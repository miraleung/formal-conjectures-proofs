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

public import Erdos706.Ws38Cert
public import Mathlib
public import Erdos706.Defs

/-!
# Spectral transfer for Erdős Problem 706

Constructs an invariant probability measure on proper $k$-colorings of a countable algebraic
plane $E \subset \mathbb{R}^2$, extracts spectral measures on $\widehat{E}$, applies Haar
rigidity to the non-continuous component, pushes the continuous component back to $\mathbb{R}^2$,
and derives a contradiction with `Ws38Cert.Hr_ge_one_64`.
-/

@[expose] public section


open Filter Real MeasureTheory Topology
open scoped EuclideanGeometry BoundedContinuousFunction RealInnerProductSpace

namespace Erdos706.Ws38

section Compactness

/-- De Bruijn–Erdős compactness for finite-color distance graphs on a subset `E ⊆ ℝ²`. -/
theorem coloring_compactness
    (E : Set ℝ²) (A : Finset ℝ) (k : ℕ)
    (hfin : ∀ P : Finset E,
      (SimpleGraph.DistancePlaneGraph (A : Set ℝ)
        (P.image Subtype.val : Set ℝ²)).Colorable k) :
    ∃ ω₀ : E → Fin k,
      ∀ x y : E, x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω₀ x ≠ ω₀ y := by
  classical
  let C : Finset E → Set (E → Fin k) := fun P =>
    {ω | ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y}
  have hC_closed : ∀ P : Finset E, IsClosed (C P) := by
    intro P
    have hEq : C P = ⋂ x ∈ P, ⋂ y ∈ P,
        {ω : E → Fin k | x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y} := by
      ext ω
      simp [C]
    rw [hEq]
    refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => ?_
    by_cases hxy : x ≠ y ∧ dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ)
    · have hset : {ω : E → Fin k | x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y} =
          (fun ω : E → Fin k => (ω x, ω y)) ⁻¹' {p : Fin k × Fin k | p.1 ≠ p.2} := by
        ext ω
        simp [hxy.1, hxy.2]
      rw [hset]
      exact (isClosed_discrete _).preimage ((continuous_apply x).prodMk (continuous_apply y))
    · have hset : {ω : E → Fin k | x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y} =
          Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h1 h2
        exact absurd ⟨h1, h2⟩ hxy
      rw [hset]
      exact isClosed_univ
  have hC_nonempty : ∀ P : Finset E, (C P).Nonempty := by
    intro P
    obtain ⟨col⟩ := hfin P
    rcases k with _ | k
    · by_cases hP : P.Nonempty
      · obtain ⟨x, hx⟩ := hP
        exact Fin.elim0 (col ⟨(x : ℝ²), Finset.mem_image_of_mem _ hx⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hP
        by_cases hE : Nonempty E
        · obtain ⟨x₀⟩ := hE
          obtain ⟨col0⟩ := hfin {x₀}
          exact Fin.elim0 (col0 ⟨(x₀ : ℝ²), by simp⟩)
        · rw [not_nonempty_iff] at hE
          exact ⟨fun x => False.elim (hE.false x), fun x hx => False.elim (hE.false x)⟩
    · refine ⟨fun x => if hx : x ∈ P then
          col ⟨(x : ℝ²), Finset.mem_image_of_mem _ hx⟩ else 0, ?_⟩
      intro x hx y hy hne hd
      simp only [hx, hy, ↓reduceDIte]
      apply col.valid
      refine ⟨fun heq => hne (Subtype.ext (by simpa using congrArg Subtype.val heq)), ?_⟩
      exact hd
  have h_inter : (⋂ P : Finset E, C P).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun P => C P) ?_ hC_nonempty (fun P => (hC_closed P).isCompact) hC_closed
    intro P Q
    refine ⟨P ∪ Q, ?_, ?_⟩
    · intro ω hω x hx y hy hne hd
      exact hω x (Finset.mem_union_left Q hx) y (Finset.mem_union_left Q hy) hne hd
    · intro ω hω x hx y hy hne hd
      exact hω x (Finset.mem_union_right P hx) y (Finset.mem_union_right P hy) hne hd
  obtain ⟨ω₀, hω₀⟩ := h_inter
  refine ⟨ω₀, fun x y hne hd => ?_⟩
  exact (Set.mem_iInter.mp hω₀ {x, y}) x (by simp) y (by simp) hne hd

end Compactness

section AlgebraicPlane

/-- Abstract interface for the countable algebraic plane `(E, K)` and its action on `ℝ²`. -/
structure SpectralPlaneData where
  E : Submodule ℚ ℝ²
  [countable_E : Countable E]
  K : Type
  [commGroup_K : CommGroup K]
  [countable_K : Countable K]
  act : K →* (ℝ² ≃ₗᵢ[ℝ] ℝ²)
  act_mem : ∀ k (x : E), act k (x : ℝ²) ∈ E
  span_E : Submodule.span ℝ (E : Set ℝ²) = ⊤
  dense_K : ∀ e : E, (e : ℝ²) ≠ 0 →
    Metric.sphere (0 : ℝ²) ‖(e : ℝ²)‖ ⊆ closure (Set.range (fun k : K => act k (e : ℝ²)))

attribute [instance] SpectralPlaneData.countable_E
attribute [instance] SpectralPlaneData.commGroup_K
attribute [instance] SpectralPlaneData.countable_K

/-- The action of `K` on `P.E`. -/
noncomputable def kAct (P : SpectralPlaneData) (κ : P.K) (x : P.E) : P.E :=
  ⟨P.act κ (x : ℝ²), P.act_mem κ x⟩

@[simp]
lemma kAct_coe (P : SpectralPlaneData) (κ : P.K) (x : P.E) :
    (kAct P κ x : ℝ²) = P.act κ (x : ℝ²) := rfl

lemma kAct_add (P : SpectralPlaneData) (κ : P.K) (x y : P.E) :
    kAct P κ (x + y) = kAct P κ x + kAct P κ y := by
  ext1
  simp [kAct, map_add]

lemma kAct_mul (P : SpectralPlaneData) (κ₁ κ₂ : P.K) (x : P.E) :
    kAct P (κ₁ * κ₂) x = kAct P κ₁ (kAct P κ₂ x) := by
  ext1
  simp [kAct, map_mul]

lemma kAct_one (P : SpectralPlaneData) (x : P.E) :
    kAct P 1 x = x := by
  ext1
  simp [kAct]

end AlgebraicPlane

section InvariantMeasure

/-- The set of proper `k`-colorings of `P.E` for distance set `A`. -/
def omegaSet (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ) : Set (P.E → Fin k) :=
  {ω : P.E → Fin k | ∀ x y : P.E, x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y}

/-- The compact space of proper `k`-colorings of `P.E` for distance set `A`. -/
abbrev Omega (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ) : Type :=
  (omegaSet P A k : Type)

lemma isClosed_omegaSet (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ) :
    IsClosed (omegaSet P A k) := by
  classical
  have hEq : omegaSet P A k =
      ⋂ x : P.E, ⋂ y : P.E,
        {ω : P.E → Fin k | x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y} := by
    ext ω
    simp [omegaSet]
  rw [hEq]
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  by_cases hxy : x ≠ y ∧ dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ)
  · have hset : {ω : P.E → Fin k | x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y} =
        (fun ω : P.E → Fin k => (ω x, ω y)) ⁻¹' {p : Fin k × Fin k | p.1 ≠ p.2} := by
      ext ω
      simp [hxy.1, hxy.2]
    rw [hset]
    exact (isClosed_discrete _).preimage ((continuous_apply x).prodMk (continuous_apply y))
  · have hset : {ω : P.E → Fin k | x ≠ y → dist (x : ℝ²) (y : ℝ²) ∈ (A : Set ℝ) → ω x ≠ ω y} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hxy
    rw [hset]
    exact isClosed_univ

instance instCompactSpaceOmega (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ) :
    CompactSpace (Omega P A k) :=
  isCompact_iff_compactSpace.mp (isClosed_omegaSet P A k).isCompact

/-- Translation of a coloring by `x : P.E`. -/
noncomputable def shiftE {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (x : P.E) (ω : Omega P A k) : Omega P A k :=
  ⟨fun y => ω.1 (y + x), fun y z hne hd => by
    apply ω.2 (y + x) (z + x) (fun h => hne (add_right_cancel h))
    simpa [dist_eq_norm] using hd⟩

lemma continuous_shiftE {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ} (x : P.E) :
    Continuous (shiftE (P := P) (A := A) (k := k) x) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun y => ?_
  exact (continuous_apply (y + x)).comp continuous_subtype_val

/-- Rotation of a coloring by `κ : P.K`. -/
noncomputable def rotK {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (κ : P.K) (ω : Omega P A k) : Omega P A k :=
  ⟨fun y => ω.1 (kAct P κ⁻¹ y), fun y z hne hd => by
    apply ω.2 (kAct P κ⁻¹ y) (kAct P κ⁻¹ z)
    · intro h
      apply hne
      have h1 := congrArg (kAct P κ) h
      simpa [← kAct_mul, kAct_one] using h1
    · have hdist : dist (kAct P κ⁻¹ y : ℝ²) (kAct P κ⁻¹ z : ℝ²) = dist (y : ℝ²) (z : ℝ²) := by
        simp only [kAct_coe, dist_eq_norm, ← map_sub]
        exact (P.act κ⁻¹).norm_map _
      rwa [hdist]⟩

lemma continuous_rotK {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ} (κ : P.K) :
    Continuous (rotK (P := P) (A := A) (k := k) κ) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun y => ?_
  exact (continuous_apply (kAct P κ⁻¹ y)).comp continuous_subtype_val

lemma rotK_shiftE {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (κ : P.K) (x : P.E) (ω : Omega P A k) :
    rotK κ (shiftE x ω) = shiftE (kAct P κ x) (rotK κ ω) := by
  ext y
  simp only [rotK, shiftE]
  congr 1
  rw [kAct_add, ← kAct_mul, inv_mul_cancel, kAct_one]

/-- Uniform average of a nonempty finite family of probability measures. -/
noncomputable def avgProb {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨((Fintype.card ι : ENNReal)⁻¹) • ∑ i : ι, (f i : Measure X), by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

lemma avgProb_integral {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ProbabilityMeasure X) (φ : X →ᵇ ℝ) :
    ∫ x, φ x ∂(avgProb f) = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ x, φ x ∂(f i) := by
  change ∫ x, φ x ∂(((Fintype.card ι : ENNReal)⁻¹) • ∑ i : ι, (f i : Measure X)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure]
  · rfl
  · intro i _
    exact φ.integrable _

lemma avgProb_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ProbabilityMeasure X)
    {g : X → Y} (hg : Measurable g) :
    (avgProb f).map g = avgProb (fun i => (f i).map g) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  simp only [ProbabilityMeasure.map, ProbabilityMeasure.coe_mk, avgProb,
    Measure.map_apply hg hs, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]

lemma card_filter_eq_slice {n : ℕ} (i : Fin n) (m : Fin (n + 1)) :
    (Finset.univ.filter (fun c : Fin n → Fin (n + 1) => c i = m)).card * (n + 1) =
      Fintype.card (Fin n → Fin (n + 1)) := by
  classical
  have hconst : ∀ m' : Fin (n + 1),
      (Finset.univ.filter (fun c : Fin n → Fin (n + 1) => c i = m')).card =
      (Finset.univ.filter (fun c : Fin n → Fin (n + 1) => c i = m)).card := by
    intro m'
    refine Finset.card_bij (fun c _ => Function.update c i m) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      simp
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      apply funext
      intro j
      by_cases hj : j = i
      · subst hj; exact hc₁.trans hc₂.symm
      · have := congrFun heq j
        simp only [Function.update_of_ne hj] at this
        exact this
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨Function.update c i m', by simp, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hc]
      · simp [Function.update_of_ne hj]
  have hsum : ∑ m' : Fin (n + 1),
      (Finset.univ.filter (fun c : Fin n → Fin (n + 1) => c i = m')).card =
      Fintype.card (Fin n → Fin (n + 1)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
  rw [Finset.sum_congr rfl (fun m' _ => hconst m'), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
  exact hsum

lemma inv_card_mul_sum_sub_le
    {G : Type*} [AddCommGroup G] (e : ℕ → G) (f : G → ℝ) (M : ℝ) (hM : ∀ g, |f g| ≤ M)
    (n i₀ : ℕ) (hn : i₀ + 1 ≤ n) :
    |(Fintype.card (Fin n → Fin (n + 1)) : ℝ)⁻¹ *
      (∑ c : Fin n → Fin (n + 1), f (e i₀ + ∑ j : Fin n, (c j : ℕ) • e j) -
       ∑ c : Fin n → Fin (n + 1), f (∑ j : Fin n, (c j : ℕ) • e j))| ≤
      (2 / (n + 1 : ℝ)) * M := by
  classical
  let ι := Fin n → Fin (n + 1)
  let i : Fin n := ⟨i₀, by omega⟩
  let S : ι → G := fun c => ∑ j : Fin n, (c j : ℕ) • e j
  let F : ι → ℝ := fun c => f (e i₀ + S c)
  let Gf : ι → ℝ := fun c => f (S c)
  let A_sub := Finset.univ.filter (fun c : ι => (c i : ℕ) < n)
  let B_sub := Finset.univ.filter (fun c : ι => 0 < (c i : ℕ))
  have hcancel : ∑ c ∈ A_sub, F c = ∑ c ∈ B_sub, Gf c := by
    refine Finset.sum_bij (fun c hc =>
      Function.update c i ⟨(c i : ℕ) + 1, by
        simp only [A_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩)
      ?_ ?_ ?_ ?_
    · intro c hc
      simp only [B_sub, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      apply funext
      intro j
      by_cases hj : j = i
      · subst hj
        have h1 : (c₁ i : ℕ) + 1 = (c₂ i : ℕ) + 1 := by
          simpa using congrArg Fin.val (congrFun heq i)
        exact Fin.ext (by omega)
      · simpa [Function.update_of_ne hj] using congrFun heq j
    · intro c hc
      simp only [B_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨Function.update c i ⟨(c i : ℕ) - 1, by omega⟩, ?_, ?_⟩
      · simp only [A_sub, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        omega
      · apply funext
        intro j
        by_cases hj : j = i
        · subst hj; apply Fin.ext; simp; omega
        · simp [Function.update_of_ne hj]
    · intro c hc
      simp only [F, Gf, S]
      congr 1
      have hsum_upd : ∑ j : Fin n,
          ((Function.update c i ⟨(c i : ℕ) + 1, by
            simp only [A_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩ j : ℕ) •
            e j) = e i₀ + ∑ j : Fin n, (c j : ℕ) • e j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j => (c j : ℕ) • e j) (Finset.mem_univ i)]
        have her : ∑ j ∈ Finset.univ.erase i,
            ((Function.update c i ⟨(c i : ℕ) + 1, by
              simp only [A_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩ j : ℕ) •
              e j) = ∑ j ∈ Finset.univ.erase i, (c j : ℕ) • e j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [her, Function.update_self]
        simp only [add_smul, one_smul, i]
        abel
      rw [hsum_upd]
  have hsplitF : ∑ c : ι, F c = (∑ c ∈ A_sub, F c) + (∑ c ∈ A_subᶜ, F c) :=
    (Finset.sum_add_sum_compl A_sub F).symm
  have hsplitG : ∑ c : ι, Gf c = (∑ c ∈ B_sub, Gf c) + (∑ c ∈ B_subᶜ, Gf c) :=
    (Finset.sum_add_sum_compl B_sub Gf).symm
  change |(Fintype.card ι : ℝ)⁻¹ * (∑ c : ι, F c - ∑ c : ι, Gf c)| ≤ _
  rw [hsplitF, hsplitG, hcancel]
  have hsub_eq : (∑ c ∈ B_sub, Gf c) + (∑ c ∈ A_subᶜ, F c) -
      ((∑ c ∈ B_sub, Gf c) + (∑ c ∈ B_subᶜ, Gf c)) =
      (∑ c ∈ A_subᶜ, F c) - (∑ c ∈ B_subᶜ, Gf c) := by ring
  rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hA_card : A_subᶜ.card * (n + 1) = Fintype.card ι := by
    have hEq : A_subᶜ = Finset.univ.filter (fun c : ι => c i = ⟨n, by omega⟩) := by
      ext c
      simp only [A_sub, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, Fin.ext_iff]
      omega
    rw [hEq]
    exact card_filter_eq_slice i ⟨n, by omega⟩
  have hB_card : B_subᶜ.card * (n + 1) = Fintype.card ι := by
    have hEq : B_subᶜ = Finset.univ.filter (fun c : ι => c i = 0) := by
      ext c
      simp only [B_sub, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, Nat.le_zero, Fin.ext_iff, Fin.val_zero]
    rw [hEq]
    exact card_filter_eq_slice i 0
  have hsum_bd : |∑ c ∈ A_subᶜ, F c - ∑ c ∈ B_subᶜ, Gf c| ≤
      (A_subᶜ.card : ℝ) * M + (B_subᶜ.card : ℝ) * M := by
    calc |∑ c ∈ A_subᶜ, F c - ∑ c ∈ B_subᶜ, Gf c|
        ≤ |∑ c ∈ A_subᶜ, F c| + |∑ c ∈ B_subᶜ, Gf c| := abs_sub _ _
      _ ≤ (∑ c ∈ A_subᶜ, |F c|) + (∑ c ∈ B_subᶜ, |Gf c|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _ ∈ A_subᶜ, M) + (∑ _ ∈ B_subᶜ, M) :=
          add_le_add (Finset.sum_le_sum fun c _ => hM _) (Finset.sum_le_sum fun c _ => hM _)
      _ = (A_subᶜ.card : ℝ) * M + (B_subᶜ.card : ℝ) * M := by simp [nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hA_real : (Fintype.card ι : ℝ)⁻¹ * (A_subᶜ.card : ℝ) = (n + 1 : ℝ)⁻¹ := by
    have h1 : (A_subᶜ.card : ℝ) * (n + 1 : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hA_card
    field_simp; linarith
  have hB_real : (Fintype.card ι : ℝ)⁻¹ * (B_subᶜ.card : ℝ) = (n + 1 : ℝ)⁻¹ := by
    have h1 : (B_subᶜ.card : ℝ) * (n + 1 : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hB_card
    field_simp; linarith
  calc (Fintype.card ι : ℝ)⁻¹ * |∑ c ∈ A_subᶜ, F c - ∑ c ∈ B_subᶜ, Gf c|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((A_subᶜ.card : ℝ) * M + (B_subᶜ.card : ℝ) * M) := by gcongr
    _ = ((Fintype.card ι : ℝ)⁻¹ * (A_subᶜ.card : ℝ) +
          (Fintype.card ι : ℝ)⁻¹ * (B_subᶜ.card : ℝ)) * M := by ring
    _ = ((n + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹) * M := by rw [hA_real, hB_real]
    _ = (2 / (n + 1 : ℝ)) * M := by ring

noncomputable def avgSeq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Type*} [AddCommGroup G]
    (act : G → X → X) (_hact_cont : ∀ g, Continuous (act g))
    (e : ℕ → G) (μ₀ : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  avgProb (fun c : Fin n → Fin (n + 1) =>
    μ₀.map (act (∑ i : Fin n, (c i : ℕ) • e i)))

lemma tendsto_avgProb_map_sub
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {G : Type*} [AddCommGroup G]
    (act : G → X → X)
    (hact_add : ∀ g h x, act (g + h) x = act g (act h x))
    (hact_cont : ∀ g, Continuous (act g))
    (e : ℕ → G) (μ₀ : ProbabilityMeasure X) (φb : X →ᵇ ℝ) (i₀ : ℕ) :
    Tendsto (fun n : ℕ =>
      |∫ x, φb x ∂((avgSeq act hact_cont e μ₀ n).map (act (e i₀))) -
       ∫ x, φb x ∂(avgSeq act hact_cont e μ₀ n)|)
      Filter.atTop (nhds 0) := by
  have hbd : ∀ n ≥ i₀ + 1,
      |∫ x, φb x ∂((avgSeq act hact_cont e μ₀ n).map (act (e i₀))) -
       ∫ x, φb x ∂(avgSeq act hact_cont e μ₀ n)| ≤
        (2 / (n + 1 : ℝ)) * ‖φb‖ := by
    intro n hn
    let ι := Fin n → Fin (n + 1)
    let S : ι → G := fun c => ∑ j : Fin n, (c j : ℕ) • e j
    let f : G → ℝ := fun g => ∫ x, φb (act g x) ∂(μ₀ : Measure X)
    have hf_bd : ∀ g, |f g| ≤ ‖φb‖ := fun g => by
      calc |f g| ≤ ∫ x, |φb (act g x)| ∂(μ₀ : Measure X) := abs_integral_le_integral_abs
        _ ≤ ∫ _, ‖φb‖ ∂(μ₀ : Measure X) := by
            refine integral_mono
              (Integrable.of_bound
                (φb.continuous.comp (hact_cont g)).abs.aestronglyMeasurable ‖φb‖
                (ae_of_all _ fun x => by
                  simpa [Real.norm_eq_abs] using φb.norm_coe_le_norm _))
              (integrable_const _) fun x => φb.norm_coe_le_norm _
        _ = ‖φb‖ := by simp
    have h_lhs : ∫ x, φb x ∂((avgSeq act hact_cont e μ₀ n).map (act (e i₀))) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ c : ι, f (e i₀ + S c) := by
      rw [avgSeq, avgProb_map (fun c : ι => μ₀.map (act (S c)))
        (hact_cont (e i₀)).measurable, avgProb_integral]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (hact_cont (e i₀)).measurable (hact_cont (S c)).measurable,
        integral_map ((hact_cont (e i₀)).comp (hact_cont (S c))).measurable.aemeasurable
          φb.continuous.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Function.comp_apply, hact_add]
    have h_rhs : ∫ x, φb x ∂(avgSeq act hact_cont e μ₀ n) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ c : ι, f (S c) := by
      rw [avgSeq, avgProb_integral]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map (hact_cont (S c)).measurable.aemeasurable
          φb.continuous.aestronglyMeasurable]
    rw [h_lhs, h_rhs, ← mul_sub]
    exact inv_card_mul_sum_sub_le e f ‖φb‖ hf_bd n i₀ hn
  have htend0 : Tendsto (fun n : ℕ => (2 / (n + 1 : ℝ)) * ‖φb‖) Filter.atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h1.mul_const ‖φb‖
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ htend0
  filter_upwards [Filter.eventually_ge_atTop (i₀ + 1)] with n hn
  exact hbd n hn

/-- Averaging a countable `AddCommGroup` acting continuously on a compact `T2` space produces
an invariant probability measure inside any closed, average-closed, invariant set `M`. -/
theorem exists_invariant_prob_of_addCommGroup
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {G : Type*} [AddCommGroup G] [Countable G]
    (act : G → X → X)
    (hact_add : ∀ g h x, act (g + h) x = act g (act h x))
    (hact_cont : ∀ g, Continuous (act g))
    (M : Set (ProbabilityMeasure X)) (hM_closed : IsClosed M)
    (hM_avg : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ProbabilityMeasure X),
      (∀ i, f i ∈ M) → avgProb f ∈ M)
    (hM_act : ∀ g (μ : ProbabilityMeasure X), μ ∈ M →
      μ.map (act g) ∈ M)
    (μ₀ : ProbabilityMeasure X) (hμ₀ : μ₀ ∈ M) :
    ∃ μ ∈ M, ∀ g : G, μ.map (act g) = μ := by
  classical
  have : Nonempty G := ⟨0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let seq : ℕ → ProbabilityMeasure X := avgSeq act hact_cont e μ₀
  have hseq_mem : ∀ n, seq n ∈ M := by
    intro n
    dsimp only [seq, avgSeq]
    apply hM_avg
    intro c
    exact hM_act _ μ₀ hμ₀
  obtain ⟨μ, -, hμ_cluster⟩ := isCompact_univ.exists_clusterPt (f := Filter.map seq Filter.atTop)
    (by simp)
  have hμ_M : μ ∈ M := by
    rw [← hM_closed.closure_eq, mem_closure_iff_clusterPt]
    exact hμ_cluster.mono
      (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hseq_mem)))
  refine ⟨μ, hμ_M, fun g => ?_⟩
  obtain ⟨i₀, rfl⟩ := he g
  let := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  refine ProbabilityMeasure.toMeasure_injective ?_
  refine congrArg FiniteMeasure.toMeasure
    (FiniteMeasure.ext_of_forall_integral_eq
      (μ := (μ.map (act (e i₀))).toFiniteMeasure)
      (ν := μ.toFiniteMeasure) fun φb => ?_)
  let g_fn : ProbabilityMeasure X → ℝ := fun ν =>
    |∫ x, φb x ∂(ν.map (act (e i₀))) - ∫ x, φb x ∂ν|
  have hdiff_tendsto : Tendsto (g_fn ∘ seq) Filter.atTop (nhds 0) :=
    tendsto_avgProb_map_sub act hact_add hact_cont e μ₀ φb i₀
  have h_cont : Continuous g_fn :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φb).comp
      (ProbabilityMeasure.continuous_map (hact_cont (e i₀)))).sub
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φb) |>.abs
  have hcl : ClusterPt (g_fn μ) (Filter.map (g_fn ∘ seq) Filter.atTop) := by
    rw [← Filter.map_map]
    exact hμ_cluster.map h_cont.continuousAt tendsto_map
  have hne : (nhds (g_fn μ) ⊓ nhds 0).NeBot := hcl.mono hdiff_tendsto
  have heq0 : g_fn μ = 0 := eq_of_nhds_neBot hne
  rw [abs_eq_zero, sub_eq_zero] at heq0
  exact heq0

/-- Existence of an `E`- and `K`-invariant probability measure on `Omega P A k`. -/
theorem exists_invariant_prob_Omega
    (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ)
    (hnonempty : Nonempty (Omega P A k)) :
    ∃ μ : ProbabilityMeasure (Omega P A k),
      (∀ x : P.E, μ.map (shiftE x) = μ) ∧
      (∀ κ : P.K, μ.map (rotK κ) = μ) := by
  classical
  obtain ⟨ω₀⟩ := hnonempty
  let μ₀ : ProbabilityMeasure (Omega P A k) := ⟨Measure.dirac ω₀, inferInstance⟩
  obtain ⟨μ_E, -, hμ_E⟩ := exists_invariant_prob_of_addCommGroup
    (X := Omega P A k)
    (act := fun (x : P.E) (ω : Omega P A k) => shiftE x ω)
    (fun x y ω => by ext z; simp [shiftE, add_assoc])
    continuous_shiftE
    Set.univ isClosed_univ (fun _ _ => Set.mem_univ _) (fun _ _ _ => Set.mem_univ _)
    μ₀ (Set.mem_univ _)
  let M_E : Set (ProbabilityMeasure (Omega P A k)) :=
    {ν | ∀ x : P.E, ν.map (shiftE x) = ν}
  have hM_E_closed : IsClosed M_E := by
    have hEq : M_E = ⋂ x : P.E, ⋂ φ : (Omega P A k) →ᵇ ℝ,
        {ν : ProbabilityMeasure (Omega P A k) |
          ∫ ω, φ ω ∂(ν.map (shiftE x)) = ∫ ω, φ ω ∂ν} := by
      ext ν
      simp only [M_E, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h x φ; rw [h x]
      · intro h x
        let := TopologicalSpace.metrizableSpace_of_t3_secondCountable (Omega P A k)
        apply ProbabilityMeasure.toMeasure_injective
        refine congrArg FiniteMeasure.toMeasure
          (FiniteMeasure.ext_of_forall_integral_eq
            (μ := (ν.map (shiftE x)).toFiniteMeasure)
            (ν := ν.toFiniteMeasure) fun φ => ?_)
        exact h x φ
    rw [hEq]
    refine isClosed_iInter fun x => isClosed_iInter fun φ => ?_
    exact isClosed_eq
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
        (ProbabilityMeasure.continuous_map (continuous_shiftE x)))
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)
  have hM_E_avg : ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (f : ι → ProbabilityMeasure (Omega P A k)), (∀ i, f i ∈ M_E) → avgProb f ∈ M_E := by
    intro ι _ _ f hf x
    rw [avgProb_map _ (continuous_shiftE x).measurable]
    exact congrArg avgProb (funext fun i => hf i x)
  have hM_E_rot : ∀ κ : Additive P.K, ∀ ν : ProbabilityMeasure (Omega P A k), ν ∈ M_E →
      ν.map (rotK (Additive.toMul κ)) ∈ M_E := by
    intro κ ν hν x
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν : Measure (Omega P A k)).map (rotK (Additive.toMul κ))).map (shiftE x) =
      (ν : Measure (Omega P A k)).map (rotK (Additive.toMul κ))
    rw [Measure.map_map (continuous_shiftE x).measurable (continuous_rotK _).measurable]
    have hcomm : shiftE (A := A) (k := k) x ∘ rotK (Additive.toMul κ) =
        rotK (Additive.toMul κ) ∘ shiftE (kAct P (Additive.toMul κ)⁻¹ x) := by
      ext ω y
      simp only [Function.comp_apply, rotK_shiftE, ← kAct_mul, mul_inv_cancel, kAct_one]
    rw [hcomm, ← Measure.map_map (continuous_rotK _).measurable (continuous_shiftE _).measurable]
    have hinv := congrArg ProbabilityMeasure.toMeasure (hν (kAct P (Additive.toMul κ)⁻¹ x))
    change (ν : Measure (Omega P A k)).map (shiftE (kAct P (Additive.toMul κ)⁻¹ x)) =
      (ν : Measure (Omega P A k)) at hinv
    rw [hinv]
  have : Countable (Additive P.K) := inferInstanceAs (Countable P.K)
  obtain ⟨μ, hμ_E', hμ_K⟩ := exists_invariant_prob_of_addCommGroup
    (X := Omega P A k)
    (act := fun (κ : Additive P.K) (ω : Omega P A k) => rotK (Additive.toMul κ) ω)
    (fun κ₁ κ₂ ω => by
      ext y
      simp only [rotK, toMul_add, mul_inv_rev, kAct_mul])
    (fun κ => continuous_rotK (Additive.toMul κ))
    M_E hM_E_closed hM_E_avg hM_E_rot μ_E hμ_E
  exact ⟨μ, hμ_E', fun κ => hμ_K (Additive.ofMul κ)⟩

end InvariantMeasure

section SpectralMeasure

/-- The Pontryagin dual `DualE P = AddChar P.E Circle` with the topology of pointwise
convergence on `P.E`. -/
abbrev DualE (P : SpectralPlaneData) : Type := AddChar P.E Circle

noncomputable instance instTopologicalSpaceDualE (P : SpectralPlaneData) :
    TopologicalSpace (DualE P) :=
  TopologicalSpace.induced (fun χ : DualE P => (χ : P.E → Circle)) inferInstance

lemma isInducing_coe_dualE (P : SpectralPlaneData) :
    Topology.IsInducing (fun χ : DualE P => (χ : P.E → Circle)) := ⟨rfl⟩

lemma isClosed_range_coe_dualE (P : SpectralPlaneData) :
    IsClosed (Set.range (fun χ : DualE P => (χ : P.E → Circle))) := by
  have hEq : Set.range (fun χ : DualE P => (χ : P.E → Circle)) =
      {f : P.E → Circle | f 0 = 1} ∩
      ⋂ x : P.E, ⋂ y : P.E, {f : P.E → Circle | f (x + y) = f x * f y} := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨χ, rfl⟩
      exact ⟨χ.map_zero_eq_one, fun x y => χ.map_add_eq_mul x y⟩
    · rintro ⟨h0, hadd⟩
      exact ⟨⟨f, h0, hadd⟩, rfl⟩
  rw [hEq]
  refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  exact isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y))

lemma isClosedEmbedding_coe_dualE (P : SpectralPlaneData) :
    Topology.IsClosedEmbedding (fun χ : DualE P => (χ : P.E → Circle)) :=
  ⟨⟨isInducing_coe_dualE P, DFunLike.coe_injective⟩, isClosed_range_coe_dualE P⟩

instance instT2SpaceDualE (P : SpectralPlaneData) : T2Space (DualE P) :=
  (isClosedEmbedding_coe_dualE P).toIsEmbedding.t2Space

instance instSecondCountableDualE (P : SpectralPlaneData) : SecondCountableTopology (DualE P) :=
  (isInducing_coe_dualE P).secondCountableTopology

instance instCompactSpaceDualE (P : SpectralPlaneData) : CompactSpace (DualE P) :=
  (isClosedEmbedding_coe_dualE P).compactSpace

noncomputable instance instMeasurableSpaceDualE (P : SpectralPlaneData) :
    MeasurableSpace (DualE P) :=
  borel (DualE P)

instance instBorelSpaceDualE (P : SpectralPlaneData) : BorelSpace (DualE P) := ⟨rfl⟩

instance instIsTopologicalGroupDualE (P : SpectralPlaneData) : IsTopologicalGroup (DualE P) where
  continuous_mul := by
    rw [(isInducing_coe_dualE P).continuous_iff]
    have hcont : Continuous (fun χ : DualE P => (χ : P.E → Circle)) := continuous_induced_dom
    exact (hcont.comp continuous_fst).mul (hcont.comp continuous_snd)
  continuous_inv := by
    rw [(isInducing_coe_dualE P).continuous_iff]
    have hcont : Continuous (fun χ : DualE P => (χ : P.E → Circle)) := continuous_induced_dom
    have hEq : (fun χ : DualE P => (χ : P.E → Circle)) ∘ Inv.inv =
        (fun χ : DualE P => (χ : P.E → Circle))⁻¹ := by
      ext χ x
      simp [AddChar.inv_apply, AddChar.map_neg_eq_inv]
    rw [hEq]
    exact hcont.inv

/-- The canonical embedding `j : ℝ² → DualE P`, `ξ ↦ (x ↦ exp(i ⟪x, ξ⟫))`. -/
noncomputable def jMap (P : SpectralPlaneData) (ξ : ℝ²) : DualE P where
  toFun x := Circle.exp (inner ℝ (x : ℝ²) ξ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [inner_add_left, Circle.exp_add]

lemma continuous_jMap (P : SpectralPlaneData) : Continuous (jMap P) := by
  rw [(isInducing_coe_dualE P).continuous_iff]
  refine continuous_pi fun x => ?_
  change Continuous (fun ξ : ℝ² => (⟨Complex.exp (inner ℝ (x : ℝ²) ξ * Complex.I),
    (Circle.exp (inner ℝ (x : ℝ²) ξ)).2⟩ : Circle))
  exact Continuous.subtype_mk
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const)) _

lemma jMap_add (P : SpectralPlaneData) (ξ₁ ξ₂ : ℝ²) :
    jMap P (ξ₁ + ξ₂) = jMap P ξ₁ * jMap P ξ₂ := by
  apply AddChar.ext
  intro x
  simp [jMap, inner_add_right, Circle.exp_add]

lemma jMap_zero (P : SpectralPlaneData) : jMap P 0 = 1 := by
  apply AddChar.ext
  intro x
  simp [jMap]

lemma injective_jMap (P : SpectralPlaneData) : Function.Injective (jMap P) := by
  intro ξ₁ ξ₂ h
  have horth : ∀ x : P.E, inner ℝ (x : ℝ²) (ξ₁ - ξ₂) = 0 := by
    intro x
    by_contra hne
    have hexp1 : Circle.exp (inner ℝ (x : ℝ²) (ξ₁ - ξ₂)) = 1 := by
      have hx := DFunLike.congr_fun h x
      simp only [jMap, AddChar.coe_mk] at hx
      simp [inner_sub_right, Circle.exp_sub, hx]
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp1
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      exact hne hm
    let n : ℤ := 2 * m
    let q : ℚ := (n : ℚ)⁻¹
    let x' : P.E := q • x
    have hexp2 : Circle.exp (inner ℝ (x' : ℝ²) (ξ₁ - ξ₂)) = 1 := by
      have hx' := DFunLike.congr_fun h x'
      simp only [jMap, AddChar.coe_mk] at hx'
      simp [inner_sub_right, Circle.exp_sub, hx']
    obtain ⟨m', hm'⟩ := Circle.exp_eq_one.mp hexp2
    have hval : inner ℝ (x' : ℝ²) (ξ₁ - ξ₂) = Real.pi := by
      change inner ℝ ((q : ℝ) • (x : ℝ²)) (ξ₁ - ξ₂) = Real.pi
      rw [real_inner_smul_left, hm]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hm0
      simp only [q, Rat.cast_inv, Rat.cast_intCast, n]
      push_cast
      field_simp [hn0]
    rw [hval] at hm'
    have hpi : (1 : ℝ) = (m' : ℝ) * 2 := by
      have := congrArg (· / Real.pi) hm'
      field_simp [Real.pi_ne_zero] at this ⊢
      linarith
    have h2 : (1 : ℤ) = m' * 2 := by exact_mod_cast hpi
    omega
  have hsub : ξ₁ - ξ₂ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have hmem : ξ₁ - ξ₂ ∈ Submodule.span ℝ (P.E : Set ℝ²) := by
      rw [P.span_E]; trivial
    refine Submodule.span_induction (p := fun y _ => inner ℝ y (ξ₁ - ξ₂) = 0)
      (fun y hy => horth ⟨y, hy⟩) (by simp)
      (fun y z _ _ hy hz => by rw [inner_add_left, hy, hz, add_zero])
      (fun c y _ hy => by rw [real_inner_smul_left, hy, mul_zero]) hmem
  exact sub_eq_zero.mp hsub

/-- Haar probability measure on `DualE P`. -/
noncomputable def haarD (P : SpectralPlaneData) : Measure (DualE P) :=
  Measure.haarMeasure ⊤

instance instIsProbabilityMeasureHaarD (P : SpectralPlaneData) :
    IsProbabilityMeasure (haarD P) := by
  constructor
  exact Measure.haarMeasure_self

instance instIsMulLeftInvariantHaarD (P : SpectralPlaneData) :
    (haarD P).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure ⊤

lemma integral_eval_haarD (P : SpectralPlaneData) (w : P.E) :
    ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(haarD P) = if w = 0 then 1 else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp
  · simp only [hw, ↓reduceIte]
    have hw0 : (w : ℝ²) ≠ 0 := fun h => hw (Subtype.ext h)
    let ξ : ℝ² := (Real.pi / ‖(w : ℝ²)‖ ^ 2) • (w : ℝ²)
    let χ₀ : DualE P := jMap P ξ
    have hχ₀ : ((χ₀ w : Circle) : ℂ) = -1 := by
      have hinner : inner ℝ (w : ℝ²) ξ = Real.pi := by
        simp only [ξ, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hw0]
      simp only [χ₀, jMap, AddChar.coe_mk, hinner, Circle.coe_exp]
      exact Complex.exp_pi_mul_I
    have hinv : ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(haarD P) =
        ∫ χ : DualE P, (((χ₀ * χ) w : Circle) : ℂ) ∂(haarD P) :=
      (integral_mul_left_eq_self (μ := haarD P)
        (f := fun χ : DualE P => ((χ w : Circle) : ℂ)) χ₀).symm
    have hmul : ∫ χ : DualE P, (((χ₀ * χ) w : Circle) : ℂ) ∂(haarD P) =
        ((χ₀ w : Circle) : ℂ) * ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(haarD P) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun χ => ?_)
      simp [AddChar.mul_apply]
    rw [hmul, hχ₀] at hinv
    have h2 : (2 : ℂ) * ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(haarD P) = 0 := by
      linear_combination hinv
    exact mul_eq_zero.mp h2 |>.resolve_left (by norm_num)

lemma nonempty_basisIndex (P : SpectralPlaneData) :
    Nonempty (Module.Basis.ofVectorSpaceIndex ℚ P.E) := by
  by_contra h
  rw [not_nonempty_iff] at h
  let B := Module.Basis.ofVectorSpace ℚ P.E
  have hzero : ∀ x : P.E, x = 0 := by
    intro x
    have hrepr : B.repr x = 0 := by
      ext i
      exact (h.false i).elim
    rw [← B.repr.symm_apply_apply x, hrepr, map_zero]
  have hle : Submodule.span ℝ (P.E : Set ℝ²) ≤ ⊥ := by
    rw [Submodule.span_le]
    intro y hy
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    exact congrArg Subtype.val (hzero ⟨y, hy⟩)
  rw [P.span_E] at hle
  have h0 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ => (1 : ℝ)) ∈ (⊥ : Submodule ℝ ℝ²) :=
    hle trivial
  rw [Submodule.mem_bot] at h0
  have h0' := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) h0) 0
  simp at h0'

noncomputable def folnerBasis (P : SpectralPlaneData) :=
  Module.Basis.ofVectorSpace ℚ P.E

noncomputable def folnerEnum (P : SpectralPlaneData) :
    ℕ → Module.Basis.ofVectorSpaceIndex ℚ P.E :=
  letI := nonempty_basisIndex P
  Classical.choose (exists_surjective_nat (Module.Basis.ofVectorSpaceIndex ℚ P.E))

lemma folnerEnum_surjective (P : SpectralPlaneData) :
    Function.Surjective (folnerEnum P) := by
  let _ := nonempty_basisIndex P
  exact Classical.choose_spec (exists_surjective_nat (Module.Basis.ofVectorSpaceIndex ℚ P.E))

noncomputable def folnerSupp (P : SpectralPlaneData) (n : ℕ) :
    Finset (Module.Basis.ofVectorSpaceIndex ℚ P.E) :=
  (Finset.range (n + 1)).image (folnerEnum P)

def folnerDen (n : ℕ) : ℕ := Nat.factorial (n + 1)

def folnerRad (n : ℕ) : ℕ := (n + 1) * folnerDen n

noncomputable def folnerGridMap (P : SpectralPlaneData) (n : ℕ)
    (c : folnerSupp P n → ℤ) : P.E :=
  ∑ i : folnerSupp P n, ((c i : ℚ) / (folnerDen n : ℚ)) • folnerBasis P i.1

lemma injective_folnerGridMap (P : SpectralPlaneData) (n : ℕ) :
    Function.Injective (folnerGridMap P n) := by
  intro c₁ c₂ h
  ext i
  have hden : (folnerDen n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
  have hrepr := congrArg (fun x => (folnerBasis P).repr x i.1) h
  simp only [folnerGridMap, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply] at hrepr
  have hsum : ∀ (c : folnerSupp P n → ℤ),
      (∑ j : folnerSupp P n, ((c j : ℚ) / (folnerDen n : ℚ)) *
        if j.1 = i.1 then (1 : ℚ) else 0) = (c i : ℚ) / (folnerDen n : ℚ) := by
    intro c
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ i.1 := fun hji => hj (Subtype.ext hji)
      simp [hne]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum c₁, hsum c₂, div_eq_div_iff hden hden] at hrepr
  have hmul : (c₁ i : ℚ) = (c₂ i : ℚ) := mul_right_cancel₀ hden hrepr
  exact_mod_cast hmul

/-- Følner sequence of finite subsets of the countable `ℚ`-vector space `P.E`. -/
noncomputable def folnerE (P : SpectralPlaneData) (n : ℕ) : Finset P.E :=
  (Fintype.piFinset fun _ : folnerSupp P n =>
    Finset.Icc (-(folnerRad n : ℤ)) (folnerRad n : ℤ)).image (folnerGridMap P n)

lemma folnerE_nonempty (P : SpectralPlaneData) (n : ℕ) : (folnerE P n).Nonempty := by
  refine ⟨folnerGridMap P n 0, Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  intro _
  simp [Finset.mem_Icc]

lemma folnerE_card (P : SpectralPlaneData) (n : ℕ) :
    (folnerE P n).card = (2 * folnerRad n + 1) ^ (folnerSupp P n).card := by
  rw [folnerE, Finset.card_image_of_injective _ (injective_folnerGridMap P n),
    Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
  congr 1
  omega

lemma card_Icc_shift_not_mem (R : ℕ) (m : ℤ) :
    ((Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
      (fun z => z + m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ))).card ≤ m.natAbs := by
  by_cases hm : 0 ≤ m
  · have hsub : (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun z => z + m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)) ⊆
        Finset.Icc ((R : ℤ) - m + 1) (R : ℤ) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hz ⊢
      rcases hz with ⟨⟨hz1, hz2⟩, hnot⟩
      exact ⟨by linarith [hnot (by linarith)], hz2⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  · have hsub : (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun z => z + m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)) ⊆
        Finset.Icc (-(R : ℤ)) (-(R : ℤ) - m - 1) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hz ⊢
      rcases hz with ⟨⟨hz1, hz2⟩, hnot⟩
      have hz_lt : z + m < -(R : ℤ) := by
        by_contra hge
        exact absurd (by linarith : z + m ≤ (R : ℤ)) (not_le.mpr (hnot (not_lt.mp hge)))
      exact ⟨hz1, by linarith⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega

lemma folnerE_folner (P : SpectralPlaneData) (w : P.E) :
    Tendsto (fun n => (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) /
      ((folnerE P n).card : ℝ)) atTop (nhds 0) := by
  classical
  let T := ((folnerBasis P).repr w).support
  let N₀ : ℕ := T.sup (fun i => Classical.choose (folnerEnum_surjective P i))
  let N₁ : ℕ := max N₀ (T.sup (fun i => ((folnerBasis P).repr w i).den))
  let C : ℝ := ∑ i ∈ T, |(((folnerBasis P).repr w i : ℚ) : ℝ)|
  have hbound : ∀ n ≥ N₁,
      (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) /
        ((folnerE P n).card : ℝ) ≤ C / (2 * (n + 1 : ℝ)) := by
    intro n hn
    have hT_sub : T ⊆ folnerSupp P n := by
      intro i hi
      simp only [folnerSupp, Finset.mem_image, Finset.mem_range]
      refine ⟨Classical.choose (folnerEnum_surjective P i), ?_,
        Classical.choose_spec (folnerEnum_surjective P i)⟩
      have hle : Classical.choose (folnerEnum_surjective P i) ≤ N₀ :=
        Finset.le_sup (f := fun j => Classical.choose (folnerEnum_surjective P j)) hi
      omega
    have hm_exists : ∀ i ∈ T, ∃ m : ℤ,
        (m : ℚ) / (folnerDen n : ℚ) = (folnerBasis P).repr w i := by
      intro i hi
      let q := (folnerBasis P).repr w i
      have hden_le : q.den ≤ n + 1 := by
        have hsup : q.den ≤ T.sup (fun j => ((folnerBasis P).repr w j).den) :=
          Finset.le_sup (f := fun j => ((folnerBasis P).repr w j).den) hi
        omega
      have hdvd : q.den ∣ folnerDen n := Nat.dvd_factorial q.den_pos hden_le
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨q.num * (k : ℤ), ?_⟩
      have hq : (folnerBasis P).repr w i = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hk0 : (k : ℚ) ≠ 0 := by
        have hpos : 0 < k := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hk
          exact (Nat.factorial_pos (n + 1)).ne' hk
        exact_mod_cast hpos.ne'
      have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      rw [hq, hk]
      push_cast
      field_simp [hk0, hden0]
    let m : Module.Basis.ofVectorSpaceIndex ℚ P.E → ℤ := fun i =>
      if hi : i ∈ T then Classical.choose (hm_exists i hi) else 0
    have hm_eq : ∀ i ∈ T, (m i : ℚ) / (folnerDen n : ℚ) = (folnerBasis P).repr w i := by
      intro i hi
      simp only [m, hi, ↓reduceDIte]
      exact Classical.choose_spec (hm_exists i hi)
    let box := Fintype.piFinset fun _ : folnerSupp P n =>
      Finset.Icc (-(folnerRad n : ℤ)) (folnerRad n : ℤ)
    let bad (i : folnerSupp P n) : Finset (folnerSupp P n → ℤ) :=
      box.filter (fun c => c i + m i.1 ∉ Finset.Icc (-(folnerRad n : ℤ)) (folnerRad n : ℤ))
    have hfilter_sub : (folnerE P n).filter (fun x => x + w ∉ folnerE P n) ⊆
        (Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T)).biUnion
          (fun i => (bad i).image (folnerGridMap P n)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hx_mem, hx_not⟩
      rw [folnerE, Finset.mem_image] at hx_mem
      rcases hx_mem with ⟨c, hc_box, rfl⟩
      by_contra hnone
      apply hx_not
      let c' : folnerSupp P n → ℤ := fun i => if i.1 ∈ T then c i + m i.1 else c i
      have hc'_box : c' ∈ box := by
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hiT : i.1 ∈ T
        · simp only [c', hiT, ↓reduceIte]
          by_contra hnot
          apply hnone
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩,
            Finset.mem_image.mpr ⟨c, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨hc_box, hnot⟩
        · simp only [c', hiT, ↓reduceIte]
          exact (Fintype.mem_piFinset.mp hc_box) i
      have hgrid : folnerGridMap P n c' = folnerGridMap P n c + w := by
        have hw_sum : w = ∑ i : folnerSupp P n,
            (if i.1 ∈ T then ((m i.1 : ℚ) / (folnerDen n : ℚ)) else 0) •
              folnerBasis P i.1 := by
          have hrepr : w = ((folnerBasis P).repr w).sum fun i r => r • folnerBasis P i := by
            simpa [Finsupp.linearCombination_apply] using
              ((folnerBasis P).linearCombination_repr w).symm
          rw [hrepr, Finsupp.sum]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (folnerSupp P n))
            (fun i : folnerSupp P n => i.1 ∈ T)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∉ T),
              (if i.1 ∈ T then ((m i.1 : ℚ) / (folnerDen n : ℚ)) else 0) •
                folnerBasis P i.1 = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            simp [(Finset.mem_filter.mp hi).2]
          rw [h0, add_zero]
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
              (if i.1 ∈ T then ((m i.1 : ℚ) / (folnerDen n : ℚ)) else 0) •
                folnerBasis P i.1 =
              ∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
                ((folnerBasis P).repr w i.1) • folnerBasis P i.1 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiT := (Finset.mem_filter.mp hi).2
            simp only [hiT, ↓reduceIte, hm_eq i.1 hiT]
          rw [h1]
          refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
          · intro i hi
            exact ⟨⟨i, hT_sub hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          · intro i _; rfl
        rw [hw_sum, folnerGridMap, folnerGridMap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hiT : i.1 ∈ T
        · simp only [c', hiT, ↓reduceIte, ← add_smul]
          congr 1
          push_cast
          ring
        · simp [c', hiT]
      rw [← hgrid]
      exact Finset.mem_image.mpr ⟨c', hc'_box, rfl⟩
    have hbad_card : ∀ i : folnerSupp P n,
        (bad i).card ≤ (m i.1).natAbs * (2 * folnerRad n + 1) ^ ((folnerSupp P n).card - 1) := by
      intro i
      let I_bad := (Finset.Icc (-(folnerRad n : ℤ)) (folnerRad n : ℤ)).filter
        (fun z => z + m i.1 ∉ Finset.Icc (-(folnerRad n : ℤ)) (folnerRad n : ℤ))
      let S_fn : folnerSupp P n → Finset ℤ := fun j =>
        if j = i then I_bad else Finset.Icc (-(folnerRad n : ℤ)) (folnerRad n : ℤ)
      have hbad_eq : bad i = Fintype.piFinset S_fn := by
        ext c
        simp only [bad, box, Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hc, hnot⟩ j
          dsimp only [S_fn]
          by_cases hj : j = i
          · rw [ite_eq_left hj, hj]
            exact Finset.mem_filter.mpr ⟨hc i, hnot⟩
          · rw [ite_eq_right hj]
            exact hc j
        · intro hc
          refine ⟨fun j => ?_, ?_⟩
          · have := hc j
            by_cases hj : j = i
            · subst hj; simp only [S_fn, ↓reduceIte, I_bad, Finset.mem_filter] at this; exact this.1
            · simp only [S_fn, hj, ↓reduceIte] at this; exact this
          · have := hc i
            simp only [S_fn, ↓reduceIte, I_bad, Finset.mem_filter] at this
            exact this.2
      rw [hbad_eq, Fintype.card_piFinset]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (S_fn j).card) (Finset.mem_univ i)]
      have hSi : (S_fn i).card ≤ (m i.1).natAbs := by
        simp only [S_fn, ↓reduceIte, I_bad]
        exact card_Icc_shift_not_mem (folnerRad n) (m i.1)
      have hrest : ∏ j ∈ Finset.univ.erase i, (S_fn j).card =
          (2 * folnerRad n + 1) ^ ((folnerSupp P n).card - 1) := by
        have hcongr : ∀ j ∈ Finset.univ.erase i, (S_fn j).card = 2 * folnerRad n + 1 := by
          intro j hj
          have hne := Finset.ne_of_mem_erase hj
          simp only [S_fn, hne, ↓reduceIte, Int.card_Icc]
          omega
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
      rw [hrest]
      exact Nat.mul_le_mul_right _ hSi
    have hcard_le : ((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card ≤
        ∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
          (m i.1).natAbs * (2 * folnerRad n + 1) ^ ((folnerSupp P n).card - 1) := by
      calc ((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card
          ≤ ((Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T)).biUnion
              (fun i => (bad i).image (folnerGridMap P n))).card :=
            Finset.card_le_card hfilter_sub
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
              ((bad i).image (folnerGridMap P n)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
              (m i.1).natAbs * (2 * folnerRad n + 1) ^ ((folnerSupp P n).card - 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (Finset.card_image_le).trans (hbad_card i)
    have hpos_card : (0 : ℝ) < (folnerE P n).card := by
      exact_mod_cast (folnerE_nonempty P n).card_pos
    have hS_pos : 0 < (folnerSupp P n).card := by
      rw [folnerSupp, Finset.card_pos]
      exact ⟨folnerEnum P 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩
    have hcard_eq : ((folnerE P n).card : ℝ) =
        (2 * (folnerRad n : ℝ) + 1) *
          (2 * (folnerRad n : ℝ) + 1) ^ ((folnerSupp P n).card - 1) := by
      rw [folnerE_card]
      push_cast
      rw [← pow_succ', Nat.sub_add_cancel hS_pos]
    have hpow_pos : (0 : ℝ) < (2 * (folnerRad n : ℝ) + 1) ^ ((folnerSupp P n).card - 1) := by
      positivity
    have hstep1 : (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) /
        ((folnerE P n).card : ℝ) ≤
        (∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
          ((m i.1).natAbs : ℝ)) / (2 * (folnerRad n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos_card (by positivity)]
      have hcast : (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) ≤
          (∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
            ((m i.1).natAbs : ℝ)) *
            (2 * (folnerRad n : ℝ) + 1) ^ ((folnerSupp P n).card - 1) := by
        have := (Nat.cast_le (α := ℝ)).mpr hcard_le
        push_cast at this
        rwa [← Finset.sum_mul] at this
      calc (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) *
              (2 * (folnerRad n : ℝ) + 1)
          ≤ (∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
              ((m i.1).natAbs : ℝ)) *
              (2 * (folnerRad n : ℝ) + 1) ^ ((folnerSupp P n).card - 1) *
              (2 * (folnerRad n : ℝ) + 1) := by gcongr
        _ = (∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
              ((m i.1).natAbs : ℝ)) * ((folnerE P n).card : ℝ) := by
            rw [hcard_eq]; ring
    have hsum_m : (∑ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
        ((m i.1).natAbs : ℝ)) = C * (folnerDen n : ℝ) := by
      have hcongr : ∀ i ∈ Finset.univ.filter (fun i : folnerSupp P n => i.1 ∈ T),
          ((m i.1).natAbs : ℝ) =
            |(((folnerBasis P).repr w i.1 : ℚ) : ℝ)| * (folnerDen n : ℝ) := by
        intro i hi
        have hiT := (Finset.mem_filter.mp hi).2
        have hrat := congrArg (fun (q : ℚ) => (q : ℝ)) (hm_eq i.1 hiT)
        push_cast at hrat
        have hden_pos : (0 : ℝ) < (folnerDen n : ℝ) := by
          exact_mod_cast Nat.factorial_pos (n + 1)
        rw [← hrat, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne']
        have habs : ((m i.1).natAbs : ℝ) = |(m i.1 : ℝ)| := by
          have _ := congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs (m i.1))
          simp
        exact habs
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
      · intro i hi; exact ⟨⟨i, hT_sub hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · intro i _; rfl
    refine hstep1.trans ?_
    rw [hsum_m]
    have hden_pos : (0 : ℝ) < (folnerDen n : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    have hrad : (2 * (n + 1 : ℝ)) * (folnerDen n : ℝ) ≤ 2 * (folnerRad n : ℝ) + 1 := by
      simp only [folnerRad]
      push_cast
      linarith
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc C * (folnerDen n : ℝ) / (2 * (folnerRad n : ℝ) + 1)
        ≤ C * (folnerDen n : ℝ) / ((2 * (n + 1 : ℝ)) * (folnerDen n : ℝ)) := by gcongr
      _ = C / (2 * (n + 1 : ℝ)) := by
          field_simp [hden_pos.ne']
  have htend : Tendsto (fun n : ℕ => C / (2 * (n + 1 : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 1))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [div_eq_mul_inv] using h1.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [eventually_atTop]
    exact ⟨N₁, hbound⟩

lemma continuous_eval_dualE (P : SpectralPlaneData) (w : P.E) :
    Continuous (fun χ : DualE P => ((χ w : Circle) : ℂ)) :=
  continuous_subtype_val.comp ((continuous_apply w).comp continuous_induced_dom)

/-- Uniqueness of finite Borel measures on `DualE P` determined by their Fourier coefficients. -/
lemma finiteMeasure_dualE_ext (P : SpectralPlaneData)
    {ν₁ ν₂ : FiniteMeasure (DualE P)}
    (h : ∀ w : P.E,
      ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(ν₁ : Measure (DualE P)) =
      ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(ν₂ : Measure (DualE P))) :
    ν₁ = ν₂ := by
  let S : Set C(DualE P, ℂ) :=
    {f | ∃ l : List (ℂ × P.E),
      ∀ χ : DualE P, f χ = (l.map fun p => p.1 * ((χ p.2 : Circle) : ℂ)).sum}
  let A : StarSubalgebra ℂ C(DualE P, ℂ) :=
    { carrier := S
      mul_mem' := by
        rintro f g ⟨lf, hf⟩ ⟨lg, hg⟩
        refine ⟨lf.flatMap fun p => lg.map fun q => (p.1 * q.1, p.2 + q.2), fun χ => ?_⟩
        rw [ContinuousMap.mul_apply, hf χ, hg χ]
        clear hf hg f g
        induction lf with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
            List.sum_append, add_mul, ih]
          congr 1
          clear ih ps
          induction lg with
          | nil => simp
          | cons q qs ihg =>
            simp only [List.map_cons, List.sum_cons, mul_add, ihg]
            congr 1
            simp only [AddChar.map_add_eq_mul, Circle.coe_mul]
            ring
      one_mem' := ⟨[(1, 0)], fun χ => by simp⟩
      add_mem' := by
        rintro f g ⟨lf, hf⟩ ⟨lg, hg⟩
        exact ⟨lf ++ lg, fun χ => by simp [hf χ, hg χ]⟩
      zero_mem' := ⟨[], fun χ => by simp⟩
      algebraMap_mem' := fun r => ⟨[(r, 0)], fun χ => by simp⟩
      star_mem' := by
        rintro f ⟨lf, hf⟩
        refine ⟨lf.map fun p => (star p.1, -p.2), fun χ => ?_⟩
        rw [ContinuousMap.star_apply, hf χ]
        clear hf f
        induction lf with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, star_add, ih, star_mul']
          congr 1
          have hstar : star ((χ p.2 : Circle) : ℂ) = ((χ (-p.2) : Circle) : ℂ) := by
            rw [AddChar.map_neg_eq_inv]
            apply mul_left_cancel₀ (Circle.coe_ne_zero (χ p.2))
            have h1 : ((χ p.2 : Circle) : ℂ) * star ((χ p.2 : Circle) : ℂ) = 1 := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              simp [Circle.norm_coe]
            have h2 : ((χ p.2 : Circle) : ℂ) * (((χ p.2)⁻¹ : Circle) : ℂ) = 1 := by
              rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
            rw [h1, h2]
          rw [hstar, mul_comm] }
  have hsep : A.SeparatesPoints := by
    intro χ₁ χ₂ hne
    have hfun : ∃ w : P.E, χ₁ w ≠ χ₂ w := by
      by_contra hall
      push Not at hall
      exact hne (by apply AddChar.ext; intro w; exact hall w)
    obtain ⟨w, hw⟩ := hfun
    let fw : C(DualE P, ℂ) := ⟨fun χ => ((χ w : Circle) : ℂ), continuous_eval_dualE P w⟩
    refine ⟨fw, ⟨fw, ⟨[(1, w)], fun χ => by simp [fw]⟩, rfl⟩, ?_⟩
    · intro heq
      exact hw (Subtype.ext heq)
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hint_A : ∀ f ∈ A,
      ∫ χ : DualE P, f χ ∂(ν₁ : Measure (DualE P)) =
      ∫ χ : DualE P, f χ ∂(ν₂ : Measure (DualE P)) := by
    rintro f ⟨l, hf⟩
    have hfun : (f : DualE P → ℂ) =
        fun χ => (l.map fun p => p.1 * ((χ p.2 : Circle) : ℂ)).sum := funext hf
    rw [hfun]
    clear hf hfun f
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hint1 : Integrable (fun χ : DualE P => p.1 * ((χ p.2 : Circle) : ℂ))
          (ν₁ : Measure (DualE P)) :=
        (continuous_const.mul (continuous_eval_dualE P p.2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun χ : DualE P => p.1 * ((χ p.2 : Circle) : ℂ))
          (ν₂ : Measure (DualE P)) :=
        (continuous_const.mul (continuous_eval_dualE P p.2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcont_ps : Continuous
          (fun χ : DualE P => (ps.map fun q => q.1 * ((χ q.2 : Circle) : ℂ)).sum) := by
        refine continuous_list_sum _ fun q _ => ?_
        exact continuous_const.mul (continuous_eval_dualE P q.2)
      have hint_ps1 := hcont_ps.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := (ν₁ : Measure (DualE P)))
      have hint_ps2 := hcont_ps.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := (ν₂ : Measure (DualE P)))
      rw [integral_add hint1 hint_ps1, integral_add hint2 hint_ps2, ih,
        integral_const_mul, integral_const_mul, h p.2]
  have hint_all : ∀ f : C(DualE P, ℂ),
      ∫ χ : DualE P, f χ ∂(ν₁ : Measure (DualE P)) =
      ∫ χ : DualE P, f χ ∂(ν₂ : Measure (DualE P)) := by
    intro f
    have hf_mem : f ∈ A.topologicalClosure := by rw [htop]; trivial
    change f ∈ closure (A : Set C(DualE P, ℂ)) at hf_mem
    rw [mem_closure_iff_seq_limit] at hf_mem
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := hf_mem
    have hlim : ∀ (ν : FiniteMeasure (DualE P)),
        Tendsto (fun n => ∫ χ : DualE P, seq n χ ∂(ν : Measure (DualE P))) atTop
          (nhds (∫ χ : DualE P, f χ ∂(ν : Measure (DualE P)))) := by
      intro ν
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n, ‖∫ χ : DualE P, seq n χ ∂(ν : Measure (DualE P)) -
          ∫ χ : DualE P, f χ ∂(ν : Measure (DualE P))‖ ≤
          ‖seq n - f‖ * ((ν : Measure (DualE P)) Set.univ).toReal := by
        intro n
        have hint_sn := (seq n).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := (ν : Measure (DualE P)))
        have hint_f := f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := (ν : Measure (DualE P)))
        rw [← integral_sub hint_sn hint_f]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle_pt : ∀ χ : DualE P, ‖seq n χ - f χ‖ ≤ ‖seq n - f‖ := fun χ =>
          ContinuousMap.norm_coe_le_norm (seq n - f) χ
        have hbound : ∫ χ : DualE P, ‖seq n χ - f χ‖ ∂(ν : Measure (DualE P)) ≤
            ∫ _ : DualE P, ‖seq n - f‖ ∂(ν : Measure (DualE P)) := by
          refine integral_mono ?_ (integrable_const _) hle_pt
          exact (hint_sn.sub hint_f).norm
        simpa [Measure.real_def, smul_eq_mul, mul_comm] using hbound
      have ht0 : Tendsto (fun n => ‖seq n - f‖ * ((ν : Measure (DualE P)) Set.univ).toReal)
          atTop (nhds 0) := by
        have hnorm : Tendsto (fun n => ‖seq n - f‖) atTop (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hseq_tend
        simpa using hnorm.mul_const ((ν : Measure (DualE P)) Set.univ).toReal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hle)
    have hconst : (fun n => ∫ χ : DualE P, seq n χ ∂(ν₁ : Measure (DualE P))) =
        (fun n => ∫ χ : DualE P, seq n χ ∂(ν₂ : Measure (DualE P))) := by
      ext n
      exact hint_A (seq n) (hseq_mem n)
    have hlim1 := hlim ν₁
    rw [hconst] at hlim1
    exact tendsto_nhds_unique hlim1 (hlim ν₂)
  let _ := TopologicalSpace.metrizableSpace_of_t3_secondCountable (DualE P)
  refine FiniteMeasure.ext_of_forall_integral_eq fun g => ?_
  let gC : C(DualE P, ℂ) := ⟨fun χ => (g χ : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have heq := congrArg Complex.re (hint_all gC)
  have hre : ∀ (ν : FiniteMeasure (DualE P)),
      (∫ χ : DualE P, gC χ ∂(ν : Measure (DualE P))).re =
      ∫ χ : DualE P, g χ ∂(ν : Measure (DualE P)) := by
    intro ν
    have hint_g : Integrable (fun χ : DualE P => (g χ : ℂ)) (ν : Measure (DualE P)) :=
      gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ χ : DualE P, (g χ : ℂ) ∂(ν : Measure (DualE P))).re = _
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_g]
    rfl
  simpa [hre] using heq

lemma exists_spectralMeasure_unit (P : SpectralPlaneData)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : P.E → H →L[ℂ] H)
    (hT0 : T 0 = ContinuousLinearMap.id ℂ H)
    (hTadd : ∀ x y : P.E, T (x + y) = (T x).comp (T y))
    (hTunit : ∀ x : P.E, ∀ u v : H, inner ℂ (T x u) (T x v) = inner ℂ u v)
    (u : H) (hu : ‖u‖ = 1) :
    ∃ ν : ProbabilityMeasure (DualE P),
      ∀ w : P.E,
        ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(ν : Measure (DualE P)) = inner ℂ u (T w u) := by
  let Φ : ℕ → DualE P → ℝ := fun n χ =>
    ((folnerE P n).card : ℝ)⁻¹ *
      ‖∑ x ∈ folnerE P n, ((χ (-x) : Circle) : ℂ) • T x u‖ ^ 2
  have hΦ_nonneg : ∀ n χ, 0 ≤ Φ n χ := fun n χ => by positivity
  have hΦ_cont : ∀ n, Continuous (Φ n) := fun n => by
    refine continuous_const.mul ((Continuous.norm ?_).pow 2)
    refine continuous_finsetSum _ fun x _ => ?_
    exact (continuous_eval_dualE P (-x)).smul continuous_const
  have hΦ_fourier : ∀ (n : ℕ) (w : P.E),
      ∫ χ : DualE P, (Φ n χ : ℂ) * ((χ w : Circle) : ℂ) ∂(haarD P) =
        (((folnerE P n).filter (fun x => x + w ∈ folnerE P n)).card : ℂ) /
          ((folnerE P n).card : ℂ) * inner ℂ u (T w u) := by
    intro n w
    have hinner_eq : ∀ χ : DualE P, (Φ n χ : ℂ) * ((χ w : Circle) : ℂ) =
        ((folnerE P n).card : ℂ)⁻¹ *
          ∑ x ∈ folnerE P n, ∑ y ∈ folnerE P n,
            ((χ (x - y + w) : Circle) : ℂ) * inner ℂ u (T (y - x) u) := by
      intro χ
      have hnorm : ((‖∑ x ∈ folnerE P n, ((χ (-x) : Circle) : ℂ) • T x u‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (∑ x ∈ folnerE P n, ((χ (-x) : Circle) : ℂ) • T x u)
            (∑ y ∈ folnerE P n, ((χ (-y) : Circle) : ℂ) • T y u) := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      simp only [Φ, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hnorm]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hstar : starRingEnd ℂ ((χ (-x) : Circle) : ℂ) = ((χ x : Circle) : ℂ) := by
        rw [AddChar.map_neg_eq_inv]
        apply mul_left_cancel₀ (Circle.coe_ne_zero ((χ x)⁻¹))
        have h1 : (((χ x)⁻¹ : Circle) : ℂ) * ((χ x : Circle) : ℂ) = 1 := by
          rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        have h2 : (((χ x)⁻¹ : Circle) : ℂ) *
            starRingEnd ℂ (((χ x)⁻¹ : Circle) : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp [Circle.norm_coe]
        rw [h1, h2]
      have hT_yx : inner ℂ (T x u) (T y u) = inner ℂ u (T (y - x) u) := by
        have hy : T y u = T x (T (y - x) u) := by
          have h := hTadd x (y - x)
          rw [add_sub_cancel] at h
          rw [h, ContinuousLinearMap.comp_apply]
        rw [hy, hTunit]
      rw [hstar, hT_yx]
      have hχ : ((χ x : Circle) : ℂ) * ((χ (-y) : Circle) : ℂ) * ((χ w : Circle) : ℂ) =
          ((χ (x - y + w) : Circle) : ℂ) := by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
          Circle.coe_mul, Circle.coe_mul]
      rw [← hχ]
      ring
    simp_rw [hinner_eq]
    rw [integral_const_mul]
    have hint_term : ∀ x y : P.E, Integrable
        (fun χ : DualE P => ((χ (x - y + w) : Circle) : ℂ) * inner ℂ u (T (y - x) u))
        (haarD P) := fun x y =>
      ((continuous_eval_dualE P (x - y + w)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => hint_term x y]
    have hsum_xy : (∑ x ∈ folnerE P n, ∫ χ : DualE P,
        ∑ y ∈ folnerE P n, ((χ (x - y + w) : Circle) : ℂ) * inner ℂ u (T (y - x) u) ∂(haarD P)) =
        ∑ x ∈ folnerE P n,
          (if x + w ∈ folnerE P n then inner ℂ u (T w u) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hint_term x y]
      have hy_term : ∀ y ∈ folnerE P n,
          (∫ χ : DualE P, ((χ (x - y + w) : Circle) : ℂ) * inner ℂ u (T (y - x) u) ∂(haarD P)) =
            if y = x + w then inner ℂ u (T w u) else 0 := by
        intro y _
        rw [integral_mul_const, integral_eval_haarD]
        by_cases hy : y = x + w
        · subst hy
          have hsub : x + w - x = w := by abel
          simp [hsub]
        · have h0 : x - y + w ≠ 0 := fun heq => hy (by rw [← sub_zero (x + w), ← heq]; abel)
          simp [h0, hy]
      rw [Finset.sum_congr rfl hy_term, Finset.sum_ite_eq']
    rw [hsum_xy, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    ring
  have hΦ_mass : ∀ n, ∫ χ : DualE P, Φ n χ ∂(haarD P) = 1 := by
    intro n
    have h0 := hΦ_fourier n 0
    simp only [AddChar.map_zero_eq_one, Circle.coe_one, mul_one, add_zero] at h0
    have hfilt : (folnerE P n).filter (fun x => x ∈ folnerE P n) = folnerE P n := by
      ext x; simp
    have hF_c : ((folnerE P n).card : ℂ) ≠ 0 :=
      by exact_mod_cast (folnerE_nonempty P n).card_pos.ne'
    have huu : inner ℂ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]
      simp
    rw [hfilt, div_self hF_c, one_mul, hT0, ContinuousLinearMap.id_apply, huu] at h0
    have hre := congrArg Complex.re h0
    have hint_Φ : Integrable (fun χ : DualE P => (Φ n χ : ℂ)) (haarD P) :=
      (Complex.continuous_ofReal.comp (hΦ_cont n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_Φ]
      at hre
    simpa using hre
  let Φ_nn : ℕ → DualE P → NNReal := fun n χ => ⟨Φ n χ, hΦ_nonneg n χ⟩
  let μ_n : ℕ → ProbabilityMeasure (DualE P) := fun n =>
    ⟨(haarD P).withDensity (fun χ => ((Φ_nn n χ : NNReal) : ENNReal)), by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hint_Φ : Integrable (Φ n) (haarD P) :=
        (hΦ_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hof : (fun χ => ((Φ_nn n χ : NNReal) : ENNReal)) = fun χ => ENNReal.ofReal (Φ n χ) := by
        ext χ
        exact (ENNReal.ofReal_eq_coe_nnreal (hΦ_nonneg n χ)).symm
      rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint_Φ (ae_of_all _ (hΦ_nonneg n)),
        hΦ_mass n, ENNReal.ofReal_one]⟩
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_clusterPt (f := Filter.map μ_n atTop)
    (by simp)
  refine ⟨ν, fun w => ?_⟩
  let gRe : DualE P →ᵇ ℝ :=
    { toFun := fun χ => ((χ w : Circle) : ℂ).re
      continuous_toFun := Complex.continuous_re.comp (continuous_eval_dualE P w)
      map_bounded' := ⟨2, fun χ₁ χ₂ => by
        rw [Real.dist_eq]
        have h1 : |((χ₁ w : Circle) : ℂ).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans (by simp [Circle.norm_coe])
        have h2 : |((χ₂ w : Circle) : ℂ).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans (by simp [Circle.norm_coe])
        linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mpr (show -2 ≤ ((χ₁ w : Circle) : ℂ).re -
          ((χ₂ w : Circle) : ℂ).re ∧ ((χ₁ w : Circle) : ℂ).re -
          ((χ₂ w : Circle) : ℂ).re ≤ 2 by
            constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
              (abs_le.mp h2).1, (abs_le.mp h2).2])]⟩ }
  let gIm : DualE P →ᵇ ℝ :=
    { toFun := fun χ => ((χ w : Circle) : ℂ).im
      continuous_toFun := Complex.continuous_im.comp (continuous_eval_dualE P w)
      map_bounded' := ⟨2, fun χ₁ χ₂ => by
        rw [Real.dist_eq]
        have h1 : |((χ₁ w : Circle) : ℂ).im| ≤ 1 :=
          (Complex.abs_im_le_norm _).trans (by simp [Circle.norm_coe])
        have h2 : |((χ₂ w : Circle) : ℂ).im| ≤ 1 :=
          (Complex.abs_im_le_norm _).trans (by simp [Circle.norm_coe])
        linarith [abs_le.mpr (show -2 ≤ ((χ₁ w : Circle) : ℂ).im -
          ((χ₂ w : Circle) : ℂ).im ∧ ((χ₁ w : Circle) : ℂ).im -
          ((χ₂ w : Circle) : ℂ).im ≤ 2 by
            constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
              (abs_le.mp h2).1, (abs_le.mp h2).2])]⟩ }
  have hμ_int : ∀ n : ℕ,
      ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(μ_n n : Measure (DualE P)) =
        (((folnerE P n).filter (fun x => x + w ∈ folnerE P n)).card : ℂ) /
          ((folnerE P n).card : ℂ) * inner ℂ u (T w u) := by
    intro n
    rw [← hΦ_fourier n w]
    change ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂((haarD P).withDensity
      (fun χ => ((Φ_nn n χ : NNReal) : ENNReal))) = _
    have hmeas : Measurable (Φ_nn n) :=
      Measurable.subtype_mk (hΦ_cont n).measurable
    rw [integral_withDensity_eq_integral_smul hmeas]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    change ((Φ_nn n χ : NNReal) : ℝ) • ((χ w : Circle) : ℂ) = _
    rw [Complex.real_smul]
    rfl
  have htend_ratio : Tendsto
      (fun n => (((folnerE P n).filter (fun x => x + w ∈ folnerE P n)).card : ℂ) /
        ((folnerE P n).card : ℂ)) atTop (nhds 1) := by
    have hreal : Tendsto
        (fun n => (((folnerE P n).filter (fun x => x + w ∈ folnerE P n)).card : ℝ) /
          ((folnerE P n).card : ℝ)) atTop (nhds 1) := by
      have hcompl : ∀ n, (((folnerE P n).filter (fun x => x + w ∈ folnerE P n)).card : ℝ) /
          ((folnerE P n).card : ℝ) =
          1 - (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) /
            ((folnerE P n).card : ℝ) := by
        intro n
        have hsum := Finset.card_filter_add_card_filter_not
          (fun x => x + w ∈ folnerE P n) (s := folnerE P n)
        have hpos : (0 : ℝ) < (folnerE P n).card := by
          exact_mod_cast (folnerE_nonempty P n).card_pos
        have hcast : (((folnerE P n).filter (fun x => x + w ∈ folnerE P n)).card : ℝ) +
            (((folnerE P n).filter (fun x => x + w ∉ folnerE P n)).card : ℝ) =
            ((folnerE P n).card : ℝ) := by
          exact_mod_cast hsum
        field_simp [hpos.ne']
        linarith
      simp_rw [hcompl]
      simpa using tendsto_const_nhds.sub (folnerE_folner P w)
    have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [Function.comp_def] using hC
  have htend_int : Tendsto
      (fun n => ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(μ_n n : Measure (DualE P)))
      atTop (nhds (inner ℂ u (T w u))) := by
    simp_rw [hμ_int]
    simpa using htend_ratio.mul_const (inner ℂ u (T w u))
  have hre_eq : ∫ χ : DualE P, gRe χ ∂(ν : Measure (DualE P)) = (inner ℂ u (T w u)).re := by
    let L : ProbabilityMeasure (DualE P) → ℝ := fun ρ =>
      ∫ χ : DualE P, gRe χ ∂(ρ : Measure (DualE P))
    have hcont : Continuous L :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction gRe
    have : (𝓝 ν ⊓ Filter.map μ_n atTop).NeBot := hν
    have hcl : ClusterPt (L ν) (Filter.map (fun n => L (μ_n n)) atTop) := by
      rw [ClusterPt]
      refine NeBot.mono (Filter.map_neBot (m := L) (f := 𝓝 ν ⊓ Filter.map μ_n atTop)) ?_
      refine le_inf (le_trans (Filter.map_mono inf_le_left) hcont.continuousAt) ?_
      simpa [Filter.map_map, Function.comp_def] using
        Filter.map_mono (m := L) (inf_le_right : 𝓝 ν ⊓ Filter.map μ_n atTop ≤ Filter.map μ_n atTop)
    have ht : Tendsto (fun n => L (μ_n n)) atTop (nhds (inner ℂ u (T w u)).re) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp htend_int
      refine h1.congr fun n => ?_
      have hint_g : Integrable (fun χ : DualE P => ((χ w : Circle) : ℂ))
          (μ_n n : Measure (DualE P)) :=
        (continuous_eval_dualE P w).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change (∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(μ_n n : Measure (DualE P))).re = _
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_g]
      rfl
    have : (nhds (L ν) ⊓ nhds (inner ℂ u (T w u)).re).NeBot := hcl.mono ht
    exact tendsto_nhds_unique (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left inf_le_right)
  have him_eq : ∫ χ : DualE P, gIm χ ∂(ν : Measure (DualE P)) = (inner ℂ u (T w u)).im := by
    let L : ProbabilityMeasure (DualE P) → ℝ := fun ρ =>
      ∫ χ : DualE P, gIm χ ∂(ρ : Measure (DualE P))
    have hcont : Continuous L :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction gIm
    have : (𝓝 ν ⊓ Filter.map μ_n atTop).NeBot := hν
    have hcl : ClusterPt (L ν) (Filter.map (fun n => L (μ_n n)) atTop) := by
      rw [ClusterPt]
      refine NeBot.mono (Filter.map_neBot (m := L) (f := 𝓝 ν ⊓ Filter.map μ_n atTop)) ?_
      refine le_inf (le_trans (Filter.map_mono inf_le_left) hcont.continuousAt) ?_
      simpa [Filter.map_map, Function.comp_def] using
        Filter.map_mono (m := L) (inf_le_right : 𝓝 ν ⊓ Filter.map μ_n atTop ≤ Filter.map μ_n atTop)
    have ht : Tendsto (fun n => L (μ_n n)) atTop (nhds (inner ℂ u (T w u)).im) := by
      have h1 := Complex.continuous_im.continuousAt.tendsto.comp htend_int
      refine h1.congr fun n => ?_
      have hint_g : Integrable (fun χ : DualE P => ((χ w : Circle) : ℂ))
          (μ_n n : Measure (DualE P)) :=
        (continuous_eval_dualE P w).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change (∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(μ_n n : Measure (DualE P))).im = _
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_g]
      rfl
    have : (nhds (L ν) ⊓ nhds (inner ℂ u (T w u)).im).NeBot := hcl.mono ht
    exact tendsto_nhds_unique (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left inf_le_right)
  have hint_ν : Integrable (fun χ : DualE P => ((χ w : Circle) : ℂ))
      (ν : Measure (DualE P)) :=
    (continuous_eval_dualE P w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_ν]
    exact hre_eq
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_ν]
    exact him_eq

/-- Existence and uniqueness of the spectral measure `λ_f` on `DualE P` for a unitary
representation `T : P.E → H →L[ℂ] H`. -/
theorem exists_spectralMeasure (P : SpectralPlaneData)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : P.E → H →L[ℂ] H)
    (hT0 : T 0 = ContinuousLinearMap.id ℂ H)
    (hTadd : ∀ x y : P.E, T (x + y) = (T x).comp (T y))
    (hTunit : ∀ x : P.E, ∀ u v : H, inner ℂ (T x u) (T x v) = inner ℂ u v)
    (f : H) :
    ∃! ν : FiniteMeasure (DualE P),
      ∀ w : P.E,
        ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(ν : Measure (DualE P)) = inner ℂ f (T w f) := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨0, fun w => by simp, fun ν' hν' => finiteMeasure_dualE_ext P fun w => by
      simp [hν' w]⟩
  · let u : H := (‖f‖⁻¹ : ℂ) • f
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
    obtain ⟨ν₀, hν₀⟩ := exists_spectralMeasure_unit P T hT0 hTadd hTunit u hu
    let c : NNReal := ⟨‖f‖ ^ 2, sq_nonneg _⟩
    let ν : FiniteMeasure (DualE P) := c • ν₀.toFiniteMeasure
    have hν_eq : ∀ w : P.E,
        ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(ν : Measure (DualE P)) = inner ℂ f (T w f) := by
      intro w
      change ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂((c : NNReal) • (ν₀ : Measure (DualE P))) = _
      rw [ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal,
        Complex.real_smul, hν₀ w]
      have huw : ((‖f‖ ^ 2 : ℝ) : ℂ) * inner ℂ u (T w u) = inner ℂ f (T w f) := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, ← Complex.ofReal_inv,
          Complex.conj_ofReal]
        have hn : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf)
        rw [Complex.ofReal_pow, Complex.ofReal_inv]
        field_simp [hn]
      rw [← huw]
      rfl
    exact ⟨ν, hν_eq, fun ν' hν' => finiteMeasure_dualE_ext P fun w => by
      rw [hν' w, hν_eq w]⟩

end SpectralMeasure

section SplittingAndRigidity

/-- The action of `P.K` on `DualE P` dual to `kAct`. -/
noncomputable def dualKAct (P : SpectralPlaneData) (κ : P.K) (χ : DualE P) : DualE P where
  toFun w := χ (kAct P κ w)
  map_zero_eq_one' := by
    have h0 : kAct P κ 0 = 0 := by ext1; simp [kAct]
    rw [h0, AddChar.map_zero_eq_one]
  map_add_eq_mul' w₁ w₂ := by simp [kAct_add, AddChar.map_add_eq_mul]

lemma continuous_dualKAct (P : SpectralPlaneData) (κ : P.K) :
    Continuous (dualKAct P κ) := by
  rw [(isInducing_coe_dualE P).continuous_iff]
  refine continuous_pi fun w => ?_
  exact (continuous_apply (kAct P κ w)).comp continuous_induced_dom

lemma dualKAct_jMap (P : SpectralPlaneData) (κ : P.K) (ξ : ℝ²) :
    dualKAct P κ (jMap P ξ) = jMap P (P.act κ⁻¹ ξ) := by
  apply AddChar.ext
  intro w
  simp only [dualKAct, jMap, AddChar.coe_mk, kAct_coe]
  have hinner : inner ℝ (P.act κ (w : ℝ²)) ξ = inner ℝ (w : ℝ²) (P.act κ⁻¹ ξ) := by
    have hξ : ξ = P.act κ (P.act κ⁻¹ ξ) := by
      change ξ = (P.act κ * P.act κ⁻¹) ξ
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    conv_lhs => rw [hξ]
    exact (P.act κ).inner_map_map (w : ℝ²) (P.act κ⁻¹ ξ)
  rw [hinner]

lemma dualKAct_preimage_range_jMap (P : SpectralPlaneData) (κ : P.K) :
    dualKAct P κ ⁻¹' Set.range (jMap P) = Set.range (jMap P) := by
  ext χ
  simp only [Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨P.act κ ξ, ?_⟩
    have h1 : dualKAct P κ⁻¹ (dualKAct P κ χ) = χ := by
      apply AddChar.ext; intro w
      simp [dualKAct, ← kAct_mul, kAct_one]
    rw [← h1, ← hξ, dualKAct_jMap, inv_inv]
  · rintro ⟨ξ, rfl⟩
    exact ⟨P.act κ⁻¹ ξ, (dualKAct_jMap P κ ξ).symm⟩

lemma measurableSet_range_jMap (P : SpectralPlaneData) :
    MeasurableSet (Set.range (jMap P)) := by
  have hEq : Set.range (jMap P) = ⋃ n : ℕ, jMap P '' Metric.closedBall (0 : ℝ²) n := by
    ext χ
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨ξ, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
      exact ⟨n, ξ, hn, rfl⟩
    · rintro ⟨n, ξ, _, rfl⟩
      exact ⟨ξ, rfl⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun n => ?_
  exact ((isCompact_closedBall (0 : ℝ²) n).image (continuous_jMap P)).isClosed.measurableSet

/-- Hypothesis encapsulating Haar rigidity: any `K`-invariant finite Borel measure on
`DualE P` supported on `(Set.range (jMap P))ᶜ` is a scalar multiple of `haarD P`. -/
structure HaarRigidityHyp (P : SpectralPlaneData) : Prop where
  eq_smul_haarD : ∀ (ν : FiniteMeasure (DualE P)),
    (∀ κ : P.K, (ν : Measure (DualE P)).map (dualKAct P κ) = (ν : Measure (DualE P))) →
    (ν : Measure (DualE P)) (Set.range (jMap P)) = 0 →
    ∃ c : ENNReal, (ν : Measure (DualE P)) = c • haarD P

section HilbertSpace

variable {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
variable (μ : ProbabilityMeasure (Omega P A k))

/-- The Hilbert space `L²(Ω, μ)` over `ℂ`. -/
abbrev HSpace (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ)
    (μ : ProbabilityMeasure (Omega P A k)) : Type :=
  Lp ℂ 2 (μ : Measure (Omega P A k))

lemma measurePreserving_shiftE (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (x : P.E) :
    MeasurePreserving (shiftE (A := A) (k := k) x) (μ : Measure (Omega P A k)) μ :=
  ⟨(continuous_shiftE x).measurable, hμ_E x⟩

lemma measurePreserving_rotK (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) :
    MeasurePreserving (rotK (A := A) (k := k) κ) (μ : Measure (Omega P A k)) μ :=
  ⟨(continuous_rotK κ).measurable, hμ_K κ⟩

lemma norm_compMeasurePreserving {f : Omega P A k → Omega P A k}
    (hf : MeasurePreserving f (μ : Measure (Omega P A k)) μ) (u : HSpace P A k μ) :
    ‖Lp.compMeasurePreserving f hf u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving u hf),
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hf]

/-- Unitary translation operator `T_x` on `L²(Ω, μ)`. -/
noncomputable def shiftOp (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (x : P.E) : HSpace P A k μ →L[ℂ] HSpace P A k μ :=
  (Lp.compMeasurePreservingₗ ℂ (shiftE x)
    (measurePreserving_shiftE μ hμ_E x)).mkContinuous 1 fun u => by
    rw [one_mul]
    exact (norm_compMeasurePreserving μ (measurePreserving_shiftE μ hμ_E x) u).le

/-- Unitary rotation operator `U_κ` on `L²(Ω, μ)`. -/
noncomputable def rotOp (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) : HSpace P A k μ →L[ℂ] HSpace P A k μ :=
  (Lp.compMeasurePreservingₗ ℂ (rotK κ)
    (measurePreserving_rotK μ hμ_K κ)).mkContinuous 1 fun u => by
    rw [one_mul]
    exact (norm_compMeasurePreserving μ (measurePreserving_rotK μ hμ_K κ) u).le

lemma shiftOp_zero (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    shiftOp μ hμ_E 0 = ContinuousLinearMap.id ℂ (HSpace P A k μ) := by
  ext f : 1
  simp only [shiftOp, LinearMap.mkContinuous_apply, ContinuousLinearMap.id_apply]
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_shiftE μ hμ_E 0)
  have h0 : (shiftE (P := P) (A := A) (k := k) 0) = id := by
    ext ω y; simp [shiftE]
  change (Lp.compMeasurePreserving (shiftE 0) (measurePreserving_shiftE μ hμ_E 0) f :
    Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))] _
  refine h1.trans (ae_of_all _ fun ω => ?_)
  simp [h0]

lemma shiftOp_add (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (x y : P.E) :
    shiftOp μ hμ_E (x + y) = (shiftOp μ hμ_E x).comp (shiftOp μ hμ_E y) := by
  ext f : 1
  simp only [shiftOp, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply]
  apply Lp.ext
  have hxy := Lp.coeFn_compMeasurePreserving f (measurePreserving_shiftE μ hμ_E (x + y))
  have hx := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving (shiftE y) (measurePreserving_shiftE μ hμ_E y) f)
    (measurePreserving_shiftE μ hμ_E x)
  have hy := Lp.coeFn_compMeasurePreserving f (measurePreserving_shiftE μ hμ_E y)
  have hy' : (fun ω => (Lp.compMeasurePreserving (shiftE y)
      (measurePreserving_shiftE μ hμ_E y) f) (shiftE x ω)) =ᵐ[(μ : Measure (Omega P A k))]
      (fun ω => f (shiftE y (shiftE x ω))) :=
    (measurePreserving_shiftE μ hμ_E x).quasiMeasurePreserving.ae_eq_comp hy
  have hcomp : ∀ ω : Omega P A k, shiftE y (shiftE x ω) = shiftE (x + y) ω := by
    intro ω; ext z; simp [shiftE, add_assoc, add_comm y x]
  change (Lp.compMeasurePreserving (shiftE (x + y))
    (measurePreserving_shiftE μ hμ_E (x + y)) f : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
    (Lp.compMeasurePreserving (shiftE x) (measurePreserving_shiftE μ hμ_E x)
      (Lp.compMeasurePreserving (shiftE y) (measurePreserving_shiftE μ hμ_E y) f) :
      Omega P A k → ℂ)
  filter_upwards [hxy, hx, hy'] with ω hωxy hωx hωy
  simp only [Function.comp_apply] at hωxy hωx hωy
  rw [hωxy, hωx, hωy, hcomp]

lemma shiftOp_unitary (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (x : P.E) (u v : HSpace P A k μ) :
    inner ℂ (shiftOp μ hμ_E x u) (shiftOp μ hμ_E x v) = inner ℂ u v := by
  rw [L2.inner_def, L2.inner_def]
  have hu := Lp.coeFn_compMeasurePreserving u (measurePreserving_shiftE μ hμ_E x)
  have hv := Lp.coeFn_compMeasurePreserving v (measurePreserving_shiftE μ hμ_E x)
  have hcomp : (fun ω : Omega P A k =>
      inner ℂ ((shiftOp μ hμ_E x u : Omega P A k → ℂ) ω)
        ((shiftOp μ hμ_E x v : Omega P A k → ℂ) ω)) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => inner ℂ ((u : Omega P A k → ℂ) (shiftE x ω))
        ((v : Omega P A k → ℂ) (shiftE x ω)) := by
    filter_upwards [hu, hv] with ω hωu hωv
    change inner ℂ ((Lp.compMeasurePreserving (shiftE x)
      (measurePreserving_shiftE μ hμ_E x) u : Omega P A k → ℂ) ω)
      ((Lp.compMeasurePreserving (shiftE x)
      (measurePreserving_shiftE μ hμ_E x) v : Omega P A k → ℂ) ω) = _
    rw [hωu, hωv]
    rfl
  rw [integral_congr_ae hcomp]
  have hmap : (μ : Measure (Omega P A k)).map (shiftE x) = μ := hμ_E x
  have haes : AEStronglyMeasurable
      (fun ω : Omega P A k => inner ℂ ((u : Omega P A k → ℂ) ω) ((v : Omega P A k → ℂ) ω))
      ((μ : Measure (Omega P A k)).map (shiftE x)) := by
    rw [hmap]
    exact (Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v)
  change ∫ ω : Omega P A k, (fun ω' : Omega P A k =>
      inner ℂ ((u : Omega P A k → ℂ) ω') ((v : Omega P A k → ℂ) ω')) (shiftE x ω)
      ∂(μ : Measure (Omega P A k)) = _
  rw [← integral_map (continuous_shiftE x).measurable.aemeasurable haes, hmap]

lemma rotOp_unitary (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) (u v : HSpace P A k μ) :
    inner ℂ (rotOp μ hμ_K κ u) (rotOp μ hμ_K κ v) = inner ℂ u v := by
  rw [L2.inner_def, L2.inner_def]
  have hu := Lp.coeFn_compMeasurePreserving u (measurePreserving_rotK μ hμ_K κ)
  have hv := Lp.coeFn_compMeasurePreserving v (measurePreserving_rotK μ hμ_K κ)
  have hcomp : (fun ω : Omega P A k =>
      inner ℂ ((rotOp μ hμ_K κ u : Omega P A k → ℂ) ω)
        ((rotOp μ hμ_K κ v : Omega P A k → ℂ) ω)) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => inner ℂ ((u : Omega P A k → ℂ) (rotK κ ω))
        ((v : Omega P A k → ℂ) (rotK κ ω)) := by
    filter_upwards [hu, hv] with ω hωu hωv
    change inner ℂ ((Lp.compMeasurePreserving (rotK κ)
      (measurePreserving_rotK μ hμ_K κ) u : Omega P A k → ℂ) ω)
      ((Lp.compMeasurePreserving (rotK κ)
      (measurePreserving_rotK μ hμ_K κ) v : Omega P A k → ℂ) ω) = _
    rw [hωu, hωv]
    rfl
  rw [integral_congr_ae hcomp]
  have hmap : (μ : Measure (Omega P A k)).map (rotK κ) = μ := hμ_K κ
  have haes : AEStronglyMeasurable
      (fun ω : Omega P A k => inner ℂ ((u : Omega P A k → ℂ) ω) ((v : Omega P A k → ℂ) ω))
      ((μ : Measure (Omega P A k)).map (rotK κ)) := by
    rw [hmap]
    exact (Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v)
  change ∫ ω : Omega P A k, (fun ω' : Omega P A k =>
      inner ℂ ((u : Omega P A k → ℂ) ω') ((v : Omega P A k → ℂ) ω')) (rotK κ ω)
      ∂(μ : Measure (Omega P A k)) = _
  rw [← integral_map (continuous_rotK κ).measurable.aemeasurable haes, hmap]

lemma shiftOp_rotOp_comm (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) (x : P.E) (u : HSpace P A k μ) :
    shiftOp μ hμ_E x (rotOp μ hμ_K κ u) = rotOp μ hμ_K κ (shiftOp μ hμ_E (kAct P κ x) u) := by
  apply Lp.ext
  have hL1 : (shiftOp μ hμ_E x (rotOp μ hμ_K κ u) : Omega P A k → ℂ)
      =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => (rotOp μ hμ_K κ u : Omega P A k → ℂ) (shiftE x ω) :=
    Lp.coeFn_compMeasurePreserving (rotOp μ hμ_K κ u)
      (measurePreserving_shiftE μ hμ_E x)
  have hL2 : (fun ω => (rotOp μ hμ_K κ u : Omega P A k → ℂ) (shiftE x ω))
      =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => (u : Omega P A k → ℂ) (rotK κ (shiftE x ω)) :=
    (measurePreserving_shiftE μ hμ_E x).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u (measurePreserving_rotK μ hμ_K κ))
  have hR1 : (rotOp μ hμ_K κ (shiftOp μ hμ_E (kAct P κ x) u) : Omega P A k → ℂ)
      =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => (shiftOp μ hμ_E (kAct P κ x) u : Omega P A k → ℂ) (rotK κ ω) :=
    Lp.coeFn_compMeasurePreserving (shiftOp μ hμ_E (kAct P κ x) u)
      (measurePreserving_rotK μ hμ_K κ)
  have hR2 : (fun ω => (shiftOp μ hμ_E (kAct P κ x) u : Omega P A k → ℂ) (rotK κ ω))
      =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => (u : Omega P A k → ℂ) (shiftE (kAct P κ x) (rotK κ ω)) :=
    (measurePreserving_rotK μ hμ_K κ).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u (measurePreserving_shiftE μ hμ_E (kAct P κ x)))
  filter_upwards [hL1, hL2, hR1, hR2] with ω hl1 hl2 hr1 hr2
  rw [hl1, hl2, hr1, hr2, rotK_shiftE]

noncomputable def colorIndFun (P : SpectralPlaneData) (A : Finset ℝ) (k : ℕ)
    (i : Fin k) (ω : Omega P A k) : ℂ :=
  if ω.1 0 = i then 1 else 0

lemma memLp_colorIndFun (i : Fin k) :
    MemLp (colorIndFun P A k i) 2 (μ : Measure (Omega P A k)) :=
  MemLp.of_bound (Measurable.aestronglyMeasurable (by
    refine Measurable.ite (MeasurableSet.preimage (MeasurableSet.singleton i) ?_)
      measurable_const measurable_const
    exact (continuous_apply (0 : P.E)).measurable.comp continuous_subtype_val.measurable))
    (1 : ℝ) (ae_of_all _ fun ω => by dsimp [colorIndFun]; split_ifs <;> simp)

/-- Indicator of `{ω | ω 0 = i}` in `L²(Ω, μ)`. -/
noncomputable def colorInd (i : Fin k) : HSpace P A k μ :=
  (memLp_colorIndFun μ i).toLp (colorIndFun P A k i)

/-- Constant function `1` in `L²(Ω, μ)`. -/
noncomputable def oneH : HSpace P A k μ :=
  (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))

lemma colorInd_ae (i : Fin k) :
    (colorInd μ i : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 0 = i then (1 : ℂ) else 0 :=
  MemLp.coeFn_toLp (memLp_colorIndFun μ i)

lemma sum_colorInd_eq_oneH : ∑ i : Fin k, colorInd μ i = oneH μ := by
  apply Lp.ext
  have hsum : ((∑ i : Fin k, colorInd μ i : HSpace P A k μ) : Omega P A k → ℂ)
      =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => ∑ i : Fin k, (colorInd μ i : Omega P A k → ℂ) ω := by
    suffices h : ∀ s : Finset (Fin k),
        ((∑ i ∈ s, colorInd μ i : HSpace P A k μ) : Omega P A k → ℂ)
          =ᵐ[(μ : Measure (Omega P A k))]
          fun ω => ∑ i ∈ s, (colorInd μ i : Omega P A k → ℂ) ω from h Finset.univ
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (colorInd μ a) (∑ i ∈ s, colorInd μ i), ih] with ω hadd hih
      simp only [Pi.add_apply] at hadd
      rw [hadd, hih]
  refine hsum.trans ?_
  have hcoe : ∀ i : Fin k, (colorInd μ i : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 0 = i then (1 : ℂ) else 0 :=
    fun i => colorInd_ae μ i
  have h1 : (oneH μ : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))] fun _ => (1 : ℂ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℂ))
  have hall : (fun ω : Omega P A k => ∑ i : Fin k, (colorInd μ i : Omega P A k → ℂ) ω)
      =ᵐ[(μ : Measure (Omega P A k))] fun _ => (1 : ℂ) := by
    have hfin : ∀ᵐ ω ∂(μ : Measure (Omega P A k)), ∀ i : Fin k,
        (colorInd μ i : Omega P A k → ℂ) ω = if ω.1 0 = i then (1 : ℂ) else 0 :=
      ae_all_iff.mpr hcoe
    filter_upwards [hfin] with ω hω
    simp_rw [hω]
    simp
  exact hall.trans h1.symm

lemma shiftOp_oneH (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (x : P.E) : shiftOp μ hμ_E x (oneH μ) = oneH μ := by
  apply Lp.ext
  have hL := Lp.coeFn_compMeasurePreserving (oneH μ) (measurePreserving_shiftE μ hμ_E x)
  have h1 : (oneH μ : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))] fun _ => (1 : ℂ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℂ))
  have h1s : (fun ω => (oneH μ : Omega P A k → ℂ) (shiftE x ω)) =ᵐ[(μ : Measure (Omega P A k))]
      fun _ => (1 : ℂ) :=
    (measurePreserving_shiftE μ hμ_E x).quasiMeasurePreserving.ae_eq_comp h1
  exact hL.trans (h1s.trans h1.symm)

lemma rotOp_colorInd (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) (i : Fin k) : rotOp μ hμ_K κ (colorInd μ i) = colorInd μ i := by
  apply Lp.ext
  have hL := Lp.coeFn_compMeasurePreserving (colorInd μ i) (measurePreserving_rotK μ hμ_K κ)
  have hci : (colorInd μ i : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 0 = i then (1 : ℂ) else 0 :=
    colorInd_ae μ i
  have hcis : (fun ω => (colorInd μ i : Omega P A k → ℂ) (rotK κ ω)) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if (rotK κ ω).1 0 = i then (1 : ℂ) else 0 :=
    (measurePreserving_rotK μ hμ_K κ).quasiMeasurePreserving.ae_eq_comp hci
  filter_upwards [hL, hcis, hci] with ω hl his hi
  change (Lp.compMeasurePreserving (rotK κ)
      (measurePreserving_rotK μ hμ_K κ) (colorInd μ i) : Omega P A k → ℂ) ω = _
  simp only [Function.comp_apply] at hl
  rw [hl, his, hi]
  simp [rotK, kAct]
  rfl

lemma inner_colorInd_ne {i j : Fin k} (hij : i ≠ j) :
    inner ℂ (colorInd μ i) (colorInd μ j) = 0 := by
  rw [L2.inner_def]
  have hci : (colorInd μ i : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 0 = i then (1 : ℂ) else 0 := colorInd_ae μ i
  have hcj : (colorInd μ j : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 0 = j then (1 : ℂ) else 0 := colorInd_ae μ j
  have h0 : (fun ω : Omega P A k =>
      inner ℂ ((colorInd μ i : Omega P A k → ℂ) ω) ((colorInd μ j : Omega P A k → ℂ) ω))
      =ᵐ[(μ : Measure (Omega P A k))] fun _ => (0 : ℂ) := by
    filter_upwards [hci, hcj] with ω hi hj
    rw [hi, hj]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · simp
    · simp
    · simp
  rw [integral_congr_ae h0, integral_zero]

lemma inner_colorInd_shiftOp_eq_zero
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hA_pos : ∀ a ∈ A, 0 < a) (i : Fin k) (x : P.E) (hx : ‖(x : ℝ²)‖ ∈ (A : Set ℝ)) :
    inner ℂ (colorInd μ i) (shiftOp μ hμ_E x (colorInd μ i)) = 0 := by
  rw [L2.inner_def]
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [ZeroMemClass.coe_zero, norm_zero] at hx
    exact (hA_pos 0 hx).false
  have hci : (colorInd μ i : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 0 = i then (1 : ℂ) else 0 := colorInd_ae μ i
  have hT : (shiftOp μ hμ_E x (colorInd μ i) : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => (colorInd μ i : Omega P A k → ℂ) (shiftE x ω) :=
    Lp.coeFn_compMeasurePreserving (colorInd μ i) (measurePreserving_shiftE μ hμ_E x)
  have hcis :
      (fun ω => (colorInd μ i : Omega P A k → ℂ) (shiftE x ω)) =ᵐ[(μ : Measure (Omega P A k))]
      fun ω => if ω.1 x = i then (1 : ℂ) else 0 := by
    have h := (measurePreserving_shiftE μ hμ_E x).quasiMeasurePreserving.ae_eq_comp hci
    refine h.trans (ae_of_all _ fun ω => ?_)
    simp [shiftE]
  have h0 : (fun ω : Omega P A k =>
      inner ℂ ((colorInd μ i : Omega P A k → ℂ) ω)
        ((shiftOp μ hμ_E x (colorInd μ i) : Omega P A k → ℂ) ω))
      =ᵐ[(μ : Measure (Omega P A k))] fun _ => (0 : ℂ) := by
    filter_upwards [hci, hT, hcis] with ω hi ht hxs
    rw [hi, ht, hxs]
    split_ifs with h1 h2
    · exfalso
      apply ω.2 0 x hx0.symm
      · simpa [dist_eq_norm] using hx
      · exact h1.trans h2.symm
    · simp
    · simp
    · simp
  rw [integral_congr_ae h0, integral_zero]

/-- The spectral measure `λ_f` on `DualE P` for `f : HSpace P A k μ`. -/
noncomputable def spectralMeas
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (f : HSpace P A k μ) : FiniteMeasure (DualE P) :=
  Classical.choose (exists_spectralMeasure P (shiftOp μ hμ_E)
    (shiftOp_zero μ hμ_E) (shiftOp_add μ hμ_E) (shiftOp_unitary μ hμ_E) f)

lemma spectralMeas_spec
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (f : HSpace P A k μ) (w : P.E) :
    ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(spectralMeas μ hμ_E f : Measure (DualE P)) =
      inner ℂ f (shiftOp μ hμ_E w f) :=
  (Classical.choose_spec (exists_spectralMeasure P (shiftOp μ hμ_E)
    (shiftOp_zero μ hμ_E) (shiftOp_add μ hμ_E) (shiftOp_unitary μ hμ_E) f)).1 w

lemma spectralMeas_unique
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (f : HSpace P A k μ) {ν : FiniteMeasure (DualE P)}
    (hν : ∀ w : P.E,
      ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(ν : Measure (DualE P)) =
        inner ℂ f (shiftOp μ hμ_E w f)) :
    ν = spectralMeas μ hμ_E f :=
  finiteMeasure_dualE_ext P fun w => by rw [hν w, spectralMeas_spec]

lemma spectralMeas_univ
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (f : HSpace P A k μ) :
    ((spectralMeas μ hμ_E f : Measure (DualE P)) Set.univ).toReal = ‖f‖ ^ 2 := by
  have h0 := spectralMeas_spec μ hμ_E f 0
  simp only [AddChar.map_zero_eq_one, Circle.coe_one, integral_const, shiftOp_zero,
    ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h0
  have hre := congrArg Complex.re h0
  simpa [Measure.real_def, ← Complex.ofReal_pow] using hre

lemma spectralMeas_parallelogram
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (u v : HSpace P A k μ) :
    spectralMeas μ hμ_E (u + v) + spectralMeas μ hμ_E (u - v) =
      (2 : NNReal) • spectralMeas μ hμ_E u + (2 : NNReal) • spectralMeas μ hμ_E v := by
  refine finiteMeasure_dualE_ext P fun w => ?_
  have hint : ∀ f : HSpace P A k μ, Integrable (fun χ : DualE P => ((χ w : Circle) : ℂ))
      (spectralMeas μ hμ_E f : Measure (DualE P)) := fun f =>
    (continuous_eval_dualE P w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL : ∫ χ : DualE P, ((χ w : Circle) : ℂ)
      ∂((spectralMeas μ hμ_E (u + v) + spectralMeas μ hμ_E (u - v) : FiniteMeasure (DualE P)) :
        Measure (DualE P)) =
      inner ℂ (u + v) (shiftOp μ hμ_E w (u + v)) +
        inner ℂ (u - v) (shiftOp μ hμ_E w (u - v)) := by
    change ∫ χ : DualE P, ((χ w : Circle) : ℂ)
        ∂((spectralMeas μ hμ_E (u + v) : Measure (DualE P)) +
          (spectralMeas μ hμ_E (u - v) : Measure (DualE P))) = _
    rw [integral_add_measure (hint _) (hint _), spectralMeas_spec, spectralMeas_spec]
  have hR : ∫ χ : DualE P, ((χ w : Circle) : ℂ)
      ∂(((2 : NNReal) • spectralMeas μ hμ_E u + (2 : NNReal) • spectralMeas μ hμ_E v :
        FiniteMeasure (DualE P)) : Measure (DualE P)) =
      2 * inner ℂ u (shiftOp μ hμ_E w u) + 2 * inner ℂ v (shiftOp μ hμ_E w v) := by
    change ∫ χ : DualE P, ((χ w : Circle) : ℂ)
        ∂(((2 : ENNReal) • (spectralMeas μ hμ_E u : Measure (DualE P))) +
          ((2 : ENNReal) • (spectralMeas μ hμ_E v : Measure (DualE P)))) = _
    rw [integral_add_measure
      ((hint u).smul_measure (by norm_num : (2 : ENNReal) ≠ ⊤))
      ((hint v).smul_measure (by norm_num : (2 : ENNReal) ≠ ⊤)),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, Complex.real_smul,
      spectralMeas_spec]
    norm_num
  rw [hL, hR]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

lemma spectralMeas_smul
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (c : ℂ) (u : HSpace P A k μ) :
    spectralMeas μ hμ_E (c • u) =
      (NNReal.mk (‖c‖ ^ 2) (sq_nonneg _)) • spectralMeas μ hμ_E u := by
  refine (spectralMeas_unique μ hμ_E (c • u) fun w => ?_).symm
  change ∫ χ : DualE P, ((χ w : Circle) : ℂ)
      ∂((NNReal.mk (‖c‖ ^ 2) (sq_nonneg _) : NNReal) •
        (spectralMeas μ hμ_E u : Measure (DualE P))) = _
  rw [ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
    spectralMeas_spec, map_smul, inner_smul_left, inner_smul_right]
  have hc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [NNReal.coe_mk, Complex.ofReal_pow]
  rw [← mul_assoc, hc, Complex.ofReal_pow]

lemma spectralMeas_shiftOp
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (x : P.E) (f : HSpace P A k μ) :
    spectralMeas μ hμ_E (shiftOp μ hμ_E x f) = spectralMeas μ hμ_E f := by
  refine (spectralMeas_unique μ hμ_E _ fun w => ?_).symm
  rw [spectralMeas_spec]
  have hcomm : shiftOp μ hμ_E w (shiftOp μ hμ_E x f) =
      shiftOp μ hμ_E x (shiftOp μ hμ_E w f) := by
    rw [← ContinuousLinearMap.comp_apply, ← shiftOp_add, add_comm, shiftOp_add,
      ContinuousLinearMap.comp_apply]
  rw [hcomm, shiftOp_unitary]

lemma spectralMeas_rotOp
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) (f : HSpace P A k μ) :
    (spectralMeas μ hμ_E (rotOp μ hμ_K κ f) : Measure (DualE P)) =
      (spectralMeas μ hμ_E f : Measure (DualE P)).map (dualKAct P κ) := by
  let ν : FiniteMeasure (DualE P) :=
    ⟨(spectralMeas μ hμ_E f : Measure (DualE P)).map (dualKAct P κ),
      Measure.isFiniteMeasure_map _ _⟩
  suffices h : ν = spectralMeas μ hμ_E (rotOp μ hμ_K κ f) from
    (congrArg FiniteMeasure.toMeasure h).symm
  refine spectralMeas_unique μ hμ_E _ fun w => ?_
  change ∫ χ : DualE P, ((χ w : Circle) : ℂ)
      ∂((spectralMeas μ hμ_E f : Measure (DualE P)).map (dualKAct P κ)) = _
  rw [integral_map (continuous_dualKAct P κ).measurable.aemeasurable
    (continuous_eval_dualE P w).aestronglyMeasurable]
  have hev : (fun χ : DualE P => ((dualKAct P κ χ w : Circle) : ℂ)) =
      fun χ => ((χ (kAct P κ w) : Circle) : ℂ) := rfl
  rw [hev, spectralMeas_spec, shiftOp_rotOp_comm, rotOp_unitary]

/-- The continuous-spectrum subspace `H_c` of vectors whose spectral measure is supported on
`Set.range (jMap P)`. -/
noncomputable def Hc
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    Submodule ℂ (HSpace P A k μ) where
  carrier := {f | (spectralMeas μ hμ_E f : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0}
  zero_mem' := by
    have h0 : spectralMeas μ hμ_E 0 = 0 :=
      (spectralMeas_unique μ hμ_E 0 fun w => by simp).symm
    change (spectralMeas μ hμ_E 0 : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
    rw [h0]
    rfl
  add_mem' {u v} hu hv := by
    have hpar := congrArg (fun ν : FiniteMeasure (DualE P) =>
      (ν : Measure (DualE P)) (Set.range (jMap P))ᶜ) (spectralMeas_parallelogram μ hμ_E u v)
    change (spectralMeas μ hμ_E (u + v) : Measure (DualE P)) (Set.range (jMap P))ᶜ +
        (spectralMeas μ hμ_E (u - v) : Measure (DualE P)) (Set.range (jMap P))ᶜ =
      (2 : ENNReal) * (spectralMeas μ hμ_E u : Measure (DualE P)) (Set.range (jMap P))ᶜ +
        (2 : ENNReal) * (spectralMeas μ hμ_E v : Measure (DualE P)) (Set.range (jMap P))ᶜ at hpar
    rw [hu, hv, mul_zero, add_zero] at hpar
    exact add_eq_zero.mp hpar |>.1
  smul_mem' c u hu := by
    change (spectralMeas μ hμ_E (c • u) : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
    rw [spectralMeas_smul]
    change ((NNReal.mk (‖c‖ ^ 2) (sq_nonneg _)) : ENNReal) *
      (spectralMeas μ hμ_E u : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
    rw [hu, mul_zero]

lemma isClosed_Hc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    IsClosed (Hc μ hμ_E : Set (HSpace P A k μ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f_seq f hf_mem hf_tend
  have hle : ∀ n, (spectralMeas μ hμ_E f : Measure (DualE P)) (Set.range (jMap P))ᶜ ≤
      2 * ENNReal.ofReal (‖f - f_seq n‖ ^ 2) := by
    intro n
    have hpar := congrArg (fun ν : FiniteMeasure (DualE P) =>
      (ν : Measure (DualE P)) (Set.range (jMap P))ᶜ)
      (spectralMeas_parallelogram μ hμ_E (f_seq n) (f - f_seq n))
    have hsum : f_seq n + (f - f_seq n) = f := add_sub_cancel _ _
    rw [hsum] at hpar
    change (spectralMeas μ hμ_E f : Measure (DualE P)) (Set.range (jMap P))ᶜ +
        (spectralMeas μ hμ_E (f_seq n - (f - f_seq n)) : Measure (DualE P))
          (Set.range (jMap P))ᶜ =
      (2 : ENNReal) * (spectralMeas μ hμ_E (f_seq n) : Measure (DualE P)) (Set.range (jMap P))ᶜ +
        (2 : ENNReal) *
          (spectralMeas μ hμ_E (f - f_seq n) : Measure (DualE P)) (Set.range (jMap P))ᶜ at hpar
    have hn0 : (spectralMeas μ hμ_E (f_seq n) : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0 :=
      hf_mem n
    rw [hn0, mul_zero, zero_add] at hpar
    have h1 : (spectralMeas μ hμ_E f : Measure (DualE P)) (Set.range (jMap P))ᶜ ≤
        2 * (spectralMeas μ hμ_E (f - f_seq n) : Measure (DualE P)) (Set.range (jMap P))ᶜ :=
      (le_self_add).trans hpar.le
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (measure_mono (Set.subset_univ _)).trans ?_
    have huniv := spectralMeas_univ μ hμ_E (f - f_seq n)
    rw [← huniv, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have htend : Tendsto (fun n => 2 * ENNReal.ofReal (‖f - f_seq n‖ ^ 2)) atTop (nhds 0) := by
    have hnorm : Tendsto (fun n => ‖f - f_seq n‖ ^ 2) atTop (nhds 0) := by
      have h0 : Tendsto (fun n => ‖f - f_seq n‖) atTop (nhds 0) := by
        simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hf_tend
      simpa using h0.pow 2
    have hof : Tendsto (fun n => ENNReal.ofReal (‖f - f_seq n‖ ^ 2)) atTop (nhds 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    have hmul := (ENNReal.continuous_const_mul
      (by norm_num : (2 : ENNReal) ≠ ⊤)).continuousAt.tendsto.comp hof
    simpa [Function.comp_def] using hmul
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le

lemma shiftOp_mem_Hc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    {f : HSpace P A k μ} (hf : f ∈ Hc μ hμ_E) (x : P.E) :
    shiftOp μ hμ_E x f ∈ Hc μ hμ_E := by
  change (spectralMeas μ hμ_E (shiftOp μ hμ_E x f) : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
  rw [spectralMeas_shiftOp]
  exact hf

lemma rotOp_mem_Hc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    {f : HSpace P A k μ} (hf : f ∈ Hc μ hμ_E) (κ : P.K) :
    rotOp μ hμ_K κ f ∈ Hc μ hμ_E := by
  change (spectralMeas μ hμ_E (rotOp μ hμ_K κ f) : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
  rw [spectralMeas_rotOp, Measure.map_apply (continuous_dualKAct P κ).measurable
    (measurableSet_range_jMap P).compl]
  have hpre : dualKAct P κ ⁻¹' (Set.range (jMap P))ᶜ = (Set.range (jMap P))ᶜ := by
    rw [Set.preimage_compl, dualKAct_preimage_range_jMap]
  rw [hpre]
  exact hf

lemma oneH_mem_Hc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    oneH μ ∈ Hc μ hμ_E := by
  have hdirac : spectralMeas μ hμ_E (oneH μ) =
      ⟨Measure.dirac (1 : DualE P), inferInstance⟩ := by
    refine (spectralMeas_unique μ hμ_E (oneH μ) fun w => ?_).symm
    change ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(Measure.dirac (1 : DualE P)) = _
    rw [integral_dirac, shiftOp_oneH]
    have h1 : inner ℂ (oneH μ) (oneH μ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K]
      have hnorm : ‖oneH μ‖ = 1 := by
        have hcoe : (oneH μ : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))] fun _ => (1 : ℂ) :=
          MemLp.coeFn_toLp _
        rw [Lp.norm_def]
        have hsn : eLpNorm (oneH μ) 2 (μ : Measure (Omega P A k)) = 1 := by
          rw [eLpNorm_congr_ae hcoe, eLpNorm_const (1 : ℂ) (by norm_num)
            (IsProbabilityMeasure.ne_zero _)]
          simp [measure_univ]
        rw [hsn]
        simp
      rw [hnorm]; simp
    rw [h1]; simp
  change (spectralMeas μ hμ_E (oneH μ) : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
  rw [hdirac]
  change (Measure.dirac (1 : DualE P)) (Set.range (jMap P))ᶜ = 0
  rw [Measure.dirac_apply' _ (measurableSet_range_jMap P).compl]
  exact Set.indicator_of_notMem
    (by simp [Set.mem_compl_iff, Set.mem_range]; exact ⟨0, jMap_zero P⟩) 1

section TrigPoly

/-- Continuous character evaluation `χ ↦ χ x` on `DualE P`. -/
noncomputable def evalCharCont (P : SpectralPlaneData) (x : P.E) : C(DualE P, ℂ) :=
  ⟨fun χ => ((χ x : Circle) : ℂ), continuous_eval_dualE P x⟩

@[simp]
lemma evalCharCont_apply (P : SpectralPlaneData) (x : P.E) (χ : DualE P) :
    evalCharCont P x χ = ((χ x : Circle) : ℂ) := rfl

lemma evalCharCont_zero (P : SpectralPlaneData) : evalCharCont P 0 = 1 := by
  ext χ; simp

lemma evalCharCont_add (P : SpectralPlaneData) (x y : P.E) :
    evalCharCont P (x + y) = evalCharCont P x * evalCharCont P y := by
  ext χ; simp [AddChar.map_add_eq_mul]

lemma evalCharCont_neg (P : SpectralPlaneData) (x : P.E) :
    evalCharCont P (-x) = star (evalCharCont P x) := by
  ext χ
  change ((χ (-x) : Circle) : ℂ) = star ((χ x : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv]
  have hn : ‖((χ x : Circle) : ℂ)‖ = 1 := Circle.norm_coe (χ x)
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

/-- Trigonometric polynomial on `DualE P` with coefficients `c : P.E →₀ ℂ`. -/
noncomputable def trigPoly (P : SpectralPlaneData) (c : P.E →₀ ℂ) : C(DualE P, ℂ) :=
  ∑ x ∈ c.support, c x • evalCharCont P x

/-- Trigonometric operator `∑ x, c x • T_x` on `L²(Ω, μ)`. -/
noncomputable def trigOp (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (c : P.E →₀ ℂ) : HSpace P A k μ →L[ℂ] HSpace P A k μ :=
  ∑ x ∈ c.support, c x • shiftOp μ hμ_E x

lemma trigPoly_zero (P : SpectralPlaneData) : trigPoly P 0 = 0 := by
  simp [trigPoly]

lemma trigPoly_single (P : SpectralPlaneData) (x : P.E) (a : ℂ) :
    trigPoly P (Finsupp.single x a) = a • evalCharCont P x := by
  by_cases ha : a = 0
  · subst ha; simp [trigPoly]
  · simp [trigPoly, Finsupp.support_single _ ha]

lemma trigPoly_add (P : SpectralPlaneData) (c₁ c₂ : P.E →₀ ℂ) :
    trigPoly P (c₁ + c₂) = trigPoly P c₁ + trigPoly P c₂ := by
  classical
  let s := c₁.support ∪ c₂.support
  have h12 : (c₁ + c₂).support ⊆ s := Finsupp.support_add
  have h1 : c₁.support ⊆ s := Finset.subset_union_left
  have h2 : c₂.support ⊆ s := Finset.subset_union_right
  simp only [trigPoly]
  rw [Finset.sum_subset h12 (fun x _ hx => by
      simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, not_not] at hx
      simp [hx]),
    Finset.sum_subset h1 (fun x _ hx => by
      simp only [Finsupp.mem_support_iff, not_not] at hx
      simp [hx]),
    Finset.sum_subset h2 (fun x _ hx => by
      simp only [Finsupp.mem_support_iff, not_not] at hx
      simp [hx]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_smul]

lemma trigPoly_dense (P : SpectralPlaneData) (φ : C(DualE P, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : P.E →₀ ℂ, ‖trigPoly P c - φ‖ < ε := by
  let S : StarSubalgebra ℂ C(DualE P, ℂ) :=
    StarAlgebra.adjoin ℂ (Set.range (evalCharCont P))
  have hS_sep : S.SeparatesPoints := by
    intro χ₁ χ₂ hne
    have hneq : ∃ x : P.E, χ₁ x ≠ χ₂ x := by
      by_contra h
      push Not at h
      exact hne (DFunLike.ext _ _ h)
    obtain ⟨x, hx⟩ := hneq
    refine ⟨evalCharCont P x, ⟨evalCharCont P x,
      StarAlgebra.subset_adjoin ℂ (Set.range (evalCharCont P)) (Set.mem_range_self x), rfl⟩, ?_⟩
    simpa [evalCharCont] using fun h => hx (Subtype.ext h)
  have hS_top : S.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hS_sep
  have hmem : φ ∈ closure (S : Set C(DualE P, ℂ)) := by
    have : φ ∈ S.topologicalClosure := by rw [hS_top]; trivial
    exact this
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨f, hfS, hdist⟩ := hmem ε hε
  rw [dist_comm] at hdist
  have hrepr : ∀ g ∈ S, ∃ c : P.E →₀ ℂ, trigPoly P c = g := by
    intro g hg
    refine StarAlgebra.adjoin_induction (p := fun g _ => ∃ c : P.E →₀ ℂ, trigPoly P c = g)
      ?_ ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨x, rfl⟩
      exact ⟨Finsupp.single x 1, by rw [trigPoly_single, one_smul]⟩
    · intro r
      refine ⟨Finsupp.single 0 (algebraMap ℂ ℂ r), ?_⟩
      ext χ
      simp [trigPoly_single, evalCharCont_zero, Algebra.algebraMap_eq_smul_one]
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, trigPoly_add P c₁ c₂⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      classical
      have hmul : trigPoly P c₁ * trigPoly P c₂ =
          ∑ x ∈ c₁.support, ∑ y ∈ c₂.support, (c₁ x * c₂ y) • evalCharCont P (x + y) := by
        simp only [trigPoly]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ext χ
        simp [evalCharCont_add]
        ring
      have hsum_single : ∀ {ι : Type} (s : Finset ι) (F : ι → P.E →₀ ℂ),
          trigPoly P (∑ i ∈ s, F i) = ∑ i ∈ s, trigPoly P (F i) := by
        intro ι s F
        induction s using Finset.induction with
        | empty => simp [trigPoly_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, trigPoly_add, ih, Finset.sum_insert ha]
      refine ⟨∑ x ∈ c₁.support, ∑ y ∈ c₂.support, Finsupp.single (x + y) (c₁ x * c₂ y), ?_⟩
      rw [hsum_single]
      simp_rw [hsum_single, trigPoly_single]
      exact hmul.symm
    · rintro _ _ ⟨c, rfl⟩
      classical
      have hsum_single : ∀ {ι : Type} (s : Finset ι) (F : ι → P.E →₀ ℂ),
          trigPoly P (∑ i ∈ s, F i) = ∑ i ∈ s, trigPoly P (F i) := by
        intro ι s F
        induction s using Finset.induction with
        | empty => simp [trigPoly_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, trigPoly_add, ih, Finset.sum_insert ha]
      refine ⟨∑ x ∈ c.support, Finsupp.single (-x) (star (c x)), ?_⟩
      rw [hsum_single]
      simp_rw [trigPoly_single, evalCharCont_neg]
      ext χ
      simp [trigPoly]
  obtain ⟨c, rfl⟩ := hrepr f hfS
  exact ⟨c, by simpa [dist_eq_norm] using hdist⟩

lemma trigOp_mem_orthogonal
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    {b : HSpace P A k μ} (hb : b ∈ (Hc μ hμ_E)ᗮ) (c : P.E →₀ ℂ) :
    trigOp μ hμ_E c b ∈ (Hc μ hμ_E)ᗮ := by
  have hshift : ∀ x : P.E, shiftOp μ hμ_E x b ∈ (Hc μ hμ_E)ᗮ := by
    intro x h hh
    have hneg : shiftOp μ hμ_E (-x) h ∈ Hc μ hμ_E := shiftOp_mem_Hc μ hμ_E hh (-x)
    have h0 := hb (shiftOp μ hμ_E (-x) h) hneg
    have h1 : inner ℂ (shiftOp μ hμ_E (-x) h) (shiftOp μ hμ_E (-x) (shiftOp μ hμ_E x b)) =
        inner ℂ h (shiftOp μ hμ_E x b) := shiftOp_unitary μ hμ_E (-x) _ _
    have h2 : shiftOp μ hμ_E (-x) (shiftOp μ hμ_E x b) = b := by
      rw [← ContinuousLinearMap.comp_apply, ← shiftOp_add, neg_add_cancel, shiftOp_zero]
      rfl
    rw [h2] at h1
    exact h1.symm.trans h0
  rw [trigOp, sum_apply]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply]
  exact Submodule.smul_mem _ _ (hshift x)

lemma trigOp_inner_shiftOp
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (c : P.E →₀ ℂ) (f : HSpace P A k μ) (w : P.E) :
    inner ℂ (trigOp μ hμ_E c f) (shiftOp μ hμ_E w (trigOp μ hμ_E c f)) =
      ∫ χ : DualE P,
        (star (trigPoly P c χ) * trigPoly P c χ) * ((χ w : Circle) : ℂ)
        ∂(spectralMeas μ hμ_E f : Measure (DualE P)) := by
  have hT : shiftOp μ hμ_E w (trigOp μ hμ_E c f) =
      ∑ y ∈ c.support, c y • shiftOp μ hμ_E (w + y) f := by
    simp only [trigOp, sum_apply, map_sum, FunLike.coe_smul, Pi.smul_apply, map_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [shiftOp_add]
    rfl
  rw [hT]
  change inner ℂ ((∑ x ∈ c.support, c x • shiftOp μ hμ_E x) f) _ = _
  rw [sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right]
  have hterm : ∀ x y : P.E,
      inner ℂ (shiftOp μ hμ_E x f) (shiftOp μ hμ_E (w + y) f) =
        ∫ χ : DualE P,
          (star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)
          ∂(spectralMeas μ hμ_E f : Measure (DualE P)) := by
    intro x y
    have hunit := (shiftOp_unitary μ hμ_E (-x) (shiftOp μ hμ_E x f)
      (shiftOp μ hμ_E (w + y) f)).symm
    have hL : shiftOp μ hμ_E (-x) (shiftOp μ hμ_E x f) = f := by
      rw [← ContinuousLinearMap.comp_apply, ← shiftOp_add, neg_add_cancel, shiftOp_zero]
      rfl
    have hR : shiftOp μ hμ_E (-x) (shiftOp μ hμ_E (w + y) f) =
        shiftOp μ hμ_E (-x + (w + y)) f := by
      rw [← ContinuousLinearMap.comp_apply, ← shiftOp_add]
    rw [hL, hR, ← spectralMeas_spec] at hunit
    rw [hunit]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    have hch : ((-x + (w + y) : P.E)) = (-x + y) + w := by abel
    dsimp only
    rw [hch, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    simp only [Circle.coe_mul, Circle.coe_inv]
    have hn : ‖((χ x : Circle) : ℂ)‖ = 1 := Circle.norm_coe (χ x)
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  simp_rw [hterm]
  have hint : ∀ x ∈ c.support, ∀ y ∈ c.support,
      Integrable (fun χ : DualE P =>
        (star (c x) * (c y *
          ((star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)))))
        (spectralMeas μ hμ_E f : Measure (DualE P)) := by
    intro x _ y _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (continuous_const.mul
      (((continuous_eval_dualE P x).star.mul (continuous_eval_dualE P y)).mul
        (continuous_eval_dualE P w)))
  have hpull : (∑ x ∈ c.support, ∑ y ∈ c.support,
      (starRingEnd ℂ) (c x) * (c y * ∫ χ : DualE P,
        (star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)
        ∂(spectralMeas μ hμ_E f : Measure (DualE P)))) =
      ∫ χ : DualE P, ∑ x ∈ c.support, ∑ y ∈ c.support,
        (starRingEnd ℂ) (c x) * (c y *
          ((star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)))
        ∂(spectralMeas μ hμ_E f : Measure (DualE P)) := by
    simp_rw [← integral_const_mul]
    have hpull_inner : ∀ x ∈ c.support,
        (∑ y ∈ c.support, ∫ χ : DualE P,
          (starRingEnd ℂ) (c x) * (c y *
            ((star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)))
          ∂(spectralMeas μ hμ_E f : Measure (DualE P))) =
        ∫ χ : DualE P, ∑ y ∈ c.support,
          (starRingEnd ℂ) (c x) * (c y *
            ((star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)))
          ∂(spectralMeas μ hμ_E f : Measure (DualE P)) := by
      intro x hx
      rw [← integral_finsetSum _ fun y hy => by simpa [mul_assoc] using hint x hx y hy]
    rw [Finset.sum_congr rfl hpull_inner]
    rw [← integral_finsetSum _ fun x hx => integrable_finsetSum _ fun y hy => by
      simpa [mul_assoc] using hint x hx y hy]
  have hswap : (∑ y ∈ c.support, c y * ∑ x ∈ c.support, (starRingEnd ℂ) (c x) *
      ∫ χ : DualE P, (star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)
        ∂(spectralMeas μ hμ_E f : Measure (DualE P))) =
    ∑ x ∈ c.support, ∑ y ∈ c.support, (starRingEnd ℂ) (c x) * (c y *
      ∫ χ : DualE P, (star ((χ x : Circle) : ℂ) * ((χ y : Circle) : ℂ)) * ((χ w : Circle) : ℂ)
        ∂(spectralMeas μ hμ_E f : Measure (DualE P))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hswap, hpull]
  refine integral_congr_ae (ae_of_all _ fun χ => ?_)
  simp only [trigPoly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, evalCharCont_apply, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Complex.star_def]
  ring



lemma trigOp_norm_sq
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (c : P.E →₀ ℂ) (f : HSpace P A k μ) :
    ‖trigOp μ hμ_E c f‖ ^ 2 =
      ∫ χ : DualE P, ‖trigPoly P c χ‖ ^ 2
        ∂(spectralMeas μ hμ_E f : Measure (DualE P)) := by
  have h0 := trigOp_inner_shiftOp μ hμ_E c f 0
  rw [shiftOp_zero, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.coe_algebraMap, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  rw [hre]
  have hint : Integrable (fun χ : DualE P => star (trigPoly P c χ) * trigPoly P c χ)
      (spectralMeas μ hμ_E f : Measure (DualE P)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (trigPoly P c).continuous.star.mul (trigPoly P c).continuous
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun χ => ?_)
  change (star (trigPoly P c χ) * trigPoly P c χ).re = ‖trigPoly P c χ‖ ^ 2
  simp only [Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma spectralMeas_trigOp
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (c : P.E →₀ ℂ) (f : HSpace P A k μ) :
    (spectralMeas μ hμ_E (trigOp μ hμ_E c f) : Measure (DualE P)) =
      (spectralMeas μ hμ_E f : Measure (DualE P)).withDensity
        (fun χ => ENNReal.ofReal (‖trigPoly P c χ‖ ^ 2)) := by
  let wfn : DualE P → ENNReal := fun χ => ENNReal.ofReal (‖trigPoly P c χ‖ ^ 2)
  have hw_meas : Measurable wfn :=
    ENNReal.measurable_ofReal.comp ((trigPoly P c).continuous.norm.pow 2).measurable
  have hfin : IsFiniteMeasure ((spectralMeas μ hμ_E f : Measure (DualE P)).withDensity wfn) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun χ : DualE P => ‖trigPoly P c χ‖ ^ 2)
        (spectralMeas μ hμ_E f : Measure (DualE P)) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact ((trigPoly P c).continuous.norm.pow 2)
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp
      hint.hasFiniteIntegral
  let ν : FiniteMeasure (DualE P) :=
    ⟨(spectralMeas μ hμ_E f : Measure (DualE P)).withDensity wfn, hfin⟩
  suffices h : ν = spectralMeas μ hμ_E (trigOp μ hμ_E c f) from
    (congrArg FiniteMeasure.toMeasure h).symm
  refine spectralMeas_unique μ hμ_E _ fun w => ?_
  change ∫ χ : DualE P, ((χ w : Circle) : ℂ)
      ∂((spectralMeas μ hμ_E f : Measure (DualE P)).withDensity wfn) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
    (ae_of_all _ fun χ => ENNReal.ofReal_lt_top)]
  rw [trigOp_inner_shiftOp]
  refine integral_congr_ae (ae_of_all _ fun χ => ?_)
  have h1 : (wfn χ).toReal = ‖trigPoly P c χ‖ ^ 2 :=
    ENNReal.toReal_ofReal (sq_nonneg _)
  dsimp only
  rw [h1, Complex.real_smul]
  have h2 : ((‖trigPoly P c χ‖ ^ 2 : ℝ) : ℂ) = star (trigPoly P c χ) * trigPoly P c χ := by
    simp only [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2]

lemma spectralMeas_orth_Hc
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    {b : HSpace P A k μ} (hb : b ∈ (Hc μ hμ_E)ᗮ) :
    (spectralMeas μ hμ_E b : Measure (DualE P)) (Set.range (jMap P)) = 0 := by
  have hsub : Set.range (jMap P) = ⋃ n : ℕ, jMap P '' Metric.closedBall (0 : ℝ²) (n : ℝ) := by
    ext χ
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨ξ, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
      exact ⟨n, ξ, hn, rfl⟩
    · rintro ⟨n, ξ, _, rfl⟩
      exact ⟨ξ, rfl⟩
  rw [hsub, measure_iUnion_null_iff]
  intro n
  let K₀ : Set (DualE P) := jMap P '' Metric.closedBall (0 : ℝ²) (n : ℝ)
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_closedBall (0 : ℝ²) (n : ℝ)).image (continuous_jMap P)
  have hK₀_closed : IsClosed K₀ := hK₀_compact.isClosed
  let : MetricSpace (DualE P) := TopologicalSpace.metrizableSpaceMetric (DualE P)
  let φ : ℕ → C(DualE P, ℝ) := fun m =>
    ⟨fun χ => max (1 - ((m + 1 : ℕ) : ℝ) * Metric.infDist χ K₀) 0,
      ((continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K₀))).max
        continuous_const)⟩
  have hφ_nonneg : ∀ m χ, 0 ≤ φ m χ := fun m χ => le_max_right _ _
  have hφ_le_one : ∀ m χ, φ m χ ≤ 1 := fun m χ =>
    max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)) zero_le_one
  have hφ_on : ∀ m, ∀ χ ∈ K₀, φ m χ = 1 := fun m χ hχ => by
    simp [φ, Metric.infDist_zero_of_mem hχ]
  have hφ_tend : ∀ χ : DualE P,
      Tendsto (fun m => φ m χ) atTop (nhds (K₀.indicator (fun _ => (1 : ℝ)) χ)) := by
    intro χ
    by_cases hχ : χ ∈ K₀
    · simp only [Set.indicator_of_mem hχ]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hφ_on m χ hχ).symm)
    · simp only [Set.indicator_of_notMem hχ]
      have hpos : 0 < Metric.infDist χ K₀ :=
        (hK₀_closed.notMem_iff_infDist_pos (by
          exact ⟨jMap P 0, 0, Metric.mem_closedBall_self (Nat.cast_nonneg n), rfl⟩)).mp hχ
      have hEv : ∀ᶠ m : ℕ in atTop, φ m χ = 0 := by
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist χ K₀)
        filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have h1 : 1 ≤ ((m + 1 : ℕ) : ℝ) * Metric.infDist χ K₀ := by
          have hm' : (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ m + 1)
          have := (div_lt_iff₀ hpos).mp hM
          nlinarith
        exact max_eq_right (sub_nonpos.mpr h1)
      exact tendsto_const_nhds.congr' (hEv.mono fun _ h => h.symm)
  let ofRealC : C(ℝ, ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  have happrox : ∀ m : ℕ, ∃ c : P.E →₀ ℂ,
      ‖trigPoly P c - ofRealC.comp (φ m)‖ < (1 : ℝ) / (m + 1 : ℕ) :=
    fun m => trigPoly_dense P (ofRealC.comp (φ m)) (by positivity)
  choose c hc using happrox
  have hc_bound : ∀ m χ, ‖trigPoly P (c m) χ‖ ≤ 2 := by
    intro m χ
    have h1 : ‖trigPoly P (c m) χ - (φ m χ : ℂ)‖ ≤ (1 : ℝ) / (m + 1 : ℕ) :=
      (ContinuousMap.norm_coe_le_norm _ χ).trans (hc m).le
    have h2 : ‖(φ m χ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg m χ)]
      exact hφ_le_one m χ
    have h3 : (1 : ℝ) / (m + 1 : ℕ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by positivity)
    calc ‖trigPoly P (c m) χ‖
        = ‖(trigPoly P (c m) χ - (φ m χ : ℂ)) + (φ m χ : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖trigPoly P (c m) χ - (φ m χ : ℂ)‖ + ‖(φ m χ : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (h1.trans h3) h2
      _ = 2 := by norm_num
  have hc_tend : ∀ χ : DualE P,
      Tendsto (fun m => ‖trigPoly P (c m) χ‖ ^ 2) atTop
        (nhds (K₀.indicator (fun _ => (1 : ℝ)) χ)) := by
    intro χ
    have hdiff : Tendsto (fun m => ‖trigPoly P (c m) χ - (φ m χ : ℂ)‖) atTop (nhds 0) := by
      refine squeeze_zero (fun m => norm_nonneg _) (fun m =>
        (ContinuousMap.norm_coe_le_norm _ χ).trans (hc m).le) ?_
      simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsub : Tendsto (fun m => trigPoly P (c m) χ - (φ m χ : ℂ)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
    have hφc : Tendsto (fun m => (φ m χ : ℂ)) atTop
        (nhds (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)) := by
      have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (hφ_tend χ)
      by_cases hχ : χ ∈ K₀ <;> simpa [hχ, Function.comp_def] using ht
    have htrig : Tendsto (fun m => trigPoly P (c m) χ) atTop
        (nhds (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)) := by
      simpa using hsub.add hφc
    have hsq : Tendsto (fun m => ‖trigPoly P (c m) χ‖ ^ 2) atTop
        (nhds (‖(K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp htrig
    have heq : ‖(K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ^ 2 =
        K₀.indicator (fun _ => (1 : ℝ)) χ := by
      by_cases hχ : χ ∈ K₀ <;> simp [hχ]
    rwa [heq] at hsq
  have hK₀_meas : MeasurableSet K₀ := hK₀_closed.measurableSet
  have hind_meas : AEStronglyMeasurable
      (fun χ : DualE P => (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ))
      (spectralMeas μ hμ_E b : Measure (DualE P)) := by
    have heq : (fun χ : DualE P => (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)) =
        K₀.indicator (fun _ => (1 : ℂ)) := by
      ext χ; by_cases hχ : χ ∈ K₀ <;> simp [hχ]
    rw [heq]
    exact (measurable_const.indicator hK₀_meas).aestronglyMeasurable
  have hint_diff : ∀ m, Integrable (fun χ : DualE P =>
      ‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ^ 2)
      (spectralMeas μ hμ_E b : Measure (DualE P)) := by
    intro m
    refine Integrable.of_bound
      (((trigPoly P (c m)).continuous.aestronglyMeasurable.sub hind_meas).norm.pow 2) 9
      (ae_of_all _ fun χ => ?_)
    have hsub : ‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ≤ 3 := by
      have h1 : ‖(K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ≤ 1 := by
        by_cases hχ : χ ∈ K₀ <;> simp [hχ]
      exact (norm_sub_le _ _).trans (add_le_add (hc_bound m χ) h1) |>.trans (by norm_num)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ))]
  have hL2 : Tendsto (fun m => ∫ χ : DualE P,
      ‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ^ 2
      ∂(spectralMeas μ hμ_E b : Measure (DualE P))) atTop (nhds 0) := by
    refine (tendsto_integral_of_dominated_convergence (fun _ => (9 : ℝ))
      (f := fun _ => (0 : ℝ))
      (fun m => (hint_diff m).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun χ => ?_) (ae_of_all _ fun χ => ?_)).trans_eq (by simp)
    · have hsub : ‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ≤ 3 := by
        have h1 : ‖(K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ≤ 1 := by
          by_cases hχ : χ ∈ K₀ <;> simp [hχ]
        exact (norm_sub_le _ _).trans (add_le_add (hc_bound m χ) h1) |>.trans (by norm_num)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ))]
    · have hdiff : Tendsto (fun m => ‖trigPoly P (c m) χ - (φ m χ : ℂ)‖) atTop (nhds 0) := by
        refine squeeze_zero (fun m => norm_nonneg _) (fun m =>
          (ContinuousMap.norm_coe_le_norm _ χ).trans (hc m).le) ?_
        simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hsub : Tendsto (fun m => trigPoly P (c m) χ - (φ m χ : ℂ)) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
      have hφc : Tendsto (fun m => (φ m χ : ℂ)) atTop
          (nhds (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)) := by
        have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (hφ_tend χ)
        by_cases hχ : χ ∈ K₀ <;> simpa [hχ, Function.comp_def] using ht
      have htrig : Tendsto (fun m => trigPoly P (c m) χ) atTop
          (nhds (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)) := by
        simpa using hsub.add hφc
      simpa [Function.comp_def] using (continuous_norm.pow 2).continuousAt.tendsto.comp
        (htrig.sub (tendsto_const_nhds (x := (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ))))
  have htrig_sub : ∀ c₁ c₂ : P.E →₀ ℂ,
      trigPoly P (c₁ - c₂) = trigPoly P c₁ - trigPoly P c₂ := by
    intro c₁ c₂
    have h := trigPoly_add P (c₁ - c₂) c₂
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hOp_sub : ∀ c₁ c₂ : P.E →₀ ℂ,
      trigOp μ hμ_E (c₁ - c₂) b = trigOp μ hμ_E c₁ b - trigOp μ hμ_E c₂ b := by
    intro c₁ c₂
    have hadd : ∀ d₁ d₂ : P.E →₀ ℂ,
        trigOp μ hμ_E (d₁ + d₂) b = trigOp μ hμ_E d₁ b + trigOp μ hμ_E d₂ b := by
      intro d₁ d₂
      classical
      let s := d₁.support ∪ d₂.support
      have h12 : (d₁ + d₂).support ⊆ s := Finsupp.support_add
      have h1 : d₁.support ⊆ s := Finset.subset_union_left
      have h2 : d₂.support ⊆ s := Finset.subset_union_right
      simp only [trigOp, sum_apply, FunLike.coe_smul, Pi.smul_apply]
      rw [Finset.sum_subset h12 (fun x _ hx => by
          simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, not_not] at hx
          simp [hx]),
        Finset.sum_subset h1 (fun x _ hx => by
          simp only [Finsupp.mem_support_iff, not_not] at hx
          simp [hx]),
        Finset.sum_subset h2 (fun x _ hx => by
          simp only [Finsupp.mem_support_iff, not_not] at hx
          simp [hx]),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [add_smul]
    have h := hadd (c₁ - c₂) c₂
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hc_cauchy : CauchySeq (fun m => trigOp μ hμ_E (c m) b) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL2) (ε ^ 2 / 4) hpos
    refine ⟨N, fun m hm k hk => ?_⟩
    have hm' := hN m hm
    have hk' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hm' hk'
    have hnorm : ‖trigOp μ hμ_E (c m) b - trigOp μ hμ_E (c k) b‖ ^ 2 ≤
        2 * ∫ χ : DualE P,
          ‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ^ 2
          ∂(spectralMeas μ hμ_E b : Measure (DualE P)) +
        2 * ∫ χ : DualE P,
          ‖trigPoly P (c k) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ ^ 2
          ∂(spectralMeas μ hμ_E b : Measure (DualE P)) := by
      rw [← hOp_sub, trigOp_norm_sq, htrig_sub]
      have hint_m := hint_diff m
      have hint_k := hint_diff k
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_m.const_mul 2) (hint_k.const_mul 2)]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((hint_m.const_mul 2).add (hint_k.const_mul 2)) (ae_of_all _ fun χ => ?_)
      have htri : ‖trigPoly P (c m) χ - trigPoly P (c k) χ‖ ≤
          ‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ +
          ‖trigPoly P (c k) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ := by
        simpa [sub_sub_sub_cancel_right] using
          norm_sub_le (trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ))
            (trigPoly P (c k) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ))
      have hsq : (‖trigPoly P (c m) χ - trigPoly P (c k) χ‖) ^ 2 ≤
          (‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ +
           ‖trigPoly P (c k) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only
      rw [ContinuousMap.sub_apply]
      linarith [sq_nonneg (‖trigPoly P (c m) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖ -
        ‖trigPoly P (c k) χ - (K₀.indicator (fun _ => (1 : ℝ)) χ : ℂ)‖)]
    have hlt : ‖trigOp μ hμ_E (c m) b - trigOp μ hμ_E (c k) b‖ ^ 2 < ε ^ 2 := by
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  obtain ⟨v, hv_tend⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  have hv_orth : v ∈ (Hc μ hμ_E)ᗮ :=
    (Submodule.isClosed_orthogonal (Hc μ hμ_E)).mem_of_tendsto hv_tend
      (Eventually.of_forall fun m => trigOp_mem_orthogonal μ hμ_E hb (c m))
  have hv_Hc : v ∈ Hc μ hμ_E := by
    change (spectralMeas μ hμ_E v : Measure (DualE P)) (Set.range (jMap P))ᶜ = 0
    have hKc_tend : Tendsto (fun m =>
        (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
          (Set.range (jMap P))ᶜ) atTop (nhds 0) := by
      have hle : ∀ m,
          (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
            (Set.range (jMap P))ᶜ ≤
          ENNReal.ofReal (∫ χ : DualE P,
            K₀ᶜ.indicator (fun χ => ‖trigPoly P (c m) χ‖ ^ 2) χ
            ∂(spectralMeas μ hμ_E b : Measure (DualE P))) := by
        intro m
        have hsubK : (Set.range (jMap P))ᶜ ⊆ K₀ᶜ := by
          intro χ hχ hK
          apply hχ
          rcases hK with ⟨ξ, _, rfl⟩
          exact ⟨ξ, rfl⟩
        refine (measure_mono hsubK).trans_eq ?_
        rw [spectralMeas_trigOp, withDensity_apply _ hK₀_closed.measurableSet.compl]
        have hintK : Integrable (fun χ : DualE P =>
            K₀ᶜ.indicator (fun χ => ‖trigPoly P (c m) χ‖ ^ 2) χ)
            (spectralMeas μ hμ_E b : Measure (DualE P)) := by
          refine (Continuous.integrable_of_hasCompactSupport
            ((trigPoly P (c m)).continuous.norm.pow 2)
            (HasCompactSupport.of_compactSpace _)).indicator hK₀_closed.measurableSet.compl
        rw [← lintegral_indicator hK₀_closed.measurableSet.compl]
        have hEq : ∫⁻ χ : DualE P, K₀ᶜ.indicator (fun χ => ENNReal.ofReal (‖trigPoly P (c m) χ‖ ^ 2)) χ
            ∂(spectralMeas μ hμ_E b : Measure (DualE P)) =
            ∫⁻ χ : DualE P, ENNReal.ofReal (K₀ᶜ.indicator (fun χ => ‖trigPoly P (c m) χ‖ ^ 2) χ)
            ∂(spectralMeas μ hμ_E b : Measure (DualE P)) := by
          refine lintegral_congr_ae (ae_of_all _ fun χ => ?_)
          by_cases hχ : χ ∈ K₀ᶜ <;> simp [hχ]
        rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hintK
          (ae_of_all _ fun χ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) χ)]
      have hreal_tend : Tendsto (fun m => ∫ χ : DualE P,
          K₀ᶜ.indicator (fun χ => ‖trigPoly P (c m) χ‖ ^ 2) χ
          ∂(spectralMeas μ hμ_E b : Measure (DualE P))) atTop (nhds 0) := by
        refine (tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
          (f := fun _ => (0 : ℝ))
          (fun m => ((Continuous.aestronglyMeasurable
            ((trigPoly P (c m)).continuous.norm.pow 2)).indicator
            hK₀_closed.measurableSet.compl))
          (integrable_const _) (fun m => ae_of_all _ fun χ => ?_)
          (ae_of_all _ fun χ => ?_)).trans_eq (by simp)
        · change ‖K₀ᶜ.indicator (fun x => ‖trigPoly P (c m) x‖ ^ 2) χ‖ ≤ 4
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) χ)]
          by_cases hχ : χ ∈ K₀ᶜ
          · rw [Set.indicator_of_mem hχ]
            nlinarith [hc_bound m χ, norm_nonneg (trigPoly P (c m) χ)]
          · rw [Set.indicator_of_notMem hχ]
            norm_num
        · by_cases hχ : χ ∈ K₀ᶜ
          · simp only [Set.indicator_of_mem hχ]
            have hnot : χ ∉ K₀ := hχ
            simpa [hnot] using hc_tend χ
          · simp [Set.indicator_of_notMem hχ]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (nhds 0))
        ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tend).trans_eq
          (by simp)) (fun _ => bot_le) hle
    have hpar_le : ∀ m, (spectralMeas μ hμ_E v : Measure (DualE P)) (Set.range (jMap P))ᶜ ≤
        2 * (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
          (Set.range (jMap P))ᶜ +
        2 * ENNReal.ofReal (‖v - trigOp μ hμ_E (c m) b‖ ^ 2) := by
      intro m
      have hpar := spectralMeas_parallelogram μ hμ_E (trigOp μ hμ_E (c m) b)
        (v - trigOp μ hμ_E (c m) b)
      rw [add_sub_cancel] at hpar
      have hpar_eval := congrArg (fun ν : FiniteMeasure (DualE P) =>
        (ν : Measure (DualE P)) (Set.range (jMap P))ᶜ) hpar
      change (spectralMeas μ hμ_E v : Measure (DualE P)) (Set.range (jMap P))ᶜ +
          (spectralMeas μ hμ_E _ : Measure (DualE P)) (Set.range (jMap P))ᶜ =
        2 * (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
          (Set.range (jMap P))ᶜ +
        2 * (spectralMeas μ hμ_E (v - trigOp μ hμ_E (c m) b) : Measure (DualE P))
          (Set.range (jMap P))ᶜ at hpar_eval
      have h1 : (spectralMeas μ hμ_E v : Measure (DualE P)) (Set.range (jMap P))ᶜ ≤
          2 * (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
            (Set.range (jMap P))ᶜ +
          2 * (spectralMeas μ hμ_E (v - trigOp μ hμ_E (c m) b) : Measure (DualE P))
            (Set.range (jMap P))ᶜ :=
        le_trans (le_add_right le_rfl) hpar_eval.le
      have h2 : (spectralMeas μ hμ_E (v - trigOp μ hμ_E (c m) b) : Measure (DualE P))
            (Set.range (jMap P))ᶜ ≤ ENNReal.ofReal (‖v - trigOp μ hμ_E (c m) b‖ ^ 2) := by
        refine (measure_mono (Set.subset_univ _)).trans ?_
        have huniv := spectralMeas_univ μ hμ_E (v - trigOp μ hμ_E (c m) b)
        rw [← huniv, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact h1.trans (by gcongr)
    have hR_tend : Tendsto (fun m =>
        2 * (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
          (Set.range (jMap P))ᶜ +
        2 * ENNReal.ofReal (‖v - trigOp μ hμ_E (c m) b‖ ^ 2)) atTop (nhds 0) := by
      have hnorm0 : Tendsto (fun m => ‖v - trigOp μ hμ_E (c m) b‖ ^ 2) atTop (nhds 0) := by
        have h0 : Tendsto (fun m => ‖v - trigOp μ hμ_E (c m) b‖) atTop (nhds 0) := by
          simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hv_tend
        simpa using h0.pow 2
      have h2 : Tendsto (fun m => 2 * ENNReal.ofReal (‖v - trigOp μ hμ_E (c m) b‖ ^ 2))
          atTop (nhds 0) := by
        have hmul := (ENNReal.continuous_const_mul
          (by norm_num : (2 : ENNReal) ≠ ⊤)).continuousAt.tendsto.comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0)
        simpa [Function.comp_def] using hmul
      have h1 : Tendsto (fun m =>
          2 * (spectralMeas μ hμ_E (trigOp μ hμ_E (c m) b) : Measure (DualE P))
            (Set.range (jMap P))ᶜ) atTop (nhds 0) := by
        have hmul := (ENNReal.continuous_const_mul
          (by norm_num : (2 : ENNReal) ≠ ⊤)).continuousAt.tendsto.comp hKc_tend
        simpa [Function.comp_def] using hmul
      simpa using h1.add h2
    exact le_antisymm (ge_of_tendsto hR_tend (Eventually.of_forall hpar_le)) bot_le
  have hv0 : v = 0 := inner_self_eq_zero.mp (hv_orth v hv_Hc)
  have hnorm_zero : Tendsto (fun m => ‖trigOp μ hμ_E (c m) b‖ ^ 2) atTop (nhds 0) := by
    have h0 := (continuous_norm.pow 2).continuousAt.tendsto.comp hv_tend
    simpa [hv0, Function.comp_def] using h0
  have hmeas_tend : Tendsto (fun m => ‖trigOp μ hμ_E (c m) b‖ ^ 2) atTop
      (nhds (((spectralMeas μ hμ_E b : Measure (DualE P)) K₀).toReal)) := by
    have hlim : Tendsto (fun m => ∫ χ : DualE P, ‖trigPoly P (c m) χ‖ ^ 2
        ∂(spectralMeas μ hμ_E b : Measure (DualE P))) atTop
        (nhds (∫ χ : DualE P, K₀.indicator (fun _ => (1 : ℝ)) χ
          ∂(spectralMeas μ hμ_E b : Measure (DualE P)))) :=
      tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
        (fun m => ((trigPoly P (c m)).continuous.norm.pow 2).aestronglyMeasurable)
        (integrable_const _)
        (fun m => ae_of_all _ fun χ => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [hc_bound m χ, norm_nonneg (trigPoly P (c m) χ)])
        (ae_of_all _ hc_tend)
    simp_rw [trigOp_norm_sq]
    refine hlim.trans_eq ?_
    rw [integral_indicator hK₀_closed.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  have htoReal0 : ((spectralMeas μ hμ_E b : Measure (DualE P)) K₀).toReal = 0 :=
    tendsto_nhds_unique hmeas_tend hnorm_zero
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top _ _)

end TrigPoly


section Rigidity

instance completeSpace_Hc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    CompleteSpace (Hc μ hμ_E) :=
  (isClosed_Hc μ hμ_E).completeSpace_coe

/-- Orthogonal projection of `colorInd μ i` onto `Hc`. -/
noncomputable def projHc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (i : Fin k) : HSpace P A k μ :=
  ((Hc μ hμ_E).starProjection (colorInd μ i) : HSpace P A k μ)

/-- Orthogonal complement `colorInd μ i - projHc μ hμ_E i` in `Hcᗮ`. -/
noncomputable def perpHc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (i : Fin k) : HSpace P A k μ :=
  colorInd μ i - projHc μ hμ_E i

lemma projHc_mem_Hc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (i : Fin k) : projHc μ hμ_E i ∈ Hc μ hμ_E :=
  Submodule.coe_mem _

lemma perpHc_mem_orth (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (i : Fin k) : perpHc μ hμ_E i ∈ (Hc μ hμ_E)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

lemma sum_projHc_eq_oneH (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    ∑ i : Fin k, projHc μ hμ_E i = oneH μ := by
  simp only [projHc, ← map_sum, sum_colorInd_eq_oneH]
  exact Submodule.starProjection_eq_self_iff.mpr (oneH_mem_Hc μ hμ_E)

lemma rotOp_mem_Hc_orth (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    {b : HSpace P A k μ} (hb : b ∈ (Hc μ hμ_E)ᗮ) (κ : P.K) :
    rotOp μ hμ_K κ b ∈ (Hc μ hμ_E)ᗮ := by
  intro h hh
  have hinv : rotOp μ hμ_K κ⁻¹ h ∈ Hc μ hμ_E := rotOp_mem_Hc μ hμ_E hμ_K hh κ⁻¹
  have h0 := hb (rotOp μ hμ_K κ⁻¹ h) hinv
  have hcomp : rotOp μ hμ_K κ (rotOp μ hμ_K κ⁻¹ h) = h := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (rotOp μ hμ_K κ⁻¹ h)
      (measurePreserving_rotK μ hμ_K κ)
    have h2 := (measurePreserving_rotK μ hμ_K κ).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving h (measurePreserving_rotK μ hμ_K κ⁻¹))
    filter_upwards [h1, h2] with ω hω1 hω2
    change (Lp.compMeasurePreserving (rotK κ) (measurePreserving_rotK μ hμ_K κ)
      (rotOp μ hμ_K κ⁻¹ h) : Omega P A k → ℂ) ω = _
    simp only [Function.comp_apply] at hω1 hω2
    rw [hω1]
    change (Lp.compMeasurePreserving (rotK κ⁻¹) (measurePreserving_rotK μ hμ_K κ⁻¹) h :
      Omega P A k → ℂ) (rotK κ ω) = _
    rw [hω2]
    have hrot : rotK κ⁻¹ (rotK κ ω) = ω := by
      ext y
      simp [rotK, ← kAct_mul, kAct_one]
    rw [hrot]
  have hunit := rotOp_unitary μ hμ_K κ (rotOp μ hμ_K κ⁻¹ h) b
  rw [hcomp] at hunit
  exact hunit.trans h0

lemma rotOp_projHc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) (i : Fin k) :
    rotOp μ hμ_K κ (projHc μ hμ_E i) = projHc μ hμ_E i := by
  let u := rotOp μ hμ_K κ (projHc μ hμ_E i)
  have hu_Hc : u ∈ Hc μ hμ_E := rotOp_mem_Hc μ hμ_E hμ_K (projHc_mem_Hc μ hμ_E i) κ
  have hsub : colorInd μ i - u = rotOp μ hμ_K κ (perpHc μ hμ_E i) := by
    rw [perpHc, map_sub, rotOp_colorInd]
  have hsub_orth : colorInd μ i - u ∈ (Hc μ hμ_E)ᗮ := by
    rw [hsub]
    exact rotOp_mem_Hc_orth μ hμ_E hμ_K (perpHc_mem_orth μ hμ_E i) κ
  have hdiff_Hc : projHc μ hμ_E i - u ∈ Hc μ hμ_E :=
    Submodule.sub_mem _ (projHc_mem_Hc μ hμ_E i) hu_Hc
  have hdiff_orth : projHc μ hμ_E i - u ∈ (Hc μ hμ_E)ᗮ := by
    have heq : projHc μ hμ_E i - u = (colorInd μ i - u) - perpHc μ hμ_E i := by
      simp [perpHc]
    rw [heq]
    exact Submodule.sub_mem _ hsub_orth (perpHc_mem_orth μ hμ_E i)
  have h0 : projHc μ hμ_E i - u = 0 :=
    inner_self_eq_zero.mp (hdiff_orth _ hdiff_Hc)
  exact (sub_eq_zero.mp h0).symm

lemma rotOp_perpHc (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (κ : P.K) (i : Fin k) :
    rotOp μ hμ_K κ (perpHc μ hμ_E i) = perpHc μ hμ_E i := by
  rw [perpHc, map_sub, rotOp_colorInd, rotOp_projHc]

lemma inner_projHc_shiftOp_eq_zero
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (hHaar : HaarRigidityHyp P) (hA_pos : ∀ a ∈ A, 0 < a)
    (i : Fin k) (z : P.E) (hz : ‖(z : ℝ²)‖ ∈ (A : Set ℝ)) :
    inner ℂ (projHc μ hμ_E i) (shiftOp μ hμ_E z (projHc μ hμ_E i)) = 0 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [ZeroMemClass.coe_zero, norm_zero] at hz
    exact (hA_pos 0 hz).false
  have hKinv : ∀ κ : P.K,
      (spectralMeas μ hμ_E (perpHc μ hμ_E i) : Measure (DualE P)).map (dualKAct P κ) =
        spectralMeas μ hμ_E (perpHc μ hμ_E i) := by
    intro κ
    rw [← spectralMeas_rotOp μ hμ_E hμ_K κ (perpHc μ hμ_E i), rotOp_perpHc]
  have horth0 : (spectralMeas μ hμ_E (perpHc μ hμ_E i) : Measure (DualE P))
      (Set.range (jMap P)) = 0 :=
    spectralMeas_orth_Hc μ hμ_E (perpHc_mem_orth μ hμ_E i)
  have hperp_zero : inner ℂ (perpHc μ hμ_E i) (shiftOp μ hμ_E z (perpHc μ hμ_E i)) = 0 := by
    rw [← spectralMeas_spec]
    obtain ⟨c, hc⟩ := hHaar.eq_smul_haarD (spectralMeas μ hμ_E (perpHc μ hμ_E i)) hKinv horth0
    rw [hc, integral_smul_measure, integral_eval_haarD P z, ite_eq_right hz0, smul_zero]
  have hcol0 := inner_colorInd_shiftOp_eq_zero μ hμ_E hA_pos i z hz
  have hsplit : colorInd μ i = projHc μ hμ_E i + perpHc μ hμ_E i := by simp [perpHc]
  have hp_mem : shiftOp μ hμ_E z (projHc μ hμ_E i) ∈ Hc μ hμ_E :=
    shiftOp_mem_Hc μ hμ_E (projHc_mem_Hc μ hμ_E i) z
  have hb_orth : shiftOp μ hμ_E z (perpHc μ hμ_E i) ∈ (Hc μ hμ_E)ᗮ := by
    intro h hh
    have hneg : shiftOp μ hμ_E (-z) h ∈ Hc μ hμ_E := shiftOp_mem_Hc μ hμ_E hh (-z)
    have h0 := perpHc_mem_orth μ hμ_E i (shiftOp μ hμ_E (-z) h) hneg
    have h1 := shiftOp_unitary μ hμ_E (-z) h (shiftOp μ hμ_E z (perpHc μ hμ_E i))
    have h2 : shiftOp μ hμ_E (-z) (shiftOp μ hμ_E z (perpHc μ hμ_E i)) = perpHc μ hμ_E i := by
      rw [← ContinuousLinearMap.comp_apply, ← shiftOp_add, neg_add_cancel, shiftOp_zero,
        ContinuousLinearMap.id_apply]
    rw [h2] at h1
    exact h1.symm.trans h0
  have h1 : inner ℂ (projHc μ hμ_E i) (shiftOp μ hμ_E z (perpHc μ hμ_E i)) = 0 :=
    hb_orth _ (projHc_mem_Hc μ hμ_E i)
  have h2 : inner ℂ (perpHc μ hμ_E i) (shiftOp μ hμ_E z (projHc μ hμ_E i)) = 0 := by
    rw [← inner_conj_symm, perpHc_mem_orth μ hμ_E i _ hp_mem, map_zero]
  rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, hperp_zero] at hcol0
  simpa using hcol0

lemma sum_projHc_norm_sq_le_one
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    ∑ i : Fin k, ‖projHc μ hμ_E i‖ ^ 2 ≤ 1 := by
  have hle : ∀ i : Fin k, ‖projHc μ hμ_E i‖ ^ 2 ≤ ‖colorInd μ i‖ ^ 2 := by
    intro i
    have hsplit : colorInd μ i = projHc μ hμ_E i + perpHc μ hμ_E i := by simp [perpHc]
    have horth : inner ℂ (projHc μ hμ_E i) (perpHc μ hμ_E i) = 0 :=
      perpHc_mem_orth μ hμ_E i _ (projHc_mem_Hc μ hμ_E i)
    have hpyth : ‖colorInd μ i‖ ^ 2 = ‖projHc μ hμ_E i‖ ^ 2 + ‖perpHc μ hμ_E i‖ ^ 2 := by
      have hc : inner ℂ (colorInd μ i) (colorInd μ i) =
          inner ℂ (projHc μ hμ_E i) (projHc μ hμ_E i) +
            inner ℂ (perpHc μ hμ_E i) (perpHc μ hμ_E i) := by
        nth_rw 1 2 [hsplit]
        rw [inner_add_left, inner_add_right, inner_add_right, horth]
        have hsymm : inner ℂ (perpHc μ hμ_E i) (projHc μ hμ_E i) = 0 := by
          rw [← inner_conj_symm, horth, map_zero]
        rw [hsymm]
        ring
      have hre := congrArg Complex.re hc
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
    linarith [sq_nonneg ‖perpHc μ hμ_E i‖]
  have hsum_col : ∑ i : Fin k, ‖colorInd μ i‖ ^ 2 = 1 := by
    have h1 : ‖oneH μ‖ ^ 2 = 1 := by
      have hcoe : (oneH μ : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))] fun _ => (1 : ℂ) :=
        MemLp.coeFn_toLp _
      rw [Lp.norm_def]
      have hsn : eLpNorm (oneH μ) 2 (μ : Measure (Omega P A k)) = 1 := by
        rw [eLpNorm_congr_ae hcoe, eLpNorm_const (1 : ℂ) (by norm_num)
          (IsProbabilityMeasure.ne_zero _)]
        simp [measure_univ]
      rw [hsn]; simp
    have hc : ∑ i : Fin k, inner ℂ (colorInd μ i) (colorInd μ i) =
        inner ℂ (oneH μ) (oneH μ) := by
      rw [← sum_colorInd_eq_oneH, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_inner, Finset.sum_eq_single i]
      · intro j _ hji
        exact inner_colorInd_ne μ hji
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hre := congrArg Complex.re hc
    have hr : ∑ i : Fin k, ‖colorInd μ i‖ ^ 2 = ‖oneH μ‖ ^ 2 := by
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
    rw [hr, h1]
  exact (Finset.sum_le_sum fun i _ => hle i).trans_eq hsum_col

lemma one_div_card_le_sum_spectralMeas_one
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) (hk : 0 < k) :
    (1 : ℝ) / (k : ℝ) ≤
      ∑ i : Fin k, ((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)) {1}).toReal := by
  let c : Fin k → ℂ := fun i => inner ℂ (oneH μ) (projHc μ hμ_E i)
  have hone_norm : ‖oneH μ‖ = 1 := by
    have hcoe : (oneH μ : Omega P A k → ℂ) =ᵐ[(μ : Measure (Omega P A k))] fun _ => (1 : ℂ) :=
      MemLp.coeFn_toLp _
    rw [Lp.norm_def]
    have hsn : eLpNorm (oneH μ) 2 (μ : Measure (Omega P A k)) = 1 := by
      rw [eLpNorm_congr_ae hcoe, eLpNorm_const (1 : ℂ) (by norm_num)
        (IsProbabilityMeasure.ne_zero _)]
      simp [measure_univ]
    rw [hsn]; simp
  have hone_inner : inner ℂ (oneH μ) (oneH μ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hone_norm]; simp
  have hsum_c : ∑ i : Fin k, c i = 1 := by
    simp only [c, ← inner_sum, sum_projHc_eq_oneH, hone_inner]
  have hcs : (1 : ℝ) / (k : ℝ) ≤ ∑ i : Fin k, ‖c i‖ ^ 2 := by
    have h1 : (1 : ℝ) ≤ (∑ i : Fin k, ‖c i‖) ^ 2 := by
      have htri : (1 : ℝ) ≤ ∑ i : Fin k, ‖c i‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
          _ = ‖∑ i : Fin k, c i‖ := by rw [hsum_c]
          _ ≤ ∑ i : Fin k, ‖c i‖ := norm_sum_le _ _
      nlinarith
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin k))) (f := fun i => ‖c i‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hsq
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hk_pos]
    linarith
  have hterm : ∀ i : Fin k,
      ‖c i‖ ^ 2 ≤ ((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)) {1}).toReal := by
    intro i
    let q := c i • oneH μ
    let r := projHc μ hμ_E i - q
    have hr_orth : inner ℂ (oneH μ) r = 0 := by
      simp only [r, q, inner_sub_right, inner_smul_right, hone_inner, mul_one, c, sub_self]
    have hsplit : spectralMeas μ hμ_E (projHc μ hμ_E i) =
        spectralMeas μ hμ_E q + spectralMeas μ hμ_E r := by
      refine (spectralMeas_unique μ hμ_E (projHc μ hμ_E i) fun w => ?_).symm
      change ∫ χ : DualE P, ((χ w : Circle) : ℂ)
          ∂((spectralMeas μ hμ_E q : Measure (DualE P)) +
            (spectralMeas μ hμ_E r : Measure (DualE P))) = _
      have hint : ∀ f : HSpace P A k μ,
          Integrable (fun χ : DualE P => ((χ w : Circle) : ℂ))
            (spectralMeas μ hμ_E f : Measure (DualE P)) :=
        fun f => Continuous.integrable_of_hasCompactSupport
          (continuous_eval_dualE P w) (HasCompactSupport.of_compactSpace _)
      rw [integral_add_measure (hint q) (hint r), spectralMeas_spec, spectralMeas_spec]
      have hqr : inner ℂ q (shiftOp μ hμ_E w r) = 0 := by
        have hunit := (shiftOp_unitary μ hμ_E (-w) q (shiftOp μ hμ_E w r)).symm
        have hL : shiftOp μ hμ_E (-w) q = q := by
          simp only [q, map_smul, shiftOp_oneH]
        have hR : shiftOp μ hμ_E (-w) (shiftOp μ hμ_E w r) = r := by
          rw [← ContinuousLinearMap.comp_apply, ← shiftOp_add, neg_add_cancel, shiftOp_zero,
            ContinuousLinearMap.id_apply]
        rw [hL, hR] at hunit
        rw [hunit]
        simp only [q, inner_smul_left, hr_orth, mul_zero]
      have hrq : inner ℂ r (shiftOp μ hμ_E w q) = 0 := by
        have hT : shiftOp μ hμ_E w q = q := by simp only [q, map_smul, shiftOp_oneH]
        rw [hT]
        simp only [q, inner_smul_right]
        have hr1 : inner ℂ r (oneH μ) = 0 := by
          rw [← inner_conj_symm, hr_orth, map_zero]
        rw [hr1, mul_zero]
      have hp_eq : projHc μ hμ_E i = q + r := by simp [r]
      conv_rhs => rw [hp_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hqr, hrq]
      ring
    have hq_meas : spectralMeas μ hμ_E q =
        (NNReal.mk (‖c i‖ ^ 2) (sq_nonneg _)) • ⟨Measure.dirac (1 : DualE P), inferInstance⟩ := by
      have h1 : spectralMeas μ hμ_E (oneH μ) = ⟨Measure.dirac (1 : DualE P), inferInstance⟩ := by
        refine (spectralMeas_unique μ hμ_E (oneH μ) fun w => ?_).symm
        change ∫ χ : DualE P, ((χ w : Circle) : ℂ) ∂(Measure.dirac (1 : DualE P)) = _
        rw [integral_dirac, shiftOp_oneH, hone_inner]
        simp
      rw [← h1]
      exact spectralMeas_smul μ hμ_E (c i) (oneH μ)
    have hmeas_eq : (spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)) {1} =
        ENNReal.ofReal (‖c i‖ ^ 2) +
          (spectralMeas μ hμ_E r : Measure (DualE P)) {1} := by
      rw [hsplit]
      change (spectralMeas μ hμ_E q : Measure (DualE P)) {1} +
          (spectralMeas μ hμ_E r : Measure (DualE P)) {1} = _
      rw [hq_meas]
      change ((NNReal.mk (‖c i‖ ^ 2) (sq_nonneg _) : ENNReal) •
          (Measure.dirac (1 : DualE P))) {1} + _ = _
      simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : DualE P)),
        ENNReal.ofReal_eq_coe_nnreal (sq_nonneg ‖c i‖)]
    have hle_enn : ENNReal.ofReal (‖c i‖ ^ 2) ≤
        (spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)) {1} := by
      rw [hmeas_eq]
      exact le_self_add
    have hle_real := ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hle_real
  exact hcs.trans (Finset.sum_le_sum fun i _ => hterm i)

end Rigidity

end HilbertSpace

end SplittingAndRigidity

section PushforwardMeasure

/-- A Borel-measurable left inverse `DualE P → ℝ²` of `jMap P`. -/
noncomputable def leftInvJ (P : SpectralPlaneData) : DualE P → ℝ² :=
  fun χ => by
    classical
    exact if h : ∃ n : ℕ, χ ∈ jMap P '' Metric.closedBall (0 : ℝ²) (n : ℝ) then
      Classical.choose (Nat.find_spec h)
    else 0

lemma leftInvJ_jMap (P : SpectralPlaneData) (ξ : ℝ²) : leftInvJ P (jMap P ξ) = ξ := by
  classical
  have hex : ∃ n : ℕ, jMap P ξ ∈ jMap P '' Metric.closedBall (0 : ℝ²) (n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
    exact ⟨n, ξ, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hn), rfl⟩
  simp only [leftInvJ, dite_eq_left hex]
  exact injective_jMap P (Classical.choose_spec (Nat.find_spec hex)).2

lemma jMap_leftInvJ_of_mem (P : SpectralPlaneData) {χ : DualE P}
    (hχ : χ ∈ Set.range (jMap P)) : jMap P (leftInvJ P χ) = χ := by
  obtain ⟨ξ, rfl⟩ := hχ
  rw [leftInvJ_jMap]

lemma measurable_leftInvJ (P : SpectralPlaneData) : Measurable (leftInvJ P) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  let K : ℕ → Set (DualE P) := fun n => jMap P '' Metric.closedBall (0 : ℝ²) (n : ℝ)
  have hK_closed : ∀ n, IsClosed (K n) := fun n =>
    ((isCompact_closedBall (0 : ℝ²) (n : ℝ)).image (continuous_jMap P)).isClosed
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n => (hK_closed n).measurableSet
  have hpiece : ∀ n : ℕ, MeasurableSet (K n ∩ (leftInvJ P ⁻¹' U)) := by
    intro n
    let D : Set (DualE P) := K n \ ⋃ m < n, K m
    -- On `D`, `Nat.find h = n`, wait: we just need `K n ∩ leftInvJ ⁻¹' U` or `D ∩ leftInvJ ⁻¹' U`!
    -- Even better: `leftInvJ P` agrees on `K n` with the inverse of `jMap P` on `closedBall 0 n`!
    have hag : ∀ χ ∈ K n, leftInvJ P χ ∈ U ↔
        ∃ ξ ∈ Metric.closedBall (0 : ℝ²) (n : ℝ), jMap P ξ = χ ∧ ξ ∈ U := by
      intro χ hχ
      rcases hχ with ⟨ξ, hξ, rfl⟩
      rw [leftInvJ_jMap]
      constructor
      · intro hξU; exact ⟨ξ, hξ, rfl, hξU⟩
      · rintro ⟨ξ', _, hjj, hξ'U⟩
        rwa [← injective_jMap P hjj]
    have heq : K n ∩ (leftInvJ P ⁻¹' U) =
        jMap P '' (Metric.closedBall (0 : ℝ²) (n : ℝ) ∩ U) := by
      ext χ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hχK, hχU⟩
        obtain ⟨ξ, hξ, rfl, hξU⟩ := (hag χ hχK).mp hχU
        exact ⟨ξ, ⟨hξ, hξU⟩, rfl⟩
      · rintro ⟨ξ, ⟨hξ, hξU⟩, rfl⟩
        exact ⟨⟨ξ, hξ, rfl⟩, by simpa [leftInvJ_jMap] using hξU⟩
    rw [heq]
    -- `jMap P` restricted to `closedBall 0 n` is a closed embedding!
    let B : Set ℝ² := Metric.closedBall (0 : ℝ²) (n : ℝ)
    have hB_compact : IsCompact B := isCompact_closedBall (0 : ℝ²) (n : ℝ)
    -- `U` is open, so `B \ U` is compact, hence `jMap '' (B \ U)` is compact (closed),
    -- and `jMap '' (B ∩ U) = K n \ jMap '' (B \ U)` by injectivity of `jMap`!
    have hdiff : jMap P '' (B ∩ U) = K n \ (jMap P '' (B \ U)) := by
      ext χ
      simp only [Set.mem_sdiff, Set.mem_image, K]
      constructor
      · rintro ⟨ξ, ⟨hξB, hξU⟩, rfl⟩
        refine ⟨⟨ξ, hξB, rfl⟩, ?_⟩
        rintro ⟨ξ', ⟨_, hξ'nU⟩, hjj⟩
        rw [injective_jMap P hjj] at hξ'nU
        exact hξ'nU hξU
      · rintro ⟨⟨ξ, hξB, rfl⟩, hnot⟩
        refine ⟨ξ, ⟨hξB, ?_⟩, rfl⟩
        by_contra hξnU
        exact hnot ⟨ξ, ⟨hξB, hξnU⟩, rfl⟩
    rw [hdiff]
    have hBU_comp : IsCompact (B \ U) := hB_compact.diff hU
    exact (hK_meas n).diff (hBU_comp.image (continuous_jMap P)).isClosed.measurableSet
  have hunion : leftInvJ P ⁻¹' U =
      (⋃ n : ℕ, K n ∩ (leftInvJ P ⁻¹' U)) ∪
        (if (0 : ℝ²) ∈ U then (Set.range (jMap P))ᶜ else ∅) := by
    ext χ
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    by_cases hχ : χ ∈ Set.range (jMap P)
    · have hnot : χ ∉ (Set.range (jMap P))ᶜ := fun h => h hχ
      have hite : χ ∉ (if (0 : ℝ²) ∈ U then (Set.range (jMap P))ᶜ else ∅) := by
        split_ifs <;> simp [hnot]
      simp only [hite, or_false]
      obtain ⟨ξ, rfl⟩ := hχ
      constructor
      · intro hU
        obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
        exact ⟨n, ⟨ξ, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hn), rfl⟩, hU⟩
      · rintro ⟨n, _, hU⟩
        exact hU
    · have hnotK : ∀ n, χ ∉ K n := fun n ⟨ξ, _, hξ⟩ => hχ ⟨ξ, hξ⟩
      have h0 : leftInvJ P χ = 0 := by
        classical
        have hex : ¬ ∃ n : ℕ, χ ∈ K n := fun ⟨n, hn⟩ => hnotK n hn
        exact dite_eq_right hex
      simp only [hnotK, false_and, exists_false, false_or, h0]
      split_ifs with h0U
      · simp [h0U, hχ]
      · simp [h0U]
  rw [hunion]
  refine (MeasurableSet.iUnion hpiece).union ?_
  split_ifs
  · exact (measurableSet_range_jMap P).compl
  · exact MeasurableSet.empty

lemma map_jMap_map_leftInvJ {P : SpectralPlaneData} {ν : Measure (DualE P)}
    (hν : ν (Set.range (jMap P))ᶜ = 0) :
    (ν.map (leftInvJ P)).map (jMap P) = ν := by
  rw [Measure.map_map (continuous_jMap P).measurable (measurable_leftInvJ P)]
  have hae : ∀ᵐ χ ∂ν, jMap P (leftInvJ P χ) = id χ := by
    rw [ae_iff]
    refine measure_mono_null (fun χ hχ => ?_) hν
    intro hr
    exact hχ (jMap_leftInvJ_of_mem P hr)
  calc ν.map (jMap P ∘ leftInvJ P)
      = ν.map id := Measure.map_congr hae
    _ = ν := Measure.map_id

/-- Pushforward of the continuous-spectrum spectral measures to `ℝ²`. -/
noncomputable def sigma {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (μ : ProbabilityMeasure (Omega P A k))
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) : Measure ℝ² :=
  ∑ i : Fin k, ((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)).map (leftInvJ P))

lemma isFiniteMeasure_sigma {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (μ : ProbabilityMeasure (Omega P A k))
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    IsFiniteMeasure (sigma μ hμ_E) := by
  classical
  dsimp only [sigma]
  infer_instance

lemma sigma_univ_le_one {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (μ : ProbabilityMeasure (Omega P A k))
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) :
    (sigma μ hμ_E Set.univ).toReal ≤ 1 := by
  have := isFiniteMeasure_sigma μ hμ_E
  dsimp only [sigma]
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  have hterm : ∀ i : Fin k,
      ((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)).map (leftInvJ P)
        Set.univ).toReal = ‖projHc μ hμ_E i‖ ^ 2 := by
    intro i
    rw [Measure.map_apply (measurable_leftInvJ P) MeasurableSet.univ, Set.preimage_univ]
    exact spectralMeas_univ μ hμ_E (projHc μ hμ_E i)
  simp_rw [hterm]
  exact sum_projHc_norm_sq_le_one μ hμ_E

lemma one_div_card_le_sigma_zero {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (μ : ProbabilityMeasure (Omega P A k))
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ) (hk : 0 < k) :
    (1 : ℝ) / (k : ℝ) ≤ (sigma μ hμ_E {0}).toReal := by
  have := isFiniteMeasure_sigma μ hμ_E
  dsimp only [sigma]
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  have hle : ∀ i : Fin k,
      ((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)) {1}).toReal ≤
      ((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)).map (leftInvJ P)
        {0}).toReal := by
    intro i
    rw [Measure.map_apply (measurable_leftInvJ P) (measurableSet_singleton (0 : ℝ²))]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro χ hχ
    simp only [Set.mem_singleton_iff] at hχ
    subst hχ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← jMap_zero P, leftInvJ_jMap]
  exact (one_div_card_le_sum_spectralMeas_one μ hμ_E hk).trans (Finset.sum_le_sum fun i _ => hle i)

noncomputable def circleVec (d θ : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![d * Real.cos θ, d * Real.sin θ]

lemma norm_circleVec {d : ℝ} (hd : 0 ≤ d) (θ : ℝ) : ‖circleVec d θ‖ = d := by
  rw [EuclideanSpace.norm_eq]
  simp only [circleVec, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h1 : (d * Real.cos θ) ^ 2 + (d * Real.sin θ) ^ 2 = d ^ 2 := by
    calc (d * Real.cos θ) ^ 2 + (d * Real.sin θ) ^ 2
        = d ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = d ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h2 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![d * Real.cos θ, d * Real.sin θ]).ofLp 0 ^ 2 +
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![d * Real.cos θ, d * Real.sin θ]).ofLp 1 ^ 2 =
      d ^ 2 := h1
  exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) hd).mpr (by rw [← sq, h2])

lemma continuous_circleVec (d : ℝ) : Continuous (circleVec d) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin

lemma inner_circleVec (d θ : ℝ) (ξ : ℝ²) :
    inner ℝ (circleVec d θ) ξ =
      d * (Real.cos θ * ξ 0 + Real.sin θ * ξ 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [circleVec, RCLike.inner_apply, conj_trivial]
  change ξ 0 * (d * Real.cos θ) + ξ 1 * (d * Real.sin θ) = _
  ring

lemma j0_eq_avg_cos_inner (d : ℝ) (ξ : ℝ²) :
    Erdos706.J0 (d * ‖ξ‖) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (inner ℝ (circleVec d θ) ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [norm_zero, mul_zero, Erdos706.J0_zero, inner_zero_right, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let z : ℂ := ⟨ξ 0, ξ 1⟩
    have hz0 : z ≠ 0 := by
      intro hz
      apply hξ
      ext i
      fin_cases i
      · exact congrArg Complex.re hz
      · exact congrArg Complex.im hz
    let φ := Complex.arg z
    have hnorm_z : ‖z‖ = ‖ξ‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      congr 1
      simp only [z, Real.norm_eq_abs, sq_abs]
      ring
    have hre : ξ 0 = ‖ξ‖ * Real.cos φ := by
      rw [← hnorm_z]
      exact (Complex.norm_mul_cos_arg z).symm
    have him : ξ 1 = ‖ξ‖ * Real.sin φ := by
      rw [← hnorm_z]
      exact (Complex.norm_mul_sin_arg z).symm
    have hinner : ∀ θ : ℝ, inner ℝ (circleVec d θ) ξ = d * ‖ξ‖ * Real.cos (θ - φ) := by
      intro θ
      rw [inner_circleVec, hre, him, Real.cos_sub]
      ring
    simp_rw [hinner]
    rw [Erdos706.J0]
    congr 1
    have hper : Function.Periodic (fun θ : ℝ => Real.cos (d * ‖ξ‖ * Real.cos θ)) (2 * Real.pi) := by
      intro θ
      simp [Real.cos_add_two_pi]
    rw [intervalIntegral.integral_comp_sub_right (fun θ => Real.cos (d * ‖ξ‖ * Real.cos θ)) φ]
    rw [show (0 - φ : ℝ) = -φ by ring, show (2 * Real.pi - φ : ℝ) = -φ + 2 * Real.pi by ring,
      hper.intervalIntegral_add_eq (-φ) 0, zero_add]

lemma continuous_J0 : Continuous Erdos706.J0 := by
  have hint :
      Continuous (fun t : ℝ =>
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos (t * Real.cos θ)) := by
    refine continuous_of_dominated (F := fun t θ => Real.cos (t * Real.cos θ))
      (bound := fun _ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (measure_Ioc_lt_top.ne) |>.integrable) ?_
    · intro t
      exact (Real.continuous_cos.comp
        (continuous_const.mul Real.continuous_cos)).aestronglyMeasurable
    · intro t
      exact ae_of_all _ fun θ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _
    · filter_upwards with θ
      exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hle0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have heq : Erdos706.J0 = fun t : ℝ =>
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos (t * Real.cos θ) := by
    ext t
    simp [Erdos706.J0, intervalIntegral.integral_of_le hle0]
  rw [heq]
  exact continuous_const.mul hint

lemma integrable_J0_mul_norm (d : ℝ) (ρ : Measure ℝ²) [IsFiniteMeasure ρ] :
    Integrable (fun ξ : ℝ² => Erdos706.J0 (d * ‖ξ‖)) ρ := by
  have hcont : Continuous (fun ξ : ℝ² => Erdos706.J0 (d * ‖ξ‖)) :=
    continuous_J0.comp (continuous_const.mul continuous_norm)
  exact Integrable.of_bound hcont.aestronglyMeasurable 1
    (ae_of_all _ fun ξ => by simpa [Real.norm_eq_abs] using Erdos706.abs_J0_le_one _)

lemma integral_J0_sigma_eq_zero {P : SpectralPlaneData} {A : Finset ℝ} {k : ℕ}
    (μ : ProbabilityMeasure (Omega P A k))
    (hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ)
    (hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ)
    (hHaar : HaarRigidityHyp P) (hA_pos : ∀ a ∈ A, 0 < a)
    (hA_rad : ∀ d ∈ A, ∃ z : P.E, ‖(z : ℝ²)‖ = d)
    {d : ℝ} (hd : d ∈ A) :
    ∫ ξ : ℝ², Erdos706.J0 (d * ‖ξ‖) ∂(sigma μ hμ_E) = 0 := by
  have := isFiniteMeasure_sigma μ hμ_E
  obtain ⟨z₀, hz₀⟩ := hA_rad d hd
  have hz₀_ne : (z₀ : ℝ²) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz₀
    linarith [hA_pos d hd]
  have hd_nonneg : 0 ≤ d := (hA_pos d hd).le
  have hrho_term : ∀ i : Fin k,
      ∫ ξ : ℝ², Erdos706.J0 (d * ‖ξ‖)
        ∂((spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)).map (leftInvJ P)) = 0 := by
    intro i
    let ρ := (spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P)).map (leftInvJ P)
    have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
    have hK_zero : ∀ κ : P.K,
        ∫ ξ : ℝ², ((jMap P ξ (kAct P κ z₀) : Circle) : ℂ) ∂ρ = 0 := by
      intro κ
      have hnorm_k : ‖(kAct P κ z₀ : ℝ²)‖ = d := by
        rw [kAct_coe, (P.act κ).norm_map, hz₀]
      have h0 := inner_projHc_shiftOp_eq_zero μ hμ_E hμ_K hHaar hA_pos i (kAct P κ z₀)
        (hnorm_k ▸ hd)
      rw [← spectralMeas_spec] at h0
      have hsupp : (spectralMeas μ hμ_E (projHc μ hμ_E i) : Measure (DualE P))
          (Set.range (jMap P))ᶜ = 0 := projHc_mem_Hc μ hμ_E i
      rw [← map_jMap_map_leftInvJ hsupp] at h0
      rw [integral_map (continuous_jMap P).measurable.aemeasurable
        (continuous_eval_dualE P (kAct P κ z₀)).aestronglyMeasurable] at h0
      exact h0
    have hv_zero : ∀ v : ℝ², ‖v‖ = d →
        ∫ ξ : ℝ², Complex.exp (↑(inner ℝ v ξ) * Complex.I) ∂ρ = 0 := by
      intro v hv
      have hmem : v ∈ closure (Set.range (fun κ : P.K => P.act κ (z₀ : ℝ²))) :=
        P.dense_K z₀ hz₀_ne (by simpa [Metric.mem_sphere, dist_zero_right, hz₀] using hv)
      rw [Metric.mem_closure_iff] at hmem
      have hseq : ∀ m : ℕ, ∃ κ : P.K, dist v (P.act κ (z₀ : ℝ²)) < (1 : ℝ) / (m + 1 : ℕ) := by
        intro m
        obtain ⟨b, ⟨κ, rfl⟩, hb⟩ := hmem ((1 : ℝ) / (m + 1 : ℕ)) (by positivity)
        exact ⟨κ, hb⟩
      choose κ hκ using hseq
      have htend_v : Tendsto (fun m => P.act (κ m) (z₀ : ℝ²)) atTop (nhds v) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
        refine ⟨M, fun m hm => ?_⟩
        rw [dist_comm]
        exact (hκ m).trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hm)) hM.le)
      have hlim : Tendsto (fun m => ∫ ξ : ℝ²,
          Complex.exp (↑(inner ℝ (P.act (κ m) (z₀ : ℝ²)) ξ) * Complex.I) ∂ρ) atTop
          (nhds (∫ ξ : ℝ², Complex.exp (↑(inner ℝ v ξ) * Complex.I) ∂ρ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun m => (Continuous.aestronglyMeasurable (by
            exact Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
                continuous_const))))
          (integrable_const _) (fun m => ae_of_all _ fun ξ => ?_)
          (ae_of_all _ fun ξ => ?_)
        · rw [Complex.norm_exp_ofReal_mul_I]
        · exact (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
              continuous_const)).continuousAt.tendsto.comp htend_v
      have h0m : ∀ m, ∫ ξ : ℝ²,
          Complex.exp (↑(inner ℝ (P.act (κ m) (z₀ : ℝ²)) ξ) * Complex.I) ∂ρ = 0 := by
        intro m
        simpa [jMap, Circle.coe_exp, kAct_coe] using hK_zero (κ m)
      exact tendsto_nhds_unique (hlim.congr' (Eventually.of_forall fun m => h0m m))
        tendsto_const_nhds
    have hcos_zero : ∀ θ : ℝ,
        ∫ ξ : ℝ², Real.cos (inner ℝ (circleVec d θ) ξ) ∂ρ = 0 := by
      intro θ
      have h0 := congrArg Complex.re (hv_zero (circleVec d θ) (norm_circleVec hd_nonneg θ))
      have hint :
          Integrable (fun ξ : ℝ² => Complex.exp (↑(inner ℝ (circleVec d θ) ξ) * Complex.I)) ρ := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by
          exact Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
              continuous_const))) 1 (ae_of_all _ fun ξ => ?_)
        rw [Complex.norm_exp_ofReal_mul_I]
      change Complex.reCLM
        (∫ ξ : ℝ², Complex.exp (↑(inner ℝ (circleVec d θ) ξ) * Complex.I) ∂ρ) = 0 at h0
      rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at h0
      simpa [Complex.exp_ofReal_mul_I_re] using h0
    have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∫ ξ : ℝ², Real.cos (inner ℝ (circleVec d θ) ξ) ∂ρ) =
        ∫ ξ : ℝ², (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (inner ℝ (circleVec d θ) ξ)) ∂ρ := by
      have hle0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      simp_rw [intervalIntegral.integral_of_le hle0]
      have hint_prod : Integrable (Function.uncurry fun (θ : ℝ) (ξ : ℝ²) =>
          Real.cos (inner ℝ (circleVec d θ) ξ))
          ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod ρ) := by
        have hcont : Continuous (Function.uncurry fun (θ : ℝ) (ξ : ℝ²) =>
            Real.cos (inner ℝ (circleVec d θ) ξ)) :=
          Real.continuous_cos.comp
            ((continuous_circleVec d).comp continuous_fst |>.inner continuous_snd)
        refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun ⟨θ, ξ⟩ => ?_)
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _
      have hsw := integral_integral_swap hint_prod
      simpa [intervalIntegral.integral_of_le hle0] using hsw
    have h0_outer : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∫ ξ : ℝ², Real.cos (inner ℝ (circleVec d θ) ξ) ∂ρ) = 0 := by
      simp_rw [hcos_zero]
      simp
    rw [h0_outer] at hswap
    simp_rw [j0_eq_avg_cos_inner d]
    rw [integral_const_mul, ← hswap, mul_zero]
  dsimp only [sigma]
  rw [integral_finsetSum_measure (fun i _ => integrable_J0_mul_norm d _)]
  simp_rw [hrho_term, Finset.sum_const_zero]

end PushforwardMeasure

section Contradiction

/-- Core spectral-transfer contradiction: for `r ≥ 1`, `Q = 160000`, `A = {1, Q, ..., Q^(r-1)}`,
and `k = 2^r - 1`, if `(P, HaarRigidityHyp P)` holds and `P.E` realizes all radii in `A`,
then some finite subset of `P.E` is not `k`-colorable for distance set `A`. -/
theorem exists_finite_noncolorable_of_plane (P : SpectralPlaneData)
    (hHaar : HaarRigidityHyp P) (r : ℕ) (hr : 1 ≤ r)
    (hA_rad : ∀ d ∈ (Finset.range r).image (fun i => ((160000 : ℝ) ^ i)),
      ∃ z : P.E, ‖(z : ℝ²)‖ = d) :
    let A : Finset ℝ := (Finset.range r).image (fun i => ((160000 : ℝ) ^ i))
    let k : ℕ := 2 ^ r - 1
    ¬ ∀ S : Finset P.E,
      (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (S.image Subtype.val : Set ℝ²)).Colorable k := by
  intro A k hcol
  have hk_pos : 0 < k := by
    have : 2 ≤ 2 ^ r := Nat.one_lt_two_pow (by omega : r ≠ 0)
    omega
  have hA_pos : ∀ a ∈ A, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    positivity
  obtain ⟨ω₀, hω₀⟩ := coloring_compactness P.E A k hcol
  have hOmega : Nonempty (Omega P A k) := ⟨⟨ω₀, hω₀⟩⟩
  obtain ⟨μ, hμ_E0, hμ_K0⟩ := exists_invariant_prob_Omega P A k hOmega
  have hμ_E : ∀ x : P.E, (μ : Measure (Omega P A k)).map (shiftE x) = μ :=
    fun x => by
      simpa using congrArg ProbabilityMeasure.toMeasure (hμ_E0 x)
  have hμ_K : ∀ κ : P.K, (μ : Measure (Omega P A k)).map (rotK κ) = μ :=
    fun κ => by
      simpa using congrArg ProbabilityMeasure.toMeasure (hμ_K0 κ)
  let σ := sigma μ hμ_E
  have := isFiniteMeasure_sigma μ hμ_E
  have hσ_univ : (σ Set.univ).toReal ≤ 1 := sigma_univ_le_one μ hμ_E
  have hσ_zero : (1 : ℝ) / (k : ℝ) ≤ (σ {0}).toReal :=
    one_div_card_le_sigma_zero μ hμ_E hk_pos
  have hσ_J0 : ∀ d ∈ A, ∫ ξ : ℝ², Erdos706.J0 (d * ‖ξ‖) ∂σ = 0 :=
    fun d hd => integral_J0_sigma_eq_zero μ hμ_E hμ_K hHaar hA_pos hA_rad hd
  have hJ0_int : ∀ d : ℝ, Integrable (fun ξ : ℝ² => Erdos706.J0 (d * ‖ξ‖)) σ :=
    fun d => integrable_J0_mul_norm d σ
  have hHr_int : Integrable (fun ξ : ℝ² => Erdos706.Hr r 160000 ‖ξ‖) σ := by
    simp only [Erdos706.Hr]
    refine (integrable_const _).add (integrable_finsetSum _ fun i _ => ?_)
    exact (hJ0_int _).const_mul _
  have hI_upper : ∫ ξ : ℝ², Erdos706.Hr r 160000 ‖ξ‖ ∂σ ≤ 1 := by
    simp only [Erdos706.Hr]
    rw [integral_add (integrable_const _)
        (integrable_finsetSum _ fun i _ => (hJ0_int _).const_mul _),
      integral_const, smul_eq_mul, mul_one, Measure.real_def,
      integral_finsetSum _ fun i _ => (hJ0_int _).const_mul _]
    have h0 : ∑ i ∈ Finset.range r,
        ∫ ξ : ℝ², (2 : ℝ) ^ i * Erdos706.J0 (((160000 : ℕ) : ℝ) ^ i * ‖ξ‖) ∂σ = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [integral_const_mul]
      have hmem : ((160000 : ℝ) ^ i) ∈ A := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      simpa using mul_eq_zero_of_right ((2 : ℝ) ^ i) (hσ_J0 _ hmem)
    rw [h0, add_zero]
    exact hσ_univ
  have hI_lower : (2 : ℝ) ^ r / (k : ℝ) ≤ ∫ ξ : ℝ², Erdos706.Hr r 160000 ‖ξ‖ ∂σ := by
    have hsplit : ∫ ξ : ℝ², Erdos706.Hr r 160000 ‖ξ‖ ∂σ =
        (∫ ξ in ({0} : Set ℝ²), Erdos706.Hr r 160000 ‖ξ‖ ∂σ) +
        (∫ ξ in ({0} : Set ℝ²)ᶜ, Erdos706.Hr r 160000 ‖ξ‖ ∂σ) := by
      rw [← integral_add_compl (measurableSet_singleton (0 : ℝ²)) hHr_int]
    have h0_int : ∫ ξ in ({0} : Set ℝ²), Erdos706.Hr r 160000 ‖ξ‖ ∂σ =
        (2 : ℝ) ^ r * (σ {0}).toReal := by
      have hcongr : ∀ ξ ∈ ({0} : Set ℝ²),
          Erdos706.Hr r 160000 ‖ξ‖ = (2 : ℝ) ^ r := by
        intro ξ hξ
        rw [Set.mem_singleton_iff.mp hξ, norm_zero, Erdos706.Hr_zero]
      rw [setIntegral_congr_fun (measurableSet_singleton (0 : ℝ²)) hcongr,
        setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hc_nonneg : 0 ≤ ∫ ξ in ({0} : Set ℝ²)ᶜ, Erdos706.Hr r 160000 ‖ξ‖ ∂σ := by
      refine setIntegral_nonneg (measurableSet_singleton (0 : ℝ²)).compl fun ξ _ => ?_
      exact (by norm_num : (0 : ℝ) ≤ 1 / 64).trans (Erdos706.Hr_ge_one_64 r hr ‖ξ‖ (norm_nonneg ξ))
    rw [hsplit, h0_int]
    have h2r_pos : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
    calc (2 : ℝ) ^ r / (k : ℝ) = (2 : ℝ) ^ r * (1 / (k : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ r * (σ {0}).toReal := mul_le_mul_of_nonneg_left hσ_zero h2r_pos
      _ ≤ (2 : ℝ) ^ r * (σ {0}).toReal +
          ∫ ξ in ({0} : Set ℝ²)ᶜ, Erdos706.Hr r 160000 ‖ξ‖ ∂σ := le_add_of_nonneg_right hc_nonneg
  have hgt : (1 : ℝ) < (2 : ℝ) ^ r / (k : ℝ) := by
    have hk_eq : (k : ℝ) = (2 : ℝ) ^ r - 1 := by
      have hle : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      simp [k, Nat.cast_sub hle]
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    rw [one_lt_div hk_pos_r, hk_eq]
    linarith
  linarith

end Contradiction

end Erdos706.Ws38
