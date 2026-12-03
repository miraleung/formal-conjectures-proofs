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
public import Erdos706.Ws38.AlgebraicPlane
public import Erdos706.Ws38.Bochner1D

/-!
# Cosets, Line-Continuity Events, and Invariant Line Integration

Implements Lemmas 2.4, 2.5, and 2.6 of Howe et al. (2026) for Erdős Problem 706:
1. `Wild` measures (`KAlg`-invariant Borel probability measures `ν` on `D` with `ν C_sub = 0`)
   assign measure zero to every coset of `C_sub`, to the difference event `d' * d⁻¹ ∈ C_sub`,
   and to every line-continuity event `lineCont a` (`a ≠ 0`).
2. Construction of an invariant mean `meanFZ` on `FAlg ⧸ ℤ`, the invariant line integral
   `lineInt`, and its agreement with Lebesgue integration on `Cc(ℝ)` (Lemma 2.5).
3. Hilbert-space weak line integration and vanishing of `lineInt (φ(t) * ∫ ψ(a * t) dν)`
   for wild measures `ν` (Lemma 2.6).
-/


@[expose] public section

open Complex MeasureTheory Filter Topology Real
open scoped ENNReal InnerProductSpace

namespace Erdos706.Ws38

/-! ### 1. Helper maps for `FAlg`, `EAlg`, and `C_sub` -/

/-- Coercion ring homomorphism from `FAlg` to `EAlg`. -/
noncomputable def FAlg.toEAlg : FAlg →+* EAlg where
  toFun t := ⟨((t : ℝ) : ℂ), t.2⟩
  map_one' := by ext1; simp
  map_mul' x y := by ext1; simp
  map_zero' := by ext1; simp
  map_add' x y := by ext1; simp

@[simp]
lemma FAlg.coe_toEAlg (t : FAlg) : ((FAlg.toEAlg t : EAlg) : ℂ) = ((t : ℝ) : ℂ) := rfl

lemma rat_mem_FAlg_toEAlg (q : ℚ) :
    FAlg.toEAlg ⟨(q : ℝ), rat_mem_FAlg q⟩ = ⟨(q : ℂ), rat_mem_EAlg q⟩ := by
  ext1; simp

lemma re_mem_FAlg {z : ℂ} (hz : z ∈ EAlg) : z.re ∈ FAlg := by
  change (z.re : ℂ) ∈ EAlg
  have h : (z.re : ℂ) = (z + star z) / 2 := by
    apply Complex.ext <;> simp
  rw [h]
  exact EAlg.div_mem (EAlg.add_mem hz (star_mem_EAlg hz)) (by exact_mod_cast rat_mem_EAlg 2)

lemma im_mem_FAlg {z : ℂ} (hz : z ∈ EAlg) : z.im ∈ FAlg := by
  change (z.im : ℂ) ∈ EAlg
  have h : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    apply Complex.ext
    · have hdiv : ((z - (starRingEnd ℂ) z) / (2 * Complex.I)).re = z.im := by
        rw [div_mul_eq_div_div, div_I]
        simp [Complex.conj_im]
      exact hdiv.symm
    · have hdiv : ((z - (starRingEnd ℂ) z) / (2 * Complex.I)).im = 0 := by
        rw [div_mul_eq_div_div, div_I]
        simp [Complex.conj_re]
      simpa using hdiv.symm
  rw [h]
  exact EAlg.div_mem (EAlg.sub_mem hz (star_mem_EAlg hz))
    (EAlg.mul_mem (by exact_mod_cast rat_mem_EAlg 2) i_mem_EAlg)

lemma one_mem_C_sub : (1 : D) ∈ C_sub := ⟨0, j.map_zero⟩

lemma mul_mem_C_sub {d₁ d₂ : D} (h₁ : d₁ ∈ C_sub) (h₂ : d₂ ∈ C_sub) : d₁ * d₂ ∈ C_sub := by
  obtain ⟨ξ₁, rfl⟩ := h₁
  obtain ⟨ξ₂, rfl⟩ := h₂
  exact ⟨ξ₁ + ξ₂, j.map_add ξ₁ ξ₂⟩

lemma inv_mem_C_sub {d : D} (h : d ∈ C_sub) : d⁻¹ ∈ C_sub := by
  obtain ⟨ξ, rfl⟩ := h
  exact ⟨-ξ, j.map_neg ξ⟩

lemma smul_mul_D (u : KAlg) (d₁ d₂ : D) : u • (d₁ * d₂) = (u • d₁) * (u • d₂) := by
  ext z; simp [smul_D_apply]

lemma smul_inv_D (u : KAlg) (d : D) : u • d⁻¹ = (u • d)⁻¹ := by
  ext z; simp [smul_D_apply]

/-! ### 2. Lemma 2.4: Cosets and line-continuity events -/

/-- A `KAlg`-invariant Borel probability measure `ν` on `D` is wild if `ν C_sub = 0`. -/
structure Wild (ν : Measure D) : Prop where
  isProb : IsProbabilityMeasure ν
  kAlg_invariant : ∀ u : KAlg, Measure.map (u • ·) ν = ν
  c_sub_zero : ν C_sub = 0

lemma Wild.measure_smul_image {ν : Measure D} (hν : Wild ν) (u : KAlg) {s : Set D}
    (hs : MeasurableSet s) : ν ((u • ·) '' s) = ν s := by
  have himg : (u • ·) '' s = (u⁻¹ • ·) ⁻¹' s := by
    ext d
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨d', hd', rfl⟩
      simpa [← mul_smul] using hd'
    · intro hd
      exact ⟨u⁻¹ • d, hd, by simp [← mul_smul]⟩
  rw [himg, ← Measure.map_apply (continuous_const_smul u⁻¹).measurable hs, hν.kAlg_invariant u⁻¹]

/-- Every coset of `C_sub` has `ν`-measure zero for a wild measure `ν`. -/
theorem wild_coset_zero {ν : Measure D} (hν : Wild ν) (d : D) :
    ν ((d * ·) '' C_sub) = 0 := by
  have := hν.isProb
  by_contra hne
  let coset : D → Set D := fun x ↦ (x * ·) '' C_sub
  have hcoset_mem_iff : ∀ x y : D, y ∈ coset x ↔ y * x⁻¹ ∈ C_sub := by
    intro x y
    simp only [coset, Set.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      simpa [mul_assoc, mul_comm, mul_left_comm] using hc
    · intro h
      exact ⟨y * x⁻¹, h, by rw [mul_comm, inv_mul_cancel_right]⟩
  have hcoset_eq_iff : ∀ x y : D, y ∈ coset x → coset y = coset x := by
    intro x y hy
    rw [hcoset_mem_iff] at hy
    ext z
    rw [hcoset_mem_iff, hcoset_mem_iff]
    constructor
    · intro hz
      have h1 : (z * y⁻¹) * (y * x⁻¹) ∈ C_sub := mul_mem_C_sub hz hy
      simpa [mul_assoc] using h1
    · intro hz
      have h1 : (z * x⁻¹) * (y * x⁻¹)⁻¹ ∈ C_sub := mul_mem_C_sub hz (inv_mem_C_sub hy)
      have h2 : (z * x⁻¹) * (y * x⁻¹)⁻¹ = z * y⁻¹ := by group
      rwa [h2] at h1
  have hcoset_disj : ∀ x y : D, coset x ≠ coset y → Disjoint (coset x) (coset y) := by
    intro x y hne_xy
    rw [Set.disjoint_left]
    intro z hzx hzy
    apply hne_xy
    rw [← hcoset_eq_iff x z hzx, ← hcoset_eq_iff y z hzy]
  have hcoset_meas : ∀ x : D, MeasurableSet (coset x) := by
    intro x
    have himg : coset x = (x⁻¹ * ·) ⁻¹' C_sub := by
      ext z
      rw [hcoset_mem_iff, Set.mem_preimage]
      simp [mul_comm]
    rw [himg]
    exact measurableSet_C_sub.preimage (continuous_const_mul x⁻¹).measurable
  have hcoset_smul : ∀ (u : KAlg) (x : D), (u • ·) '' coset x = coset (u • x) := by
    intro u x
    ext z
    simp only [Set.mem_image, coset]
    constructor
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨u • c, smul_mem_C_sub hc, smul_mul_D u x c⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨x * (u⁻¹ • c), ⟨u⁻¹ • c, smul_mem_C_sub hc, rfl⟩, ?_⟩
      simp [smul_mul_D, ← mul_smul]
  have hcoset_nu : ∀ u : KAlg, ν (coset (u • d)) = ν (coset d) := by
    intro u
    rw [← hcoset_smul u d, hν.measure_smul_image u (hcoset_meas d)]
  let O : Set (Set D) := Set.range (fun u : KAlg ↦ coset (u • d))
  have hO_fin : O.Finite := by
    by_contra hinf
    have hpos : 0 < ν (coset d) := pos_iff_ne_zero.mpr hne
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos.ne' (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    obtain ⟨S, hSO, hScard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
    have hmeas_S : ∀ s ∈ S, MeasurableSet s := by
      intro s hs
      obtain ⟨u, rfl⟩ := hSO hs
      exact hcoset_meas _
    have hsum : ∑ s ∈ S, ν s = ν (⋃ s ∈ S, s) :=
      (measure_biUnion_finset (fun s hs t ht hst ↦ by
        obtain ⟨u, rfl⟩ := hSO hs
        obtain ⟨v, rfl⟩ := hSO ht
        exact hcoset_disj _ _ hst) hmeas_S).symm
    have hsum_val : ∑ s ∈ S, ν s = N * ν (coset d) := by
      calc ∑ s ∈ S, ν s
          = ∑ _ ∈ S, ν (coset d) := Finset.sum_congr rfl fun s hs ↦ by
              obtain ⟨u, rfl⟩ := hSO hs
              exact hcoset_nu u
        _ = N * ν (coset d) := by simp [hScard]
    have hle1 : ν (⋃ s ∈ S, s) ≤ 1 := by
      calc ν (⋃ s ∈ S, s) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    rw [← hsum, hsum_val] at hle1
    exact absurd (lt_of_lt_of_le hN hle1) (lt_irrefl 1)
  let _ : Fintype O := hO_fin.fintype
  have act_mem : ∀ (u : KAlg) (x : O), (u • ·) '' x.1 ∈ O := by
    intro u x
    obtain ⟨v, hv⟩ := x.2
    exact ⟨u * v, by rw [← hv, hcoset_smul, ← mul_smul]⟩
  let act : KAlg →* Equiv.Perm O :=
    { toFun := fun u ↦
        { toFun := fun x ↦ ⟨(u • ·) '' x.1, act_mem u x⟩
          invFun := fun x ↦ ⟨(u⁻¹ • ·) '' x.1, act_mem u⁻¹ x⟩
          left_inv := fun x ↦ by
            ext1
            ext z
            simp only [Set.mem_image, exists_exists_and_eq_and, ← mul_smul, inv_mul_cancel,
              one_smul, exists_eq_right]
          right_inv := fun x ↦ by
            ext1
            ext z
            simp only [Set.mem_image, exists_exists_and_eq_and, ← mul_smul, mul_inv_cancel,
              one_smul, exists_eq_right] }
      map_one' := by
        ext x z
        simp
      map_mul' := fun u v ↦ by
        ext x z
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, Set.mem_image,
          exists_exists_and_eq_and, ← mul_smul] }
  let m : ℕ := Fintype.card (Equiv.Perm O)
  have hm : 0 < m := Fintype.card_pos
  have htriv : ∀ u : KAlg, coset (u • d) = coset d := by
    intro u
    obtain ⟨v, hv⟩ := kAlg_divisible m hm u
    have hpow : act u = 1 := by
      rw [← hv, map_pow]
      exact pow_card_eq_one
    have hd_mem_O : coset d ∈ O := ⟨1, by simp⟩
    have h0 : act u ⟨coset d, hd_mem_O⟩ = ⟨coset d, hd_mem_O⟩ := by
      rw [hpow]; rfl
    have h1 := congrArg Subtype.val h0
    simpa [act, hcoset_smul] using h1
  let negOne : KAlg := ⟨-1, by change ((-1 : Circle) : ℂ) ∈ EAlg; simp [EAlg.neg_mem EAlg.one_mem]⟩
  have hneg1 : negOne • d ∈ coset d := by
    rw [← htriv negOne]
    exact ⟨1, one_mem_C_sub, by simp⟩
  rw [hcoset_mem_iff] at hneg1
  obtain ⟨ξ, hξ⟩ := hneg1
  have hd_mem : d ∈ C_sub := by
    refine ⟨(-1 / 2 : ℝ) • ξ, ?_⟩
    ext1 z
    have hz1 : j ξ (-z / 2) = ((negOne • d) * d⁻¹) (-z / 2) :=
      congrArg (fun f : D ↦ f (-z / 2)) hξ
    have hLHS : ((negOne • d) * d⁻¹) (-z / 2) = d z := by
      simp only [AddChar.mul_apply, smul_D_apply, AddChar.inv_apply, negOne]
      have hK : KAlg.toEAlg negOne = -1 := by
        ext1
        show ((negOne : Circle) : ℂ) = -1
        simp [negOne, Circle.coe_neg, Circle.coe_one]
      rw [hK]
      have harg : -1 * (-z / 2) = z / 2 := by ring
      rw [harg, ← AddChar.map_add_eq_mul]
      congr 1; ring
    have hRHS : j ξ (-z / 2) = j ((-1 / 2 : ℝ) • ξ) z := by
      simp only [j_apply]
      congr 1
      have h2 : ((2 : EAlg) : ℂ) = 2 := by norm_cast
      have h2C : ((-z / 2 : EAlg) : ℂ) = (-1 / 2 : ℂ) * (z : ℂ) := by
        push_cast; rw [h2]; ring
      have hto : toR2 (-z / 2) = (-1 / 2 : ℝ) • toR2 z := by
        ext i
        simp only [toR2, cToR2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, PiLp.smul_apply, smul_eq_mul]
        fin_cases i <;> simp [h2C]
      rw [hto, inner_smul_right, inner_smul_left]
      simp
    exact ((hLHS.symm.trans hz1.symm).trans hRHS).symm
  have hcoset_eq_C : coset d = C_sub := by
    ext z
    rw [hcoset_mem_iff]
    constructor
    · intro hz
      simpa [mul_assoc] using mul_mem_C_sub hz hd_mem
    · intro hz
      exact mul_mem_C_sub hz (inv_mem_C_sub hd_mem)
  change ¬ν (coset d) = 0 at hne
  rw [hcoset_eq_C, hν.c_sub_zero] at hne
  exact hne rfl

/-- The difference of two independent samples of a wild measure lies in `C_sub` with
measure zero. -/
theorem wild_diff_zero {ν : Measure D} (hν : Wild ν) :
    (ν.prod ν) {p : D × D | p.2 * p.1⁻¹ ∈ C_sub} = 0 := by
  have := hν.isProb
  have hmeas : MeasurableSet {p : D × D | p.2 * p.1⁻¹ ∈ C_sub} :=
    measurableSet_C_sub.preimage (continuous_snd.mul continuous_fst.inv).measurable
  rw [Measure.prod_apply hmeas]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr ?_
  refine ae_of_all _ fun d₁ ↦ ?_
  have hsec : Prod.mk d₁ ⁻¹' {p : D × D | p.2 * p.1⁻¹ ∈ C_sub} = (d₁ * ·) '' C_sub := by
    ext d₂
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      exact ⟨d₂ * d₁⁻¹, h, by rw [mul_comm, inv_mul_cancel_right]⟩
    · rintro ⟨c, hc, rfl⟩
      simpa [mul_assoc, mul_comm, mul_left_comm] using hc
  simp_rw [hsec]
  exact wild_coset_zero hν d₁

/-- The line-continuity event `L_a = {d ∈ D | t ↦ d (a * t) is continuous on FAlg}`. -/
def lineCont (a : EAlg) : Set D :=
  {d : D | Continuous (fun t : FAlg ↦ d (a * FAlg.toEAlg t))}

private lemma dense_rat_FAlg : DenseRange (fun q : ℚ ↦ (⟨(q : ℝ), rat_mem_FAlg q⟩ : FAlg)) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcl : x ∈ closure (Set.range (fun q : ℚ ↦ (q : ℝ))) := by
    rw [Rat.denseRange_cast.closure_eq]; trivial
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨y, ⟨q, rfl⟩, hdist⟩ := hcl ε hε
  exact ⟨⟨(q : ℝ), rat_mem_FAlg q⟩, ⟨q, rfl⟩, hdist⟩

lemma lineCont_iff_exists_freq (a : EAlg) (d : D) :
    d ∈ lineCont a ↔
      ∃ lam : ℝ, ∀ t : FAlg, d (a * FAlg.toEAlg t) = Circle.exp (lam * (t : ℝ)) := by
  constructor
  · intro hcont
    let f : FAlg → Circle := fun t ↦ d (a * FAlg.toEAlg t)
    have hf0 : f 0 = 1 := by simp [f]
    have hf_add : ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂ := fun t₁ t₂ ↦ by
      simp [f, mul_add, AddChar.map_add_eq_mul]
    have hf_cont0 : ContinuousAt f 0 := hcont.continuousAt
    have hnhds : f ⁻¹' {z : Circle | 0 < (z : ℂ).re} ∈ 𝓝 (0 : FAlg) := by
      apply hf_cont0.preimage_mem_nhds
      have hopen : IsOpen {z : Circle | 0 < (z : ℂ).re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
      refine hopen.mem_nhds ?_
      simp [hf0]
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    let θ : FAlg → ℝ := fun t ↦ Complex.arg (f t : ℂ)
    have hθ_exp : ∀ t : FAlg, dist t 0 < δ → Circle.exp (θ t) = f t := by
      intro t ht
      have hre : 0 < ((f t : Circle) : ℂ).re := hsub ht
      apply Circle.coe_injective
      rw [Circle.coe_exp]
      have hnorm : ‖(f t : ℂ)‖ = 1 := Circle.norm_coe _
      have harg := Complex.norm_mul_exp_arg_mul_I (f t : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at harg
      simpa [θ, mul_comm] using harg
    have hθ_range : ∀ t : FAlg, dist t 0 < δ → |θ t| < Real.pi / 2 := by
      intro t ht
      have hre : 0 < ((f t : Circle) : ℂ).re := hsub ht
      have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
      simpa [θ] using harg
    have hθ_add : ∀ t₁ t₂ : FAlg,
        dist t₁ 0 < δ / 2 → dist t₂ 0 < δ / 2 → θ (t₁ + t₂) = θ t₁ + θ t₂ := by
      intro t₁ t₂ ht₁ ht₂
      have ht₁2 : dist (t₁ + t₂) 0 < δ := by
        simp only [Subtype.dist_eq, ZeroMemClass.coe_zero, Real.dist_eq, sub_zero] at ht₁ ht₂ ⊢
        exact (abs_add_le (t₁ : ℝ) (t₂ : ℝ)).trans_lt (by linarith)
      have ht₁' : dist t₁ 0 < δ := lt_trans ht₁ (half_lt_self hδ)
      have ht₂' : dist t₂ 0 < δ := lt_trans ht₂ (half_lt_self hδ)
      have hexp : Circle.exp (θ (t₁ + t₂)) = Circle.exp (θ t₁ + θ t₂) := by
        rw [Circle.exp_add, hθ_exp _ ht₁2, hθ_exp _ ht₁', hθ_exp _ ht₂', hf_add]
      rw [Circle.exp_eq_exp] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hbd1 := hθ_range (t₁ + t₂) ht₁2
      have hbd2 := hθ_range t₁ ht₁'
      have hbd3 := hθ_range t₂ ht₂'
      have hdiff : |θ (t₁ + t₂) - (θ t₁ + θ t₂)| < 3 * Real.pi / 2 := by
        rw [abs_lt]
        rw [abs_lt] at hbd1 hbd2 hbd3
        constructor <;> linarith
      rw [hk, add_sub_cancel_left] at hdiff
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
            rw [abs_of_nonpos (by linarith)]; linarith
          · exact absurd rfl hkne
          · have : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
            rw [abs_of_nonneg (by linarith)]; linarith
        rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hdiff
        have : 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) :=
          le_mul_of_one_le_left (mul_pos two_pos Real.pi_pos).le h1
        linarith [Real.pi_pos]
      subst hk0
      simpa using hk
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < 2 / δ := div_pos two_pos hδ
      exact Nat.cast_pos.mp (this.trans hN)
    let eN : FAlg := ⟨(1 / N : ℚ), rat_mem_FAlg (1 / N)⟩
    have heN_dist : dist eN 0 < δ / 2 := by
      simp only [Subtype.dist_eq, ZeroMemClass.coe_zero, Real.dist_eq, sub_zero]
      simp only [eN, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      rw [abs_of_pos (by positivity)]
      exact (div_lt_div_iff₀ (Nat.cast_pos.mpr hN_pos) zero_lt_two).mpr
        (by rw [one_mul, mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
    let lam : ℝ := (N : ℝ) * θ eN
    have hrat_eq : ∀ q : ℚ, f ⟨(q : ℝ), rat_mem_FAlg q⟩ = Circle.exp (lam * (q : ℝ)) := by
      intro q
      let b : ℕ := q.den
      have hb_pos : 0 < b := q.pos
      let M : ℕ := N * b
      have hM_pos : 0 < M := Nat.mul_pos hN_pos hb_pos
      let eM : FAlg := ⟨(1 / M : ℚ), rat_mem_FAlg (1 / M)⟩
      have hk_dist : ∀ k : ℕ, k ≤ b → dist ((k : ℕ) • eM) 0 < δ / 2 := by
        intro k hk
        simp only [Subtype.dist_eq, ZeroMemClass.coe_zero, Real.dist_eq, sub_zero]
        simp only [nsmul_eq_mul, eM, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        have hk_le : (k : ℝ) * (1 / (M : ℝ)) ≤ 1 / (N : ℝ) := by
          have hM_eq : (M : ℝ) = (N : ℝ) * (b : ℝ) := by push_cast [M]; rfl
          rw [mul_one_div, hM_eq, div_le_div_iff₀
            (mul_pos (Nat.cast_pos.mpr hN_pos) (Nat.cast_pos.mpr hb_pos))
            (Nat.cast_pos.mpr hN_pos)]
          have hk_le' : (k : ℝ) ≤ b := Nat.cast_le.mpr hk
          nlinarith [show (0 : ℝ) < N from Nat.cast_pos.mpr hN_pos]
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (one_div_nonneg.mpr (Nat.cast_nonneg M)))]
        refine lt_of_le_of_lt hk_le ?_
        simp only [Subtype.dist_eq, ZeroMemClass.coe_zero, Real.dist_eq, sub_zero] at heN_dist
        simpa [eN, abs_of_pos (div_pos (zero_lt_one (α := ℝ)) (Nat.cast_pos.mpr hN_pos))]
          using heN_dist
      have hθ_nsmul : ∀ k : ℕ, k ≤ b → θ (k • eM) = (k : ℝ) * θ eM := by
        intro k hk
        induction k with
        | zero => simp [θ, hf0]
        | succ k ih =>
          rw [succ_nsmul, hθ_add (k • eM) eM (hk_dist k (Nat.le_of_succ_le hk))
            (by simpa using hk_dist 1 hb_pos), ih (Nat.le_of_succ_le hk)]
          push_cast; ring
      have hb_eM : b • eM = eN := by
        ext1
        simp only [nsmul_eq_mul, eM, eN, Rat.cast_div,
          Rat.cast_one, Rat.cast_natCast, M]
        push_cast
        have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        field_simp [hbR, hNR]
      have hθ_eM : θ eM = θ eN / (b : ℝ) := by
        have h := hθ_nsmul b le_rfl
        rw [hb_eM] at h
        have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
        field_simp [hbR]
        linarith
      have hfeM : f eM = Circle.exp (lam * ((1 / M : ℚ) : ℝ)) := by
        rw [← hθ_exp eM (lt_trans (by simpa using hk_dist 1 hb_pos) (half_lt_self hδ)), hθ_eM]
        congr 1
        simp only [lam, M, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        push_cast
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
        field_simp [hNR, hbR]
      let num : ℤ := q.num * (N : ℤ)
      have hq_eq : (⟨(q : ℝ), rat_mem_FAlg q⟩ : FAlg) = num • eM := by
        ext1
        simp only [zsmul_eq_mul, eM, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast, num, M]
        rw [Rat.cast_def q]
        push_cast
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
        field_simp [hNR, hbR]
        ring
      have hf_zsmul : ∀ (m : ℤ) (x : FAlg), f (m • x) = (f x) ^ m := by
        intro m x
        induction m using Int.induction_on with
        | zero => simp [hf0]
        | succ k ih =>
          rw [add_zsmul, one_zsmul, hf_add, ih, zpow_add, zpow_one]
        | pred k ih =>
          rw [sub_zsmul, one_zsmul, sub_eq_add_neg, hf_add, ih]
          have hneg : f (-x) = (f x)⁻¹ := by
            have h0 : f (-x) * f x = 1 := by rw [← hf_add, neg_add_cancel, hf0]
            exact eq_inv_of_mul_eq_one_left h0
          rw [hneg, ← zpow_neg_one (f x), ← zpow_add]
      rw [hq_eq, hf_zsmul, hfeM, ← Circle.exp_zsmul]
      congr 1
      simp only [zsmul_eq_mul, num, M, b, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      rw [Rat.cast_def q]
      push_cast
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      field_simp [hNR, hbR]
    refine ⟨lam, fun t ↦ ?_⟩
    have hcont_rhs : Continuous (fun t : FAlg ↦ Circle.exp (lam * (t : ℝ))) :=
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
    exact congrFun (dense_rat_FAlg.equalizer hcont hcont_rhs (funext hrat_eq)) t
  · rintro ⟨lam, hlam⟩
    change Continuous (fun t : FAlg ↦ d (a * FAlg.toEAlg t))
    simp_rw [hlam]
    exact Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

/-- `lineCont a` is a Borel measurable subset of `D`. -/
theorem measurableSet_lineCont (a : EAlg) : MeasurableSet (lineCont a) := by
  let S : ℕ → Set D := fun n ↦
    {d : D | ∃ lam ∈ Set.Icc (-(n : ℝ)) n,
      ∀ t : FAlg, d (a * FAlg.toEAlg t) = Circle.exp (lam * (t : ℝ))}
  have h_eq : lineCont a = ⋃ n : ℕ, S n := by
    ext d
    rw [Set.mem_iUnion, lineCont_iff_exists_freq]
    constructor
    · rintro ⟨lam, hlam⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |lam|
      exact ⟨n, lam, abs_le.mp hn, hlam⟩
    · rintro ⟨n, lam, _, hlam⟩
      exact ⟨lam, hlam⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  let K : Set (ℝ × D) :=
    {p : ℝ × D | p.1 ∈ Set.Icc (-(n : ℝ)) n ∧
      ∀ t : FAlg, p.2 (a * FAlg.toEAlg t) = Circle.exp (p.1 * (t : ℝ))}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : ℝ × D | p.1 ∈ Set.Icc (-(n : ℝ)) n} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × D |
        ∀ t : FAlg, p.2 (a * FAlg.toEAlg t) = Circle.exp (p.1 * (t : ℝ))} := by
      have : {p : ℝ × D |
          ∀ t : FAlg, p.2 (a * FAlg.toEAlg t) = Circle.exp (p.1 * (t : ℝ))} =
          ⋂ t : FAlg, {p : ℝ × D | p.2 (a * FAlg.toEAlg t) = Circle.exp (p.1 * (t : ℝ))} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
      · exact ((continuous_apply (a * FAlg.toEAlg t)).comp isInducing_coeFn_D.continuous).comp
          continuous_snd
      · exact Circle.exp.continuous.comp (continuous_fst.mul continuous_const)
    exact h1.inter h2
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hK_closed (fun p hp ↦ ⟨hp.1, trivial⟩)
  have hS_eq : S n = Prod.snd '' K := by
    ext d
    simp [S, K]
  rw [hS_eq]
  exact (hK_compact.image continuous_snd).isClosed.measurableSet

private lemma lineCont_inter_subset_C_sub {a b : EAlg} (ha : a ≠ 0)
    (hind : ((b : ℂ) / (a : ℂ)).im ≠ 0) :
    lineCont a ∩ lineCont b ⊆ C_sub := by
  intro d ⟨hda, hdb⟩
  rw [lineCont_iff_exists_freq] at hda hdb
  obtain ⟨lam, hlam⟩ := hda
  obtain ⟨η, hη⟩ := hdb
  let w : ℂ := (b : ℂ) / (a : ℂ)
  have hw_mem : w ∈ EAlg := EAlg.div_mem b.2 a.2
  let c₁ : ℝ := w.re
  let c₂ : ℝ := w.im
  have hc₂_ne : c₂ ≠ 0 := hind
  let toCoord : EAlg →+ FAlg × FAlg :=
    { toFun := fun z ↦
        let q : ℂ := (z : ℂ) / (a : ℂ)
        let hq : q ∈ EAlg := EAlg.div_mem z.2 a.2
        let s : FAlg := ⟨q.im / c₂, FAlg.div_mem (im_mem_FAlg hq) (im_mem_FAlg hw_mem)⟩
        let t : FAlg := ⟨q.re - (s : ℝ) * c₁,
          FAlg.sub_mem (re_mem_FAlg hq) (FAlg.mul_mem s.2 (re_mem_FAlg hw_mem))⟩
        (t, s)
      map_zero' := by ext <;> simp [c₁, c₂]
      map_add' := fun z₁ z₂ ↦ by
        ext
        · simp only [Subfield.coe_add, Complex.add_re, Complex.add_im, add_div, Prod.fst_add]
          ring
        · simp only [Subfield.coe_add, Complex.add_im, add_div, Prod.snd_add] }
  have hz_decomp : ∀ z : EAlg,
      z = a * FAlg.toEAlg (toCoord z).1 + b * FAlg.toEAlg (toCoord z).2 := by
    intro z
    ext1
    push_cast
    have haC : (a : ℂ) ≠ 0 := fun h ↦ ha (Subtype.ext h)
    have hq_eq : ((z : ℂ) / (a : ℂ)) =
        ((toCoord z).1 : ℝ) + ((toCoord z).2 : ℝ) * w := by
      apply Complex.ext
      · simp [toCoord, c₁, c₂, w]
      · simp only [toCoord, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_add]
        change ((z : ℂ) / (a : ℂ)).im = ((z : ℂ) / (a : ℂ)).im / c₂ * w.im
        rw [show w.im = c₂ from rfl, div_mul_cancel₀ _ hc₂_ne]
    calc (z : ℂ) = (a : ℂ) * ((z : ℂ) / (a : ℂ)) := by field_simp [haC]
      _ = (a : ℂ) * (((toCoord z).1 : ℝ) + ((toCoord z).2 : ℝ) * ((b : ℂ) / (a : ℂ))) := by
          rw [hq_eq]
      _ = (a : ℂ) * ((toCoord z).1 : ℝ) + (b : ℂ) * ((toCoord z).2 : ℝ) := by
          field_simp [haC]
  let L : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦
        let q : ℂ := z / (a : ℂ)
        let s : ℝ := q.im / c₂
        let t : ℝ := q.re - s * c₁
        lam * t + η * s
      map_add' := fun z₁ z₂ ↦ by
        simp only [add_div, Complex.add_re, Complex.add_im]
        ring
      map_smul' := fun r z ↦ by
        dsimp only
        rw [Complex.real_smul, mul_div_assoc]
        simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul, RingHom.id_apply]
        ring }
  let L_R2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := L.comp cToR2.symm.toLinearMap
  let L_cont : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := L_R2.toContinuousLinearMap
  obtain ⟨ξ, hξ⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).surjective L_cont
  refine ⟨ξ, ?_⟩
  ext z
  have hinner : ⟪ξ, toR2 z⟫_ℝ = L (z : ℂ) := by
    have h1 := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ f (toR2 z)) hξ
    have h2 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) ξ (toR2 z) =
        ⟪ξ, toR2 z⟫_ℝ := rfl
    rw [h2] at h1
    rw [h1]
    simp [L_cont, L_R2, toR2]
  rw [j_apply, hinner]
  have hL_eq : L (z : ℂ) = lam * ((toCoord z).1 : ℝ) + η * ((toCoord z).2 : ℝ) := rfl
  rw [hL_eq, Circle.exp_add]
  conv_rhs => rw [hz_decomp z, AddChar.map_add_eq_mul, hlam, hη]

/-- Every line-continuity event `lineCont a` (`a ≠ 0`) has `ν`-measure zero for a wild measure `ν`.
-/
theorem wild_lineCont_zero {ν : Measure D} (hν : Wild ν) {a : EAlg} (ha : a ≠ 0) :
    ν (lineCont a) = 0 := by
  have := hν.isProb
  let u : ℕ → KAlg := fun n ↦
    let num : ℂ := ((1 - (n + 1 : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I
    let den : ℂ := ((1 + (n + 1 : ℝ) ^ 2 : ℝ) : ℂ)
    let c : ℂ := num / den
    have hc_norm : ‖c‖ = 1 := by
      have hpos : (0 : ℝ) < 1 + (n + 1 : ℝ) ^ 2 := by positivity
      simp only [c, num, den, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hsq : ‖num‖ ^ 2 = (1 + (n + 1 : ℝ) ^ 2) ^ 2 := by
        rw [Complex.sq_norm]
        simp only [num, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        ring
      have hnum : ‖num‖ = 1 + (n + 1 : ℝ) ^ 2 := by
        have hnn : 0 ≤ ‖num‖ := norm_nonneg _
        nlinarith
      rw [hnum, div_self hpos.ne']
    have hc_mem : c ∈ EAlg := by
      have hn1 : ((n : ℂ) + 1) ∈ EAlg :=
        EAlg.add_mem (by simp) EAlg.one_mem
      dsimp only [c, num, den]
      push_cast
      refine EAlg.div_mem (EAlg.add_mem ?_ ?_) ?_
      · exact EAlg.sub_mem EAlg.one_mem (EAlg.pow_mem hn1 2)
      · exact EAlg.mul_mem
          (EAlg.mul_mem (by exact_mod_cast rat_mem_EAlg 2) hn1)
          i_mem_EAlg
      · exact EAlg.add_mem EAlg.one_mem (EAlg.pow_mem hn1 2)
    ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩, hc_mem⟩
  let S : ℕ → Set D := fun n ↦ (u n • ·) '' lineCont a
  have hS_eq : ∀ n : ℕ, S n = lineCont ((KAlg.toEAlg (u n))⁻¹ * a) := by
    intro n
    ext d
    simp only [S, Set.mem_image, lineCont, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d', hd', rfl⟩
      have heq : (fun t : FAlg ↦ (u n • d') ((KAlg.toEAlg (u n))⁻¹ * a * FAlg.toEAlg t)) =
          fun t : FAlg ↦ d' (a * FAlg.toEAlg t) := by
        ext t
        simp only [smul_D_apply]
        congr 1
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by
          intro h0
          have h0' : ((u n : Circle) : ℂ) = 0 := congrArg Subtype.val h0
          have hnorm := Circle.norm_coe (u n : Circle)
          rw [h0', norm_zero] at hnorm
          norm_num at hnorm), one_mul]
      rw [heq]
      exact hd'
    · intro hd
      refine ⟨(u n)⁻¹ • d, ?_, by simp [← mul_smul]⟩
      have heq : (fun t : FAlg ↦ ((u n)⁻¹ • d) (a * FAlg.toEAlg t)) =
          fun t : FAlg ↦ d ((KAlg.toEAlg (u n))⁻¹ * a * FAlg.toEAlg t) := by
        ext t
        simp only [smul_D_apply]
        congr 1
        rw [map_inv, mul_assoc]
      rw [heq]
      exact hd
  have hS_meas : ∀ n : ℕ, ν (S n) = ν (lineCont a) := fun n ↦
    hν.measure_smul_image (u n) (measurableSet_lineCont a)
  have hS_inter : ∀ m n : ℕ, m ≠ n → ν (S m ∩ S n) = 0 := by
    intro m n hmn
    rw [hS_eq m, hS_eq n]
    refine measure_mono_null (lineCont_inter_subset_C_sub ?_ ?_) hν.c_sub_zero
    · refine mul_ne_zero (inv_ne_zero ?_) ha
      intro h0
      have h0' : ((u m : Circle) : ℂ) = 0 := congrArg Subtype.val h0
      have hnorm := Circle.norm_coe (u m : Circle)
      rw [h0', norm_zero] at hnorm
      norm_num at hnorm
    · have haC : (a : ℂ) ≠ 0 := fun h ↦ ha (Subtype.ext h)
      have hu_ne : ∀ k : ℕ, ((u k : Circle) : ℂ) ≠ 0 := fun k h0 ↦ by
        have hnorm := Circle.norm_coe (u k : Circle)
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      have hu_inv : ∀ k : ℕ, ((KAlg.toEAlg (u k) : EAlg) : ℂ)⁻¹ = ((u k : Circle) : ℂ)⁻¹ :=
        fun _ ↦ rfl
      have hstar : (((u n : Circle) : ℂ)⁻¹) = star ((u n : Circle) : ℂ) := by
        refine inv_eq_of_mul_eq_one_left ?_
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
      have hquo : (((((KAlg.toEAlg (u n))⁻¹ * a : EAlg) : ℂ)) /
          (((KAlg.toEAlg (u m))⁻¹ * a : EAlg) : ℂ)) =
          ((u m : Circle) : ℂ) * star ((u n : Circle) : ℂ) := by
        push_cast
        rw [hu_inv m, hu_inv n, hstar]
        field_simp [haC, hu_ne m]
      rw [hquo]
      have him : (((u m : Circle) : ℂ) * star ((u n : Circle) : ℂ)).im =
          (2 * ((m : ℝ) - n) * (1 + (m + 1 : ℝ) * (n + 1 : ℝ))) /
            ((1 + (m + 1 : ℝ) ^ 2) * (1 + (n + 1 : ℝ) ^ 2)) := by
        have hval : ∀ k : ℕ, ((u k : Circle) : ℂ) =
            (((1 - (k + 1 : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (k + 1 : ℝ) : ℝ) : ℂ) * Complex.I) /
              ((1 + (k + 1 : ℝ) ^ 2 : ℝ) : ℂ) := fun _ ↦ rfl
        rw [hval m, hval n]
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero, Complex.add_im, zero_add]
        have hm0 : (1 + (m + 1 : ℝ) ^ 2) ≠ 0 := by positivity
        have hn0 : (1 + (n + 1 : ℝ) ^ 2) ≠ 0 := by positivity
        field_simp [hm0, hn0]
        ring
      rw [him]
      have hden_pos : 0 < (1 + (m + 1 : ℝ) ^ 2) * (1 + (n + 1 : ℝ) ^ 2) := by positivity
      have hnum_ne : 2 * ((m : ℝ) - n) * (1 + (m + 1 : ℝ) * (n + 1 : ℝ)) ≠ 0 := by
        have h1 : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
        have h2 : 0 < 1 + (m + 1 : ℝ) * (n + 1 : ℝ) := by positivity
        exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h2.ne'
      exact div_ne_zero hnum_ne hden_pos.ne'
  by_contra hne
  have hpos : 0 < ν (lineCont a) := pos_iff_ne_zero.mpr hne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos.ne' (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
  have hsum_le : ∑ k ∈ Finset.range N, ν (S k) ≤ ν (⋃ k ∈ Finset.range N, S k) := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one]
      have hunion_eq : (⋃ k ∈ insert N (Finset.range N), S k) =
          S N ∪ ⋃ k ∈ Finset.range N, S k := by
        ext x; simp
      rw [hunion_eq]
      have hdisj_ae : ν (S N ∩ ⋃ k ∈ Finset.range N, S k) = 0 := by
        rw [Set.inter_iUnion₂]
        refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun k hk ↦ ?_
        exact hS_inter N k (Finset.mem_range.mp hk).ne'
      have hS_measSet : ∀ k, MeasurableSet (S k) := fun k ↦ by
        rw [hS_eq]; exact measurableSet_lineCont _
      have hunion := measure_union_add_inter (S N)
        (Finset.measurableSet_biUnion (Finset.range N) fun k _ ↦ hS_measSet k)
        (μ := ν)
      rw [Set.inter_comm] at hdisj_ae
      rw [Set.inter_comm, hdisj_ae, add_zero] at hunion
      rw [hunion, add_comm]
      exact add_le_add le_rfl ih
  have h1 : (N : ℝ≥0∞) * ν (lineCont a) ≤ 1 := by
    calc (N : ℝ≥0∞) * ν (lineCont a)
        = ∑ k ∈ Finset.range N, ν (S k) := by simp [hS_meas]
      _ ≤ ν (⋃ k ∈ Finset.range N, S k) := hsum_le
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact absurd (lt_of_lt_of_le hN h1) (lt_irrefl 1)

/-! ### 3. Invariant mean on an abelian group and `lineInt` (Lemma 2.5) -/

section InvariantMean

variable {G : Type*} [AddCommGroup G]

noncomputable def multiAvg : List G → ℕ → (G → ℝ) → ℝ
  | [], _, f => f 0
  | g :: gs, N, f => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, multiAvg gs N (fun x ↦ f (x + k • g))

lemma multiAvg_add (gs : List G) (N : ℕ) (f₁ f₂ : G → ℝ) :
    multiAvg gs N (fun x ↦ f₁ x + f₂ x) = multiAvg gs N f₁ + multiAvg gs N f₂ := by
  induction gs generalizing f₁ f₂ with
  | nil => simp [multiAvg]
  | cons g gs ih =>
    simp only [multiAvg, ih, Finset.sum_add_distrib, mul_add]

lemma multiAvg_smul (gs : List G) (N : ℕ) (c : ℝ) (f : G → ℝ) :
    multiAvg gs N (fun x ↦ c * f x) = c * multiAvg gs N f := by
  induction gs generalizing f with
  | nil => simp [multiAvg]
  | cons g gs ih =>
    simp only [multiAvg, ih, ← Finset.mul_sum]
    ring

lemma multiAvg_one (gs : List G) {N : ℕ} (hN : 1 ≤ N) :
    multiAvg gs N (fun _ ↦ 1) = 1 := by
  induction gs with
  | nil => simp [multiAvg]
  | cons g gs ih =>
    simp only [multiAvg, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hN0

lemma multiAvg_nonneg (gs : List G) (N : ℕ) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ multiAvg gs N f := by
  induction gs generalizing f with
  | nil => exact hf 0
  | cons g gs ih =>
    simp only [multiAvg]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun k _ ↦ ih (fun x ↦ hf (x + k • g)))

lemma multiAvg_abs_le (gs : List G) {N : ℕ} (hN : 1 ≤ N) {f : G → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |multiAvg gs N f| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  induction gs generalizing f with
  | nil => exact hC 0
  | cons g gs ih =>
    have hsum : |∑ k ∈ Finset.range N, multiAvg gs N (fun x ↦ f (x + k • g))| ≤ (N : ℝ) * C := by
      calc |∑ k ∈ Finset.range N, multiAvg gs N (fun x ↦ f (x + k • g))|
          ≤ ∑ k ∈ Finset.range N, |multiAvg gs N (fun x ↦ f (x + k • g))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range N, C := Finset.sum_le_sum fun k _ ↦ ih (fun x ↦ hC _)
        _ = (N : ℝ) * C := by simp [nsmul_eq_mul]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [multiAvg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))]
    calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, multiAvg gs N (fun x ↦ f (x + k • g))|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = C := by field_simp [hN_pos.ne']

lemma multiAvg_translate_diff (gs : List G) {N : ℕ} (hN : 1 ≤ N) {f : G → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {g : G} (hg : g ∈ gs) :
    |multiAvg gs N (fun x ↦ f (x + g)) - multiAvg gs N f| ≤ 2 * C / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction gs generalizing f with
  | nil => simp at hg
  | cons g' gs ih =>
    rw [List.mem_cons] at hg
    rcases hg with rfl | hg'
    · simp only [multiAvg, ← mul_sub]
      have hcomm : ∀ k : ℕ, (fun x ↦ f (x + k • g + g)) = fun x ↦ f (x + (k + 1) • g) := by
        intro k; ext x; rw [succ_nsmul, add_assoc]
      simp_rw [hcomm]
      have htele : (∑ k ∈ Finset.range N, multiAvg gs N (fun x ↦ f (x + (k + 1) • g))) -
          ∑ k ∈ Finset.range N, multiAvg gs N (fun x ↦ f (x + k • g)) =
          multiAvg gs N (fun x ↦ f (x + N • g)) - multiAvg gs N f := by
        have h := Finset.sum_range_sub (fun k ↦ multiAvg gs N (fun x ↦ f (x + k • g))) N
        simpa using h
      rw [htele, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hbd1 : |multiAvg gs N (fun x ↦ f (x + N • g))| ≤ C :=
        multiAvg_abs_le gs hN (fun x ↦ hC _)
      have hbd2 : |multiAvg gs N f| ≤ C := multiAvg_abs_le gs hN hC
      have hdiff : |multiAvg gs N (fun x ↦ f (x + N • g)) - multiAvg gs N f| ≤ 2 * C :=
        (abs_sub _ _).trans (by linarith)
      calc (N : ℝ)⁻¹ * |multiAvg gs N (fun x ↦ f (x + N • g)) - multiAvg gs N f|
          ≤ (N : ℝ)⁻¹ * (2 * C) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hN_pos.le)
        _ = 2 * C / N := by ring
    · have hcomm2 : ∀ k : ℕ, (fun x ↦ f (x + g + k • g')) = fun x ↦ f (x + k • g' + g) := by
        intro k; ext x; rw [add_assoc, add_comm g (k • g'), ← add_assoc]
      have hsum : |∑ k ∈ Finset.range N,
          (multiAvg gs N (fun x ↦ f (x + k • g' + g)) -
            multiAvg gs N (fun x ↦ f (x + k • g')))| ≤ (N : ℝ) * (2 * C / N) := by
        calc |∑ k ∈ Finset.range N,
              (multiAvg gs N (fun x ↦ f (x + k • g' + g)) -
                multiAvg gs N (fun x ↦ f (x + k • g')))|
            ≤ ∑ k ∈ Finset.range N,
                |multiAvg gs N (fun x ↦ f (x + k • g' + g)) -
                  multiAvg gs N (fun x ↦ f (x + k • g'))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range N, (2 * C / N) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              simpa only [← hcomm2 k] using ih (f := fun x ↦ f (x + k • g')) (fun x ↦ hC _) hg'
          _ = (N : ℝ) * (2 * C / N) := by simp [nsmul_eq_mul]
      simp only [multiAvg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N,
              (multiAvg gs N (fun x ↦ f (x + k • g' + g)) -
                multiAvg gs N (fun x ↦ f (x + k • g')))|
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * C / N)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
        _ = 2 * C / N := by field_simp [hN_pos.ne']

end InvariantMean

/-- The discrete quotient group `FAlg ⧸ ℤ`. -/
abbrev FZ := FAlg ⧸ (AddSubgroup.zmultiples (1 : FAlg))

noncomputable def fzFilter : Filter (Finset FZ × ℕ) :=
  (atTop : Filter (Finset FZ)) ×ˢ (atTop : Filter ℕ)

instance : NeBot fzFilter := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩

noncomputable def fzUltrafilter : Ultrafilter (Finset FZ × ℕ) :=
  Ultrafilter.of fzFilter

lemma fzUltrafilter_le : (fzUltrafilter : Filter (Finset FZ × ℕ)) ≤ fzFilter :=
  Ultrafilter.of_le fzFilter

/-- A translation-invariant positive normalized mean on bounded functions `FZ → ℝ`. -/
noncomputable def meanFZ (f : FZ → ℝ) : ℝ :=
  limUnder fzUltrafilter (fun p : Finset FZ × ℕ ↦ multiAvg p.1.toList p.2 f)

private lemma tendsto_meanFZ {f : FZ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun p : Finset FZ × ℕ ↦ multiAvg p.1.toList p.2 f) fzUltrafilter (𝓝 (meanFZ f)) := by
  have hmem : ∀ᶠ p in (fzUltrafilter : Filter (Finset FZ × ℕ)),
      multiAvg p.1.toList p.2 f ∈ Set.Icc (-C) C := by
    refine fzUltrafilter_le ?_
    change ∀ᶠ p : Finset FZ × ℕ in atTop ×ˢ atTop, multiAvg p.1.toList p.2 f ∈ Set.Icc (-C) C
    rw [Filter.eventually_prod_iff]
    refine ⟨fun _ ↦ True, Filter.Eventually.of_forall (fun _ ↦ trivial), fun n ↦ 1 ≤ n,
      eventually_ge_atTop 1, fun {_} _ {_} hn ↦ ?_⟩
    exact abs_le.mp (multiAvg_abs_le _ hn hC)
  obtain ⟨x, hx⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (fzUltrafilter.map (fun p : Finset FZ × ℕ ↦ multiAvg p.1.toList p.2 f)) (mem_map.1 hmem)
  exact tendsto_nhds_limUnder ⟨x, hx.2⟩

lemma meanFZ_add {f₁ f₂ : FZ → ℝ} {C₁ C₂ : ℝ} (h₁ : ∀ x, |f₁ x| ≤ C₁) (h₂ : ∀ x, |f₂ x| ≤ C₂) :
    meanFZ (fun x ↦ f₁ x + f₂ x) = meanFZ f₁ + meanFZ f₂ := by
  have h12 : ∀ x, |f₁ x + f₂ x| ≤ C₁ + C₂ :=
    fun x ↦ (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))
  have ht1 := tendsto_meanFZ h₁
  have ht2 := tendsto_meanFZ h₂
  have ht12 := tendsto_meanFZ h12
  have heq : (fun p : Finset FZ × ℕ ↦ multiAvg p.1.toList p.2 (fun x ↦ f₁ x + f₂ x)) =
      fun p ↦ multiAvg p.1.toList p.2 f₁ + multiAvg p.1.toList p.2 f₂ := by
    ext p; exact multiAvg_add _ _ _ _
  rw [heq] at ht12
  exact tendsto_nhds_unique ht12 (ht1.add ht2)

lemma meanFZ_smul (c : ℝ) {f : FZ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    meanFZ (fun x ↦ c * f x) = c * meanFZ f := by
  have hc : ∀ x, |c * f x| ≤ |c| * C := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
  have ht := tendsto_meanFZ hC
  have htc := tendsto_meanFZ hc
  have heq : (fun p : Finset FZ × ℕ ↦ multiAvg p.1.toList p.2 (fun x ↦ c * f x)) =
      fun p ↦ c * multiAvg p.1.toList p.2 f := by
    ext p; exact multiAvg_smul _ _ _ _
  rw [heq] at htc
  exact tendsto_nhds_unique htc (tendsto_const_nhds.mul ht)

lemma meanFZ_one : meanFZ (fun _ ↦ 1) = 1 := by
  have ht := tendsto_meanFZ (f := fun _ : FZ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ by norm_num)
  refine tendsto_nhds_unique ht ?_
  refine tendsto_const_nhds.congr' ?_
  refine fzUltrafilter_le ?_
  change ∀ᶠ p : Finset FZ × ℕ in atTop ×ˢ atTop, (1 : ℝ) = multiAvg p.1.toList p.2 (fun _ ↦ 1)
  rw [Filter.eventually_prod_iff]
  exact ⟨fun _ ↦ True, Filter.Eventually.of_forall (fun _ ↦ trivial), fun n ↦ 1 ≤ n,
    eventually_ge_atTop 1, fun {_} _ {_} hn ↦ (multiAvg_one _ hn).symm⟩

lemma meanFZ_nonneg {f : FZ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ meanFZ f := by
  have ht := tendsto_meanFZ hC
  exact ge_of_tendsto ht (Eventually.of_forall fun p ↦ multiAvg_nonneg _ _ hf)

lemma meanFZ_abs_le {f : FZ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |meanFZ f| ≤ C := by
  have ht := (tendsto_meanFZ hC).abs
  refine le_of_tendsto ht (fzUltrafilter_le ?_)
  change ∀ᶠ p : Finset FZ × ℕ in atTop ×ˢ atTop, |multiAvg p.1.toList p.2 f| ≤ C
  rw [Filter.eventually_prod_iff]
  exact ⟨fun _ ↦ True, Filter.Eventually.of_forall (fun _ ↦ trivial), fun n ↦ 1 ≤ n,
    eventually_ge_atTop 1, fun {_} _ {_} hn ↦ multiAvg_abs_le _ hn hC⟩

lemma meanFZ_translate (s : FZ) {f : FZ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    meanFZ (fun x ↦ f (x + s)) = meanFZ f := by
  have hC' : ∀ x, |f (x + s)| ≤ C := fun x ↦ hC (x + s)
  have ht1 := tendsto_meanFZ hC'
  have ht2 := tendsto_meanFZ hC
  have hdiff : Tendsto (fun p : Finset FZ × ℕ ↦
      multiAvg p.1.toList p.2 (fun x ↦ f (x + s)) - multiAvg p.1.toList p.2 f)
      fzUltrafilter (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
    refine fzUltrafilter_le ?_
    change ∀ᶠ p : Finset FZ × ℕ in atTop ×ˢ atTop,
      dist (multiAvg p.1.toList p.2 (fun x ↦ f (x + s)) - multiAvg p.1.toList p.2 f) 0 < ε
    rw [Filter.eventually_prod_iff]
    refine ⟨fun S ↦ s ∈ S,
      eventually_ge_atTop {s} |>.mono (fun S hS ↦ hS (Finset.mem_singleton_self s)),
      fun n ↦ max N₀ 1 ≤ n, eventually_ge_atTop (max N₀ 1), fun {S} hS {n} hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [Real.dist_eq, sub_zero]
    calc |multiAvg S.toList n (fun x ↦ f (x + s)) - multiAvg S.toList n f|
        ≤ 2 * C / n := multiAvg_translate_diff S.toList hn1 hC (Finset.mem_toList.mpr hS)
      _ < ε := by
          have h1 : 2 * C / ε < n := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn0)
          exact (div_lt_comm₀ hn_pos hε).mpr h1
  have hlim : meanFZ (fun x ↦ f (x + s)) - meanFZ f = 0 :=
    tendsto_nhds_unique (ht1.sub ht2) hdiff
  linarith

/-- A function `h : FAlg → E` is bounded and boundedly supported. -/
def BoundedCompactSupp {E : Type*} [NormedAddCommGroup E] (h : FAlg → E) : Prop :=
  (∃ C : ℝ, ∀ t : FAlg, ‖h t‖ ≤ C) ∧ (∃ R : ℝ, ∀ t : FAlg, R < |(t : ℝ)| → h t = 0)

lemma quotient_eq_add_zmultiples {t₁ t₂ : FAlg}
    (ht : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : FAlg)) t₁ t₂) :
    ∃ m : ℤ, t₁ + (m : FAlg) = t₂ := by
  rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at ht
  obtain ⟨m, hm⟩ := ht
  refine ⟨m, ?_⟩
  rw [zsmul_one] at hm
  exact (eq_add_of_neg_add_eq hm.symm).symm

lemma summable_of_boundedCompactSupp {E : Type*} [NormedAddCommGroup E]
    {h : FAlg → E} (hh : ∃ R : ℝ, ∀ t : FAlg, R < |(t : ℝ)| → h t = 0) (t : FAlg) :
    Summable (fun k : ℤ ↦ h (t + k)) := by
  obtain ⟨R, hR⟩ := hh
  let S : Finset ℤ := Finset.Icc (⌊-(t : ℝ) - |R|⌋ - 1) (⌈-(t : ℝ) + |R|⌉ + 1)
  refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
  apply hR
  simp only [S, Finset.mem_Icc, not_and, not_le] at hk
  by_cases hk1 : k < ⌊-(t : ℝ) - |R|⌋ - 1
  · have hk1' : (k : ℝ) ≤ -(t : ℝ) - |R| - 1 := by
      have := Int.floor_le (-(t : ℝ) - |R|)
      have : (k : ℝ) ≤ (⌊-(t : ℝ) - |R|⌋ : ℝ) - 1 := by exact_mod_cast hk1.le
      linarith
    have hneg : (t : ℝ) + k < -|R| := by linarith
    have hneg0 : (t : ℝ) + k < 0 := lt_of_lt_of_le hneg (neg_nonpos.mpr (abs_nonneg R))
    change R < |(t : ℝ) + k|
    rw [abs_of_neg hneg0]
    linarith [le_abs_self R]
  · have hk2 := hk (not_lt.mp hk1)
    have hk2' : -(t : ℝ) + |R| + 1 ≤ (k : ℝ) := by
      have := Int.le_ceil (-(t : ℝ) + |R|)
      have : (⌈-(t : ℝ) + |R|⌉ : ℝ) + 1 ≤ k := by exact_mod_cast hk2.le
      linarith
    have hpos : |R| < (t : ℝ) + k := by linarith
    have hpos0 : 0 ≤ (t : ℝ) + k := (abs_nonneg R).trans hpos.le
    change R < |(t : ℝ) + k|
    rw [abs_of_nonneg hpos0]
    exact lt_of_le_of_lt (le_abs_self R) hpos

lemma periodize_well_def {h : FAlg → ℂ}
    (t₁ t₂ : FAlg) (ht : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : FAlg)) t₁ t₂) :
    (∑' k : ℤ, h (t₁ + k)) = ∑' k : ℤ, h (t₂ + k) := by
  obtain ⟨m, rfl⟩ := quotient_eq_add_zmultiples ht
  have heq : (fun k : ℤ ↦ h (t₁ + (m : FAlg) + k)) = fun k : ℤ ↦ h (t₁ + (m + k : ℤ)) := by
    ext k; congr 1; push_cast; ring
  rw [heq]
  exact ((Equiv.addLeft m).tsum_eq (fun k : ℤ ↦ h (t₁ + k))).symm

/-- Periodization of a boundedly supported function `h : FAlg → ℂ` onto `FZ = FAlg ⧸ ℤ`. -/
noncomputable def periodize (h : FAlg → ℂ) : FZ → ℂ :=
  open Classical in
  if BoundedCompactSupp h then
    fun x ↦ Quotient.liftOn x (fun t : FAlg ↦ ∑' k : ℤ, h (t + k))
      (fun t₁ t₂ ht ↦ periodize_well_def t₁ t₂ ht)
  else 0

private lemma periodize_mk {h : FAlg → ℂ} (hh : BoundedCompactSupp h) (t : FAlg) :
    periodize h (QuotientAddGroup.mk t) = ∑' k : ℤ, h (t + k) := by
  classical
  simp [periodize, hh]

private lemma periodize_bounded {h : FAlg → ℂ} (hh : BoundedCompactSupp h) :
    ∃ M : ℝ, ∀ x : FZ, ‖periodize h x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hh.1
  obtain ⟨R, hR⟩ := hh.2
  let N : ℤ := ⌈|R|⌉ + 1
  refine ⟨(2 * (N : ℝ) + 1) * C, fun x ↦ ?_⟩
  induction x using Quotient.inductionOn' with
  | h t =>
    change ‖periodize h (QuotientAddGroup.mk t)‖ ≤ _
    rw [periodize_mk hh]
    let m : ℤ := ⌊(t : ℝ)⌋
    let S : Finset ℤ := Finset.Icc (-m - N) (-m + N)
    have hsupp : ∀ k : ℤ, k ∉ S → h (t + k) = 0 := by
      intro k hk
      apply hR
      simp only [S, Finset.mem_Icc, not_and, not_le] at hk
      have hm1 : (m : ℝ) ≤ (t : ℝ) := Int.floor_le (t : ℝ)
      have hm2 : (t : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one (t : ℝ)
      have hN : |R| < (N : ℝ) := by
        have := Int.le_ceil |R|
        push_cast [N]
        linarith
      change R < |(t : ℝ) + k|
      by_cases hk1 : k < -m - N
      · have hk1' : (k : ℝ) ≤ -(m : ℝ) - (N : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hk1
        have hneg : (t : ℝ) + k < -|R| := by linarith
        have hneg0 : (t : ℝ) + k < 0 := lt_of_lt_of_le hneg (neg_nonpos.mpr (abs_nonneg R))
        rw [abs_of_neg hneg0]
        linarith [le_abs_self R]
      · have hk2 := hk (not_lt.mp hk1)
        have hk2' : -(m : ℝ) + (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk2
        have hpos : |R| < (t : ℝ) + k := by linarith
        have hpos0 : 0 ≤ (t : ℝ) + k := (abs_nonneg R).trans hpos.le
        rw [abs_of_nonneg hpos0]
        exact lt_of_le_of_lt (le_abs_self R) hpos
    rw [tsum_eq_sum hsupp]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ S, ‖h (t + k)‖
        ≤ ∑ _ ∈ S, C := Finset.sum_le_sum fun k _ ↦ hC _
      _ = (S.card : ℝ) * C := by simp [nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ) + 1) * C := by
          have hcard : S.card ≤ (2 * N + 1).toNat := by
            simp only [S, Int.card_Icc]
            have : -m + N + 1 - (-m - N) = 2 * N + 1 := by ring
            rw [this]
          have hN0 : 0 ≤ 2 * N + 1 := by
            have : (0 : ℝ) ≤ |R| := abs_nonneg R
            have : (0 : ℤ) ≤ ⌈|R|⌉ := Int.ceil_nonneg this
            omega
          have hcard_R : (S.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
            calc (S.card : ℝ) ≤ ((2 * N + 1).toNat : ℝ) := Nat.cast_le.mpr hcard
              _ = (2 * N + 1 : ℤ) := by exact_mod_cast Int.toNat_of_nonneg hN0
              _ = 2 * (N : ℝ) + 1 := by push_cast; ring
          gcongr
          exact (norm_nonneg (h 0)).trans (hC 0)

/-- Invariant line integration `I(h)` for bounded, boundedly supported `h : FAlg → ℂ`. -/
noncomputable def lineInt (h : FAlg → ℂ) : ℂ :=
  ⟨meanFZ (fun x ↦ (periodize h x).re), meanFZ (fun x ↦ (periodize h x).im)⟩

lemma BoundedCompactSupp.add {h₁ h₂ : FAlg → ℂ}
    (h1 : BoundedCompactSupp h₁) (h2 : BoundedCompactSupp h₂) :
    BoundedCompactSupp (fun t ↦ h₁ t + h₂ t) := by
  obtain ⟨C₁, hC₁⟩ := h1.1
  obtain ⟨C₂, hC₂⟩ := h2.1
  obtain ⟨R₁, hR₁⟩ := h1.2
  obtain ⟨R₂, hR₂⟩ := h2.2
  refine ⟨⟨C₁ + C₂, fun t ↦ (norm_add_le _ _).trans (add_le_add (hC₁ t) (hC₂ t))⟩,
    ⟨max R₁ R₂, fun t ht ↦ ?_⟩⟩
  dsimp only
  rw [hR₁ t (lt_of_le_of_lt (le_max_left _ _) ht), hR₂ t (lt_of_le_of_lt (le_max_right _ _) ht),
    add_zero]

lemma BoundedCompactSupp.smul {h : FAlg → ℂ} (hh : BoundedCompactSupp h) (c : ℂ) :
    BoundedCompactSupp (fun t ↦ c * h t) := by
  obtain ⟨C, hC⟩ := hh.1
  obtain ⟨R, hR⟩ := hh.2
  refine ⟨⟨‖c‖ * C,
      fun t ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg c)⟩,
    ⟨R, fun t ht ↦ ?_⟩⟩
  dsimp only
  rw [hR t ht, mul_zero]

lemma BoundedCompactSupp.translate {h : FAlg → ℂ} (hh : BoundedCompactSupp h) (s : FAlg) :
    BoundedCompactSupp (fun t ↦ h (t + s)) := by
  obtain ⟨C, hC⟩ := hh.1
  obtain ⟨R, hR⟩ := hh.2
  refine ⟨⟨C, fun t ↦ hC _⟩, ⟨R + |(s : ℝ)|, fun t ht ↦ hR (t + s) ?_⟩⟩
  have h1 : |(t : ℝ)| - |(s : ℝ)| ≤ |(t : ℝ) + (s : ℝ)| := abs_sub_abs_le_abs_add _ _
  change R < |(t : ℝ) + (s : ℝ)|
  linarith

private lemma periodize_add {h₁ h₂ : FAlg → ℂ}
    (h1 : BoundedCompactSupp h₁) (h2 : BoundedCompactSupp h₂) (x : FZ) :
    periodize (fun t ↦ h₁ t + h₂ t) x = periodize h₁ x + periodize h₂ x := by
  induction x using Quotient.inductionOn' with
  | h t =>
    change periodize _ (QuotientAddGroup.mk t) =
      periodize h₁ (QuotientAddGroup.mk t) + periodize h₂ (QuotientAddGroup.mk t)
    rw [periodize_mk (h1.add h2), periodize_mk h1, periodize_mk h2]
    exact (summable_of_boundedCompactSupp h1.2 t).tsum_add
      (summable_of_boundedCompactSupp h2.2 t)

private lemma periodize_smul {h : FAlg → ℂ} (hh : BoundedCompactSupp h) (c : ℂ) (x : FZ) :
    periodize (fun t ↦ c * h t) x = c * periodize h x := by
  induction x using Quotient.inductionOn' with
  | h t =>
    change periodize _ (QuotientAddGroup.mk t) = c * periodize h (QuotientAddGroup.mk t)
    rw [periodize_mk (hh.smul c), periodize_mk hh, tsum_mul_left]

lemma lineInt_add {h₁ h₂ : FAlg → ℂ}
    (h1 : BoundedCompactSupp h₁) (h2 : BoundedCompactSupp h₂) :
    lineInt (fun t ↦ h₁ t + h₂ t) = lineInt h₁ + lineInt h₂ := by
  obtain ⟨M₁, hM₁⟩ := periodize_bounded h1
  obtain ⟨M₂, hM₂⟩ := periodize_bounded h2
  have h1_re : ∀ x, |(periodize h₁ x).re| ≤ M₁ := fun x ↦ (Complex.abs_re_le_norm _).trans (hM₁ x)
  have h2_re : ∀ x, |(periodize h₂ x).re| ≤ M₂ := fun x ↦ (Complex.abs_re_le_norm _).trans (hM₂ x)
  have h1_im : ∀ x, |(periodize h₁ x).im| ≤ M₁ := fun x ↦ (Complex.abs_im_le_norm _).trans (hM₁ x)
  have h2_im : ∀ x, |(periodize h₂ x).im| ≤ M₂ := fun x ↦ (Complex.abs_im_le_norm _).trans (hM₂ x)
  apply Complex.ext
  · simp only [lineInt, periodize_add h1 h2, Complex.add_re]
    exact meanFZ_add h1_re h2_re
  · simp only [lineInt, periodize_add h1 h2, Complex.add_im]
    exact meanFZ_add h1_im h2_im

lemma lineInt_smul (c : ℂ) {h : FAlg → ℂ} (hh : BoundedCompactSupp h) :
    lineInt (fun t ↦ c * h t) = c * lineInt h := by
  obtain ⟨M, hM⟩ := periodize_bounded hh
  have h_re : ∀ x, |(periodize h x).re| ≤ M := fun x ↦ (Complex.abs_re_le_norm _).trans (hM x)
  have h_im : ∀ x, |(periodize h x).im| ≤ M := fun x ↦ (Complex.abs_im_le_norm _).trans (hM x)
  have hc_re : ∀ x, |c.re * (periodize h x).re| ≤ |c.re| * M := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_re x) (abs_nonneg _)
  have hc_im : ∀ x, |(-c.im) * (periodize h x).im| ≤ |c.im| * M := fun x ↦ by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (h_im x) (abs_nonneg _)
  have hc_re2 : ∀ x, |c.re * (periodize h x).im| ≤ |c.re| * M := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_im x) (abs_nonneg _)
  have hc_im2 : ∀ x, |c.im * (periodize h x).re| ≤ |c.im| * M := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_re x) (abs_nonneg _)
  apply Complex.ext
  · simp only [lineInt, periodize_smul hh c, Complex.mul_re]
    have heq : (fun x ↦ c.re * (periodize h x).re - c.im * (periodize h x).im) =
        fun x ↦ c.re * (periodize h x).re + (-c.im) * (periodize h x).im := by
      ext x; ring
    rw [heq, meanFZ_add hc_re hc_im, meanFZ_smul c.re h_re, meanFZ_smul (-c.im) h_im]
    ring
  · simp only [lineInt, periodize_smul hh c, Complex.mul_im]
    rw [meanFZ_add hc_re2 hc_im2, meanFZ_smul c.re h_im, meanFZ_smul c.im h_re]

lemma lineInt_translate (s : FAlg) {h : FAlg → ℂ} (hh : BoundedCompactSupp h) :
    lineInt (fun t ↦ h (t + s)) = lineInt h := by
  obtain ⟨M, hM⟩ := periodize_bounded hh
  have heq : ∀ x : FZ, periodize (fun t ↦ h (t + s)) x =
      periodize h (x + QuotientAddGroup.mk s) := by
    intro x
    induction x using Quotient.inductionOn' with
    | h t =>
      change periodize _ (QuotientAddGroup.mk t) =
        periodize h (QuotientAddGroup.mk (t + s))
      rw [periodize_mk (hh.translate s), periodize_mk hh]
      congr 1; ext k; congr 1; ring
  have h_re : ∀ x, |(periodize h x).re| ≤ M := fun x ↦ (Complex.abs_re_le_norm _).trans (hM x)
  have h_im : ∀ x, |(periodize h x).im| ≤ M := fun x ↦ (Complex.abs_im_le_norm _).trans (hM x)
  apply Complex.ext
  · simp only [lineInt, heq]
    exact meanFZ_translate (QuotientAddGroup.mk s) h_re
  · simp only [lineInt, heq]
    exact meanFZ_translate (QuotientAddGroup.mk s) h_im

private lemma summable_re_of_bcs {h : FAlg → ℂ} (hh : BoundedCompactSupp h) (t : FAlg) :
    Summable (fun k : ℤ ↦ (h (t + k)).re) := by
  obtain ⟨R, hR⟩ := hh.2
  exact summable_of_boundedCompactSupp (E := ℝ) (h := fun u ↦ (h u).re)
    ⟨R, fun u hu ↦ by rw [hR u hu, Complex.zero_re]⟩ t

private lemma summable_norm_of_bcs {h : FAlg → ℂ} (hh : BoundedCompactSupp h) (t : FAlg) :
    Summable (fun k : ℤ ↦ ‖h (t + k)‖) := by
  obtain ⟨R, hR⟩ := hh.2
  exact summable_of_boundedCompactSupp (E := ℝ) (h := fun u ↦ ‖h u‖)
    ⟨R, fun u hu ↦ by rw [hR u hu, norm_zero]⟩ t

lemma lineInt_re_nonneg {h : FAlg → ℂ} (hh : BoundedCompactSupp h)
    (hnonneg : ∀ t, 0 ≤ (h t).re ∧ (h t).im = 0) :
    0 ≤ (lineInt h).re ∧ (lineInt h).im = 0 := by
  obtain ⟨M, hM⟩ := periodize_bounded hh
  have hp_nonneg : ∀ x : FZ, 0 ≤ (periodize h x).re ∧ (periodize h x).im = 0 := by
    intro x
    induction x using Quotient.inductionOn' with
    | h t =>
      change 0 ≤ (periodize h (QuotientAddGroup.mk t)).re ∧
        (periodize h (QuotientAddGroup.mk t)).im = 0
      rw [periodize_mk hh]
      have hs := summable_re_of_bcs hh t
      have hre : (∑' k : ℤ, h (t + k)) = ((∑' k : ℤ, (h (t + k)).re : ℝ) : ℂ) := by
        have h_eq : (fun k : ℤ ↦ h (t + k)) = fun k : ℤ ↦ ((h (t + k)).re : ℂ) := by
          ext k; exact Complex.ext rfl (hnonneg _).2
        rw [h_eq]
        exact (Complex.ofRealCLM.map_tsum hs).symm
      rw [hre]
      simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
      exact tsum_nonneg fun k ↦ (hnonneg _).1
  constructor
  · exact meanFZ_nonneg (fun x ↦ (Complex.abs_re_le_norm _).trans (hM x)) (fun x ↦ (hp_nonneg x).1)
  · have h0 : (fun x ↦ (periodize h x).im) = fun _ ↦ 0 := funext fun x ↦ (hp_nonneg x).2
    simp only [lineInt, h0]
    have ht := meanFZ_smul 0 (f := fun _ : FZ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ by norm_num)
    simpa using ht

lemma norm_lineInt_le {h₁ h₂ : FAlg → ℂ}
    (h1 : BoundedCompactSupp h₁) (h2 : BoundedCompactSupp h₂)
    (hle : ∀ t, ‖h₁ t‖ ≤ (h₂ t).re ∧ (h₂ t).im = 0) :
    ‖lineInt h₁‖ ≤ (lineInt h₂).re := by
  by_cases hz : lineInt h₁ = 0
  · rw [hz, norm_zero]
    exact (lineInt_re_nonneg h2 (fun t ↦ ⟨(norm_nonneg _).trans (hle t).1, (hle t).2⟩)).1
  let u : ℂ := star (lineInt h₁) / (‖lineInt h₁‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hz)]
  have hu_mul : u * lineInt h₁ = (‖lineInt h₁‖ : ℂ) := by
    have hmul : star (lineInt h₁) * lineInt h₁ = (‖lineInt h₁‖ ^ 2 : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    calc u * lineInt h₁ = (star (lineInt h₁) * lineInt h₁) / (‖lineInt h₁‖ : ℂ) := by ring
      _ = (‖lineInt h₁‖ ^ 2 : ℂ) / (‖lineInt h₁‖ : ℂ) := by rw [hmul]
      _ = (‖lineInt h₁‖ : ℂ) := by
          have hne : (‖lineInt h₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          field_simp [hne]
  have hre : ‖lineInt h₁‖ = (lineInt (fun t ↦ u * h₁ t)).re := by
    rw [lineInt_smul u h1, hu_mul, Complex.ofReal_re]
  rw [hre]
  have hdiff_nn : 0 ≤ (lineInt (fun t ↦ h₂ t + (-1) * (u * h₁ t))).re := by
    have hp_le : ∀ x : FZ, (periodize (fun t ↦ u * h₁ t) x).re ≤ (periodize h₂ x).re := by
      intro x
      induction x using Quotient.inductionOn' with
      | h t =>
        change (periodize (fun t ↦ u * h₁ t) (QuotientAddGroup.mk t)).re ≤
          (periodize h₂ (QuotientAddGroup.mk t)).re
        rw [periodize_mk (h1.smul u), periodize_mk h2]
        have hs1 := summable_norm_of_bcs (h1.smul u) t
        have hs2 := summable_re_of_bcs h2 t
        have h_le1 : (∑' k : ℤ, u * h₁ (t + k)).re ≤ ‖∑' k : ℤ, u * h₁ (t + k)‖ :=
          Complex.re_le_norm _
        have h_le2 : ‖∑' k : ℤ, u * h₁ (t + k)‖ ≤ ∑' k : ℤ, ‖u * h₁ (t + k)‖ :=
          norm_tsum_le_tsum_norm hs1
        have h_eq2 : (∑' k : ℤ, h₂ (t + k)).re = ∑' k : ℤ, (h₂ (t + k)).re := by
          have h_eq : (fun k : ℤ ↦ h₂ (t + k)) = fun k : ℤ ↦ ((h₂ (t + k)).re : ℂ) := by
            ext k; exact Complex.ext rfl (hle _).2
          have h_tsum : (∑' k : ℤ, ((h₂ (t + k)).re : ℂ)) =
              ((∑' k : ℤ, (h₂ (t + k)).re : ℝ) : ℂ) := (Complex.ofRealCLM.map_tsum hs2).symm
          rw [h_eq, h_tsum, Complex.ofReal_re]
        have h_le3 : (∑' k : ℤ, ‖u * h₁ (t + k)‖) ≤ (∑' k : ℤ, h₂ (t + k)).re := by
          rw [h_eq2]
          exact hs1.tsum_le_tsum (fun k ↦ by rw [norm_mul, hu_norm, one_mul]; exact (hle _).1) hs2
        exact h_le1.trans (h_le2.trans h_le3)
    have hdiff_p : ∀ x : FZ,
        0 ≤ (periodize (fun t ↦ h₂ t + (-1) * (u * h₁ t)) x).re := fun x ↦ by
      rw [periodize_add h2 ((h1.smul u).smul (-1)), periodize_smul (h1.smul u) (-1)]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
        Complex.one_im, neg_zero, zero_mul, sub_zero]
      linarith [hp_le x]
    obtain ⟨M', hM'⟩ := periodize_bounded (h2.add ((h1.smul u).smul (-1)))
    exact meanFZ_nonneg (fun x ↦ (Complex.abs_re_le_norm _).trans (hM' x)) hdiff_p
  rw [lineInt_add h2 ((h1.smul u).smul (-1)), lineInt_smul (-1) (h1.smul u)] at hdiff_nn
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
    Complex.one_im, neg_zero, zero_mul, sub_zero] at hdiff_nn
  linarith

private noncomputable def meanFZ_C (f : FZ → ℂ) : ℂ :=
  ⟨meanFZ (fun x ↦ (f x).re), meanFZ (fun x ↦ (f x).im)⟩

private lemma meanFZ_C_add {f₁ f₂ : FZ → ℂ} {M₁ M₂ : ℝ}
    (h1 : ∀ x, ‖f₁ x‖ ≤ M₁) (h2 : ∀ x, ‖f₂ x‖ ≤ M₂) :
    meanFZ_C (fun x ↦ f₁ x + f₂ x) = meanFZ_C f₁ + meanFZ_C f₂ := by
  apply Complex.ext
  · simp only [meanFZ_C, Complex.add_re]
    exact meanFZ_add (fun x ↦ (Complex.abs_re_le_norm _).trans (h1 x))
      (fun x ↦ (Complex.abs_re_le_norm _).trans (h2 x))
  · simp only [meanFZ_C, Complex.add_im]
    exact meanFZ_add (fun x ↦ (Complex.abs_im_le_norm _).trans (h1 x))
      (fun x ↦ (Complex.abs_im_le_norm _).trans (h2 x))

private lemma meanFZ_C_smul (c : ℂ) {f : FZ → ℂ} {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    meanFZ_C (fun x ↦ c * f x) = c * meanFZ_C f := by
  have h_re : ∀ x, |(f x).re| ≤ M := fun x ↦ (Complex.abs_re_le_norm _).trans (h x)
  have h_im : ∀ x, |(f x).im| ≤ M := fun x ↦ (Complex.abs_im_le_norm _).trans (h x)
  apply Complex.ext
  · simp only [meanFZ_C, Complex.mul_re]
    have heq : (fun x ↦ c.re * (f x).re - c.im * (f x).im) =
        fun x ↦ c.re * (f x).re + (-c.im) * (f x).im := by ext x; ring
    rw [heq,
      meanFZ_add (fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_re x) (abs_nonneg _))
        (fun x ↦ by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (h_im x) (abs_nonneg _)),
      meanFZ_smul c.re h_re, meanFZ_smul (-c.im) h_im]
    ring
  · simp only [meanFZ_C, Complex.mul_im]
    rw [meanFZ_add
        (fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_im x) (abs_nonneg _))
        (fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_re x) (abs_nonneg _)),
      meanFZ_smul c.re h_im, meanFZ_smul c.im h_re]

private lemma norm_meanFZ_C_le {f : FZ → ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M) :
    ‖meanFZ_C f‖ ≤ √2 * M := by
  have hre : |meanFZ (fun x ↦ (f x).re)| ≤ M :=
    meanFZ_abs_le (fun x ↦ (Complex.abs_re_le_norm _).trans (h x))
  have him : |meanFZ (fun x ↦ (f x).im)| ≤ M :=
    meanFZ_abs_le (fun x ↦ (Complex.abs_im_le_norm _).trans (h x))
  have hsq : ‖meanFZ_C f‖ ^ 2 ≤ (√2 * M) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [meanFZ_C]
    have h1 : meanFZ (fun x ↦ (f x).re) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hre]
    have h2 : meanFZ (fun x ↦ (f x).im) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp him]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hnn1 : 0 ≤ ‖meanFZ_C f‖ := norm_nonneg _
  have hnn2 : 0 ≤ √2 * M := mul_nonneg (Real.sqrt_nonneg 2) hM
  nlinarith

private lemma meanFZ_C_translate (s : FZ) {f : FZ → ℂ} {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    meanFZ_C (fun x ↦ f (x + s)) = meanFZ_C f := by
  apply Complex.ext
  · exact meanFZ_translate s (fun x ↦ (Complex.abs_re_le_norm _).trans (h x))
  · exact meanFZ_translate s (fun x ↦ (Complex.abs_im_le_norm _).trans (h x))

private lemma addCircle_mk_well_def (t₁ t₂ : FAlg)
    (ht : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : FAlg)) t₁ t₂) :
    (t₁ : AddCircle (1 : ℝ)) = (t₂ : AddCircle (1 : ℝ)) := by
  obtain ⟨m, rfl⟩ := quotient_eq_add_zmultiples ht
  rw [QuotientAddGroup.eq]
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨m, by simp⟩

private lemma meanFZ_C_fourier (n : ℤ) :
    meanFZ_C (fun x : FZ ↦ Quotient.liftOn x
      (fun t : FAlg ↦ (fourier n (t : AddCircle (1 : ℝ)) : ℂ))
      (fun t₁ t₂ ht ↦ by rw [addCircle_mk_well_def t₁ t₂ ht])) = if n = 0 then 1 else 0 := by
  let f : FZ → ℂ := fun x ↦ Quotient.liftOn x
    (fun t : FAlg ↦ (fourier n (t : AddCircle (1 : ℝ)) : ℂ))
    (fun t₁ t₂ ht ↦ by rw [addCircle_mk_well_def t₁ t₂ ht])
  change meanFZ_C f = _
  split_ifs with hn
  · subst hn
    have h1 : f = fun _ ↦ 1 := by
      ext x
      induction x using Quotient.inductionOn' with
      | h t =>
        change f (QuotientAddGroup.mk t) = 1
        simp [f]
    rw [h1]
    apply Complex.ext
    · simp [meanFZ_C, meanFZ_one]
    · simp only [meanFZ_C, Complex.one_im]
      have ht := meanFZ_smul 0 (f := fun _ : FZ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ by norm_num)
      simpa using ht
  · have hf_bd : ∀ x, ‖f x‖ ≤ 1 := by
      intro x
      induction x using Quotient.inductionOn' with
      | h t =>
        change ‖(fourier n (t : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 1
        simp [Complex.norm_exp]
    let q : ℚ := 1 / (2 * n)
    let s : FAlg := ⟨(q : ℝ), rat_mem_FAlg q⟩
    have htrans : (fun x ↦ f (x + QuotientAddGroup.mk s)) = fun x ↦ -f x := by
      ext x
      induction x using Quotient.inductionOn' with
      | h t =>
        change (fourier n ((t + s : FAlg) : AddCircle (1 : ℝ)) : ℂ) =
          -(fourier n (t : AddCircle (1 : ℝ)) : ℂ)
        simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
        have hmul : 2 * Real.pi * Complex.I * n * (((t + s : FAlg) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * n * (t : ℝ) + Real.pi * Complex.I := by
          simp only [s, q, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
            Rat.cast_ofNat, Rat.cast_intCast]
          have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
          push_cast
          field_simp [hnC]
        rw [hmul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
    have heq := meanFZ_C_translate (QuotientAddGroup.mk s) hf_bd
    rw [htrans, show (fun x ↦ -f x) = fun x ↦ (-1 : ℂ) * f x by ext x; ring,
      meanFZ_C_smul (-1) hf_bd] at heq
    have h2 : (2 : ℂ) * meanFZ_C f = 0 := by
      calc (2 : ℂ) * meanFZ_C f = meanFZ_C f - (-1 : ℂ) * meanFZ_C f := by ring
        _ = 0 := by rw [heq, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Lemma 2.5**: For `φ : ℝ → ℂ` continuous with compact support,
`lineInt (φ|_{FAlg}) = ∫ x, φ x`. -/
theorem lineInt_ofReal_continuous_compactSupport {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    lineInt (fun t : FAlg ↦ φ (t : ℝ)) = ∫ x : ℝ, φ x := by
  let K : Set ℝ := tsupport φ
  have hK_comp : IsCompact K := hφ_supp
  have hK_supp : Function.support φ ⊆ K := subset_tsupport φ
  obtain ⟨R₀, hR₀_sub⟩ := hK_comp.isBounded.subset_ball 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : K ⊆ Metric.ball 0 R := hR₀_sub.trans (Metric.ball_subset_ball (le_max_left _ _))
  have h_bd_supp : BoundedCompactSupp (fun t : FAlg ↦ φ (t : ℝ)) := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨⟨max C 0, fun t ↦ ?_⟩, ⟨R, fun t ht ↦ ?_⟩⟩
    · by_cases htR : |(t : ℝ)| ≤ R
      · exact (hC (t : ℝ) (abs_le.mp htR)).trans (le_max_left _ _)
      · have h0 : φ (t : ℝ) = 0 := by
          by_contra hne
          have hmem : (t : ℝ) ∈ Metric.ball 0 R := hR_sub (hK_supp hne)
          simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
          exact htR hmem.le
        dsimp only
        rw [h0, norm_zero]
        exact le_max_right _ _
    · by_contra hne
      have hmem : (t : ℝ) ∈ Metric.ball 0 R := hR_sub (hK_supp hne)
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith
  let Φ : AddCircle (1 : ℝ) → ℂ := fun x ↦ Quotient.liftOn x
    (fun x : ℝ ↦ ∑' k : ℤ, φ (x + k)) (by
      intro x y hxy
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) x y at hxy
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hxy
      obtain ⟨m, hm⟩ := hxy
      rw [zsmul_one] at hm
      have hx : y = x + m := eq_add_of_neg_add_eq hm.symm
      have heq : (fun k : ℤ ↦ φ (y + k)) = fun k : ℤ ↦ φ (x + (m + k : ℤ)) := by
        ext k; congr 1; rw [hx]; push_cast; ring
      rw [heq]
      exact ((Equiv.addLeft m).tsum_eq (fun k : ℤ ↦ φ (x + k))).symm)
  have hΦ_cont : Continuous Φ := by
    rw [continuous_coinduced_dom]
    let N : ℤ := ⌈R⌉ + 1
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    let S : Finset ℤ := Finset.Icc (-⌊x₀⌋ - N - 2) (-⌊x₀⌋ + N + 2)
    have h_eq : ∀ᶠ x in 𝓝 x₀, (∑' k : ℤ, φ (x + k)) = ∑ k ∈ S, φ (x + k) := by
      filter_upwards [Metric.ball_mem_nhds x₀ (zero_lt_one)] with x hx
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      have hmem : x + k ∈ Metric.ball 0 R := hR_sub (hK_supp hne)
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      simp only [Metric.mem_ball, Real.dist_eq] at hx
      have hfloor1 : (⌊x₀⌋ : ℝ) ≤ x₀ := Int.floor_le x₀
      have hfloor2 : x₀ < (⌊x₀⌋ : ℝ) + 1 := Int.lt_floor_add_one x₀
      have hN : R < (N : ℝ) := by
        have := Int.le_ceil R
        push_cast [N]; linarith
      have hk_bd : -(⌊x₀⌋ : ℝ) - N - 2 ≤ k ∧ (k : ℝ) ≤ -(⌊x₀⌋ : ℝ) + N + 2 := by
        rw [abs_lt] at hmem hx
        constructor <;> linarith
      apply hk
      simp only [S, Finset.mem_Icc]
      exact ⟨by exact_mod_cast hk_bd.1, by exact_mod_cast hk_bd.2⟩
    refine ContinuousAt.congr
      (continuous_finsetSum S fun k _ ↦ hφ.comp (continuous_id.add continuous_const)).continuousAt
      (h_eq.mono fun x hx ↦ hx.symm)
  let ΦC : C(AddCircle (1 : ℝ), ℂ) := ⟨Φ, hΦ_cont⟩
  let toF : C(AddCircle (1 : ℝ), ℂ) → (FZ → ℂ) := fun g x ↦
    Quotient.liftOn x (fun t : FAlg ↦ g (t : AddCircle (1 : ℝ)))
      (fun t₁ t₂ ht ↦ by rw [addCircle_mk_well_def t₁ t₂ ht])
  have hline_eq : lineInt (fun t : FAlg ↦ φ (t : ℝ)) = meanFZ_C (toF ΦC) := by
    have heq : periodize (fun t : FAlg ↦ φ (t : ℝ)) = toF ΦC := by
      ext x
      induction x using Quotient.inductionOn' with
      | h t =>
        change periodize _ (QuotientAddGroup.mk t) = toF ΦC (QuotientAddGroup.mk t)
        rw [periodize_mk h_bd_supp]
        rfl
    simp [lineInt, meanFZ_C, heq]
  rw [hline_eq]
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h_fourier_int : ∀ n : ℤ,
      meanFZ_C (toF (fourier n : C(AddCircle (1 : ℝ), ℂ))) =
        ∫ x : AddCircle (1 : ℝ), (fourier n x : ℂ) ∂AddCircle.haarAddCircle := by
    intro n
    rw [meanFZ_C_fourier n]
    split_ifs with hn
    · subst hn
      simp
    · exact (integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index hn zero_lt_one)).symm
  have h_span_eq : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      meanFZ_C (toF g) = ∫ x : AddCircle (1 : ℝ), g x ∂AddCircle.haarAddCircle := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨n, rfl⟩ := hu
      exact h_fourier_int n
    | zero =>
      simp only [ContinuousMap.coe_zero, Pi.zero_apply, integral_zero]
      have h0_f : toF 0 = fun _ ↦ 0 := by
        ext x
        induction x using Quotient.inductionOn' with
        | h t => rfl
      rw [h0_f]
      apply Complex.ext
      · simp only [meanFZ_C, Complex.zero_re]
        have ht := meanFZ_smul 0 (f := fun _ : FZ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ by norm_num)
        simpa using ht
      · simp only [meanFZ_C, Complex.zero_im]
        have ht := meanFZ_smul 0 (f := fun _ : FZ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ by norm_num)
        simpa using ht
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hg₁_bd : ∀ x, ‖toF g₁ x‖ ≤ ‖g₁‖ := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h t => exact g₁.norm_coe_le_norm (t : AddCircle (1 : ℝ))
      have hg₂_bd : ∀ x, ‖toF g₂ x‖ ≤ ‖g₂‖ := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h t => exact g₂.norm_coe_le_norm (t : AddCircle (1 : ℝ))
      have hadd_f : toF (g₁ + g₂) = fun x ↦ toF g₁ x + toF g₂ x := by
        ext x
        induction x using Quotient.inductionOn' with
        | h t => rfl
      rw [hadd_f, meanFZ_C_add hg₁_bd hg₂_bd, ih₁, ih₂]
      have hi1 : Integrable g₁ AddCircle.haarAddCircle :=
        g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable g₂ AddCircle.haarAddCircle :=
        g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (integral_add hi1 hi2).symm
    | smul c g _ ih =>
      have hg_bd : ∀ x, ‖toF g x‖ ≤ ‖g‖ := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h t => exact g.norm_coe_le_norm (t : AddCircle (1 : ℝ))
      have hsmul_f : toF (c • g) = fun x ↦ c * toF g x := by
        ext x
        induction x using Quotient.inductionOn' with
        | h t => rfl
      rw [hsmul_f, meanFZ_C_smul c hg_bd, ih]
      simp [integral_const_mul]
  have h_cont_mean : Continuous (fun g : C(AddCircle (1 : ℝ), ℂ) ↦ meanFZ_C (toF g)) := by
    rw [Metric.continuous_iff]
    intro g ε hε
    refine ⟨ε / 2, half_pos hε, fun g' hg' ↦ ?_⟩
    have hdiff_bd : ∀ x, ‖toF g' x - toF g x‖ ≤ dist g' g := fun x ↦ by
      induction x using Quotient.inductionOn' with
      | h t =>
        change ‖g' (t : AddCircle (1 : ℝ)) - g (t : AddCircle (1 : ℝ))‖ ≤ dist g' g
        simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g' - g) (t : AddCircle (1 : ℝ))
    have hg_bd : ∀ x, ‖toF g x‖ ≤ ‖g‖ := fun x ↦ by
      induction x using Quotient.inductionOn' with
      | h t => exact g.norm_coe_le_norm (t : AddCircle (1 : ℝ))
    have hg'_bd : ∀ x, ‖toF g' x‖ ≤ ‖g'‖ := fun x ↦ by
      induction x using Quotient.inductionOn' with
      | h t => exact g'.norm_coe_le_norm (t : AddCircle (1 : ℝ))
    have hsub : meanFZ_C (toF g') - meanFZ_C (toF g) =
        meanFZ_C (fun x ↦ toF g' x + (-1 : ℂ) * toF g x) := by
      rw [meanFZ_C_add hg'_bd (fun x ↦ by
        rw [norm_mul, norm_neg, norm_one, one_mul]; exact hg_bd x),
        meanFZ_C_smul (-1) hg_bd]
      ring
    rw [dist_eq_norm, hsub]
    have h_eq : (fun x ↦ toF g' x + (-1 : ℂ) * toF g x) = fun x ↦ toF g' x - toF g x := by
      ext x; ring
    rw [h_eq]
    calc ‖meanFZ_C (fun x ↦ toF g' x - toF g x)‖
        ≤ √2 * dist g' g := norm_meanFZ_C_le dist_nonneg hdiff_bd
      _ < √2 * (ε / 2) := mul_lt_mul_of_pos_left hg' (Real.sqrt_pos.mpr two_pos)
      _ ≤ 2 * (ε / 2) := by
          gcongr
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
      _ = ε := mul_div_cancel₀ ε two_ne_zero
  have h_cont_int : Continuous
      (fun g : C(AddCircle (1 : ℝ), ℂ) ↦
        ∫ x : AddCircle (1 : ℝ), g x ∂AddCircle.haarAddCircle) := by
    rw [Metric.continuous_iff]
    intro g ε hε
    refine ⟨ε, hε, fun g' hg' ↦ ?_⟩
    have hi1 : Integrable g' AddCircle.haarAddCircle :=
      g'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable g AddCircle.haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub hi1 hi2]
    calc ‖∫ x : AddCircle (1 : ℝ), (g' x - g x) ∂AddCircle.haarAddCircle‖
        ≤ ∫ x : AddCircle (1 : ℝ), ‖g' x - g x‖ ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (1 : ℝ), dist g' g ∂AddCircle.haarAddCircle := by
          refine integral_mono (hi1.sub hi2).norm (integrable_const _) fun x ↦ ?_
          simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g' - g) x
      _ = dist g' g := by simp
      _ < ε := hg'
  have h_all : meanFZ_C (toF ΦC) =
      ∫ x : AddCircle (1 : ℝ), ΦC x ∂AddCircle.haarAddCircle := by
    have hmem :
        ΦC ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      trivial
    exact (isClosed_eq h_cont_mean h_cont_int).closure_subset_iff.mpr h_span_eq hmem
  rw [h_all]
  have h_coeff := fourierCoeff_eq_intervalIntegral Φ 0 0
  have h_lhs : fourierCoeff Φ 0 = ∫ x : AddCircle (1 : ℝ), ΦC x ∂AddCircle.haarAddCircle := by
    simp [fourierCoeff, ΦC]
  have h_rhs : (1 / (1 : ℝ)) • ∫ x in (0 : ℝ)..0 + 1, @fourier 1 (-0) x • Φ x =
      ∫ x in (0 : ℝ)..1, ∑' k : ℤ, φ (x + k) := by
    simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, smul_eq_mul, one_mul]
    rfl
  rw [← h_lhs, h_coeff, h_rhs]
  let N : ℤ := ⌈R⌉ + 1
  let S : Finset ℤ := Finset.Icc (-N - 1) (N + 1)
  have h_eq_sum : ∀ x ∈ Set.Icc (0 : ℝ) 1, (∑' k : ℤ, φ (x + k)) = ∑ k ∈ S, φ (x + k) := by
    intro x hx
    refine tsum_eq_sum fun k hk ↦ ?_
    by_contra hne
    have hmem : x + k ∈ Metric.ball 0 R := hR_sub (hK_supp hne)
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    have hN : R < (N : ℝ) := by
      have := Int.le_ceil R
      push_cast [N]; linarith
    have hk_bd : -(N : ℝ) - 1 ≤ k ∧ (k : ℝ) ≤ (N : ℝ) + 1 := by
      rw [abs_lt] at hmem
      constructor <;> linarith [hx.1, hx.2]
    apply hk
    simp only [S, Finset.mem_Icc]
    exact ⟨by exact_mod_cast hk_bd.1, by exact_mod_cast hk_bd.2⟩
  have h_int_congr : (∫ x in (0 : ℝ)..1, ∑' k : ℤ, φ (x + k)) =
      ∫ x in (0 : ℝ)..1, ∑ k ∈ S, φ (x + k) :=
    intervalIntegral.integral_congr fun x hx ↦
      h_eq_sum x (by simpa [Set.uIcc_of_le zero_le_one] using hx)
  rw [h_int_congr]
  rw [intervalIntegral.integral_finsetSum (s := S) (f := fun k x ↦ φ (x + k)) fun k _ ↦
    (hφ.comp (continuous_id.add continuous_const)).intervalIntegrable _ _]
  have h_shift : ∀ k : ℤ, (∫ x in (0 : ℝ)..1, φ (x + k)) =
      ∫ x in (k : ℝ)..(k + 1 : ℝ), φ x := by
    intro k
    rw [intervalIntegral.integral_comp_add_right]
    simp [add_comm (1 : ℝ) (k : ℝ)]
  simp_rw [h_shift]
  have h_sum_split : (∑ k ∈ S, ∫ x in (k : ℝ)..(k + 1 : ℝ), φ x) =
      ∫ x in ((-N - 1 : ℤ) : ℝ)..((N + 2 : ℤ) : ℝ), φ x := by
    let a0 : ℤ := -N - 1
    let M : ℕ := (2 * N + 3).toNat
    have hM_eq : (M : ℤ) = 2 * N + 3 := by
      refine Int.toNat_of_nonneg ?_
      have : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg hR_pos.le
      omega
    have hS_eq : S = (Finset.range M).image (fun i : ℕ ↦ a0 + i) := by
      ext k
      simp only [S, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hk
        refine ⟨(k - a0).toNat, ?_, ?_⟩
        · omega
        · omega
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hS_eq, Finset.sum_image (fun i _ j _ hij ↦ by omega)]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun i : ℕ ↦ ((a0 + i : ℤ) : ℝ)) (n := M) (f := φ)
      fun i _ ↦ hφ.intervalIntegrable _ _
    have hadj_congr : (∑ i ∈ Finset.range M,
        ∫ x in ((a0 + i : ℤ) : ℝ)..((a0 + (i + 1 : ℕ) : ℤ) : ℝ), φ x) =
        ∑ i ∈ Finset.range M,
          ∫ x in (((a0 + i : ℤ) : ℝ))..(((a0 + i : ℤ) : ℝ) + 1), φ x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; push_cast; ring
    rw [← hadj_congr, hadj]
    congr 2
    · push_cast [a0]; ring
    · push_cast [a0]; omega
  rw [h_sum_split, intervalIntegral.integral_of_le (by
    have : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg hR_pos.le
    have : (-N - 1 : ℤ) ≤ N + 2 := by omega
    exact_mod_cast this)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  by_contra hne
  have hmem : x ∈ Metric.ball 0 R := hR_sub (hK_supp hne)
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  have hN : R < (N : ℝ) := by
    have := Int.le_ceil R
    push_cast [N]; linarith
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx1 | hx2
  · have : ((-N - 1 : ℤ) : ℝ) = -(N : ℝ) - 1 := by push_cast; ring
    rw [this] at hx1
    rw [abs_lt] at hmem
    linarith
  · have : ((N + 2 : ℤ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    rw [this] at hx2
    rw [abs_lt] at hmem
    linarith

/-! ### 4. Hilbert-space weak line integration and Lemma 2.6 -/

section Lemma26

private lemma norm_ψ (z : EAlg) (d : D) : ‖ψ z d‖ = 1 := by
  rw [ψ_apply]
  exact mem_sphere_zero_iff_norm.mp (d z).2

private lemma mulPsi_memLp {ν : Measure D} (z : EAlg) (v : Lp ℂ 2 ν) :
    MeasureTheory.MemLp (fun d ↦ ψ z d * v d) 2 ν :=
  MeasureTheory.MemLp.mono' (MeasureTheory.Lp.memLp v).norm
    ((ψ z).continuous.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable v))
    (ae_of_all ν fun d ↦ by rw [norm_mul, norm_ψ, one_mul])

private noncomputable def mulPsi {ν : Measure D} (z : EAlg) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (mulPsi_memLp z v).toLp _
      map_add' := fun u v ↦ by
        ext1
        refine (MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z (u + v))).trans ?_
        filter_upwards [MeasureTheory.Lp.coeFn_add u v,
          MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z u),
          MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z v),
          MeasureTheory.Lp.coeFn_add ((mulPsi_memLp z u).toLp _)
            ((mulPsi_memLp z v).toLp _)] with d hd1 hd2 hd3 hd4
        simp only [Pi.add_apply] at hd1 hd4 ⊢
        rw [hd4, hd2, hd3, hd1, mul_add]
      map_smul' := fun c v ↦ by
        ext1
        refine (MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z (c • v))).trans ?_
        filter_upwards [MeasureTheory.Lp.coeFn_smul c v,
          MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z v),
          MeasureTheory.Lp.coeFn_smul c ((mulPsi_memLp z v).toLp _)] with d hd1 hd2 hd3
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hd1 hd3 ⊢
        rw [hd3, hd2, hd1]
        ring }
    1 fun v ↦ by
      rw [one_mul]
      simp only [MeasureTheory.Lp.norm_def,
        ENNReal.toReal_le_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)
          (MeasureTheory.Lp.eLpNorm_ne_top _)]
      refine MeasureTheory.eLpNorm_mono_ae (MeasureTheory.Lp.aestronglyMeasurable _) ?_
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z v)] with d hd
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hd, norm_mul, norm_ψ, one_mul]

private lemma mulPsi_ae {ν : Measure D} (z : EAlg) (v : Lp ℂ 2 ν) :
    (mulPsi z v : D → ℂ) =ᵐ[ν] fun d ↦ ψ z d * v d :=
  MeasureTheory.MemLp.coeFn_toLp (mulPsi_memLp z v)

private lemma mulPsi_add {ν : Measure D} (z₁ z₂ : EAlg) (v : Lp ℂ 2 ν) :
    mulPsi (z₁ + z₂) v = mulPsi z₁ (mulPsi z₂ v) := by
  ext1
  filter_upwards [mulPsi_ae (z₁ + z₂) v, mulPsi_ae z₁ (mulPsi z₂ v), mulPsi_ae z₂ v]
    with d h1 h2 h3
  rw [h1, h2, h3, ψ_add, ContinuousMap.coe_mul, Pi.mul_apply, mul_assoc]

private lemma mulPsi_zero {ν : Measure D} (v : Lp ℂ 2 ν) : mulPsi 0 v = v := by
  ext1
  filter_upwards [mulPsi_ae 0 v] with d hd
  rw [hd, ψ_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul]

private lemma inner_mulPsi_eq {ν : Measure D} (z : EAlg) (u v : Lp ℂ 2 ν) :
    ⟪mulPsi z u, mulPsi z v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulPsi_ae z u, mulPsi_ae z v] with d hu hv
  rw [hu, hv]
  simp only [inner]
  have h1 : ψ z d * star (ψ z d) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ψ]
    norm_num
  calc (ψ z d * v d) * star (ψ z d * u d)
      = (ψ z d * star (ψ z d)) * (v d * star (u d)) := by
          rw [star_mul]; ring
    _ = v d * star (u d) := by rw [h1, one_mul]

private lemma norm_mulPsi {ν : Measure D} (z : EAlg) (v : Lp ℂ 2 ν) :
    ‖mulPsi z v‖ = ‖v‖ := by
  have h : (‖mulPsi z v‖ ^ 2 : ℝ) = ‖v‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (mulPsi z v)
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [inner_mulPsi_eq] at h1
    exact_mod_cast h1.symm.trans h2
  nlinarith [norm_nonneg (mulPsi z v), norm_nonneg v]

private lemma inner_mulPsi_right {ν : Measure D} (z : EAlg) (u v : Lp ℂ 2 ν) :
    ⟪u, mulPsi z v⟫_ℂ = ⟪mulPsi (-z) u, v⟫_ℂ := by
  calc ⟪u, mulPsi z v⟫_ℂ
      = ⟪mulPsi (-z) u, mulPsi (-z) (mulPsi z v)⟫_ℂ := (inner_mulPsi_eq (-z) _ _).symm
    _ = ⟪mulPsi (-z) u, v⟫_ℂ := by rw [← mulPsi_add, neg_add_cancel, mulPsi_zero]

private lemma bcs_inner {ν : Measure D}
    {V : FAlg → Lp ℂ 2 ν} (hV : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ))) (u : Lp ℂ 2 ν) :
    BoundedCompactSupp (fun t ↦ ⟪V t, u⟫_ℂ) := by
  obtain ⟨⟨M, hM⟩, ⟨R, hR⟩⟩ := hV
  refine ⟨⟨M * ‖u‖, fun t ↦ ?_⟩, ⟨R, fun t ht ↦ ?_⟩⟩
  · calc ‖⟪V t, u⟫_ℂ‖ ≤ ‖V t‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_right (by simpa using hM t) (norm_nonneg u)
  · have h0 : ‖V t‖ = 0 := by
      have := congrArg Complex.re (hR t ht)
      simpa using this
    dsimp only
    rw [norm_eq_zero.mp h0, inner_zero_left]

private noncomputable def weakLineInt {ν : Measure D}
    {V : FAlg → Lp ℂ 2 ν} (hV : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ))) : Lp ℂ 2 ν :=
  let L : StrongDual ℂ (Lp ℂ 2 ν) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ lineInt (fun t ↦ ⟪V t, u⟫_ℂ)
        map_add' := fun u₁ u₂ ↦ by
          have h_eq : (fun t ↦ ⟪V t, u₁ + u₂⟫_ℂ) = fun t ↦ ⟪V t, u₁⟫_ℂ + ⟪V t, u₂⟫_ℂ := by
            ext t; exact inner_add_right _ _ _
          rw [h_eq, lineInt_add (bcs_inner hV u₁) (bcs_inner hV u₂)]
        map_smul' := fun c u ↦ by
          have h_eq : (fun t ↦ ⟪V t, c • u⟫_ℂ) = fun t ↦ c * ⟪V t, u⟫_ℂ := by
            ext t; exact inner_smul_right _ _ _
          rw [h_eq, lineInt_smul c (bcs_inner hV u), RingHom.id_apply, smul_eq_mul] }
      (lineInt (fun t ↦ (‖V t‖ : ℂ))).re fun u ↦ by
        have hle := norm_lineInt_le (bcs_inner hV u) (hV.smul (‖u‖ : ℂ)) fun t ↦ by
          refine ⟨?_, by simp⟩
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact (norm_inner_le_norm (V t) u).trans (by rw [mul_comm, Complex.ofReal_re])
        rw [lineInt_smul (‖u‖ : ℂ) hV, Complex.re_ofReal_mul, mul_comm] at hle
        exact hle
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm L

private lemma inner_weakLineInt {ν : Measure D}
    {V : FAlg → Lp ℂ 2 ν} (hV : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ))) (u : Lp ℂ 2 ν) :
    ⟪weakLineInt hV, u⟫_ℂ = lineInt (fun t ↦ ⟪V t, u⟫_ℂ) := by
  simp [weakLineInt]

private lemma norm_weakLineInt_le {ν : Measure D}
    {V : FAlg → Lp ℂ 2 ν} (hV : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ))) :
    ‖weakLineInt hV‖ ≤ (lineInt (fun t ↦ (‖V t‖ : ℂ))).re := by
  simp only [weakLineInt, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun u ↦ ?_
  · exact (lineInt_re_nonneg hV fun t ↦ ⟨by simp, by simp⟩).1
  · refine (norm_lineInt_le (bcs_inner hV u) (hV.smul (‖u‖ : ℂ)) fun t ↦ ?_).trans_eq ?_
    · refine ⟨?_, by simp⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact (norm_inner_le_norm _ _).trans (by rw [mul_comm, Complex.ofReal_re])
    · rw [lineInt_smul (‖u‖ : ℂ) hV, Complex.re_ofReal_mul, mul_comm]

private lemma mulPsi_weakLineInt {ν : Measure D} (z : EAlg)
    {V : FAlg → Lp ℂ 2 ν} (hV : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ))) :
    mulPsi z (weakLineInt hV) = weakLineInt (V := fun t ↦ mulPsi z (V t)) (by
      simpa [norm_mulPsi] using hV) := by
  refine ext_inner_right ℂ fun u ↦ ?_
  have hL : ⟪mulPsi z (weakLineInt hV), u⟫_ℂ = ⟪weakLineInt hV, mulPsi (-z) u⟫_ℂ := by
    have h := (inner_mulPsi_right (-z) (weakLineInt hV) u).symm
    rwa [neg_neg] at h
  rw [hL, inner_weakLineInt, inner_weakLineInt]
  congr 1; ext t
  have h := (inner_mulPsi_right (-z) (V t) u).symm
  rw [neg_neg] at h
  exact h.symm

private lemma weakLineInt_translate {ν : Measure D} (s : FAlg)
    {V : FAlg → Lp ℂ 2 ν} (hV : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ))) :
    weakLineInt (V := fun t ↦ V (t + s)) (hV.translate s) = weakLineInt hV := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [inner_weakLineInt, inner_weakLineInt]
  have h_tr := lineInt_translate s (bcs_inner hV u)
  simpa only using h_tr

private lemma weakLineInt_sub {ν : Measure D}
    {V₁ V₂ : FAlg → Lp ℂ 2 ν}
    (hV₁ : BoundedCompactSupp (fun t ↦ (‖V₁ t‖ : ℂ)))
    (hV₂ : BoundedCompactSupp (fun t ↦ (‖V₂ t‖ : ℂ))) :
    weakLineInt hV₁ - weakLineInt hV₂ =
      weakLineInt (V := fun t ↦ V₁ t - V₂ t) (by
        obtain ⟨⟨M₁, hM₁⟩, ⟨R₁, hR₁⟩⟩ := hV₁
        obtain ⟨⟨M₂, hM₂⟩, ⟨R₂, hR₂⟩⟩ := hV₂
        refine ⟨⟨M₁ + M₂, fun t ↦ ?_⟩, ⟨max R₁ R₂, fun t ht ↦ ?_⟩⟩
        · simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm]
          exact (norm_sub_le _ _).trans (add_le_add (by simpa using hM₁ t) (by simpa using hM₂ t))
        · have h1 : ‖V₁ t‖ = 0 := by
            simpa using congrArg Complex.re (hR₁ t (lt_of_le_of_lt (le_max_left _ _) ht))
          have h2 : ‖V₂ t‖ = 0 := by
            simpa using congrArg Complex.re (hR₂ t (lt_of_le_of_lt (le_max_right _ _) ht))
          dsimp only
          rw [norm_eq_zero.mp h1, norm_eq_zero.mp h2, sub_zero, norm_zero,
            Complex.ofReal_zero]) := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [inner_sub_left, inner_weakLineInt, inner_weakLineInt, inner_weakLineInt]
  have h1 := bcs_inner hV₁ u
  have h2 := bcs_inner hV₂ u
  have h_eq : (fun t ↦ ⟪V₁ t - V₂ t, u⟫_ℂ) =
      fun t ↦ ⟪V₁ t, u⟫_ℂ + (-1 : ℂ) * ⟪V₂ t, u⟫_ℂ := by
    ext t; simp [inner_sub_left]; ring
  rw [h_eq, lineInt_add h1 (h2.smul (-1)), lineInt_smul (-1) h2]
  ring

private noncomputable abbrev FChar :=
  {f : FAlg → Circle // f 0 = 1 ∧ ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂}

private lemma isClosed_fChar :
    IsClosed {f : FAlg → Circle | f 0 = 1 ∧ ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂} := by
  have heq : {f : FAlg → Circle | f 0 = 1 ∧ ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂} =
      {f : FAlg → Circle | f 0 = 1} ∩
        ⋂ (t₁ : FAlg) (t₂ : FAlg), {f : FAlg → Circle | f (t₁ + t₂) = f t₁ * f t₂} := by
    ext f; simp
  rw [heq]
  refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
  refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ ?_
  exact isClosed_eq (continuous_apply (t₁ + t₂))
    ((continuous_apply t₁).mul (continuous_apply t₂))

private noncomputable instance : CompactSpace FChar :=
  isCompact_iff_compactSpace.mp
    (isClosed_fChar.isCompact)

private noncomputable instance : MeasurableSpace FChar := borel FChar
private instance : BorelSpace FChar := ⟨rfl⟩

private noncomputable def fCharEval (t : FAlg) : C(FChar, ℂ) where
  toFun f := (f.1 t : ℂ)
  continuous_toFun :=
    continuous_subtype_val.comp ((continuous_apply t).comp continuous_subtype_val)

private noncomputable def fCharStarSubalgebra : StarSubalgebra ℂ C(FChar, ℂ) where
  carrier := (Submodule.span ℂ (Set.range fCharEval) : Set C(FChar, ℂ))
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span ⟨0, by
    ext f; simp [fCharEval, f.2.1]⟩
  mul_mem' := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t₁, rfl⟩ := hu
      induction hg using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨t₂, rfl⟩ := hv
        refine Submodule.subset_span ⟨t₁ + t₂, ?_⟩
        ext x
        simp [fCharEval, x.2.2 t₁ t₂, Circle.coe_mul]
      | zero => simp
      | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx
  algebraMap_mem' := fun c ↦ by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, by ext f; simp [fCharEval, f.2.1]⟩)
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, rfl⟩ := hu
      refine Submodule.subset_span ⟨-t, ?_⟩
      ext x
      have hinv : x.1 (-t) = (x.1 t)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← x.2.2 (-t) t, neg_add_cancel, x.2.1]
      have hstar : ((x.1 t : Circle) : ℂ)⁻¹ = star ((x.1 t : Circle) : ℂ) := by
        refine inv_eq_of_mul_eq_one_left ?_
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
      simp [fCharEval, hinv, Circle.coe_inv, hstar]
    | zero => simp
    | add x y _ _ ihx ihy => rw [star_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [star_smul]; exact Submodule.smul_mem _ (star c) ihx

private lemma fChar_measure_ext (μ₁ μ₂ : Measure FChar)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ t : FAlg, ∫ f, fCharEval t f ∂μ₁ = ∫ f, fCharEval t f ∂μ₂) : μ₁ = μ₂ := by
  have hint_alg : ∀ g ∈ fCharStarSubalgebra, ∫ f, g f ∂μ₁ = ∫ f, g f ∂μ₂ := by
    intro g hg
    have hg' : g ∈ Submodule.span ℂ (Set.range fCharEval) := hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, rfl⟩ := hu
      exact h t
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hg₁ : Integrable g₁ μ₁ := g₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg₂ : Integrable g₂ μ₁ := g₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg₁' : Integrable g₁ μ₂ := g₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg₂' : Integrable g₂ μ₂ := g₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      simp only [ContinuousMap.coe_add, Pi.add_apply]
      rw [integral_add hg₁ hg₂, integral_add hg₁' hg₂', ih₁, ih₂]
    | smul c g _ ih =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, ih]
  have hsep : fCharStarSubalgebra.SeparatesPoints := by
    intro f₁ f₂ hne
    have hex : ∃ t : FAlg, f₁.1 t ≠ f₂.1 t := by
      by_contra hall
      push Not at hall
      exact hne (Subtype.ext (funext hall))
    obtain ⟨t, ht⟩ := hex
    refine ⟨fCharEval t, ⟨fCharEval t, Submodule.subset_span (Set.mem_range_self t), rfl⟩, ?_⟩
    simpa [fCharEval] using Circle.coe_injective.ne ht
  have hclosure : fCharStarSubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      fCharStarSubalgebra hsep
  have hint_cont : ∀ g : C(FChar, ℂ), ∫ f, g f ∂μ₁ = ∫ f, g f ∂μ₂ := by
    intro g
    have hg : g ∈ closure (fCharStarSubalgebra : Set C(FChar, ℂ)) := by
      have : g ∈ (fCharStarSubalgebra.topologicalClosure : Set C(FChar, ℂ)) := by
        rw [hclosure]; trivial
      exact this
    have h_tendsto : ∀ (μ : Measure FChar) [IsFiniteMeasure μ],
        Continuous (fun g : C(FChar, ℂ) ↦ ∫ f, g f ∂μ) := by
      intro μ _
      rw [Metric.continuous_iff]
      intro g₀ ε hε
      let M : ℝ := (μ Set.univ).toReal + 1
      have hM : 0 < M := by positivity
      refine ⟨ε / M, div_pos hε hM, fun g' hg' ↦ ?_⟩
      have hsub : Integrable (fun f ↦ g' f - g₀ f) μ :=
        (g'.continuous.sub g₀.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hg₀_int : Integrable g₀ μ := g₀.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg'_int : Integrable g' μ := g'.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      rw [dist_eq_norm, ← integral_sub hg'_int hg₀_int]
      calc ‖∫ f, (g' f - g₀ f) ∂μ‖
          ≤ ∫ f, ‖g' f - g₀ f‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist g' g₀ ∂μ := by
            refine integral_mono hsub.norm (integrable_const _) fun f ↦ ?_
            simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g' - g₀) f
        _ = dist g' g₀ * (μ Set.univ).toReal := by
            simp [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ dist g' g₀ * M := mul_le_mul_of_nonneg_left (by simp [M]) dist_nonneg
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hg' hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    exact ((isClosed_eq (h_tendsto μ₁) (h_tendsto μ₂)).closure_subset_iff.mpr hint_alg) hg
  have hint_real : ∀ g : C(FChar, ℝ), ∫ f, g f ∂μ₁ = ∫ f, g f ∂μ₂ := by
    intro g
    let gC : C(FChar, ℂ) := ⟨fun f ↦ (g f : ℂ), continuous_ofReal.comp g.continuous⟩
    have hC := congrArg Complex.re (hint_cont gC)
    have hre : ∀ (μ : Measure FChar) [IsFiniteMeasure μ],
        (∫ f, gC f ∂μ).re = ∫ f, g f ∂μ := by
      intro μ _
      have hg_int : Integrable gC μ := gC.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      simpa [gC] using (Complex.reCLM.integral_comp_comm hg_int).symm
    rwa [hre μ₁, hre μ₂] at hC
  have hind : IsInducing (Subtype.val : FChar → FAlg → Circle) := IsInducing.subtypeVal
  have : CompactSpace FChar := by
    rw [← isCompact_univ_iff]
    have hclosed :
        IsClosed {f : FAlg → Circle | f 0 = 1 ∧ ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂} := by
      have h0 : IsClosed {f : FAlg → Circle | f 0 = 1} :=
        isClosed_eq (continuous_apply 0) continuous_const
      have hadd : IsClosed {f : FAlg → Circle | ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂} := by
        have : {f : FAlg → Circle | ∀ t₁ t₂ : FAlg, f (t₁ + t₂) = f t₁ * f t₂} =
            ⋂ t₁ : FAlg, ⋂ t₂ : FAlg,
              {f : FAlg → Circle | f (t₁ + t₂) = f t₁ * f t₂} := by
          ext f; simp
        rw [this]
        exact isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦
          isClosed_eq (continuous_apply (t₁ + t₂)) ((continuous_apply t₁).mul (continuous_apply t₂))
      exact h0.inter hadd
    rw [hind.isCompact_iff, Set.image_univ, Subtype.range_coe_subtype]
    exact hclosed.isCompact
  have : SecondCountableTopology FChar := hind.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace FChar :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable FChar
  refine Measure.ext_of_generateFrom_of_iUnion {s : Set FChar | IsClosed s} (fun _ ↦ Set.univ)
    borel_eq_generateFrom_isClosed isPiSystem_isClosed (Set.iUnion_const Set.univ)
    (fun _ ↦ isClosed_univ) (fun _ ↦ measure_ne_top μ₁ _) fun F hF ↦ ?_
  by_cases hFne : F.Nonempty
  · let m : MetricSpace FChar := TopologicalSpace.metrizableSpaceMetric FChar
    let infF : FChar → ℝ := fun f ↦ @Metric.infDist FChar m.toPseudoMetricSpace f F
    have hcont_infF : Continuous infF := @Metric.continuous_infDist_pt FChar m.toPseudoMetricSpace F
    let fn : ℕ → C(FChar, ℝ) := fun n ↦
      ⟨fun f ↦ max 0 (1 - (n : ℝ) * infF f),
        continuous_const.max (continuous_const.sub (continuous_const.mul hcont_infF))⟩
    have hbound : ∀ (μ : Measure FChar) (n : ℕ), ∀ᵐ f ∂μ, ‖fn n f‖ ≤ (1 : ℝ) := by
      intro μ n
      refine ae_of_all _ fun f ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact neg_one_lt_zero.le.trans (le_max_left 0 _)
      · apply max_le zero_le_one
        have hnn : 0 ≤ (n : ℝ) * infF f :=
          mul_nonneg (Nat.cast_nonneg n) (@Metric.infDist_nonneg FChar m.toPseudoMetricSpace F f)
        linarith
    have hlim : ∀ f, Tendsto (fun n ↦ fn n f) atTop (𝓝 (F.indicator 1 f)) := by
      intro f
      by_cases hf : f ∈ F
      · have hinf : infF f = 0 := @Metric.infDist_zero_of_mem FChar m.toPseudoMetricSpace F f hf
        simp only [fn, ContinuousMap.coe_mk, hinf, mul_zero, sub_zero, max_eq_right zero_le_one,
          Set.indicator_of_mem hf, Pi.one_apply]
        exact tendsto_const_nhds
      · have hF_m : @IsClosed FChar m.toUniformSpace.toTopologicalSpace F := hF
        have hpos : 0 < infF f := (hF_m.notMem_iff_infDist_pos hFne).mp hf
        simp only [Set.indicator_of_notMem hf]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / infF f)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : 1 ≤ (n : ℝ) * infF f := by
          have hn' : (1 / infF f) < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          exact (div_lt_iff₀ hpos).mp hn' |>.le
        simp [fn, max_eq_left (sub_nonpos.mpr hle)]
    have ht1 : Tendsto (fun n ↦ ∫ f, fn n f ∂μ₁) atTop (𝓝 (∫ f, F.indicator 1 f ∂μ₁)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (fn n).continuous.aestronglyMeasurable) (integrable_const 1) (hbound μ₁)
        (ae_of_all _ hlim)
    have ht2 : Tendsto (fun n ↦ ∫ f, fn n f ∂μ₂) atTop (𝓝 (∫ f, F.indicator 1 f ∂μ₂)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (fn n).continuous.aestronglyMeasurable) (integrable_const 1) (hbound μ₂)
        (ae_of_all _ hlim)
    have heq_fn : (fun n ↦ ∫ f, fn n f ∂μ₁) = (fun n ↦ ∫ f, fn n f ∂μ₂) :=
      funext fun n ↦ hint_real (fn n)
    rw [heq_fn] at ht1
    have hind : ∫ f, F.indicator 1 f ∂μ₁ = ∫ f, F.indicator 1 f ∂μ₂ := tendsto_nhds_unique ht1 ht2
    simp only [integral_indicator hF.measurableSet, Pi.one_apply, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def] at hind
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp hind
  · rw [Set.not_nonempty_iff_eq_empty.mp hFne]
    simp

private lemma eq_zero_of_tendsto_mulPsi {ν : Measure D} (hν : Wild ν) {a : EAlg} (ha : a ≠ 0)
    (v : Lp ℂ 2 ν)
    (hv : Tendsto (fun s : FAlg ↦ mulPsi (a * FAlg.toEAlg s) v) (𝓝 0) (𝓝 v)) :
    v = 0 := by
  have := hν.isProb
  let c₀ : FAlg → ℂ := fun t ↦ ⟪v, mulPsi (a * FAlg.toEAlg t) v⟫_ℂ
  have hc₀_uc : UniformContinuous c₀ := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    by_cases hv0 : v = 0
    · refine ⟨1, zero_lt_one, fun t₁ t₂ _ ↦ ?_⟩
      simp [c₀, hv0, hε]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hv' := (Metric.tendsto_nhds_nhds.mp hv) (ε / ‖v‖) (div_pos hε hv_pos)
    obtain ⟨δ, hδ, hδ_prop⟩ := hv'
    refine ⟨δ, hδ, fun t₁ t₂ ht ↦ ?_⟩
    have hdiff : c₀ t₁ - c₀ t₂ =
        ⟪v, mulPsi (a * FAlg.toEAlg t₂) (mulPsi (a * FAlg.toEAlg (t₁ - t₂)) v - v)⟫_ℂ := by
      simp only [c₀, ← inner_sub_right, map_sub, ← mulPsi_add]
      have harg : a * FAlg.toEAlg t₁ =
          a * FAlg.toEAlg t₂ + a * (FAlg.toEAlg t₁ - FAlg.toEAlg t₂) := by
        rw [mul_sub, add_sub_cancel]
      rw [harg]
    rw [dist_eq_norm, hdiff]
    calc ‖⟪v, mulPsi (a * FAlg.toEAlg t₂) (mulPsi (a * FAlg.toEAlg (t₁ - t₂)) v - v)⟫_ℂ‖
        ≤ ‖v‖ * ‖mulPsi (a * FAlg.toEAlg t₂) (mulPsi (a * FAlg.toEAlg (t₁ - t₂)) v - v)‖ :=
          norm_inner_le_norm _ _
      _ = ‖v‖ * ‖mulPsi (a * FAlg.toEAlg (t₁ - t₂)) v - v‖ := by rw [norm_mulPsi]
      _ < ‖v‖ * (ε / ‖v‖) := by
          refine mul_lt_mul_of_pos_left ?_ hv_pos
          have hdist : dist (t₁ - t₂) 0 < δ := by simpa [dist_eq_norm] using ht
          simpa [dist_eq_norm] using hδ_prop hdist
      _ = ε := mul_div_cancel₀ ε hv_pos.ne'
  let c : ℝ → ℂ := dense_FAlg.extend c₀
  have hc_cont : Continuous c := (dense_FAlg.uniformContinuous_extend hc₀_uc).continuous
  have hc_ext : ∀ t : FAlg, c (t : ℝ) = c₀ t := fun t ↦
    dense_FAlg.extend_eq hc₀_uc.continuous t
  have hc_pd : ∀ (s : Finset ℝ) (b : ℝ → ℂ),
      (∑ x ∈ s, ∑ y ∈ s, star (b x) * b y * c (y - x)).im = 0 ∧
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (b x) * b y * c (y - x)).re := by
    intro s b
    have hF_pd : ∀ (s₀ : Finset FAlg) (b₀ : FAlg → ℂ),
        (∑ x ∈ s₀, ∑ y ∈ s₀, star (b₀ x) * b₀ y * c₀ (y - x)).im = 0 ∧
        0 ≤ (∑ x ∈ s₀, ∑ y ∈ s₀, star (b₀ x) * b₀ y * c₀ (y - x)).re := by
      intro s₀ b₀
      have h_eq : (∑ x ∈ s₀, ∑ y ∈ s₀, star (b₀ x) * b₀ y * c₀ (y - x)) =
          ((‖∑ x ∈ s₀, b₀ x • mulPsi (a * FAlg.toEAlg x) v‖ ^ 2 : ℝ) : ℂ) := by
        let w := ∑ x ∈ s₀, b₀ x • mulPsi (a * FAlg.toEAlg x) v
        have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
          push_cast
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
        change _ = ((‖w‖ ^ 2 : ℝ) : ℂ)
        rw [h1]
        simp only [w, sum_inner]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]
        have h_in : ⟪mulPsi (a * FAlg.toEAlg x) v, mulPsi (a * FAlg.toEAlg y) v⟫_ℂ =
            c₀ (y - x) := by
          rw [← neg_neg (a * FAlg.toEAlg x), ← inner_mulPsi_right, ← mulPsi_add]
          have harg : -(a * FAlg.toEAlg x) + a * FAlg.toEAlg y =
              a * FAlg.toEAlg (y - x) := by
            rw [map_sub, mul_sub]; ring
          rw [harg]
        rw [h_in]
        simp only [starRingEnd_apply]
        ring
      rw [h_eq]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    have hseq_ex : ∀ (x : ℝ) (n : ℕ), ∃ t : FAlg, dist (t : ℝ) x < 1 / ((n : ℝ) + 1) := by
      intro x n
      have hcl : x ∈ closure (FAlg : Set ℝ) := by rw [dense_FAlg.closure_eq]; trivial
      obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨y, hy⟩, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩
    choose seq hseq_dist using hseq_ex
    have hseq : ∀ x : ℝ, Tendsto (fun n ↦ (seq x n : ℝ)) atTop (𝓝 x) := by
      intro x
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (hseq_dist x n).trans_le ?_⟩
      have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      exact le_trans (one_div_le_one_div_of_le (by positivity) hle) hN.le
    let S_n : ℕ → ℂ := fun n ↦
      ∑ x ∈ s, ∑ y ∈ s, star (b x) * b y * c ((seq y n : ℝ) - (seq x n : ℝ))
    have hS_lim : Tendsto S_n atTop
        (𝓝 (∑ x ∈ s, ∑ y ∈ s, star (b x) * b y * c (y - x))) := by
      refine tendsto_finsetSum s fun x _ ↦ tendsto_finsetSum s fun y _ ↦ ?_
      refine tendsto_const_nhds.mul ?_
      exact (hc_cont.tendsto (y - x)).comp ((hseq y).sub (hseq x))
    have hS_pd : ∀ n : ℕ, (S_n n).im = 0 ∧ 0 ≤ (S_n n).re := by
      intro n
      let s₀ : Finset FAlg := s.image (fun x ↦ seq x n)
      let b₀ : FAlg → ℂ := fun t ↦ ∑ x ∈ s with seq x n = t, b x
      have hsum_eq : S_n n = ∑ u ∈ s₀, ∑ w ∈ s₀, star (b₀ u) * b₀ w * c₀ (w - u) := by
        calc S_n n
            = ∑ x ∈ s, ∑ y ∈ s, star (b x) * b y * c₀ (seq y n - seq x n) := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← hc_ext (seq y n - seq x n)]
                rfl
          _ = ∑ x ∈ s, ∑ w ∈ s₀,
                ∑ y ∈ s with seq y n = w, star (b x) * b y * c₀ (w - seq x n) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun y ↦ seq y n)
                  (fun y hy ↦ Finset.mem_image_of_mem _ hy)]
                refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
                rw [(Finset.mem_filter.mp hy).2]
          _ = ∑ u ∈ s₀, ∑ x ∈ s with seq x n = u, ∑ w ∈ s₀,
                ∑ y ∈ s with seq y n = w, star (b x) * b y * c₀ (w - u) := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ seq x n)
                  (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
                refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                rw [(Finset.mem_filter.mp hx).2]
          _ = ∑ u ∈ s₀, ∑ w ∈ s₀, star (b₀ u) * b₀ w * c₀ (w - u) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                simp only [b₀, Finset.sum_mul, Finset.mul_sum, star_sum]
                rw [Finset.sum_comm]
      rw [hsum_eq]
      exact hF_pd s₀ b₀
    have him_closed : IsClosed {z : ℂ | z.im = 0} :=
      isClosed_eq Complex.continuous_im continuous_const
    have hre_closed : IsClosed {z : ℂ | 0 ≤ z.re} :=
      isClosed_le continuous_const Complex.continuous_re
    exact ⟨him_closed.mem_of_tendsto hS_lim (Eventually.of_forall fun n ↦ (hS_pd n).1),
      hre_closed.mem_of_tendsto hS_lim (Eventually.of_forall fun n ↦ (hS_pd n).2)⟩
  obtain ⟨μ, hμ_fin, _, hμ_cf⟩ := bochner_1d_of_im_zero hc_cont hc_pd
  let ι : ℝ → FChar := fun ω ↦
    ⟨fun t ↦ Circle.exp (ω * (t : ℝ)), by simp, fun t₁ t₂ ↦ by
      simp [mul_add, Circle.exp_add]⟩
  have hι_cont : Continuous ι :=
    Continuous.subtype_mk (continuous_pi fun t ↦
      Circle.exp.continuous.comp (continuous_id.mul continuous_const)) _
  let Ra : D → FChar := fun d ↦
    ⟨fun t ↦ d (a * FAlg.toEAlg t), by simp, fun t₁ t₂ ↦ by
      dsimp only
      rw [map_add, mul_add, AddChar.map_add_eq_mul]⟩
  have hRa_cont : Continuous Ra :=
    Continuous.subtype_mk (continuous_pi fun t ↦
      (continuous_apply (a * FAlg.toEAlg t)).comp isInducing_coeFn_D.continuous) _
  let ν_v : Measure D := ν.withDensity (fun d ↦ ENNReal.ofReal (‖v d‖ ^ 2))
  have hν_v_fin : IsFiniteMeasure ν_v := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hv_int : Integrable (fun d ↦ ‖v d‖ ^ 2) ν :=
      (MeasureTheory.Lp.memLp v).norm.integrable_sq
    have habs : ∀ x : ℝ, |x ^ 2| = x ^ 2 := fun x ↦ abs_of_nonneg (sq_nonneg x)
    simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, habs] using
      hv_int.hasFiniteIntegral
  let μ₁ : Measure FChar := Measure.map ι μ
  let μ₂ : Measure FChar := Measure.map Ra ν_v
  have hμ_eq : μ₁ = μ₂ := by
    refine fChar_measure_ext μ₁ μ₂ fun t ↦ ?_
    rw [integral_map hι_cont.aemeasurable (fCharEval t).continuous.aestronglyMeasurable,
      integral_map hRa_cont.aemeasurable (fCharEval t).continuous.aestronglyMeasurable]
    have hLHS : (∫ ω, fCharEval t (ι ω) ∂μ) = c (t : ℝ) := by
      rw [hμ_cf (t : ℝ)]
      congr 1; ext ω
      simp [fCharEval, ι, Circle.coe_exp, mul_comm (ω : ℝ) (t : ℝ), mul_comm _ Complex.I]
    have hRHS : (∫ d, fCharEval t (Ra d) ∂ν_v) = c (t : ℝ) := by
      rw [hc_ext t]
      have h_eq : (∫ d, fCharEval t (Ra d) ∂ν_v) =
          ∫ d, ((‖v d‖ ^ 2 : ℝ) : ℂ) * fCharEval t (Ra d) ∂ν := by
        rw [integral_withDensity_eq_integral_toReal_smul₀]
        · refine integral_congr_ae ?_
          filter_upwards with d
          rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
        · exact ((MeasureTheory.Lp.aestronglyMeasurable v).norm.pow 2).aemeasurable.ennreal_ofReal
        · filter_upwards with d; exact ENNReal.ofReal_lt_top
      rw [h_eq, show c₀ t = ⟪v, mulPsi (a * FAlg.toEAlg t) v⟫_ℂ from rfl,
        MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [mulPsi_ae (a * FAlg.toEAlg t) v] with d hd
      rw [hd]
      simp only [fCharEval, ContinuousMap.coe_mk, Ra, ψ_apply, inner]
      have hsq : ((‖v d‖ ^ 2 : ℝ) : ℂ) = v d * star (v d) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      ring
    exact hLHS.trans hRHS.symm
  have hrange_meas : MeasurableSet (Set.range ι) := by
    have h_eq : Set.range ι = ⋃ n : ℕ, ι '' Set.Icc (-(n : ℝ)) n := by
      ext f
      simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨ω, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_ge |ω|
        exact ⟨n, ω, abs_le.mp hn, rfl⟩
      · rintro ⟨n, ω, _, rfl⟩
        exact ⟨ω, rfl⟩
    rw [h_eq]
    exact MeasurableSet.iUnion fun n ↦
      ((isCompact_Icc.image hι_cont).isClosed).measurableSet
  have hpre_Ra : Ra ⁻¹' Set.range ι = lineCont a := by
    ext d
    simp only [Set.mem_preimage, Set.mem_range, lineCont_iff_exists_freq]
    constructor
    · rintro ⟨ω, hω⟩
      refine ⟨ω, fun t ↦ ?_⟩
      exact (congrArg (fun f : FChar ↦ f.1 t) hω).symm
    · rintro ⟨ω, hω⟩
      refine ⟨ω, Subtype.ext (funext fun t ↦ (hω t).symm)⟩
  have hν_v_univ : ν_v Set.univ = 0 := by
    calc ν_v Set.univ
        = μ₂ Set.univ := by rw [Measure.map_apply hRa_cont.measurable MeasurableSet.univ,
            Set.preimage_univ]
      _ = μ₁ Set.univ := by rw [hμ_eq]
      _ = μ Set.univ := by rw [Measure.map_apply hι_cont.measurable MeasurableSet.univ,
            Set.preimage_univ]
      _ = μ (ι ⁻¹' Set.range ι) := by rw [Set.preimage_range]
      _ = μ₁ (Set.range ι) := (Measure.map_apply hι_cont.measurable hrange_meas).symm
      _ = μ₂ (Set.range ι) := by rw [hμ_eq]
      _ = ν_v (Ra ⁻¹' Set.range ι) := Measure.map_apply hRa_cont.measurable hrange_meas
      _ = ν_v (lineCont a) := by rw [hpre_Ra]
      _ = 0 := by
        rw [withDensity_apply _ (measurableSet_lineCont a)]
        exact setLIntegral_measure_zero (lineCont a) _ (wild_lineCont_zero hν ha)
  have hv_sq : ∫ d, ‖v d‖ ^ 2 ∂ν = 0 := by
    have h0 : (∫⁻ d, ENNReal.ofReal (‖v d‖ ^ 2) ∂ν) = 0 := by
      simpa [ν_v, withDensity_apply _ MeasurableSet.univ] using hν_v_univ
    have hmeas : AEMeasurable (fun d ↦ ENNReal.ofReal (‖v d‖ ^ 2)) ν :=
      ((MeasureTheory.Lp.aestronglyMeasurable v).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [lintegral_eq_zero_iff' hmeas] at h0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with d hd
    have hnn : 0 ≤ ‖v d‖ ^ 2 := sq_nonneg _
    simpa [ENNReal.ofReal_eq_zero] using hd
  have hv_norm : ‖v‖ ^ 2 = 0 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [MeasureTheory.L2.inner_def] at h1
    have h2 : (∫ d, ⟪v d, v d⟫_ℂ ∂ν) = 0 := by
      have h_eq : (fun d ↦ ⟪v d, v d⟫_ℂ) = fun d ↦ ((‖v d‖ ^ 2 : ℝ) : ℂ) := by
        ext d
        simp only [inner]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h_eq, integral_complex_ofReal, hv_sq, Complex.ofReal_zero]
    rw [h2] at h1
    have h_eq_C : ((‖v‖ ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; exact h1.symm
    exact Complex.ofReal_eq_zero.mp h_eq_C
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm)

/-- **Lemma 2.6**: For a wild measure `ν`, `a ≠ 0`, and `φ ∈ Cc(ℝ)`,
`lineInt (fun t : FAlg ↦ φ (t : ℝ) * ∫ d : D, ψ (a * FAlg.toEAlg t) d ∂ν) = 0`. -/
theorem lineInt_mul_integral_psi_eq_zero {ν : Measure D} (hν : Wild ν) {a : EAlg} (ha : a ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    lineInt (fun t : FAlg ↦ φ (t : ℝ) * ∫ d : D, ψ (a * FAlg.toEAlg t) d ∂ν) = 0 := by
  have := hν.isProb
  let oneLp : Lp ℂ 2 ν := (MeasureTheory.memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have hone_ae : (oneLp : D → ℂ) =ᵐ[ν] fun _ ↦ (1 : ℂ) := MeasureTheory.MemLp.coeFn_toLp _
  have hone_norm : ‖oneLp‖ = 1 := by
    have h_eq : (‖oneLp‖ ^ 2 : ℂ) = ⟪oneLp, oneLp⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) oneLp).symm
    rw [MeasureTheory.L2.inner_def] at h_eq
    have h1 : (∫ d, ⟪oneLp d, oneLp d⟫_ℂ ∂ν) = 1 := by
      have h_ae : (fun d ↦ ⟪oneLp d, oneLp d⟫_ℂ) =ᵐ[ν] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hone_ae] with d hd
        simp [hd]
      rw [integral_congr_ae h_ae, integral_const, Measure.real_def, measure_univ]
      simp
    rw [h1] at h_eq
    have h_eq_C : ((‖oneLp‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; exact h_eq
    have hsq : ‖oneLp‖ ^ 2 = 1 := Complex.ofReal_injective h_eq_C
    nlinarith [norm_nonneg oneLp]
  obtain ⟨R₀, hR₀_sub⟩ := hφ_supp.isBounded.subset_ball 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : Function.support φ ⊆ Metric.ball 0 R :=
    (subset_tsupport φ).trans (hR₀_sub.trans (Metric.ball_subset_ball (le_max_left _ _)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hφ.continuousOn
  have hφ_bd : ∀ x : ℝ, ‖φ x‖ ≤ max C 0 := fun x ↦ by
    by_cases hx : |x| ≤ R
    · exact (hC x (abs_le.mp hx)).trans (le_max_left _ _)
    · have h0 : φ x = 0 := by
        by_contra hne
        have hmem := hR_sub hne
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
        exact hx hmem.le
      rw [h0, norm_zero]
      exact le_max_right _ _
  have hφ_supp_R : ∀ x : ℝ, R < |x| → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem := hR_sub hne
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith
  let V : FAlg → Lp ℂ 2 ν := fun t ↦
    (star (φ (t : ℝ))) • mulPsi ((-a) * FAlg.toEAlg t) oneLp
  have hV_bcs : BoundedCompactSupp (fun t ↦ (‖V t‖ : ℂ)) := by
    refine ⟨⟨max C 0, fun t ↦ ?_⟩, ⟨R, fun t ht ↦ ?_⟩⟩
    · simp only [V, Complex.norm_real, Real.norm_eq_abs, abs_norm, norm_smul, norm_mulPsi,
        hone_norm, mul_one, norm_star]
      exact hφ_bd (t : ℝ)
    · simp [V, hφ_supp_R (t : ℝ) ht]
  let Vφ : Lp ℂ 2 ν := weakLineInt hV_bcs
  have hVφ_tendsto : Tendsto (fun s : FAlg ↦ mulPsi ((-a) * FAlg.toEAlg s) Vφ) (𝓝 0) (𝓝 Vφ) := by
    have h_norm_le : ∀ s : FAlg, ‖mulPsi ((-a) * FAlg.toEAlg s) Vφ - Vφ‖ ≤
        ∫ x : ℝ, ‖φ (x - (s : ℝ)) - φ x‖ := by
      intro s
      let V_s : FAlg → Lp ℂ 2 ν := fun t ↦
        (star (φ ((t - s : FAlg) : ℝ))) • mulPsi ((-a) * FAlg.toEAlg t) oneLp
      have hV_s_bcs : BoundedCompactSupp (fun t ↦ (‖V_s t‖ : ℂ)) := by
        have h_eq : (fun t ↦ (‖V_s t‖ : ℂ)) = fun t ↦ (‖V (t + (-s))‖ : ℂ) := by
          ext t
          simp only [V_s, V, norm_smul, norm_mulPsi, hone_norm, mul_one, norm_star,
            sub_eq_add_neg]
        rw [h_eq]
        exact hV_bcs.translate (-s)
      have h_mul_eq : mulPsi ((-a) * FAlg.toEAlg s) Vφ = weakLineInt hV_s_bcs := by
        rw [mulPsi_weakLineInt]
        have h_eq_fn : (fun t ↦ mulPsi ((-a) * FAlg.toEAlg s) (V t)) =
            fun t ↦ V_s (t + s) := by
          ext t
          simp only [V, V_s, map_smul, ← mulPsi_add, add_sub_cancel_right]
          rw [show (-a) * FAlg.toEAlg s + (-a) * FAlg.toEAlg t =
            (-a) * FAlg.toEAlg (t + s) from by rw [map_add]; ring]
        have h1 : weakLineInt (V := fun t ↦ mulPsi ((-a) * FAlg.toEAlg s) (V t))
            (by simpa [norm_mulPsi] using hV_bcs) = weakLineInt (hV_s_bcs.translate s) := by
          congr 1
        rw [h1]
        exact weakLineInt_translate s hV_s_bcs
      rw [h_mul_eq, weakLineInt_sub]
      refine (norm_weakLineInt_le _).trans ?_
      have h_eq_fn : (fun t : FAlg ↦ (‖V_s t - V t‖ : ℂ)) =
          fun t : FAlg ↦ (‖φ ((t : ℝ) - (s : ℝ)) - φ (t : ℝ)‖ : ℂ) := by
        ext t
        simp only [V_s, V, ← sub_smul, norm_smul, norm_mulPsi, hone_norm, mul_one,
          ← star_sub, norm_star]
        rfl
      have h_line_eq : (lineInt (h := fun t : FAlg ↦ (‖V_s t - V t‖ : ℂ))).re =
          (lineInt (fun t : FAlg ↦ (‖φ ((t : ℝ) - (s : ℝ)) - φ (t : ℝ)‖ : ℂ))).re := by
        congr 2
      rw [h_line_eq]
      have h_cont_diff : Continuous (fun x : ℝ ↦ (‖φ (x - (s : ℝ)) - φ x‖ : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((hφ.comp (continuous_id.sub continuous_const)).sub hφ).norm
      have h_supp_diff : HasCompactSupport (fun x : ℝ ↦ (‖φ (x - (s : ℝ)) - φ x‖ : ℂ)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(R + |(s : ℝ)|)) (b := R + |(s : ℝ)|)) fun x hx ↦ ?_
        by_contra hx_not
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_not
        have hlt : R + |(s : ℝ)| < |x| := by
          rcases hx_not with h | h
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
          · exact lt_of_lt_of_le h (le_abs_self x)
        have h1 : φ (x - (s : ℝ)) = 0 :=
          hφ_supp_R _ (by have := abs_sub_abs_le_abs_sub x (s : ℝ); linarith)
        have h2 : φ x = 0 :=
          hφ_supp_R _ (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hlt)
        exact hx (by simp [h1, h2])
      rw [lineInt_ofReal_continuous_compactSupport h_cont_diff h_supp_diff,
        integral_complex_ofReal, Complex.ofReal_re]
    have h_int_tendsto : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖φ (x - y) - φ x‖) (𝓝 0) (𝓝 0) := by
      have h0_eq : (0 : ℝ) = ∫ x : ℝ, ‖φ (x - 0) - φ x‖ := by simp
      conv_rhs => rw [h0_eq]
      let g : ℝ → ℝ := (Metric.ball (0 : ℝ) (R + 1)).indicator (fun _ ↦ 2 * max C 0)
      have hg_int : Integrable g volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          measurableSet_ball
      refine tendsto_integral_filter_of_dominated_convergence g
        (Eventually.of_forall fun y ↦
          ((hφ.comp (continuous_id.sub continuous_const)).sub hφ).norm.aestronglyMeasurable)
        ?_ hg_int ?_
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
        refine ae_of_all _ fun x ↦ ?_
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        rw [Real.norm_eq_abs, abs_norm]
        by_cases hx : x ∈ Metric.ball (0 : ℝ) (R + 1)
        · dsimp only [g]
          rw [Set.indicator_of_mem hx]
          exact (norm_sub_le _ _).trans (by linarith [hφ_bd (x - y), hφ_bd x])
        · dsimp only [g]
          rw [Set.indicator_of_notMem hx]
          simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] at hx
          have h1 : φ (x - y) = 0 :=
            hφ_supp_R _ (by have := abs_sub_abs_le_abs_sub x y; linarith)
          have h2 : φ x = 0 := hφ_supp_R _ (by linarith)
          simp [h1, h2]
      · refine ae_of_all _ fun x ↦ ?_
        exact ((hφ.continuousAt.comp (continuousAt_const.sub continuousAt_id)).sub
          continuousAt_const).norm
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h_int_tendsto.comp continuous_subtype_val.continuousAt)
      (Eventually.of_forall fun s ↦ norm_nonneg _) (Eventually.of_forall h_norm_le)
  have hVφ_zero : Vφ = 0 := eq_zero_of_tendsto_mulPsi hν (neg_ne_zero.mpr ha) Vφ hVφ_tendsto
  have hinner0 : ⟪Vφ, oneLp⟫_ℂ = 0 := by rw [hVφ_zero, inner_zero_left]
  rw [inner_weakLineInt] at hinner0
  have heq : (fun t : FAlg ↦ ⟪V t, oneLp⟫_ℂ) =
      fun t : FAlg ↦ φ (t : ℝ) * ∫ d : D, ψ (a * FAlg.toEAlg t) d ∂ν := by
    ext t
    simp only [V, inner_smul_left, starRingEnd_apply, star_star]
    congr 1
    rw [neg_mul, ← inner_mulPsi_right (a * FAlg.toEAlg t) oneLp oneLp,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone_ae, mulPsi_ae (a * FAlg.toEAlg t) oneLp] with d hd1 hd2
    rw [hd2, hd1]
    simp
  rwa [heq] at hinner0

end Lemma26

end Erdos706.Ws38
