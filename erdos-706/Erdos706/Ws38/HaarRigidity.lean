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
public import Erdos706.Ws38.LineIntegration
public import Erdos706.Ws38.NumberFieldBases

/-!
# Radial Identities and Haar Rigidity for Erdős Problem 706

Implements Sections 4.1, 4.2, and 4.5 of Howe et al. (2026) for Erdős Problem 706:
1. Følner sequences on the countable abelian group `KAlg` and mean ergodicity for
   nonzero powers of `KAlg`-ergodic probability measures on `D`.
2. Interface `ErgodicFactorData` capturing a `Wild` ergodic measure `μ`, a
   `KAlg`-invariant factor σ-algebra `mY`, its wild conditional difference law `νY`,
   and the conditional multiple average convergence (Lemma 3.3).
3. Lemma 4.1: radiality of `m(z) = ∫ ψ_z dνY = ∫ ‖E[ψ_z | mY]‖² dμ`, subadditivity
   `wRad |A - B| ≤ wRad A + wRad B`, and the Følner average limit
   `Avg_{u ∈ Φ_N} mRad (2 r |Re u|) → mRad(r)²`.
4. Section 4.5 radial contradiction (`haar_rigidity_of_factor` and `eq_haar_of_factor`):
   combining Lemma 4.1, `NumberFieldBases.uniform_interval_bound`, and
   `LineIntegration.lineInt_mul_integral_psi_eq_zero` to conclude `∫ ψ_z dμ = 0`
   for all `z ≠ 0`, hence `μ` is Haar probability on `D`.
-/


@[expose] public section

open Complex MeasureTheory Filter Topology Real
open scoped ENNReal BigOperators Pointwise InnerProductSpace symmDiff

namespace Erdos706.Ws38

noncomputable local instance : DecidableEq KAlg := Classical.decEq _

/-! ### 1. Følner sequences on `KAlg` -/

/-- A Følner sequence on `KAlg`: nonempty finite subsets asymptotically invariant under
multiplication by every element of `KAlg`. -/
def IsFoelnerSeq (Φ : ℕ → Finset KAlg) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
    ∀ u : KAlg,
      Tendsto (fun N ↦ (((u • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card) atTop (𝓝 0)

lemma isFoelnerSeq_smul {Φ : ℕ → Finset KAlg} (hΦ : IsFoelnerSeq Φ) (g : ℕ → KAlg) :
    IsFoelnerSeq (fun N ↦ g N • Φ N) := by
  refine ⟨fun N ↦ (hΦ.1 N).smul_finset, fun u ↦ ?_⟩
  have heq : ∀ N,
      (((u • (g N • Φ N)) ∆ (g N • Φ N)).card : ℝ) / (g N • Φ N).card =
        (((u • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card := by
    intro N
    have hcomm : u • (g N • Φ N) = g N • (u • Φ N) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hcomm, ← Finset.smul_finset_symmDiff]
    simp [Finset.card_smul_finset]
  simpa only [heq] using hΦ.2 u

section FoelnerExistence

private noncomputable def enumKAlgSeq : ℕ → KAlg :=
  (exists_surjective_nat KAlg).choose

private lemma enumKAlgSeq_surjective : Function.Surjective enumKAlgSeq :=
  (exists_surjective_nat KAlg).choose_spec

private noncomputable def boxKAlgSeq (N M : ℕ) : Finset KAlg :=
  (Finset.univ : Finset (Fin N → Fin M)).image
    (fun a ↦ ∏ i : Fin N, enumKAlgSeq i.1 ^ (a i).1)

private lemma boxKAlgSeq_nonempty (N : ℕ) {M : ℕ} (hM : 0 < M) :
    (boxKAlgSeq N M).Nonempty := by
  refine ⟨∏ i : Fin N, enumKAlgSeq i.1 ^ (0 : ℕ), ?_⟩
  rw [boxKAlgSeq, Finset.mem_image]
  exact ⟨fun _ ↦ ⟨0, hM⟩, Finset.mem_univ _, rfl⟩

private lemma boxKAlgSeq_mono (N M : ℕ) : boxKAlgSeq N M ⊆ boxKAlgSeq N (M + 1) := by
  intro x hx
  rw [boxKAlgSeq, Finset.mem_image] at hx ⊢
  obtain ⟨a, _, rfl⟩ := hx
  exact ⟨fun i ↦ ⟨(a i).1, Nat.lt_succ_of_lt (a i).2⟩, Finset.mem_univ _, rfl⟩

private lemma smul_boxKAlgSeq_subset (N M : ℕ) (j : Fin N) :
    enumKAlgSeq j.1 • boxKAlgSeq N M ⊆ boxKAlgSeq N (M + 1) := by
  intro x hx
  rw [Finset.mem_smul_finset] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [boxKAlgSeq, Finset.mem_image] at hy
  obtain ⟨a, _, rfl⟩ := hy
  rw [boxKAlgSeq, Finset.mem_image]
  refine ⟨fun i ↦
    if i = j then ⟨(a j).1 + 1, Nat.succ_lt_succ (a j).2⟩
    else ⟨(a i).1, Nat.lt_succ_of_lt (a i).2⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  have h1 : (∏ i : Fin N, enumKAlgSeq i.1 ^ (if i = j then (a j).1 + 1 else (a i).1)) =
      enumKAlgSeq j.1 ^ ((a j).1 + 1) *
        ∏ i ∈ Finset.univ.erase j, enumKAlgSeq i.1 ^ (a i).1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
  have h2 : (∏ i : Fin N, enumKAlgSeq i.1 ^ (a i).1) =
      enumKAlgSeq j.1 ^ (a j).1 * ∏ i ∈ Finset.univ.erase j, enumKAlgSeq i.1 ^ (a i).1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [apply_ite Fin.val]
  rw [h1, h2, smul_eq_mul, ← mul_assoc, pow_succ']

private lemma boxKAlgSeq_card_le (N M : ℕ) : (boxKAlgSeq N M).card ≤ M ^ N := by
  calc (boxKAlgSeq N M).card
      ≤ (Finset.univ : Finset (Fin N → Fin M)).card := Finset.card_image_le
    _ = M ^ N := by simp

private lemma exists_good_boxKAlgSeq_size (N : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ((boxKAlgSeq N (M + 1)).card : ℝ) <
        (1 + 1 / (2 * ((N : ℝ) + 1))) * (boxKAlgSeq N M).card := by
  by_contra hno
  push Not at hno
  set ε : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hgrowth : ∀ k : ℕ, (1 + ε) ^ k ≤ ((boxKAlgSeq N (k + 1)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, zero_add]
      exact_mod_cast (boxKAlgSeq_nonempty N one_pos).card_pos
    | succ k ih =>
      have hstep := hno (k + 1) (Nat.succ_pos k)
      have h1 : (1 + ε) ^ (k + 1) = (1 + ε) * (1 + ε) ^ k := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans hstep
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ N) / (1 + ε) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt N (by linarith)
  have hlim_shift :
      Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ N) / (1 + ε) ^ (k + 1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hpos_bound : 0 < (1 + ε)⁻¹ := by positivity
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_shift (1 + ε)⁻¹ hpos_bound)
  specialize hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have hle : ((boxKAlgSeq N (k + 1)).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ N := by
    exact_mod_cast boxKAlgSeq_card_le N (k + 1)
  have h1 : (1 + ε) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ N := (hgrowth k).trans hle
  have h2 : ((k + 1 : ℕ) : ℝ) ^ N < (1 + ε) ^ k := by
    have hpow_pos : 0 < (1 + ε) ^ (k + 1) := by positivity
    have hlt := (div_lt_iff₀ hpow_pos).mp hk
    have hmul : (1 + ε)⁻¹ * (1 + ε) ^ (k + 1) = (1 + ε) ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
    linarith
  linarith

/-- There exists a Følner sequence on the countable abelian group `KAlg`. -/
theorem exists_foelnerSeq_KAlg : ∃ Φ : ℕ → Finset KAlg, IsFoelnerSeq Φ := by
  choose M hM_pos hM_bound using exists_good_boxKAlgSeq_size
  refine ⟨fun N ↦ boxKAlgSeq N (M N),
    fun N ↦ boxKAlgSeq_nonempty N (hM_pos N), fun u ↦ ?_⟩
  obtain ⟨j, rfl⟩ := enumKAlgSeq_surjective u
  have hbound : ∀ N : ℕ, j < N →
      (((enumKAlgSeq j • boxKAlgSeq N (M N)) ∆ (boxKAlgSeq N (M N))).card : ℝ) /
        (boxKAlgSeq N (M N)).card ≤ 1 / ((N : ℝ) + 1) := by
    intro N hN
    set A := enumKAlgSeq j • boxKAlgSeq N (M N)
    set B := boxKAlgSeq N (M N)
    set C := boxKAlgSeq N (M N + 1)
    have hBC : B ⊆ C := boxKAlgSeq_mono N (M N)
    have hAC : A ⊆ C := smul_boxKAlgSeq_subset N (M N) ⟨j, hN⟩
    have hcard_eq : A.card = B.card := Finset.card_smul_finset _ _
    have hsdiff_eq : (B \ A).card = (A \ B).card := by
      have h1 := Finset.card_sdiff_add_card_inter B A
      have h2 := Finset.card_sdiff_add_card_inter A B
      rw [Finset.inter_comm] at h1
      omega
    have hsymm_card : (A ∆ B).card = 2 * (A \ B).card := by
      rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
        hsdiff_eq]
      omega
    have hsdiff_sub : A \ B ⊆ C \ B := Finset.sdiff_subset_sdiff hAC (Finset.Subset.refl B)
    have hsdiff_le : (A \ B).card ≤ C.card - B.card := by
      calc (A \ B).card ≤ (C \ B).card := Finset.card_le_card hsdiff_sub
        _ = C.card - B.card := Finset.card_sdiff_of_subset hBC
    have hB_le_C : B.card ≤ C.card := Finset.card_le_card hBC
    have hB_pos : (0 : ℝ) < B.card := by
      exact_mod_cast (boxKAlgSeq_nonempty N (hM_pos N)).card_pos
    have hdiff_R : ((C.card - B.card : ℕ) : ℝ) <
        1 / (2 * ((N : ℝ) + 1)) * (B.card : ℝ) := by
      rw [Nat.cast_sub hB_le_C]
      have hb := hM_bound N
      change (C.card : ℝ) < (1 + 1 / (2 * ((N : ℝ) + 1))) * (B.card : ℝ) at hb
      linarith
    have hsymm_R : ((A ∆ B).card : ℝ) ≤ 2 * ((C.card - B.card : ℕ) : ℝ) := by
      rw [hsymm_card]
      exact_mod_cast Nat.mul_le_mul_left 2 hsdiff_le
    rw [div_le_iff₀ hB_pos]
    calc ((A ∆ B).card : ℝ)
        ≤ 2 * ((C.card - B.card : ℕ) : ℝ) := hsymm_R
      _ ≤ 2 * (1 / (2 * ((N : ℝ) + 1)) * (B.card : ℝ)) := by linarith
      _ = 1 / ((N : ℝ) + 1) * (B.card : ℝ) := by
          have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hN1]
  have hlim : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_ hlim
  exact eventually_atTop.mpr ⟨j + 1, fun N hN ↦ hbound N (by omega)⟩

end FoelnerExistence

/-! ### 2. Algebraic helpers for `FAlg`, `EAlg`, and `KAlg` -/

/-- `FAlg` is closed under square roots of nonnegative elements. -/
lemma sqrt_mem_FAlg {x : ℝ} (hx : x ∈ FAlg) (hx0 : 0 ≤ x) : Real.sqrt x ∈ FAlg := by
  let p : Polynomial EAlg := Polynomial.X ^ 2 - Polynomial.C (FAlg.toEAlg ⟨x, hx⟩)
  have hp_deg : p.degree ≠ 0 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial EAlg).degree = (2 : WithBot ℕ) :=
      Polynomial.degree_X_pow 2
    have h0 : (Polynomial.C (FAlg.toEAlg ⟨x, hx⟩)).degree ≤ 0 := Polynomial.degree_C_le
    have hlt : (Polynomial.C (FAlg.toEAlg ⟨x, hx⟩)).degree <
        (Polynomial.X ^ 2 : Polynomial EAlg).degree := by
      rw [h1]; exact lt_of_le_of_lt h0 (by decide)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt]
    rw [h1]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p hp_deg
  have hw_sq : w ^ 2 = FAlg.toEAlg ⟨x, hx⟩ := by simpa [p, sub_eq_zero] using hw
  have hwC : (w : ℂ) ^ 2 = ((Real.sqrt x : ℝ) : ℂ) ^ 2 := by
    have h1 : ((w ^ 2 : EAlg) : ℂ) = (x : ℂ) := congrArg Subtype.val hw_sq
    push_cast at h1
    rw [h1]
    exact_mod_cast (Real.sq_sqrt hx0).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwC with hpos | hneg
  · change ((Real.sqrt x : ℝ) : ℂ) ∈ EAlg
    rw [← hpos]
    exact w.2
  · change ((Real.sqrt x : ℝ) : ℂ) ∈ EAlg
    have hneg' : ((Real.sqrt x : ℝ) : ℂ) = -(w : ℂ) := by
      linear_combination hneg
    rw [hneg']
    exact EAlg.neg_mem w.2

/-- The Euclidean norm of every element of `EAlg` belongs to `FAlg`. -/
lemma norm_mem_FAlg (z : EAlg) : ‖(z : ℂ)‖ ∈ FAlg := by
  have hsq_mem : ‖(z : ℂ)‖ ^ 2 ∈ FAlg := by
    change ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ∈ EAlg
    have hmul : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) = (z : ℂ) * star (z : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    exact EAlg.mul_mem z.2 (star_mem_EAlg z.2)
  have hsqrt := sqrt_mem_FAlg hsq_mem (sq_nonneg _)
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Every `z : EAlg` factors as `u * ‖z‖` with `u ∈ KAlg`. -/
lemma exists_kAlg_mul_norm (z : EAlg) :
    ∃ u : KAlg, KAlg.toEAlg u * FAlg.toEAlg ⟨‖(z : ℂ)‖, norm_mem_FAlg z⟩ = z := by
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    subst hz
    ext1
    simp
  · have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr fun h ↦ hz (Subtype.ext h)
    let uC : ℂ := (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)
    have huC_norm : ‖uC‖ = 1 := by
      simp [uC, Complex.norm_real, div_self hnorm_pos.ne']
    have huC_mem : uC ∈ EAlg := EAlg.div_mem z.2 (norm_mem_FAlg z)
    let u : KAlg := ⟨⟨uC, mem_sphere_zero_iff_norm.mpr huC_norm⟩, huC_mem⟩
    refine ⟨u, ?_⟩
    ext1
    change uC * ((‖(z : ℂ)‖ : ℝ) : ℂ) = (z : ℂ)
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')

/-- For any `t ∈ FAlg ∩ [0, 1]`, there exists `v ∈ KAlg` with `(v : ℂ).re = t`. -/
lemma exists_kAlg_re_eq {t : ℝ} (ht : t ∈ FAlg) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ v : KAlg, (v : ℂ).re = t := by
  have h1t_mem : 1 - t ^ 2 ∈ FAlg := FAlg.sub_mem FAlg.one_mem (FAlg.pow_mem ht 2)
  have h1t_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
  let y : ℝ := Real.sqrt (1 - t ^ 2)
  have hy_mem : y ∈ FAlg := sqrt_mem_FAlg h1t_mem h1t_nn
  let vC : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  have hvC_norm : ‖vC‖ = 1 := by
    have hsq : ‖vC‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [vC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have hy2 : y * y = 1 - t ^ 2 := by
        simpa [y, sq] using Real.sq_sqrt h1t_nn
      nlinarith
    nlinarith [norm_nonneg vC]
  have hvC_mem : vC ∈ EAlg := EAlg.add_mem ht (EAlg.mul_mem hy_mem i_mem_EAlg)
  refine ⟨⟨⟨vC, mem_sphere_zero_iff_norm.mpr hvC_norm⟩, hvC_mem⟩, ?_⟩
  change vC.re = t
  simp [vC]

/-- The Section 4.2 algebraic identity (39):
`|A - B u²| = |-L + (A - B) u + L u²|` for `L² = A B` and `u ∈ KAlg`. -/
lemma norm_sub_mul_sq_eq {A B L : FAlg} (hL : (L : ℝ) ^ 2 = (A : ℝ) * (B : ℝ)) (u : KAlg) :
    ‖((FAlg.toEAlg A - FAlg.toEAlg B * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)‖ =
      ‖((-FAlg.toEAlg L + FAlg.toEAlg (A - B) * KAlg.toEAlg u +
        FAlg.toEAlg L * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)‖ := by
  have hnorm_u : ‖(u : ℂ)‖ = 1 := Circle.norm_coe (u : Circle)
  have hu_nsq : Complex.normSq (u : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm_u, one_pow]
  have hu_sq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hu_nsq
  set a : ℝ := (A : ℝ)
  set b : ℝ := (B : ℝ)
  set l : ℝ := (L : ℝ)
  set x : ℝ := (u : ℂ).re
  set y : ℝ := (u : ℂ).im
  have hcast1 : ((FAlg.toEAlg A - FAlg.toEAlg B * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ) =
      (u : ℂ) * (((a - b) * x : ℝ) - ((a + b) * y : ℝ) * Complex.I) := by
    have hlhs : ((FAlg.toEAlg A - FAlg.toEAlg B * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ) =
        (a : ℂ) - (b : ℂ) * ((u : ℂ) * (u : ℂ)) := by
      rw [Subfield.coe_sub, Subfield.coe_mul, FAlg.coe_toEAlg, FAlg.coe_toEAlg, sq,
        Subfield.coe_mul]
      rfl
    rw [hlhs]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, Complex.sub_im,
        Complex.mul_im, add_zero, zero_sub]
      dsimp only [x, y] at hu_sq ⊢
      linear_combination -a * hu_sq
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, Complex.sub_re,
        Complex.mul_re, add_zero, zero_sub]
      dsimp only [x, y]
      ring
  have hcast2 : ((-FAlg.toEAlg L + FAlg.toEAlg (A - B) * KAlg.toEAlg u +
      FAlg.toEAlg L * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ) =
      (u : ℂ) * (((a - b : ℝ) : ℂ) + ((2 * l * y : ℝ) : ℂ) * Complex.I) := by
    have hlhs : ((-FAlg.toEAlg L + FAlg.toEAlg (A - B) * KAlg.toEAlg u +
        FAlg.toEAlg L * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ) =
        -(l : ℂ) + (((a - b : ℝ) : ℂ)) * (u : ℂ) + (l : ℂ) * ((u : ℂ) * (u : ℂ)) := by
      rw [Subfield.coe_add, Subfield.coe_add, Subfield.coe_neg, Subfield.coe_mul,
        Subfield.coe_mul, FAlg.coe_toEAlg, FAlg.coe_toEAlg, Subfield.coe_sub, sq,
        Subfield.coe_mul]
      rfl
    rw [hlhs]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one,
        Complex.add_im, Complex.mul_im, add_zero]
      dsimp only [x, y] at hu_sq ⊢
      linear_combination l * hu_sq
    · simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one,
        Complex.add_re, Complex.mul_re, add_zero, neg_zero]
      dsimp only [x, y]
      ring
  have hnsq :
      Complex.normSq (((FAlg.toEAlg A - FAlg.toEAlg B * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)) =
      Complex.normSq (((-FAlg.toEAlg L + FAlg.toEAlg (A - B) * KAlg.toEAlg u +
        FAlg.toEAlg L * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)) := by
    rw [hcast1, hcast2, Complex.normSq_mul, Complex.normSq_mul, hu_nsq, one_mul, one_mul]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_sub]
    have hx2 : x ^ 2 = 1 - y ^ 2 := by linarith [hu_sq]
    have hl2 : l ^ 2 = a * b := hL
    nlinarith [hx2, hl2]
  have hsq_eq :
      ‖((FAlg.toEAlg A - FAlg.toEAlg B * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)‖ ^ 2 =
      ‖((-FAlg.toEAlg L + FAlg.toEAlg (A - B) * KAlg.toEAlg u +
        FAlg.toEAlg L * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, hnsq]
  nlinarith [norm_nonneg ((FAlg.toEAlg A - FAlg.toEAlg B * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ),
    norm_nonneg ((-FAlg.toEAlg L + FAlg.toEAlg (A - B) * KAlg.toEAlg u +
      FAlg.toEAlg L * (KAlg.toEAlg u) ^ 2 : EAlg) : ℂ)]

/-! ### 3. Mean ergodicity for nonzero powers on `L²(μ)` -/

section MeanErgodicity

private lemma measurePreserving_smul_of_wild {μ : Measure D} (hμ : Wild μ) (u : KAlg) :
    MeasurePreserving (fun d : D ↦ u • d) μ μ :=
  ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩

private noncomputable def koopmanU {μ : Measure D} (hμ : Wild μ) (u : KAlg) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := MeasureTheory.Lp.compMeasurePreserving (fun d : D ↦ u • d)
    (measurePreserving_smul_of_wild hμ u) f
  map_add' f g := (MeasureTheory.Lp.compMeasurePreserving (fun d : D ↦ u • d)
    (measurePreserving_smul_of_wild hμ u)).map_add f g
  map_smul' c f := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving (c • f)
        (measurePreserving_smul_of_wild hμ u),
      MeasureTheory.Lp.coeFn_smul c (MeasureTheory.Lp.compMeasurePreserving
        (fun d : D ↦ u • d) (measurePreserving_smul_of_wild hμ u) f),
      MeasureTheory.Lp.coeFn_compMeasurePreserving f (measurePreserving_smul_of_wild hμ u),
      (measurePreserving_smul_of_wild hμ u).quasiMeasurePreserving.ae_eq_comp
        (MeasureTheory.Lp.coeFn_smul c f)] with d h1 h2 h3 h4
    simp only [RingHom.id_apply, Function.comp_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h4, h2, h3]
  norm_map' f := MeasureTheory.Lp.norm_compMeasurePreserving f
    (measurePreserving_smul_of_wild hμ u)

private lemma koopmanU_ae {μ : Measure D} (hμ : Wild μ) (u : KAlg) (f : Lp ℂ 2 μ) :
    (koopmanU hμ u f : D → ℂ) =ᵐ[μ] fun d ↦ f (u • d) :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving f (measurePreserving_smul_of_wild hμ u)

private lemma koopmanU_one {μ : Measure D} (hμ : Wild μ) (f : Lp ℂ 2 μ) :
    koopmanU hμ 1 f = f := by
  apply MeasureTheory.Lp.ext
  filter_upwards [koopmanU_ae hμ 1 f] with d hd
  simpa using hd

private lemma koopmanU_mul {μ : Measure D} (hμ : Wild μ) (u v : KAlg) (f : Lp ℂ 2 μ) :
    koopmanU hμ (u * v) f = koopmanU hμ u (koopmanU hμ v f) := by
  apply MeasureTheory.Lp.ext
  have h1 := koopmanU_ae hμ (u * v) f
  have h2 := koopmanU_ae hμ u (koopmanU hμ v f)
  have h3 := (measurePreserving_smul_of_wild hμ u).quasiMeasurePreserving.ae_eq_comp
    (koopmanU_ae hμ v f)
  filter_upwards [h1, h2, h3] with d hd1 hd2 hd3
  rw [hd1, hd2]
  simp only [Function.comp_apply] at hd3
  rw [hd3, ← mul_smul, mul_comm]

private lemma inner_koopmanU_left {μ : Measure D} (hμ : Wild μ) (u : KAlg)
    (f g : Lp ℂ 2 μ) : ⟪koopmanU hμ u f, g⟫_ℂ = ⟪f, koopmanU hμ u⁻¹ g⟫_ℂ := by
  have h1 : ⟪koopmanU hμ u f, koopmanU hμ u (koopmanU hμ u⁻¹ g)⟫_ℂ =
      ⟪f, koopmanU hμ u⁻¹ g⟫_ℂ := (koopmanU hμ u).inner_map_map _ _
  rw [← koopmanU_mul, mul_inv_cancel, koopmanU_one] at h1
  exact h1

private lemma kAlg_zpow_surjective {q : ℤ} (hq : q ≠ 0) :
    Function.Surjective (fun u : KAlg ↦ u ^ q) := by
  intro w
  have hpos : 0 < q.natAbs := Int.natAbs_pos.mpr hq
  rcases lt_or_gt_of_ne hq with hneg | hgt
  · obtain ⟨v, hv⟩ := kAlg_divisible q.natAbs hpos w⁻¹
    refine ⟨v, ?_⟩
    have hq_eq : q = -(q.natAbs : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hneg.le
      omega
    dsimp only
    rw [hq_eq, zpow_neg, zpow_natCast, hv, inv_inv]
  · obtain ⟨v, hv⟩ := kAlg_divisible q.natAbs hpos w
    refine ⟨v, ?_⟩
    have hq_eq : q = (q.natAbs : ℤ) := (Int.natAbs_of_nonneg hgt.le).symm
    dsimp only
    rw [hq_eq, zpow_natCast, hv]

private lemma ae_eq_const_of_ergodic_real {μ : Measure D} [IsProbabilityMeasure μ]
    (herg : ∀ s : Set D, MeasurableSet s →
      (∀ u : KAlg, (fun d : D ↦ u • d) ⁻¹' s = s) → μ s = 0 ∨ μ s = 1)
    {g : D → ℝ} (hg_meas : Measurable g)
    (hg_inv : ∀ u : KAlg, ∀ᵐ d ∂μ, g (u • d) = g d) :
    ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c := by
  let A : Set D := ⋂ u : KAlg, {d : D | g (u • d) = g d}
  have hA_meas : MeasurableSet A := MeasurableSet.iInter fun u ↦
    measurableSet_eq_fun (hg_meas.comp (continuous_const_smul u).measurable) hg_meas
  have hA_ae : ∀ᵐ d ∂μ, d ∈ A := by
    rw [ae_iff]
    have hcompl : Aᶜ = ⋃ u : KAlg, {d : D | g (u • d) ≠ g d} := by
      ext d; simp [A]
    change μ Aᶜ = 0
    rw [hcompl]
    exact measure_iUnion_null fun u ↦ ae_iff.mp (hg_inv u)
  have hA_inv : ∀ u : KAlg, (fun d : D ↦ u • d) ⁻¹' A = A := by
    intro u
    ext d
    simp only [Set.mem_preimage, A, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h v
      have h1 := h (v * u⁻¹)
      have h2 := h u⁻¹
      simp only [mul_smul, inv_smul_smul] at h1 h2
      exact h1.trans h2.symm
    · intro h v
      have h1 := h (v * u)
      have h2 := h u
      simp only [mul_smul] at h1
      exact h1.trans h2.symm
  let S : ℝ → Set D := fun t ↦ A ∩ {d : D | g d ≤ t}
  have hS_meas : ∀ t : ℝ, MeasurableSet (S t) := fun t ↦
    hA_meas.inter (hg_meas measurableSet_Iic)
  have hS_inv : ∀ (t : ℝ) (u : KAlg), (fun d : D ↦ u • d) ⁻¹' (S t) = S t := by
    intro t u
    ext d
    simp only [Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have huA : u • d ∈ A ↔ d ∈ A := by
      have := congrArg (fun E : Set D ↦ d ∈ E) (hA_inv u)
      simpa using this
    rw [huA]
    constructor
    · rintro ⟨hdA, hle⟩
      have hgu : g (u • d) = g d := Set.mem_iInter.mp hdA u
      exact ⟨hdA, hgu ▸ hle⟩
    · rintro ⟨hdA, hle⟩
      have hgu : g (u • d) = g d := Set.mem_iInter.mp hdA u
      exact ⟨hdA, hgu.symm ▸ hle⟩
  have hS_zero_one : ∀ t : ℝ, μ (S t) = 0 ∨ μ (S t) = 1 := fun t ↦
    herg (S t) (hS_meas t) (hS_inv t)
  have hS_mono : Monotone S := fun s t hst d hd ↦ ⟨hd.1, hd.2.trans hst⟩
  let T : Set ℝ := {t : ℝ | μ (S t) = 1}
  have hT_ne : T.Nonempty := by
    have hunion : (⋃ n : ℕ, S n) = A := by
      ext d
      simp only [Set.mem_iUnion, S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hdA, _⟩; exact hdA
      · intro hdA
        obtain ⟨n, hn⟩ := exists_nat_ge (g d)
        exact ⟨n, hdA, hn⟩
    have htend : Tendsto (fun n : ℕ ↦ μ (S n)) atTop (𝓝 (μ (⋃ n : ℕ, S n))) :=
      tendsto_measure_iUnion_atTop (fun n m hnm ↦ hS_mono (Nat.cast_le.mpr hnm))
    have hμA : μ A = 1 := by
      have h0 : μ Aᶜ = 0 := ae_iff.mp hA_ae
      have := measure_add_measure_compl (μ := μ) hA_meas
      rw [h0, add_zero, measure_univ] at this
      exact this
    rw [hunion, hμA] at htend
    have hev : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0∞) < μ (S n) :=
      htend.eventually (lt_mem_nhds one_pos)
    obtain ⟨n, hn⟩ := hev.exists
    refine ⟨n, (hS_zero_one n).resolve_left hn.ne'⟩
  have hT_bdd : BddBelow T := by
    have hinter : (⋂ n : ℕ, S (-(n : ℝ))) = ∅ := by
      ext d
      simp only [Set.mem_iInter, S, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt (-g d)
      exact ⟨n, fun h ↦ by linarith [h.2]⟩
    have htend :
        Tendsto (fun n : ℕ ↦ μ (S (-(n : ℝ)))) atTop
          (𝓝 (μ (⋂ n : ℕ, S (-(n : ℝ))))) :=
      tendsto_measure_iInter_atTop (fun n ↦ (hS_meas _).nullMeasurableSet)
        (fun n m hnm ↦ hS_mono (by exact neg_le_neg (Nat.cast_le.mpr hnm)))
        ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at htend
    have hev : ∀ᶠ n : ℕ in atTop, μ (S (-(n : ℝ))) < 1 :=
      htend.eventually (gt_mem_nhds one_pos)
    obtain ⟨n, hn⟩ := hev.exists
    have h0 : μ (S (-(n : ℝ))) = 0 := (hS_zero_one _).resolve_right hn.ne
    refine ⟨-(n : ℝ), fun t ht ↦ ?_⟩
    by_contra hlt
    have hle : μ (S t) ≤ μ (S (-(n : ℝ))) := measure_mono (hS_mono (not_le.mp hlt).le)
    rw [ht, h0] at hle
    exact not_lt_of_ge hle one_pos
  let c : ℝ := sInf T
  have hle_c : ∀ᵐ d ∂μ, g d ≤ c := by
    have h1 : ∀ n : ℕ, ∀ᵐ d ∂μ, g d ≤ c + 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨t, htT, htc⟩ := Real.lt_sInf_add_pos hT_ne hpos_n
      have hμ1 : μ (S (c + 1 / ((n : ℝ) + 1))) = 1 := by
        refine le_antisymm
          (by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _)) ?_
        rw [← htT]
        exact measure_mono (hS_mono htc.le)
      have hcompl0 : μ (S (c + 1 / ((n : ℝ) + 1)))ᶜ = 0 := by
        have hsum := measure_add_measure_compl (μ := μ) (hS_meas (c + 1 / ((n : ℝ) + 1)))
        rw [hμ1, measure_univ] at hsum
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rwa [add_zero])
      rw [ae_iff]
      refine measure_mono_null (fun d hd ↦ ?_) hcompl0
      simp only [Set.mem_compl_iff, S, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and]
      intro _; exact hd
    filter_upwards [ae_all_iff.mpr h1] with d hd
    by_contra hgt
    have hpos : 0 < g d - c := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    linarith [hd n]
  have hge_c : ∀ᵐ d ∂μ, c ≤ g d := by
    have h1 : ∀ n : ℕ, ∀ᵐ d ∂μ, c - 1 / ((n : ℝ) + 1) < g d := by
      intro n
      have hlt : c - 1 / ((n : ℝ) + 1) < c := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hnotT : c - 1 / ((n : ℝ) + 1) ∉ T := fun hmem ↦
        not_le_of_gt hlt (csInf_le hT_bdd hmem)
      have h0 : μ (S (c - 1 / ((n : ℝ) + 1))) = 0 := (hS_zero_one _).resolve_right hnotT
      have hnotA : ∀ᵐ d ∂μ, d ∉ S (c - 1 / ((n : ℝ) + 1)) := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hA_ae, hnotA] with d hdA hdS
      by_contra hle
      exact hdS ⟨hdA, not_lt.mp hle⟩
    filter_upwards [ae_all_iff.mpr h1] with d hd
    by_contra hlt
    have hpos : 0 < c - g d := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    linarith [hd n]
  refine ⟨c, ?_⟩
  filter_upwards [hle_c, hge_c] with d h1 h2
  exact le_antisymm h1 h2

private lemma eq_const_of_koopmanU_inv {μ : Measure D} (hμ : Wild μ)
    (herg : ∀ s : Set D, MeasurableSet s →
      (∀ u : KAlg, (fun d : D ↦ u • d) ⁻¹' s = s) → μ s = 0 ∨ μ s = 1)
    {f : Lp ℂ 2 μ} (hf : ∀ u : KAlg, koopmanU hμ u f = f) :
    ∃ c : ℂ, (f : D → ℂ) =ᵐ[μ] fun _ ↦ c := by
  have := hμ.isProb
  let g : D → ℂ := (MeasureTheory.Lp.aestronglyMeasurable f).mk f
  have hfg : (f : D → ℂ) =ᵐ[μ] g := (MeasureTheory.Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_meas : Measurable g :=
    (MeasureTheory.Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hg_inv : ∀ u : KAlg, ∀ᵐ d ∂μ, g (u • d) = g d := by
    intro u
    have h1 : (koopmanU hμ u f : D → ℂ) =ᵐ[μ] (f : D → ℂ) := by rw [hf u]
    have h2 := koopmanU_ae hμ u f
    have h3 := (measurePreserving_smul_of_wild hμ u).quasiMeasurePreserving.ae_eq_comp hfg
    filter_upwards [h1, h2, h3, hfg] with d hd1 hd2 hd3 hd4
    have hfu : f (u • d) = f d := hd2.symm.trans hd1
    exact hd3.symm.trans (hfu.trans hd4)
  obtain ⟨c_re, hre⟩ := ae_eq_const_of_ergodic_real herg
    (Complex.continuous_re.measurable.comp hg_meas)
    (fun u ↦ by filter_upwards [hg_inv u] with d hd; exact congrArg Complex.re hd)
  obtain ⟨c_im, him⟩ := ae_eq_const_of_ergodic_real herg
    (Complex.continuous_im.measurable.comp hg_meas)
    (fun u ↦ by filter_upwards [hg_inv u] with d hd; exact congrArg Complex.im hd)
  refine ⟨⟨c_re, c_im⟩, ?_⟩
  filter_upwards [hfg, hre, him] with d hd1 hd2 hd3
  rw [hd1]
  exact Complex.ext hd2 hd3

private lemma tendsto_avg_koopmanU_pow {μ : Measure D} [IsProbabilityMeasure μ] (hμ : Wild μ)
    (herg : ∀ s : Set D, MeasurableSet s →
      (∀ u : KAlg, (fun d : D ↦ u • d) ⁻¹' s = s) → μ s = 0 ∨ μ s = 1)
    {q : ℤ} (hq : q ≠ 0) {Φ : ℕ → Finset KAlg} (hΦ : IsFoelnerSeq Φ)
    (f : Lp ℂ 2 μ) :
    Tendsto
      (fun N ↦ (((Φ N).card : ℂ)⁻¹) • ∑ u ∈ Φ N, koopmanU hμ (u ^ q) f)
      atTop
      (𝓝 ((MeasureTheory.memLp_const (∫ d, f d ∂μ)).toLp
        (fun _ ↦ ∫ d, f d ∂μ))) := by
  let avgOp : ℕ → Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := fun N ↦
    { toFun := fun g ↦ (((Φ N).card : ℂ)⁻¹) • ∑ u ∈ Φ N, koopmanU hμ (u ^ q) g
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply]
        rw [smul_comm]
        congr 1
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ map_smul _ _ _ }
  have havg_norm : ∀ N (g : Lp ℂ 2 μ), ‖avgOp N g‖ ≤ ‖g‖ := by
    intro N g
    dsimp only [avgOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hcard_pos : (0 : ℝ) < (Φ N).card := by exact_mod_cast (hΦ.1 N).card_pos
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc ((Φ N).card : ℝ)⁻¹ * ‖∑ u ∈ Φ N, koopmanU hμ (u ^ q) g‖
        ≤ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ‖koopmanU hμ (u ^ q) g‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((Φ N).card : ℝ)⁻¹ * ∑ _ ∈ Φ N, ‖g‖ := by
          congr 1; exact Finset.sum_congr rfl fun u _ ↦ (koopmanU hμ (u ^ q)).norm_map g
      _ = ‖g‖ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  let invSub : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {g : Lp ℂ 2 μ | ∀ u : KAlg, koopmanU hμ u g = g}
      add_mem' := fun {g₁ g₂} h₁ h₂ u ↦ by rw [map_add, h₁ u, h₂ u]
      zero_mem' := fun u ↦ map_zero _
      smul_mem' := fun c {g} hg u ↦ by rw [map_smul, hg u] }
  let cobSub : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ {w : Lp ℂ 2 μ | ∃ (h : KAlg) (g : Lp ℂ 2 μ),
      w = koopmanU hμ (h ^ q) g - g}
  have hcob_orth : cobSubᗮ = invSub := by
    ext g
    simp only [Submodule.mem_orthogonal, invSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hg u
      obtain ⟨h, hh⟩ := kAlg_zpow_surjective hq u⁻¹
      dsimp only at hh
      have hmem : koopmanU hμ (h ^ q) (koopmanU hμ u g - g) - (koopmanU hμ u g - g) ∈ cobSub :=
        Submodule.subset_span ⟨h, koopmanU hμ u g - g, rfl⟩
      have h0 := hg _ hmem
      rw [inner_sub_left, inner_koopmanU_left, hh, inv_inv, ← inner_sub_right] at h0
      have h0' : ⟪koopmanU hμ u g - g, koopmanU hμ u g - g⟫_ℂ = 0 := by
        simpa using h0
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0')
    · intro hg w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, k, rfl⟩ := hx
        rw [inner_sub_left, inner_koopmanU_left, hg _, sub_self]
      | zero => simp
      | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
  have hcob_cl_orth : cobSub.topologicalClosureᗮ = invSub := by
    rw [← hcob_orth]
    apply le_antisymm
    · exact Submodule.orthogonal_le cobSub.le_topologicalClosure
    · intro g hg w hw
      have hclosed : IsClosed {x : Lp ℂ 2 μ | ⟪x, g⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (cobSub : Set (Lp ℂ 2 μ)) ⊆ {x : Lp ℂ 2 μ | ⟪x, g⟫_ℂ = 0} :=
        fun x hx ↦ hg x hx
      exact closure_minimal hsub hclosed hw
  have hinv_orth : invSubᗮ = cobSub.topologicalClosure := by
    rw [← hcob_cl_orth]
    have : CompleteSpace cobSub.topologicalClosure :=
      cobSub.isClosed_topologicalClosure.completeSpace_coe
    exact Submodule.orthogonal_orthogonal cobSub.topologicalClosure
  have havg_gen : ∀ (h : KAlg) (g : Lp ℂ 2 μ),
      Tendsto (fun N ↦ avgOp N (koopmanU hμ (h ^ q) g - g)) atTop (𝓝 0) := by
    intro h g
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ N, ‖avgOp N (koopmanU hμ (h ^ q) g - g)‖ ≤
        ((((h • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card) * ‖g‖ := by
      intro N
      dsimp only [avgOp, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum_eq : ∑ u ∈ Φ N, koopmanU hμ (u ^ q) (koopmanU hμ (h ^ q) g - g) =
          ∑ v ∈ h • Φ N, koopmanU hμ (v ^ q) g -
            ∑ u ∈ Φ N, koopmanU hμ (u ^ q) g := by
        simp only [map_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.smul_finset_def, Finset.sum_image
          (fun a _ b _ hab ↦ mul_left_injective h (by simpa [smul_eq_mul] using hab))]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← koopmanU_mul, smul_eq_mul, mul_zpow, mul_comm (u ^ q) (h ^ q)]
      rw [hsum_eq, norm_smul, norm_inv, Complex.norm_natCast]
      have hdiff_eq :
          ∑ v ∈ h • Φ N, koopmanU hμ (v ^ q) g - ∑ u ∈ Φ N, koopmanU hμ (u ^ q) g =
          ∑ v ∈ (h • Φ N) \ (Φ N), koopmanU hμ (v ^ q) g -
            ∑ u ∈ (Φ N) \ (h • Φ N), koopmanU hμ (u ^ q) g := by
        have h1 : ∑ v ∈ (h • Φ N) \ (Φ N), koopmanU hμ (v ^ q) g +
            ∑ v ∈ (h • Φ N) ∩ (Φ N), koopmanU hμ (v ^ q) g =
            ∑ v ∈ h • Φ N, koopmanU hμ (v ^ q) g := by
          rw [← Finset.sum_union
            (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
            Finset.sdiff_union_inter]
        have h2 : ∑ u ∈ (Φ N) \ (h • Φ N), koopmanU hμ (u ^ q) g +
            ∑ u ∈ (Φ N) ∩ (h • Φ N), koopmanU hμ (u ^ q) g =
            ∑ u ∈ Φ N, koopmanU hμ (u ^ q) g := by
          rw [← Finset.sum_union
            (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
            Finset.sdiff_union_inter]
        rw [Finset.inter_comm] at h2
        rw [← h1, ← h2]
        abel
      have hnorm_diff :
          ‖∑ v ∈ h • Φ N, koopmanU hμ (v ^ q) g -
              ∑ u ∈ Φ N, koopmanU hμ (u ^ q) g‖ ≤
            (((h • Φ N) ∆ (Φ N)).card : ℝ) * ‖g‖ := by
        rw [hdiff_eq]
        calc ‖∑ v ∈ (h • Φ N) \ (Φ N), koopmanU hμ (v ^ q) g -
                ∑ u ∈ (Φ N) \ (h • Φ N), koopmanU hμ (u ^ q) g‖
            ≤ ‖∑ v ∈ (h • Φ N) \ (Φ N), koopmanU hμ (v ^ q) g‖ +
                ‖∑ u ∈ (Φ N) \ (h • Φ N), koopmanU hμ (u ^ q) g‖ := norm_sub_le _ _
          _ ≤ ∑ v ∈ (h • Φ N) \ (Φ N), ‖koopmanU hμ (v ^ q) g‖ +
                ∑ u ∈ (Φ N) \ (h • Φ N), ‖koopmanU hμ (u ^ q) g‖ :=
              add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
          _ = (((h • Φ N) \ (Φ N)).card : ℝ) * ‖g‖ +
                (((Φ N) \ (h • Φ N)).card : ℝ) * ‖g‖ := by
              simp [(koopmanU hμ _).norm_map]
          _ = (((h • Φ N) ∆ (Φ N)).card : ℝ) * ‖g‖ := by
              rw [symmDiff_def, Finset.sup_eq_union,
                Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add, add_mul]
      calc ((Φ N).card : ℝ)⁻¹ *
            ‖∑ v ∈ h • Φ N, koopmanU hμ (v ^ q) g -
              ∑ u ∈ Φ N, koopmanU hμ (u ^ q) g‖
          ≤ ((Φ N).card : ℝ)⁻¹ * ((((h • Φ N) ∆ (Φ N)).card : ℝ) * ‖g‖) :=
            mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
        _ = ((((h • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card) * ‖g‖ := by ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (by simpa using (hΦ.2 h).mul_const ‖g‖)
  have havg_cob : ∀ w ∈ cobSub, Tendsto (fun N ↦ avgOp N w) atTop (𝓝 0) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, g, rfl⟩ := hx
      exact havg_gen h g
    | zero => simp
    | add x y _ _ ihx ihy =>
      simpa only [map_add, add_zero] using ihx.add ihy
    | smul c x _ ihx =>
      simpa only [map_smul, smul_zero] using ihx.const_smul c
  have havg_cl : ∀ w ∈ cobSub.topologicalClosure,
      Tendsto (fun N ↦ avgOp N w) atTop (𝓝 0) := by
    intro w hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    change w ∈ closure (cobSub : Set (Lp ℂ 2 μ)) at hw
    obtain ⟨w₀, hw₀_mem, hw₀_dist⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ :=
      Metric.tendsto_atTop.mp (havg_cob w₀ hw₀_mem) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_zero_right]
    calc ‖avgOp N w‖ = ‖avgOp N (w - w₀) + avgOp N w₀‖ := by
          rw [← map_add, sub_add_cancel]
      _ ≤ ‖avgOp N (w - w₀)‖ + ‖avgOp N w₀‖ := norm_add_le _ _
      _ ≤ ‖w - w₀‖ + ‖avgOp N w₀‖ := add_le_add (havg_norm N _) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hw₀_dist)
          (by simpa [dist_zero_right] using hN₀ N hN)
      _ = ε := add_halves ε
  let c : ℂ := ∫ d, f d ∂μ
  let cLp : Lp ℂ 2 μ := (MeasureTheory.memLp_const c).toLp (fun _ ↦ c)
  have hcLp_ae : (cLp : D → ℂ) =ᵐ[μ] fun _ ↦ c := MeasureTheory.MemLp.coeFn_toLp _
  have hcLp_inv : ∀ u : KAlg, koopmanU hμ u cLp = cLp := by
    intro u
    apply MeasureTheory.Lp.ext
    have h1 := koopmanU_ae hμ u cLp
    have h2 := (measurePreserving_smul_of_wild hμ u).quasiMeasurePreserving.ae_eq_comp hcLp_ae
    filter_upwards [h1, h2, hcLp_ae] with d hd1 hd2 hd3
    rw [hd1, hd3]
    exact hd2
  have havg_cLp : ∀ N, avgOp N cLp = cLp := by
    intro N
    dsimp only [avgOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hcard_ne : ((Φ N).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hΦ.1 N).card_pos.ne'
    simp_rw [hcLp_inv]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  have hw_mem : f - cLp ∈ invSubᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨k, hk⟩ := eq_const_of_koopmanU_inv hμ herg hv
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun d ↦ ⟪v d, (f - cLp : Lp ℂ 2 μ) d⟫_ℂ) =ᵐ[μ]
        fun d ↦ star k * (f d - c) := by
      filter_upwards [hk, MeasureTheory.Lp.coeFn_sub f cLp, hcLp_ae] with d hvd hsub hcd
      rw [hvd, hsub, Pi.sub_apply, hcd]
      simp [inner, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul]
    have hf_int : Integrable (f : D → ℂ) μ := (MeasureTheory.Lp.memLp f).integrable one_le_two
    rw [integral_sub hf_int (integrable_const c), integral_const, Measure.real_def, measure_univ]
    simp [c]
  rw [hinv_orth] at hw_mem
  have hlim_sub := havg_cl (f - cLp) hw_mem
  have hrew : (fun N ↦ avgOp N f) = fun N ↦ cLp + avgOp N (f - cLp) := by
    ext N
    rw [map_sub, havg_cLp N, add_sub_cancel]
  change Tendsto (fun N ↦ avgOp N f) atTop (𝓝 cLp)
  rw [hrew]
  simpa using tendsto_const_nhds.add hlim_sub

private lemma tendsto_avg_integral_mul_smul_pow {μ : Measure D} (hμ : Wild μ)
    (herg : ∀ s : Set D, MeasurableSet s →
      (∀ u : KAlg, (fun d : D ↦ u • d) ⁻¹' s = s) → μ s = 0 ∨ μ s = 1)
    {q : ℤ} (hq : q ≠ 0) {Φ : ℕ → Finset KAlg} (hΦ : IsFoelnerSeq Φ)
    {a b : D → ℝ} (ha_meas : AEStronglyMeasurable a μ) (hb_meas : AEStronglyMeasurable b μ)
    {C : ℝ} (ha_bd : ∀ᵐ d ∂μ, ‖a d‖ ≤ C) (hb_bd : ∀ᵐ d ∂μ, ‖b d‖ ≤ C) :
    Tendsto
      (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ∫ d, a d * b (u ^ q • d) ∂μ)
      atTop
      (𝓝 ((∫ d, a d ∂μ) * (∫ d, b d ∂μ))) := by
  have := hμ.isProb
  let aC : D → ℂ := fun d ↦ (a d : ℂ)
  let bC : D → ℂ := fun d ↦ (b d : ℂ)
  have haC_mem : MemLp aC 2 μ :=
    MeasureTheory.MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable ha_meas) C
      (by filter_upwards [ha_bd] with d hd; simpa [aC] using hd)
  have hbC_mem : MemLp bC 2 μ :=
    MeasureTheory.MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hb_meas) C
      (by filter_upwards [hb_bd] with d hd; simpa [bC] using hd)
  let aLp : Lp ℂ 2 μ := haC_mem.toLp aC
  let bLp : Lp ℂ 2 μ := hbC_mem.toLp bC
  have haLp_ae : (aLp : D → ℂ) =ᵐ[μ] aC := haC_mem.coeFn_toLp
  have hbLp_ae : (bLp : D → ℂ) =ᵐ[μ] bC := hbC_mem.coeFn_toLp
  have hlim := tendsto_avg_koopmanU_pow hμ herg hq hΦ bLp
  have hinner_lim :=
    (Continuous.inner (𝕜 := ℂ) (continuous_const (y := aLp)) continuous_id).tendsto _
      |>.comp hlim
  have hinner_re := Complex.continuous_re.tendsto _ |>.comp hinner_lim
  have hLHS : ∀ N,
      (⟪aLp, (((Φ N).card : ℂ)⁻¹) • ∑ u ∈ Φ N, koopmanU hμ (u ^ q) bLp⟫_ℂ).re =
        ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ∫ d, a d * b (u ^ q • d) ∂μ := by
    intro N
    rw [inner_smul_right, inner_sum]
    have hterm : ∀ u : KAlg,
        ⟪aLp, koopmanU hμ (u ^ q) bLp⟫_ℂ =
          ((∫ d, a d * b (u ^ q • d) ∂μ : ℝ) : ℂ) := by
      intro u
      rw [MeasureTheory.L2.inner_def]
      have hcomp := (measurePreserving_smul_of_wild hμ (u ^ q)).quasiMeasurePreserving.ae_eq_comp
        hbLp_ae
      have hae : (fun d ↦ ⟪aLp d, (koopmanU hμ (u ^ q) bLp) d⟫_ℂ) =ᵐ[μ]
          fun d ↦ ((a d * b (u ^ q • d) : ℝ) : ℂ) := by
        filter_upwards [haLp_ae, koopmanU_ae hμ (u ^ q) bLp, hcomp] with d h1 h2 h3
        rw [h1, h2]
        simp only [Function.comp_apply] at h3
        rw [h3]
        simp [aC, bC, inner, mul_comm]
      rw [integral_congr_ae hae, integral_complex_ofReal]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum]
    have hinv : (((Φ N).card : ℂ)⁻¹) = ((((Φ N).card : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hRHS :
      (⟪aLp, (MeasureTheory.memLp_const (∫ d, bLp d ∂μ)).toLp
        (fun _ ↦ ∫ d, bLp d ∂μ)⟫_ℂ).re =
        (∫ d, a d ∂μ) * (∫ d, b d ∂μ) := by
    rw [MeasureTheory.L2.inner_def]
    have hc_eq : ∫ d, bLp d ∂μ = ((∫ d, b d ∂μ : ℝ) : ℂ) := by
      rw [integral_congr_ae hbLp_ae, integral_complex_ofReal]
    have hae : (fun d ↦ ⟪aLp d,
        ((MeasureTheory.memLp_const (p := 2) (μ := μ) (∫ d, bLp d ∂μ)).toLp
          (fun _ ↦ ∫ d, bLp d ∂μ)) d⟫_ℂ) =ᵐ[μ]
        fun d ↦ ((a d * ∫ x, b x ∂μ : ℝ) : ℂ) := by
      filter_upwards [haLp_ae, MeasureTheory.MemLp.coeFn_toLp
        (MeasureTheory.memLp_const (p := 2) (μ := μ) (∫ d, bLp d ∂μ))] with d h1 h2
      rw [h1, h2, hc_eq]
      simp [aC, inner, mul_comm]
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re, integral_mul_const]
  rw [← hRHS]
  exact hinner_re.congr fun N ↦ hLHS N

end MeanErgodicity

/-! ### 4. `ErgodicFactorData` interface and basic radial properties (Section 4.1) -/

/-- The Borel σ-algebra on `D`, used to avoid local-instance shadowing inside structures. -/
noncomputable abbrev borelSpaceD : MeasurableSpace D := inferInstance

/-- Helper abbreviation so `mY` does not shadow the ambient Borel σ-algebra on `D`. -/
abbrev CondDiffPsiProp (mY : MeasurableSpace D) [MeasurableSpace D]
    (μ νY : Measure D) : Prop :=
  ∀ z : EAlg, ∫ d, ψ z d ∂νY = ((∫ d, ‖μ[ψ z | mY] d‖ ^ 2 ∂μ : ℝ) : ℂ)

/-- Helper abbreviation so `mY` does not shadow the ambient Borel σ-algebra on `D`. -/
abbrev CondMultAvgProp (mY : MeasurableSpace D) [MeasurableSpace D]
    (μ : Measure D) : Prop :=
  ∀ (Φ : ℕ → Finset KAlg), IsFoelnerSeq Φ →
    ∀ (l : ℕ), l = 2 ∨ l = 3 →
    ∀ (v : Fin l → D → ℂ), (∀ j, Measurable (v j)) →
    (∀ j, ∃ C : ℝ, ∀ d, ‖v j d‖ ≤ C) →
    ∀ (n : Fin l → ℤ), Function.Injective n → (∀ j, n j ≠ 0) →
    Tendsto
      (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
        ∫ d, ‖μ[fun x ↦ ∏ j, v j ((u ^ n j)⁻¹ • x) | mY] d -
          ∏ j, μ[v j | mY] ((u ^ n j)⁻¹ • d)‖ ^ 2 ∂μ)
      atTop (𝓝 0)

/-- Interface for an ergodic wild `KAlg`-invariant measure `μ` on `D` equipped with a
`KAlg`-invariant factor σ-algebra `mY`, its wild conditional difference law `νY`, and
conditional multiple average convergence (Lemma 3.3). -/
structure ErgodicFactorData where
  μ : Measure D
  hμ : Wild μ
  ergodic : ∀ s : Set D, MeasurableSet s →
    (∀ u : KAlg, (fun d : D ↦ u • d) ⁻¹' s = s) → μ s = 0 ∨ μ s = 1
  νY : Measure D
  hνY : Wild νY
  mY : MeasurableSpace D
  hmY : mY ≤ borelSpaceD
  smul_mY : ∀ u : KAlg, @Measurable D D mY mY (fun d : D ↦ u • d)
  condDiff_psi : @CondDiffPsiProp mY borelSpaceD μ νY
  cond_mult_avg : @CondMultAvgProp mY borelSpaceD μ

namespace ErgodicFactorData

/-- The Fourier coefficient `m(z) = Re (∫ ψ_z dνY) = ∫ ‖E[ψ_z | mY]‖² dμ`. -/
noncomputable def m (E : ErgodicFactorData) (z : EAlg) : ℝ :=
  (∫ d, ψ z d ∂E.νY).re

/-- Radial version of `m` on `ℝ` (matching `m (FAlg.toEAlg t)` on `FAlg`). -/
noncomputable def mRad (E : ErgodicFactorData) (r : ℝ) : ℝ :=
  open Classical in
  if hr : r ∈ FAlg then E.m (FAlg.toEAlg ⟨r, hr⟩) else 0

/-- Extended-real negative log weight `wRad(r) = -log(mRad(r)) ∈ [0, ∞]`. -/
noncomputable def wRad (E : ErgodicFactorData) (r : ℝ) : ℝ≥0∞ :=
  if E.mRad r = 0 then ⊤ else ENNReal.ofReal (-Real.log (E.mRad r))

lemma m_eq_integral_sq (E : ErgodicFactorData) (z : EAlg) :
    E.m z = ∫ d, ‖E.μ[ψ z | E.mY] d‖ ^ 2 ∂E.μ := by
  rw [m, E.condDiff_psi z, Complex.ofReal_re]

lemma integral_psi_νY_eq_m (E : ErgodicFactorData) (z : EAlg) :
    ∫ d, ψ z d ∂E.νY = ((E.m z : ℝ) : ℂ) := by
  rw [E.condDiff_psi z, m_eq_integral_sq]

lemma integral_psi_νY_im (E : ErgodicFactorData) (z : EAlg) :
    (∫ d, ψ z d ∂E.νY).im = 0 := by
  rw [E.integral_psi_νY_eq_m z, Complex.ofReal_im]

lemma ae_norm_condExp_le (E : ErgodicFactorData) {f : D → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf_int : Integrable f E.μ) (hf_bd : ∀ d, ‖f d‖ ≤ C) :
    ∀ᵐ d ∂E.μ, ‖E.μ[f | E.mY] d‖ ≤ C := by
  have := E.hμ.isProb
  have : IsFiniteMeasure (E.μ.trim E.hmY) := isFiniteMeasure_trim E.hmY
  have hdir : ∀ u : KAlg, ∀ᵐ d ∂E.μ, ((u : ℂ) * E.μ[f | E.mY] d).re ≤ C := by
    intro u
    let s : Set D := {d : D | C < ((u : ℂ) * E.μ[f | E.mY] d).re}
    have hs_mY : MeasurableSet[E.mY] s := by
      have hmeas : Measurable[E.mY] (fun d ↦ ((u : ℂ) * E.μ[f | E.mY] d).re) :=
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)).measurable.comp
          stronglyMeasurable_condExp.measurable
      exact hmeas measurableSet_Ioi
    have hs_meas : MeasurableSet s := E.hmY s hs_mY
    have hce_int : Integrable (E.μ[f | E.mY]) E.μ := integrable_condExp
    have hset_eq : ∫ d in s, E.μ[f | E.mY] d ∂E.μ = ∫ d in s, f d ∂E.μ :=
      setIntegral_condExp E.hmY hf_int hs_mY
    have hre_le :
        ∫ d in s, ((u : ℂ) * E.μ[f | E.mY] d).re ∂E.μ ≤ ∫ _ in s, C ∂E.μ := by
      have h1 : ∫ d in s, ((u : ℂ) * E.μ[f | E.mY] d).re ∂E.μ =
          ((u : ℂ) * ∫ d in s, E.μ[f | E.mY] d ∂E.μ).re := by
        rw [← integral_const_mul]
        exact Complex.reCLM.integral_comp_comm (hce_int.const_mul (u : ℂ)).integrableOn
      have h2 : ∫ d in s, ((u : ℂ) * f d).re ∂E.μ =
          ((u : ℂ) * ∫ d in s, f d ∂E.μ).re := by
        rw [← integral_const_mul]
        exact Complex.reCLM.integral_comp_comm (hf_int.const_mul (u : ℂ)).integrableOn
      rw [h1, hset_eq, ← h2]
      refine setIntegral_mono_on
        (Complex.reCLM.integrable_comp (hf_int.const_mul (u : ℂ))).integrableOn
        (integrableOn_const (hs := measure_ne_top E.μ s)) hs_meas fun d _ ↦ ?_
      calc ((u : ℂ) * f d).re ≤ ‖(u : ℂ) * f d‖ := Complex.re_le_norm _
        _ = ‖(u : ℂ)‖ * ‖f d‖ := norm_mul _ _
        _ = ‖f d‖ := by rw [Circle.norm_coe (u : Circle), one_mul]
        _ ≤ C := hf_bd d
    have hint_re : IntegrableOn (fun d ↦ ((u : ℂ) * E.μ[f | E.mY] d).re) s E.μ :=
      (Complex.reCLM.integrable_comp (hce_int.const_mul (u : ℂ))).integrableOn
    have hdiff_nonpos : ∫ d in s, (((u : ℂ) * E.μ[f | E.mY] d).re - C) ∂E.μ ≤ 0 := by
      rw [integral_sub hint_re (integrableOn_const (hs := measure_ne_top E.μ s))]
      linarith
    have hμs : E.μ s = 0 := by
      by_contra hs_ne
      have hs_pos : 0 < E.μ s := pos_iff_ne_zero.mpr hs_ne
      have hpos : 0 < ∫ d in s, (((u : ℂ) * E.μ[f | E.mY] d).re - C) ∂E.μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsupp :
              Function.support (fun d ↦ ((u : ℂ) * E.μ[f | E.mY] d).re - C) ∩ s = s := by
            ext d
            simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero,
              and_iff_right_iff_imp]
            intro hd
            exact ne_of_gt (show C < ((u : ℂ) * E.μ[f | E.mY] d).re from hd)
          rwa [hsupp]
        · filter_upwards [ae_restrict_mem hs_meas] with d hd
          exact le_of_lt (sub_pos.mpr hd)
        · exact ((Complex.reCLM.integrable_comp (hce_int.const_mul (u : ℂ))).sub
            (integrable_const C)).integrableOn
      linarith
    rw [ae_iff]
    refine measure_mono_null (fun d hd ↦ ?_) hμs
    exact not_le.mp hd
  filter_upwards [ae_all_iff.mpr hdir] with d hd
  set z := E.μ[f | E.mY] d
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact hC
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let wC : ℂ := star z / (‖z‖ : ℂ)
    have hwC_norm : ‖wC‖ = 1 := by
      simp [wC, Complex.norm_real, div_self hz_pos.ne']
    let w : Circle := ⟨wC, mem_sphere_zero_iff_norm.mpr hwC_norm⟩
    have hw_cl : w ∈ closure (KAlg : Set Circle) := by
      rw [dense_KAlg.closure_eq]; trivial
    have hclosed : IsClosed {u : Circle | ((u : ℂ) * z).re ≤ C} :=
      isClosed_le (Complex.continuous_re.comp
        ((continuous_subtype_val).mul continuous_const)) continuous_const
    have hsub : (KAlg : Set Circle) ⊆ {u : Circle | ((u : ℂ) * z).re ≤ C} := by
      intro u hu
      exact hd ⟨u, hu⟩
    have hw_le : ((w : ℂ) * z).re ≤ C := (hclosed.closure_subset_iff.mpr hsub) hw_cl
    have hval : ((w : ℂ) * z).re = ‖z‖ := by
      have hmul : (w : ℂ) * z = (‖z‖ : ℂ) := by
        change star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ)
        have h1 : star z * z = (‖z‖ ^ 2 : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        rw [div_mul_eq_mul_div, h1]
        field_simp [hne]
      rw [hmul, Complex.ofReal_re]
    rwa [hval] at hw_le

lemma ae_norm_condExp_psi_le_one (E : ErgodicFactorData) (z : EAlg) :
    ∀ᵐ d ∂E.μ, ‖E.μ[ψ z | E.mY] d‖ ≤ 1 := by
  have := E.hμ.isProb
  refine E.ae_norm_condExp_le zero_le_one
    ((ψ z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun d ↦ ?_
  simp [ψ_apply, Circle.norm_coe]

lemma m_nonneg (E : ErgodicFactorData) (z : EAlg) : 0 ≤ E.m z := by
  rw [E.m_eq_integral_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

lemma m_le_one (E : ErgodicFactorData) (z : EAlg) : E.m z ≤ 1 := by
  have := E.hμ.isProb
  rw [E.m_eq_integral_sq]
  calc ∫ d, ‖E.μ[ψ z | E.mY] d‖ ^ 2 ∂E.μ
      ≤ ∫ _ : D, (1 : ℝ) ∂E.μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const 1) ?_
        filter_upwards [E.ae_norm_condExp_psi_le_one z] with d hd
        nlinarith [norm_nonneg (E.μ[ψ z | E.mY] d)]
    _ = 1 := by simp [Measure.real_def]

lemma m_zero (E : ErgodicFactorData) : E.m 0 = 1 := by
  have := E.hνY.isProb
  simp [m, ψ_zero, Measure.real_def]

lemma m_kAlg_mul (E : ErgodicFactorData) (u : KAlg) (z : EAlg) :
    E.m (KAlg.toEAlg u * z) = E.m z := by
  have h1 : ∫ d, ψ (KAlg.toEAlg u * z) d ∂E.νY = ∫ d, ψ z d ∂E.νY := by
    have hfn : (fun d ↦ ψ (KAlg.toEAlg u * z) d) = fun d ↦ ψ z (u • d) := by
      ext d; simp [ψ_apply, smul_D_apply]
    rw [hfn]
    have hmap := integral_map (continuous_const_smul u).aemeasurable
      (ψ z).continuous.aestronglyMeasurable (μ := E.νY)
    rw [E.hνY.kAlg_invariant u] at hmap
    exact hmap.symm
  simp only [m, h1]

lemma m_neg (E : ErgodicFactorData) (z : EAlg) : E.m (-z) = E.m z := by
  let negOne : KAlg :=
    ⟨-1, by change ((-1 : Circle) : ℂ) ∈ EAlg; simp [EAlg.neg_mem EAlg.one_mem]⟩
  have hneg : KAlg.toEAlg negOne * z = -z := by
    ext1
    show ((negOne : Circle) : ℂ) * (z : ℂ) = -(z : ℂ)
    simp [negOne, Circle.coe_neg, Circle.coe_one]
  rw [← hneg, E.m_kAlg_mul]

lemma mRad_coe (E : ErgodicFactorData) (t : FAlg) : E.mRad (t : ℝ) = E.m (FAlg.toEAlg t) := by
  classical
  simp [mRad, t.2]

lemma m_eq_mRad_norm (E : ErgodicFactorData) (z : EAlg) :
    E.m z = E.mRad ‖(z : ℂ)‖ := by
  obtain ⟨u, hu⟩ := exists_kAlg_mul_norm z
  conv_lhs => rw [← hu]
  rw [E.m_kAlg_mul, ← E.mRad_coe ⟨‖(z : ℂ)‖, norm_mem_FAlg z⟩]

lemma m_eq_of_norm_eq (E : ErgodicFactorData) {z₁ z₂ : EAlg}
    (h : ‖(z₁ : ℂ)‖ = ‖(z₂ : ℂ)‖) : E.m z₁ = E.m z₂ := by
  rw [E.m_eq_mRad_norm z₁, E.m_eq_mRad_norm z₂, h]

lemma mRad_neg (E : ErgodicFactorData) (r : ℝ) : E.mRad (-r) = E.mRad r := by
  classical
  by_cases hr : r ∈ FAlg
  · have hnr : -r ∈ FAlg := FAlg.neg_mem hr
    simp only [mRad, dite_eq_left hr, dite_eq_left hnr]
    have hneg : FAlg.toEAlg ⟨-r, hnr⟩ = -FAlg.toEAlg ⟨r, hr⟩ := by ext1; simp
    rw [hneg, E.m_neg]
  · have hnr : -r ∉ FAlg := fun h ↦ hr (by simpa using FAlg.neg_mem h)
    simp [mRad, dite_eq_right hr]

lemma mRad_abs (E : ErgodicFactorData) (r : ℝ) : E.mRad |r| = E.mRad r := by
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, E.mRad_neg]

lemma mRad_nonneg (E : ErgodicFactorData) (r : ℝ) : 0 ≤ E.mRad r := by
  classical
  dsimp only [mRad]
  split_ifs
  · exact E.m_nonneg _
  · exact le_rfl

lemma mRad_le_one (E : ErgodicFactorData) (r : ℝ) : E.mRad r ≤ 1 := by
  classical
  dsimp only [mRad]
  split_ifs
  · exact E.m_le_one _
  · exact zero_le_one

lemma mRad_zero (E : ErgodicFactorData) : E.mRad 0 = 1 := by
  simpa using (E.mRad_coe 0).trans (by simp [E.m_zero])

lemma wRad_zero (E : ErgodicFactorData) : E.wRad 0 = 0 := by
  simp [wRad, E.mRad_zero]

/-! ### 5. Lemma 4.1: The two radial identities (Section 4.2) -/

private lemma sq_integral_le_integral_sq {μ : Measure D} [IsProbabilityMeasure μ]
    {f : D → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun d ↦ f d ^ 2) μ) :
    (∫ d, f d ∂μ) ^ 2 ≤ ∫ d, f d ^ 2 ∂μ := by
  set c := ∫ d, f d ∂μ
  have hnn : 0 ≤ ∫ d, (f d - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun d ↦ (f d - c) ^ 2) = fun d ↦ (f d ^ 2 - 2 * c * f d) + c ^ 2 := by
    ext d; ring
  have hint1 : Integrable (fun d ↦ f d ^ 2 - 2 * c * f d) μ :=
    hf2.sub (hf.const_mul (2 * c))
  rw [hexp, integral_add hint1 (integrable_const (c ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const,
    Measure.real_def, measure_univ] at hnn
  simp only [ENNReal.toReal_one, one_smul] at hnn
  linarith

private lemma sq_finset_avg_le_avg_sq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℝ) :
    (((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x) ^ 2) ≤
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x ^ 2 := by
  set c := (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hnn : 0 ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, (f x - c) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hexp : ∑ x ∈ S, (f x - c) ^ 2 =
      ∑ x ∈ S, f x ^ 2 - 2 * c * ∑ x ∈ S, f x + (S.card : ℝ) * c ^ 2 := by
    have h1 : ∀ x ∈ S, (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp] at hnn
  have hmul : (S.card : ℝ)⁻¹ * (∑ x ∈ S, f x ^ 2 - 2 * c * ∑ x ∈ S, f x +
      (S.card : ℝ) * c ^ 2) = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x ^ 2 - c ^ 2 := by
    have hc : ∑ x ∈ S, f x = (S.card : ℝ) * c := by
      dsimp only [c]; rw [mul_inv_cancel_left₀ hcard_pos.ne']
    rw [hc]
    have h1 : ∑ x ∈ S, f x ^ 2 - 2 * c * ((S.card : ℝ) * c) + (S.card : ℝ) * c ^ 2 =
        ∑ x ∈ S, f x ^ 2 - (S.card : ℝ) * c ^ 2 := by ring
    rw [h1, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  linarith

private lemma integral_smul_of_wild {μ : Measure D} (hμ : Wild μ) (u : KAlg)
    {g : D → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ d, g (u • d) ∂μ = ∫ d, g d ∂μ := by
  have hg' : AEStronglyMeasurable g (Measure.map (fun d : D ↦ u • d) μ) := by
    rwa [hμ.kAlg_invariant u]
  have hmap := integral_map (continuous_const_smul u).aemeasurable hg'
  rw [hμ.kAlg_invariant u] at hmap
  exact hmap.symm

private lemma tendsto_avg_sq_norm_diff_zero {μ : Measure D} [IsProbabilityMeasure μ]
    {Φ : ℕ → Finset KAlg} (hΦ : IsFoelnerSeq Φ)
    {v h : KAlg → D → ℂ}
    (hv_meas : ∀ u, AEStronglyMeasurable (v u) μ)
    (hh_meas : ∀ u, AEStronglyMeasurable (h u) μ)
    (hv_bd : ∀ u, ∀ᵐ d ∂μ, ‖v u d‖ ≤ 1)
    (hh_bd : ∀ u, ∀ᵐ d ∂μ, ‖h u d‖ ≤ 1)
    (herr : Tendsto
      (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ∫ d, ‖v u d - h u d‖ ^ 2 ∂μ)
      atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
        ((∫ d, ‖v u d‖ ^ 2 ∂μ) - (∫ d, ‖h u d‖ ^ 2 ∂μ)))
      atTop (𝓝 0) := by
  have hpoint : ∀ u : KAlg,
      |(∫ d, ‖v u d‖ ^ 2 ∂μ) - (∫ d, ‖h u d‖ ^ 2 ∂μ)| ≤
        2 * Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ) := by
    intro u
    have hv2_int : Integrable (fun d ↦ ‖v u d‖ ^ 2) μ :=
      Integrable.of_bound ((hv_meas u).norm.pow 2) 1 (by
        filter_upwards [hv_bd u] with d hd
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (v u d)])
    have hh2_int : Integrable (fun d ↦ ‖h u d‖ ^ 2) μ :=
      Integrable.of_bound ((hh_meas u).norm.pow 2) 1 (by
        filter_upwards [hh_bd u] with d hd
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (h u d)])
    have hdiff_int : Integrable (fun d ↦ ‖v u d - h u d‖) μ :=
      Integrable.of_bound ((hv_meas u).sub (hh_meas u)).norm 2 (by
        filter_upwards [hv_bd u, hh_bd u] with d h1 h2
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith))
    have hdiff2_int : Integrable (fun d ↦ ‖v u d - h u d‖ ^ 2) μ :=
      Integrable.of_bound (((hv_meas u).sub (hh_meas u)).norm.pow 2) 4 (by
        filter_upwards [hv_bd u, hh_bd u] with d h1 h2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖v u d - h u d‖ ≤ 2 := (norm_sub_le (v u d) (h u d)).trans (by linarith)
        nlinarith [norm_nonneg (v u d - h u d)])
    have hstep1 : |(∫ d, ‖v u d‖ ^ 2 ∂μ) - (∫ d, ‖h u d‖ ^ 2 ∂μ)| ≤
        2 * ∫ d, ‖v u d - h u d‖ ∂μ := by
      rw [← integral_sub hv2_int hh2_int, ← integral_const_mul]
      calc |∫ d, (‖v u d‖ ^ 2 - ‖h u d‖ ^ 2) ∂μ|
          ≤ ∫ d, |‖v u d‖ ^ 2 - ‖h u d‖ ^ 2| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ d, 2 * ‖v u d - h u d‖ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (hdiff_int.const_mul 2) ?_
            filter_upwards [hv_bd u, hh_bd u] with d h1 h2
            have hfac : ‖v u d‖ ^ 2 - ‖h u d‖ ^ 2 =
                (‖v u d‖ - ‖h u d‖) * (‖v u d‖ + ‖h u d‖) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            have hrev : |‖v u d‖ - ‖h u d‖| ≤ ‖v u d - h u d‖ :=
              abs_norm_sub_norm_le _ _
            have hsum : ‖v u d‖ + ‖h u d‖ ≤ 2 := by linarith
            calc |‖v u d‖ - ‖h u d‖| * (‖v u d‖ + ‖h u d‖)
                ≤ ‖v u d - h u d‖ * 2 :=
                  mul_le_mul hrev hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
                    (norm_nonneg _)
              _ = 2 * ‖v u d - h u d‖ := mul_comm _ _
    have hcs := sq_integral_le_integral_sq hdiff_int hdiff2_int
    have hstep2 :
        ∫ d, ‖v u d - h u d‖ ∂μ ≤ Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ) :=
      Real.le_sqrt_of_sq_le hcs
    linarith
  have havg_sqrt : Tendsto
      (fun N ↦ 2 * (((Φ N).card : ℝ)⁻¹ *
        ∑ u ∈ Φ N, Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ)))
      atTop (𝓝 0) := by
    have hlim_rt : Tendsto
        (fun N ↦ 2 * Real.sqrt (((Φ N).card : ℝ)⁻¹ *
          ∑ u ∈ Φ N, ∫ d, ‖v u d - h u d‖ ^ 2 ∂μ))
        atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp herr).const_mul 2
    refine squeeze_zero (fun N ↦ by
      refine mul_nonneg zero_le_two (mul_nonneg (by positivity) ?_)
      exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (fun N ↦ ?_) hlim_rt
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine Real.le_sqrt_of_sq_le ?_
    calc (((Φ N).card : ℝ)⁻¹ *
            ∑ u ∈ Φ N, Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ)) ^ 2
        ≤ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
            (Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ)) ^ 2 :=
          sq_finset_avg_le_avg_sq (hΦ.1 N) _
      _ = ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ∫ d, ‖v u d - h u d‖ ^ 2 ∂μ := by
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) havg_sqrt
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Φ N).card : ℝ)⁻¹)]
  calc ((Φ N).card : ℝ)⁻¹ *
        |∑ u ∈ Φ N, ((∫ d, ‖v u d‖ ^ 2 ∂μ) - (∫ d, ‖h u d‖ ^ 2 ∂μ))|
      ≤ ((Φ N).card : ℝ)⁻¹ *
          ∑ u ∈ Φ N, |(∫ d, ‖v u d‖ ^ 2 ∂μ) - (∫ d, ‖h u d‖ ^ 2 ∂μ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((Φ N).card : ℝ)⁻¹ *
          ∑ u ∈ Φ N, 2 * Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hpoint u) (by positivity)
    _ = 2 * (((Φ N).card : ℝ)⁻¹ *
          ∑ u ∈ Φ N, Real.sqrt (∫ d, ‖v u d - h u d‖ ^ 2 ∂μ)) := by
        rw [← Finset.mul_sum]; ring

/-- **Lemma 4.1 (multiplicative form)**: `mRad A * mRad B ≤ mRad |A - B|` for
`A, B ∈ FAlg≥0`. -/
theorem mRad_mul_le_abs_sub (E : ErgodicFactorData) {A B : ℝ}
    (hA : A ∈ FAlg) (hB : B ∈ FAlg) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    E.mRad A * E.mRad B ≤ E.mRad |A - B| := by
  have := E.hμ.isProb
  obtain ⟨Φ, hΦ⟩ := exists_foelnerSeq_KAlg
  let Af : FAlg := ⟨A, hA⟩
  let Bf : FAlg := ⟨B, hB⟩
  let Lf : FAlg := ⟨Real.sqrt (A * B), sqrt_mem_FAlg (FAlg.mul_mem hA hB) (mul_nonneg hA0 hB0)⟩
  have hL_sq : (Lf : ℝ) ^ 2 = (Af : ℝ) * (Bf : ℝ) := Real.sq_sqrt (mul_nonneg hA0 hB0)
  -- Step 1: Convergence of Avg m(A - B u²) → mRad A * mRad B using l = 2, n = ![-1, -3]
  let v₁ : Fin 2 → D → ℂ := ![⇑(ψ (FAlg.toEAlg Af)), ⇑(ψ (-FAlg.toEAlg Bf))]
  let n₁ : Fin 2 → ℤ := ![-1, -3]
  have hn₁_inj : Function.Injective n₁ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [n₁] at hij ⊢
  have hn₁_ne : ∀ j, n₁ j ≠ 0 := fun j ↦ by fin_cases j <;> simp [n₁]
  have hv₁_meas : ∀ j, Measurable (v₁ j) := fun j ↦ by
    fin_cases j <;> exact (ψ _).continuous.measurable
  have hv₁_bd : ∀ j, ∃ C : ℝ, ∀ d, ‖v₁ j d‖ ≤ C := fun j ↦ by
    fin_cases j <;> exact ⟨1, fun d ↦ by simp [v₁, ψ_apply, Circle.norm_coe]⟩
  have herr₁ :=
    E.cond_mult_avg Φ hΦ 2 (Or.inl rfl) v₁ hv₁_meas hv₁_bd n₁ hn₁_inj hn₁_ne
  let z₁ : KAlg → EAlg := fun u ↦
    KAlg.toEAlg u * (FAlg.toEAlg Af - FAlg.toEAlg Bf * (KAlg.toEAlg u) ^ 2)
  have hprod₁ : ∀ (u : KAlg) (x : D),
      (∏ j : Fin 2, v₁ j ((u ^ n₁ j)⁻¹ • x)) = ψ (z₁ u) x := by
    intro u x
    rw [Fin.prod_univ_two]
    simp only [v₁, n₁, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, inv_inv, zpow_one,
      ψ_apply, smul_D_apply]
    have hpow : (u ^ (3 : ℤ) : KAlg) = u ^ (3 : ℕ) := zpow_natCast u 3
    rw [hpow, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [z₁, map_pow]
    ring
  have havg₁_diff := tendsto_avg_sq_norm_diff_zero (μ := E.μ) hΦ
    (v := fun u ↦ E.μ[fun x ↦ ∏ j, v₁ j ((u ^ n₁ j)⁻¹ • x) | E.mY])
    (h := fun u d ↦ ∏ j, E.μ[v₁ j | E.mY] ((u ^ n₁ j)⁻¹ • d))
    (fun u ↦ (stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable)
    (fun u ↦ by
      rw [show (fun d ↦ ∏ j, E.μ[v₁ j | E.mY] ((u ^ n₁ j)⁻¹ • d)) =
        fun d ↦ E.μ[v₁ 0 | E.mY] (u • d) * E.μ[v₁ 1 | E.mY] (u ^ (3 : ℕ) • d) by
          ext d; simp [Fin.prod_univ_two, n₁, zpow_neg]]
      exact ((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul u).measurable).aestronglyMeasurable.mul
        ((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul (u ^ (3 : ℕ))).measurable).aestronglyMeasurable)
    (fun u ↦ by
      have heq : (fun x ↦ ∏ j, v₁ j ((u ^ n₁ j)⁻¹ • x)) = ψ (z₁ u) :=
        funext (hprod₁ u)
      rw [heq]
      exact E.ae_norm_condExp_psi_le_one (z₁ u))
    (fun u ↦ by
      have h0' : ∀ᵐ d ∂E.μ, ‖E.μ[v₁ 0 | E.mY] (u • d)‖ ≤ 1 := by
        have hmp := (measurePreserving_smul_of_wild E.hμ u).quasiMeasurePreserving
        exact hmp.ae (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg Af))
      have h1' : ∀ᵐ d ∂E.μ, ‖E.μ[v₁ 1 | E.mY] (u ^ (3 : ℕ) • d)‖ ≤ 1 := by
        have hmp := (measurePreserving_smul_of_wild E.hμ (u ^ (3 : ℕ))).quasiMeasurePreserving
        exact hmp.ae (E.ae_norm_condExp_psi_le_one (-FAlg.toEAlg Bf))
      filter_upwards [h0', h1'] with d hd0 hd1
      rw [Fin.prod_univ_two]
      simp only [n₁, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, inv_inv, zpow_one,
        show (u ^ (3 : ℤ) : KAlg) = u ^ (3 : ℕ) from zpow_natCast u 3, norm_mul]
      nlinarith [norm_nonneg (E.μ[v₁ 0 | E.mY] (u • d)),
        norm_nonneg (E.μ[v₁ 1 | E.mY] (u ^ (3 : ℕ) • d))])
    herr₁
  have hprod₁_int : ∀ u : KAlg,
      ∫ d, ‖∏ j : Fin 2, E.μ[v₁ j | E.mY] ((u ^ n₁ j)⁻¹ • d)‖ ^ 2 ∂E.μ =
        ∫ d, ‖E.μ[ψ (FAlg.toEAlg Af) | E.mY] d‖ ^ 2 *
          ‖E.μ[ψ (-FAlg.toEAlg Bf) | E.mY] (u ^ (2 : ℤ) • d)‖ ^ 2 ∂E.μ := by
    intro u
    have hfn : (fun d ↦ ‖∏ j : Fin 2, E.μ[v₁ j | E.mY] ((u ^ n₁ j)⁻¹ • d)‖ ^ 2) =
        fun d ↦ (fun x ↦ ‖E.μ[ψ (FAlg.toEAlg Af) | E.mY] x‖ ^ 2 *
          ‖E.μ[ψ (-FAlg.toEAlg Bf) | E.mY] (u ^ (2 : ℤ) • x)‖ ^ 2) (u • d) := by
      ext d
      rw [Fin.prod_univ_two]
      simp only [v₁, n₁, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, inv_inv, zpow_one,
        norm_mul, mul_pow]
      congr 2
      rw [← mul_smul, ← zpow_add_one]
      norm_num
    rw [hfn]
    exact integral_smul_of_wild E.hμ u
      (((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2).mul
        (((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
          (continuous_const_smul (u ^ (2 : ℤ))).measurable).aestronglyMeasurable.norm.pow 2))
  have hmean₁ := tendsto_avg_integral_mul_smul_pow E.hμ E.ergodic (q := 2) (by norm_num) hΦ
    (a := fun d ↦ ‖E.μ[ψ (FAlg.toEAlg Af) | E.mY] d‖ ^ 2)
    (b := fun d ↦ ‖E.μ[ψ (-FAlg.toEAlg Bf) | E.mY] d‖ ^ 2)
    ((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2)
    ((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2)
    (C := 1)
    (by filter_upwards [E.ae_norm_condExp_psi_le_one (FAlg.toEAlg Af)] with d hd
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) hd)
    (by filter_upwards [E.ae_norm_condExp_psi_le_one (-FAlg.toEAlg Bf)] with d hd
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) hd)
  have hmean₁_lim : (∫ d, ‖E.μ[ψ (FAlg.toEAlg Af) | E.mY] d‖ ^ 2 ∂E.μ) *
      (∫ d, ‖E.μ[ψ (-FAlg.toEAlg Bf) | E.mY] d‖ ^ 2 ∂E.μ) = E.mRad A * E.mRad B := by
    rw [← E.m_eq_integral_sq, ← E.m_eq_integral_sq, E.m_neg, ← E.mRad_coe Af,
      ← E.mRad_coe Bf]
  rw [hmean₁_lim] at hmean₁
  have hlim_lhs : Tendsto
      (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, E.m (z₁ u))
      atTop (𝓝 (E.mRad A * E.mRad B)) := by
    have hsum := havg₁_diff.add hmean₁
    rw [zero_add] at hsum
    refine hsum.congr fun N ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have heq : (fun x ↦ ∏ j, v₁ j ((u ^ n₁ j)⁻¹ • x)) = ψ (z₁ u) :=
      funext (hprod₁ u)
    rw [heq, ← E.m_eq_integral_sq, hprod₁_int u, sub_add_cancel]
  -- Step 2: Upper bound Avg m(z₁ u) ≤ mRad |A - B| using l = 3, n = ![-1, -2, -3]
  let v₂ : Fin 3 → D → ℂ :=
    ![⇑(ψ (-FAlg.toEAlg Lf)),
      ⇑(ψ (FAlg.toEAlg (Af - Bf))),
      ⇑(ψ (FAlg.toEAlg Lf))]
  let n₂ : Fin 3 → ℤ := ![-1, -2, -3]
  have hn₂_0 : n₂ 0 = -1 := rfl
  have hn₂_1 : n₂ 1 = -2 := rfl
  have hn₂_2 : n₂ 2 = -3 := rfl
  have hv₂_0 : v₂ 0 = ⇑(ψ (-FAlg.toEAlg Lf)) := rfl
  have hv₂_1 : v₂ 1 = ⇑(ψ (FAlg.toEAlg (Af - Bf))) := rfl
  have hv₂_2 : v₂ 2 = ⇑(ψ (FAlg.toEAlg Lf)) := rfl
  have hn₂_inj : Function.Injective n₂ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [n₂] at hij ⊢
  have hn₂_ne : ∀ j, n₂ j ≠ 0 := fun j ↦ by fin_cases j <;> simp [n₂]
  have hv₂_meas : ∀ j, Measurable (v₂ j) := fun j ↦ by
    fin_cases j <;> exact (ψ _).continuous.measurable
  have hv₂_bd : ∀ j, ∃ C : ℝ, ∀ d, ‖v₂ j d‖ ≤ C := fun j ↦ by
    fin_cases j <;> exact ⟨1, fun d ↦ by simp [v₂, ψ_apply, Circle.norm_coe]⟩
  have herr₂ :=
    E.cond_mult_avg Φ hΦ 3 (Or.inr rfl) v₂ hv₂_meas hv₂_bd n₂ hn₂_inj hn₂_ne
  let z₂ : KAlg → EAlg := fun u ↦
    KAlg.toEAlg u * (-FAlg.toEAlg Lf + FAlg.toEAlg (Af - Bf) * KAlg.toEAlg u +
      FAlg.toEAlg Lf * (KAlg.toEAlg u) ^ 2)
  have hprod₂ : ∀ (u : KAlg) (x : D),
      (∏ j : Fin 3, v₂ j ((u ^ n₂ j)⁻¹ • x)) = ψ (z₂ u) x := by
    intro u x
    rw [Fin.prod_univ_three, hn₂_0, hn₂_1, hn₂_2, hv₂_0, hv₂_1, hv₂_2]
    have h1 : (u ^ (-1 : ℤ))⁻¹ = u := by simp
    have h2 : (u ^ (-2 : ℤ))⁻¹ = u ^ (2 : ℕ) := by
      rw [zpow_neg, inv_inv]; exact zpow_natCast u 2
    have h3 : (u ^ (-3 : ℤ))⁻¹ = u ^ (3 : ℕ) := by
      rw [zpow_neg, inv_inv]; exact zpow_natCast u 3
    rw [h1, h2, h3]
    simp only [ψ_apply, smul_D_apply, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [z₂, map_pow]
    ring
  have hm_eq : ∀ u : KAlg, E.m (z₁ u) = E.m (z₂ u) := by
    intro u
    dsimp only [z₁, z₂]
    rw [E.m_kAlg_mul, E.m_kAlg_mul]
    exact E.m_eq_of_norm_eq (norm_sub_mul_sq_eq hL_sq u)
  have havg₂_diff := tendsto_avg_sq_norm_diff_zero (μ := E.μ) hΦ
    (v := fun u ↦ E.μ[fun x ↦ ∏ j, v₂ j ((u ^ n₂ j)⁻¹ • x) | E.mY])
    (h := fun u d ↦ ∏ j, E.μ[v₂ j | E.mY] ((u ^ n₂ j)⁻¹ • d))
    (fun u ↦ (stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable)
    (fun u ↦ by
      rw [show (fun d ↦ ∏ j, E.μ[v₂ j | E.mY] ((u ^ n₂ j)⁻¹ • d)) =
        fun d ↦ E.μ[v₂ 0 | E.mY] (u • d) * E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d) *
          E.μ[v₂ 2 | E.mY] (u ^ (3 : ℕ) • d) by
            ext d
            rw [Fin.prod_univ_three, hn₂_0, hn₂_1, hn₂_2]
            have h1 : (u ^ (-1 : ℤ))⁻¹ = u := by simp
            have h2 : (u ^ (-2 : ℤ))⁻¹ = u ^ (2 : ℕ) := by
              rw [zpow_neg, inv_inv]; exact zpow_natCast u 2
            have h3 : (u ^ (-3 : ℤ))⁻¹ = u ^ (3 : ℕ) := by
              rw [zpow_neg, inv_inv]; exact zpow_natCast u 3
            rw [h1, h2, h3]]
      exact (((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul u).measurable).aestronglyMeasurable.mul
        ((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul (u ^ (2 : ℕ))).measurable).aestronglyMeasurable).mul
        ((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul (u ^ (3 : ℕ))).measurable).aestronglyMeasurable)
    (fun u ↦ by
      have heq : (fun x ↦ ∏ j, v₂ j ((u ^ n₂ j)⁻¹ • x)) = ψ (z₂ u) :=
        funext (hprod₂ u)
      rw [heq]
      exact E.ae_norm_condExp_psi_le_one (z₂ u))
    (fun u ↦ by
      have h0' : ∀ᵐ d ∂E.μ, ‖E.μ[v₂ 0 | E.mY] (u • d)‖ ≤ 1 :=
        (measurePreserving_smul_of_wild E.hμ u).quasiMeasurePreserving.ae
          (E.ae_norm_condExp_psi_le_one (-FAlg.toEAlg Lf))
      have h1' : ∀ᵐ d ∂E.μ, ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ≤ 1 :=
        (measurePreserving_smul_of_wild E.hμ (u ^ (2 : ℕ))).quasiMeasurePreserving.ae
          (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg (Af - Bf)))
      have h2' : ∀ᵐ d ∂E.μ, ‖E.μ[v₂ 2 | E.mY] (u ^ (3 : ℕ) • d)‖ ≤ 1 :=
        (measurePreserving_smul_of_wild E.hμ (u ^ (3 : ℕ))).quasiMeasurePreserving.ae
          (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg Lf))
      filter_upwards [h0', h1', h2'] with d hd0 hd1 hd2
      rw [Fin.prod_univ_three, hn₂_0, hn₂_1, hn₂_2]
      have h1 : (u ^ (-1 : ℤ))⁻¹ = u := by simp
      have h2 : (u ^ (-2 : ℤ))⁻¹ = u ^ (2 : ℕ) := by
        rw [zpow_neg, inv_inv]; exact zpow_natCast u 2
      have h3 : (u ^ (-3 : ℤ))⁻¹ = u ^ (3 : ℕ) := by
        rw [zpow_neg, inv_inv]; exact zpow_natCast u 3
      rw [h1, h2, h3, norm_mul, norm_mul]
      have h01 :
          ‖E.μ[v₂ 0 | E.mY] (u • d)‖ *
            ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ≤ 1 := by
        nlinarith [norm_nonneg (E.μ[v₂ 0 | E.mY] (u • d)),
          norm_nonneg (E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d))]
      nlinarith [mul_nonneg (norm_nonneg (E.μ[v₂ 0 | E.mY] (u • d)))
        (norm_nonneg (E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d))),
        norm_nonneg (E.μ[v₂ 2 | E.mY] (u ^ (3 : ℕ) • d))])
    herr₂
  have hprod₂_le : ∀ u : KAlg,
      ∫ d, ‖∏ j : Fin 3, E.μ[v₂ j | E.mY] ((u ^ n₂ j)⁻¹ • d)‖ ^ 2 ∂E.μ ≤
        E.mRad |A - B| := by
    intro u
    have h0' : ∀ᵐ d ∂E.μ, ‖E.μ[v₂ 0 | E.mY] (u • d)‖ ≤ 1 :=
      (measurePreserving_smul_of_wild E.hμ u).quasiMeasurePreserving.ae
        (E.ae_norm_condExp_psi_le_one (-FAlg.toEAlg Lf))
    have h2' : ∀ᵐ d ∂E.μ, ‖E.μ[v₂ 2 | E.mY] (u ^ (3 : ℕ) • d)‖ ≤ 1 :=
      (measurePreserving_smul_of_wild E.hμ (u ^ (3 : ℕ))).quasiMeasurePreserving.ae
        (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg Lf))
    have hmid_int :
        Integrable (fun d ↦ ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ^ 2) E.μ := by
      refine Integrable.of_bound
        (((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
          (continuous_const_smul (u ^ (2 : ℕ))).measurable).aestronglyMeasurable.norm.pow 2)
        1 ?_
      have hmp2 :=
        (measurePreserving_smul_of_wild E.hμ (u ^ (2 : ℕ))).quasiMeasurePreserving
      filter_upwards [hmp2.ae (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg (Af - Bf)))] with d hd
      rw [Real.norm_of_nonneg (sq_nonneg _), hv₂_1]
      exact pow_le_one₀ (norm_nonneg _) hd
    calc ∫ d, ‖∏ j : Fin 3, E.μ[v₂ j | E.mY] ((u ^ n₂ j)⁻¹ • d)‖ ^ 2 ∂E.μ
        ≤ ∫ d, ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ^ 2 ∂E.μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hmid_int ?_
          filter_upwards [h0', h2'] with d hd0 hd2
          rw [Fin.prod_univ_three, hn₂_0, hn₂_1, hn₂_2]
          have h1 : (u ^ (-1 : ℤ))⁻¹ = u := by simp
          have h2 : (u ^ (-2 : ℤ))⁻¹ = u ^ (2 : ℕ) := by
            rw [zpow_neg, inv_inv]; exact zpow_natCast u 2
          have h3 : (u ^ (-3 : ℤ))⁻¹ = u ^ (3 : ℕ) := by
            rw [zpow_neg, inv_inv]; exact zpow_natCast u 3
          rw [h1, h2, h3, norm_mul, norm_mul, mul_pow, mul_pow]
          have h0sq : ‖E.μ[v₂ 0 | E.mY] (u • d)‖ ^ 2 ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) hd0
          have h2sq : ‖E.μ[v₂ 2 | E.mY] (u ^ (3 : ℕ) • d)‖ ^ 2 ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) hd2
          calc ‖E.μ[v₂ 0 | E.mY] (u • d)‖ ^ 2 *
                  ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ^ 2 *
                  ‖E.μ[v₂ 2 | E.mY] (u ^ (3 : ℕ) • d)‖ ^ 2
              ≤ 1 * ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ^ 2 * 1 := by gcongr
            _ = ‖E.μ[v₂ 1 | E.mY] (u ^ (2 : ℕ) • d)‖ ^ 2 := by ring
      _ = ∫ d, ‖E.μ[ψ (FAlg.toEAlg (Af - Bf)) | E.mY] d‖ ^ 2 ∂E.μ := by
          rw [hv₂_1]
          exact integral_smul_of_wild E.hμ (u ^ (2 : ℕ))
            ((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2)
      _ = E.mRad |A - B| := by
          rw [← E.m_eq_integral_sq, ← E.mRad_coe (Af - Bf), E.mRad_abs]
          rfl
  have hlim_rhs : Tendsto
      (fun N ↦ E.mRad |A - B| + ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
        ((∫ d, ‖E.μ[fun x ↦ ∏ j, v₂ j ((u ^ n₂ j)⁻¹ • x) | E.mY] d‖ ^ 2
            ∂E.μ) -
          (∫ d, ‖∏ j, E.μ[v₂ j | E.mY] ((u ^ n₂ j)⁻¹ • d)‖ ^ 2 ∂E.μ)))
      atTop (𝓝 (E.mRad |A - B|)) := by
    simpa using tendsto_const_nhds.add havg₂_diff
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun N ↦ ?_)
  have hcard_pos : (0 : ℝ) < (Φ N).card := by exact_mod_cast (hΦ.1 N).card_pos
  have hconst : E.mRad |A - B| = ((Φ N).card : ℝ)⁻¹ * ∑ _ ∈ Φ N, E.mRad |A - B| := by
    simp [nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  dsimp only
  conv_rhs => rw [hconst, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (inv_nonneg.mpr hcard_pos.le)
  have heq : (fun x ↦ ∏ j, v₂ j ((u ^ n₂ j)⁻¹ • x)) = ψ (z₂ u) :=
    funext (hprod₂ u)
  rw [hm_eq u, heq, ← E.m_eq_integral_sq]
  linarith [hprod₂_le u]

/-- **Lemma 4.1 (part a)**: Subadditivity of `wRad`: `wRad |A - B| ≤ wRad A + wRad B`
for all `A, B ∈ FAlg≥0`. -/
theorem wRad_abs_sub_le (E : ErgodicFactorData) {A B : ℝ}
    (hA : A ∈ FAlg) (hB : B ∈ FAlg) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    E.wRad |A - B| ≤ E.wRad A + E.wRad B := by
  by_cases hmA : E.mRad A = 0
  · simp [wRad, hmA]
  · by_cases hmB : E.mRad B = 0
    · simp [wRad, hmB]
    · have hposA : 0 < E.mRad A := lt_of_le_of_ne (E.mRad_nonneg A) (Ne.symm hmA)
      have hposB : 0 < E.mRad B := lt_of_le_of_ne (E.mRad_nonneg B) (Ne.symm hmB)
      have hmul := E.mRad_mul_le_abs_sub hA hB hA0 hB0
      have hposAB : 0 < E.mRad |A - B| := lt_of_lt_of_le (mul_pos hposA hposB) hmul
      have hlogA : 0 ≤ -Real.log (E.mRad A) :=
        neg_nonneg.mpr (Real.log_nonpos hposA.le (E.mRad_le_one A))
      have hlogB : 0 ≤ -Real.log (E.mRad B) :=
        neg_nonneg.mpr (Real.log_nonpos hposB.le (E.mRad_le_one B))
      simp only [wRad, ite_eq_right hposAB.ne', ite_eq_right hmA, ite_eq_right hmB]
      rw [← ENNReal.ofReal_add hlogA hlogB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_le : Real.log (E.mRad A * E.mRad B) ≤ Real.log (E.mRad |A - B|) :=
        Real.log_le_log (mul_pos hposA hposB) hmul
      rw [Real.log_mul hmA hmB] at hlog_le
      linarith

/-- **Lemma 4.1 (part b)**: Along every Følner sequence `Φ` in `KAlg`,
`Avg_{u ∈ Φ N} mRad (2 * r * |Re u|) → mRad r ^ 2` for `r ∈ FAlg>0`. -/
theorem tendsto_avg_mRad_two_mul_re (E : ErgodicFactorData) {r : ℝ}
    (hr : r ∈ FAlg) (hr0 : 0 < r) {Φ : ℕ → Finset KAlg} (hΦ : IsFoelnerSeq Φ) :
    Tendsto
      (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, E.mRad (2 * r * |(u : ℂ).re|))
      atTop (𝓝 (E.mRad r ^ 2)) := by
  have := E.hμ.isProb
  let rf : FAlg := ⟨r, hr⟩
  let v : Fin 2 → D → ℂ := ![⇑(ψ (FAlg.toEAlg rf)), ⇑(ψ (FAlg.toEAlg rf))]
  let n : Fin 2 → ℤ := ![-1, 1]
  have hn_inj : Function.Injective n := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [n] at hij ⊢
  have hn_ne : ∀ j, n j ≠ 0 := fun j ↦ by fin_cases j <;> simp [n]
  have hv_meas : ∀ j, Measurable (v j) := fun j ↦ by
    fin_cases j <;> exact (ψ _).continuous.measurable
  have hv_bd : ∀ j, ∃ C : ℝ, ∀ d, ‖v j d‖ ≤ C := fun j ↦ by
    fin_cases j <;> exact ⟨1, fun d ↦ by simp [v, ψ_apply, Circle.norm_coe]⟩
  have herr := E.cond_mult_avg Φ hΦ 2 (Or.inl rfl) v hv_meas hv_bd n hn_inj hn_ne
  let z : KAlg → EAlg := fun u ↦ FAlg.toEAlg rf * (KAlg.toEAlg u + KAlg.toEAlg u⁻¹)
  have hprod : ∀ (u : KAlg) (x : D),
      (∏ j : Fin 2, v j ((u ^ n j)⁻¹ • x)) = ψ (z u) x := by
    intro u x
    rw [Fin.prod_univ_two]
    simp only [v, n, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, inv_inv, zpow_one,
      ψ_apply, smul_D_apply, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [z]
    ring
  have hz_norm : ∀ u : KAlg, ‖((z u : EAlg) : ℂ)‖ = 2 * r * |(u : ℂ).re| := by
    intro u
    have hinv : ((u⁻¹ : KAlg) : ℂ) = star (u : ℂ) := by
      change (((u : Circle)⁻¹ : Circle) : ℂ) = star (u : ℂ)
      rw [Circle.coe_inv]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
      norm_num
    have hsum : ((u : ℂ) + ((u⁻¹ : KAlg) : ℂ)) = ((2 * (u : ℂ).re : ℝ) : ℂ) := by
      rw [hinv]
      apply Complex.ext <;> simp [two_mul]
    have hcast : ((z u : EAlg) : ℂ) = ((2 * r * (u : ℂ).re : ℝ) : ℂ) := by
      change (r : ℂ) * ((u : ℂ) + ((u⁻¹ : KAlg) : ℂ)) =
        ((2 * r * (u : ℂ).re : ℝ) : ℂ)
      rw [hsum]
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos hr0)]
  have havg_diff := tendsto_avg_sq_norm_diff_zero (μ := E.μ) hΦ
    (v := fun u ↦ E.μ[fun x ↦ ∏ j, v j ((u ^ n j)⁻¹ • x) | E.mY])
    (h := fun u d ↦ ∏ j, E.μ[v j | E.mY] ((u ^ n j)⁻¹ • d))
    (fun u ↦ (stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable)
    (fun u ↦ by
      rw [show (fun d ↦ ∏ j, E.μ[v j | E.mY] ((u ^ n j)⁻¹ • d)) =
        fun d ↦ E.μ[v 0 | E.mY] (u • d) * E.μ[v 1 | E.mY] (u⁻¹ • d) by
          ext d; simp [Fin.prod_univ_two, n, zpow_neg]]
      exact ((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul u).measurable).aestronglyMeasurable.mul
        ((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
        (continuous_const_smul u⁻¹).measurable).aestronglyMeasurable)
    (fun u ↦ by
      have heq : (fun x ↦ ∏ j, v j ((u ^ n j)⁻¹ • x)) = ψ (z u) := funext (hprod u)
      rw [heq]
      exact E.ae_norm_condExp_psi_le_one (z u))
    (fun u ↦ by
      have h0' : ∀ᵐ d ∂E.μ, ‖E.μ[v 0 | E.mY] (u • d)‖ ≤ 1 :=
        (measurePreserving_smul_of_wild E.hμ u).quasiMeasurePreserving.ae
          (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg rf))
      have h1' : ∀ᵐ d ∂E.μ, ‖E.μ[v 1 | E.mY] (u⁻¹ • d)‖ ≤ 1 :=
        (measurePreserving_smul_of_wild E.hμ u⁻¹).quasiMeasurePreserving.ae
          (E.ae_norm_condExp_psi_le_one (FAlg.toEAlg rf))
      filter_upwards [h0', h1'] with d hd0 hd1
      rw [Fin.prod_univ_two]
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, inv_inv, zpow_one,
        norm_mul]
      nlinarith [norm_nonneg (E.μ[v 0 | E.mY] (u • d)),
        norm_nonneg (E.μ[v 1 | E.mY] (u⁻¹ • d))])
    herr
  have hprod_int : ∀ u : KAlg,
      ∫ d, ‖∏ j : Fin 2, E.μ[v j | E.mY] ((u ^ n j)⁻¹ • d)‖ ^ 2 ∂E.μ =
        ∫ d, ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] d‖ ^ 2 *
          ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] (u ^ (-2 : ℤ) • d)‖ ^ 2 ∂E.μ := by
    intro u
    have hfn : (fun d ↦ ‖∏ j : Fin 2, E.μ[v j | E.mY] ((u ^ n j)⁻¹ • d)‖ ^ 2) =
        fun d ↦ (fun x ↦ ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] x‖ ^ 2 *
          ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] (u ^ (-2 : ℤ) • x)‖ ^ 2) (u • d) := by
      ext d
      rw [Fin.prod_univ_two]
      simp only [v, n, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, inv_inv, zpow_one,
        norm_mul, mul_pow]
      have hu_eq : u⁻¹ = (u ^ (2 : ℤ))⁻¹ * u := by
        rw [show (u ^ (2 : ℤ) : KAlg) = u ^ (2 : ℕ) from zpow_natCast u 2,
          sq, mul_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [← mul_smul, ← hu_eq]
    rw [hfn]
    exact integral_smul_of_wild E.hμ u
      (((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2).mul
        (((stronglyMeasurable_condExp.mono E.hmY).comp_measurable
          (continuous_const_smul (u ^ (-2 : ℤ))).measurable).aestronglyMeasurable.norm.pow 2))
  have hmean := tendsto_avg_integral_mul_smul_pow E.hμ E.ergodic (q := -2) (by norm_num) hΦ
    (a := fun d ↦ ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] d‖ ^ 2)
    (b := fun d ↦ ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] d‖ ^ 2)
    ((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2)
    ((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2)
    (C := 1)
    (by filter_upwards [E.ae_norm_condExp_psi_le_one (FAlg.toEAlg rf)] with d hd
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) hd)
    (by filter_upwards [E.ae_norm_condExp_psi_le_one (FAlg.toEAlg rf)] with d hd
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) hd)
  have hmean_lim : (∫ d, ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] d‖ ^ 2 ∂E.μ) *
      (∫ d, ‖E.μ[ψ (FAlg.toEAlg rf) | E.mY] d‖ ^ 2 ∂E.μ) = E.mRad r ^ 2 := by
    rw [← E.m_eq_integral_sq, ← E.mRad_coe rf, sq]
  rw [hmean_lim] at hmean
  have hsum := havg_diff.add hmean
  rw [zero_add] at hsum
  refine hsum.congr fun N ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have heq : (fun x ↦ ∏ j, v j ((u ^ n j)⁻¹ • x)) = ψ (z u) := funext (hprod u)
  rw [heq, ← E.m_eq_integral_sq, hprod_int u, sub_add_cancel, E.m_eq_mRad_norm, hz_norm u]

/-! ### 6. Section 4.5: Radial contradiction and Haar rigidity -/

/-- If `mRad r > 0` for `r ∈ FAlg>0`, then there exist `H_real > 0` and a finite cover
`Q : Finset KAlg` such that every `v ∈ KAlg` has some `q ∈ Q` with
`wRad (2 * r * |Re (q * v)|) ≤ ENNReal.ofReal H_real`. -/
lemma exists_finite_cover_of_mRad_pos (E : ErgodicFactorData) {r : ℝ}
    (hr : r ∈ FAlg) (hr0 : 0 < r) (hm : 0 < E.mRad r) :
    ∃ (H_real : ℝ) (Q : Finset KAlg), 0 < H_real ∧
      ∀ v : KAlg, ∃ q ∈ Q, E.wRad (2 * r * |(q * v : ℂ).re|) ≤ ENNReal.ofReal H_real := by
  let H_real : ℝ := 1 - 2 * Real.log (E.mRad r)
  have hlog_nonpos : Real.log (E.mRad r) ≤ 0 := Real.log_nonpos hm.le (E.mRad_le_one r)
  have hH_pos : 0 < H_real := by dsimp only [H_real]; linarith
  have hexp_lt : Real.exp (-H_real) < E.mRad r ^ 2 := by
    have heq : Real.exp (-H_real) = Real.exp (-1) * E.mRad r ^ 2 := by
      have h1 : -H_real = -1 + 2 * Real.log (E.mRad r) := by dsimp only [H_real]; ring
      rw [h1, Real.exp_add, show 2 * Real.log (E.mRad r) =
        Real.log (E.mRad r) + Real.log (E.mRad r) by ring, Real.exp_add,
        Real.exp_log hm, sq]
    rw [heq]
    have hexp1 : Real.exp (-1 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    nlinarith [sq_pos_of_pos hm]
  refine ⟨H_real, ?_⟩
  by_contra hno
  push Not at hno
  have hfail : ∀ T : Finset KAlg, ∃ v : KAlg,
      ∀ q ∈ T, ENNReal.ofReal H_real < E.wRad (2 * r * |(q * v : ℂ).re|) :=
    fun T ↦ hno T hH_pos
  obtain ⟨Φ₀, hΦ₀⟩ := exists_foelnerSeq_KAlg
  choose v hv using fun N ↦ hfail (Φ₀ N)
  let Ψ : ℕ → Finset KAlg := fun N ↦ v N • Φ₀ N
  have hΨ : IsFoelnerSeq Ψ := isFoelnerSeq_smul hΦ₀ v
  have hlim := E.tendsto_avg_mRad_two_mul_re hr hr0 hΨ
  have hle_exp : ∀ N,
      ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, E.mRad (2 * r * |(u : ℂ).re|) ≤
        Real.exp (-H_real) := by
    intro N
    have hcard_pos : (0 : ℝ) < (Ψ N).card := by exact_mod_cast (hΨ.1 N).card_pos
    have hpt : ∀ u ∈ Ψ N, E.mRad (2 * r * |(u : ℂ).re|) ≤ Real.exp (-H_real) := by
      intro u hu
      rw [Finset.mem_smul_finset] at hu
      obtain ⟨q, hq, rfl⟩ := hu
      have hgt := hv N q hq
      have hcomm : ((v N • q : KAlg) : ℂ) = (q : ℂ) * (v N : ℂ) := by
        simp [smul_eq_mul, Subgroup.coe_mul, Circle.coe_mul, mul_comm]
      rw [hcomm]
      by_cases hm0 : E.mRad (2 * r * |(q * v N : ℂ).re|) = 0
      · rw [hm0]; exact (Real.exp_pos _).le
      · have hm_pos : 0 < E.mRad (2 * r * |(q * v N : ℂ).re|) :=
          lt_of_le_of_ne (E.mRad_nonneg _) (Ne.symm hm0)
        simp only [wRad, ite_eq_right hm0] at hgt
        have hlt_log : H_real < -Real.log (E.mRad (2 * r * |(q * v N : ℂ).re|)) :=
          (ENNReal.ofReal_lt_ofReal_iff (neg_pos.mpr (by
            have hle1 := E.mRad_le_one (2 * r * |(q * v N : ℂ).re|)
            by_contra hge
            have h1 : 0 ≤ Real.log (E.mRad (2 * r * |(q * v N : ℂ).re|)) := by linarith
            have h2 : Real.log (E.mRad (2 * r * |(q * v N : ℂ).re|)) ≤ 0 :=
              Real.log_nonpos hm_pos.le hle1
            have h0 : Real.log (E.mRad (2 * r * |(q * v N : ℂ).re|)) = 0 := le_antisymm h2 h1
            rw [h0, neg_zero, ENNReal.ofReal_zero] at hgt
            exact not_lt_zero hgt))).mp hgt
        have hlt_exp : E.mRad (2 * r * |(q * v N : ℂ).re|) < Real.exp (-H_real) := by
          rw [← Real.exp_log hm_pos]
          exact Real.exp_lt_exp.mpr (by linarith)
        exact hlt_exp.le
    calc ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, E.mRad (2 * r * |(u : ℂ).re|)
        ≤ ((Ψ N).card : ℝ)⁻¹ * ∑ _ ∈ Ψ N, Real.exp (-H_real) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = Real.exp (-H_real) := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  have hge := le_of_tendsto hlim (Eventually.of_forall hle_exp)
  linarith

/-- For every `r ∈ FAlg>0`, `mRad r = 0`. -/
lemma mRad_eq_zero_of_pos (E : ErgodicFactorData) {r : ℝ}
    (hr : r ∈ FAlg) (hr0 : 0 < r) : E.mRad r = 0 := by
  by_contra hne
  have hm_pos : 0 < E.mRad r := lt_of_le_of_ne (E.mRad_nonneg r) (Ne.symm hne)
  obtain ⟨H_real, Q, hH_pos, hQ⟩ := E.exists_finite_cover_of_mRad_pos hr hr0 hm_pos
  let H : ℝ≥0∞ := ENNReal.ofReal H_real
  let A₀ : Set KAlg := {u : KAlg | E.wRad (2 * r * |(u : ℂ).re|) ≤ H}
  obtain ⟨D₀, M₀, c₀, hD₀_pos, hc₀_pos, hc₀_le, hunif⟩ :=
    uniform_interval_bound Q A₀ (fun v ↦ by
      obtain ⟨q, hq, hle⟩ := hQ v
      exact ⟨q, hq, by simpa [A₀, H, Subgroup.coe_mul, Circle.coe_mul] using hle⟩)
      r hr hr0 H E.wRad E.wRad_zero
      (fun A B hA hB hA0 hB0 ↦ E.wRad_abs_sub_le hA hB hA0 hB0)
      (fun u hu ↦ hu)
  let b : ℝ := 2 * r * c₀
  have hb_pos : 0 < b := mul_pos (mul_pos two_pos hr0) hc₀_pos
  let δ : ℝ := Real.exp (-(4 * (M₀ : ℝ) * H_real))
  have hδ_pos : 0 < δ := Real.exp_pos _
  -- Uniform lower bound mRad s ≥ δ on FAlg ∩ (0, b)
  have hlb : ∀ s : FAlg, 0 < (s : ℝ) → (s : ℝ) < b → δ ≤ E.mRad (s : ℝ) := by
    intro s hs0 hsb
    let t : ℝ := (s : ℝ) / (2 * r * (D₀ : ℝ))
    have hD₀_R : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀_pos
    have hden_pos : 0 < 2 * r * (D₀ : ℝ) := mul_pos (mul_pos two_pos hr0) hD₀_R
    have ht_mem : t ∈ FAlg :=
      FAlg.div_mem s.2 (FAlg.mul_mem (FAlg.mul_mem (rat_mem_FAlg 2) hr)
        (by exact_mod_cast rat_mem_FAlg D₀))
    have ht0 : 0 < t := div_pos hs0 hden_pos
    have ht_lt : t < c₀ / (D₀ : ℝ) := by
      dsimp only [t]
      rw [div_lt_div_iff₀ hden_pos hD₀_R]
      have h1 : (s : ℝ) < 2 * r * c₀ := hsb
      nlinarith
    have ht1 : t ≤ 1 := by
      have h1 : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀_pos
      have h2 : c₀ / (D₀ : ℝ) ≤ 1 := (div_le_one hD₀_R).mpr (hc₀_le.trans h1)
      exact ht_lt.le.trans h2
    obtain ⟨v, hv⟩ := exists_kAlg_re_eq ht_mem ht0.le ht1
    have hv_abs : |(v : ℂ).re| = t := by rw [hv, abs_of_pos ht0]
    have hv_lt : |(v : ℂ).re| < c₀ / (D₀ : ℝ) := hv_abs ▸ ht_lt
    have hw_le := hunif v hv_lt
    have hs_eq : 2 * r * (D₀ : ℝ) * |(v : ℂ).re| = (s : ℝ) := by
      rw [hv_abs]; exact mul_div_cancel₀ _ hden_pos.ne'
    rw [hs_eq] at hw_le
    have h4MH : 4 * (M₀ : ℝ≥0∞) * H = ENNReal.ofReal (4 * (M₀ : ℝ) * H_real) := by
      dsimp only [H]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (M₀ : ℝ)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [h4MH] at hw_le
    have hm_ne : E.mRad (s : ℝ) ≠ 0 := by
      intro hm0
      simp only [wRad, ite_eq_left hm0] at hw_le
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hw_le)
    have hm_s_pos : 0 < E.mRad (s : ℝ) := lt_of_le_of_ne (E.mRad_nonneg _) (Ne.symm hm_ne)
    simp only [wRad, ite_eq_right hm_ne] at hw_le
    have hlog_le : -Real.log (E.mRad (s : ℝ)) ≤ 4 * (M₀ : ℝ) * H_real :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw_le
    dsimp only [δ]
    rw [← Real.exp_log hm_s_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Tent function φ supported in [b / 4, 3 * b / 4] ⊂ (0, b)
  let φ : ℝ → ℝ := fun x ↦ max 0 (b / 4 - |x - b / 2|)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun _ ↦ le_max_left 0 _
  have hφ_le : ∀ x, φ x ≤ b / 4 := fun x ↦
    max_le (by positivity) (by linarith [abs_nonneg (x - b / 2)])
  have hφ_zero_out : ∀ x, x ≤ b / 4 ∨ 3 * b / 4 ≤ x → φ x = 0 := by
    intro x hx
    refine max_eq_left ?_
    rcases hx with h1 | h2
    · have : b / 4 ≤ |x - b / 2| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    · have : b / 4 ≤ |x - b / 2| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith
  have hφ_supp_sub : Function.support φ ⊆ Set.Icc (b / 4) (3 * b / 4) := by
    intro x hx
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    exact hx (hφ_zero_out x (hnot.imp le_of_lt le_of_lt))
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp_sub
  have hφ_int_pos : 0 < ∫ x : ℝ, φ x := by
    let I : Set ℝ := Set.Icc (3 * b / 8) (5 * b / 8)
    have hI_meas : MeasurableSet I := measurableSet_Icc
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    have hle1 : ∫ x in I, (b / 8 : ℝ) ≤ ∫ x in I, φ x := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hφ_int.integrableOn hI_meas fun x hx ↦ ?_
      have habs : |x - b / 2| ≤ b / 8 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact le_trans (by linarith) (le_max_right 0 (b / 4 - |x - b / 2|))
    have hle2 : ∫ x in I, φ x ≤ ∫ x : ℝ, φ x :=
      setIntegral_le_integral hφ_int (ae_of_all _ hφ_nn)
    have hconst : ∫ _ in I, (b / 8 : ℝ) = (b / 4) * (b / 8) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
      have hlen : (5 * b / 8 - 3 * b / 8 : ℝ) = b / 4 := by ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)]
    have hpos : 0 < (b / 4) * (b / 8) := by positivity
    linarith
  let φC : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hφC_cont : Continuous φC := Complex.continuous_ofReal.comp hφ_cont
  have hφC_supp : HasCompactSupport φC :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      hφ_supp_sub (by simpa [φC] using hx)
  -- Apply Lemma 2.6 (`lineInt_mul_integral_psi_eq_zero`) with `a = 1`
  have hline0 := lineInt_mul_integral_psi_eq_zero E.hνY (a := 1) one_ne_zero hφC_cont hφC_supp
  have hline_m :
      lineInt (fun t : FAlg ↦ ((φ (t : ℝ) * E.mRad (t : ℝ) : ℝ) : ℂ)) = 0 := by
    have hfn : (fun t : FAlg ↦ φC (t : ℝ) * ∫ d : D, ψ (1 * FAlg.toEAlg t) d ∂E.νY) =
        fun t : FAlg ↦ ((φ (t : ℝ) * E.mRad (t : ℝ) : ℝ) : ℂ) := by
      ext t
      rw [one_mul, E.integral_psi_νY_eq_m, ← E.mRad_coe t]
      simp [φC]
    rwa [hfn] at hline0
  have hbcs_φ : BoundedCompactSupp (fun t : FAlg ↦ φC (t : ℝ)) := by
    refine ⟨⟨b / 4, fun t ↦ ?_⟩, ⟨b, fun t ht ↦ ?_⟩⟩
    · simp only [φC, Complex.norm_real, Real.norm_of_nonneg (hφ_nn _)]
      exact hφ_le (t : ℝ)
    · have h0 : φ (t : ℝ) = 0 := by
        apply hφ_zero_out
        rcases le_or_gt (t : ℝ) 0 with h | h
        · exact Or.inl (by linarith)
        · rw [abs_of_pos h] at ht; exact Or.inr (by linarith)
      simp [φC, h0]
  have hbcs_φm :
      BoundedCompactSupp (fun t : FAlg ↦ ((φ (t : ℝ) * E.mRad (t : ℝ) : ℝ) : ℂ)) := by
    refine ⟨⟨b / 4, fun t ↦ ?_⟩, ⟨b, fun t ht ↦ ?_⟩⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hφ_nn _) (E.mRad_nonneg _))]
      have h1 := hφ_le (t : ℝ)
      have h2 := E.mRad_le_one (t : ℝ)
      nlinarith [hφ_nn (t : ℝ)]
    · have h0 : φ (t : ℝ) = 0 := by
        apply hφ_zero_out
        rcases le_or_gt (t : ℝ) 0 with h | h
        · exact Or.inl (by linarith)
        · rw [abs_of_pos h] at ht; exact Or.inr (by linarith)
      simp [h0]
  let hdiff : FAlg → ℂ := fun t ↦
    ((φ (t : ℝ) * E.mRad (t : ℝ) : ℝ) : ℂ) + (-(δ : ℂ)) * φC (t : ℝ)
  have hbcs_diff : BoundedCompactSupp hdiff := hbcs_φm.add (hbcs_φ.smul (-(δ : ℂ)))
  have hdiff_nn : ∀ t : FAlg, 0 ≤ (hdiff t).re ∧ (hdiff t).im = 0 := by
    intro t
    have hre : (hdiff t).re = φ (t : ℝ) * (E.mRad (t : ℝ) - δ) := by
      simp only [hdiff, φC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
      ring
    have him : (hdiff t).im = 0 := by
      simp only [hdiff, φC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, neg_zero, mul_zero, zero_mul, add_zero]
    refine ⟨?_, him⟩
    rw [hre]
    by_cases hφ0 : φ (t : ℝ) = 0
    · rw [hφ0, zero_mul]
    · have hmem := hφ_supp_sub hφ0
      have ht0 : 0 < (t : ℝ) := by linarith [hmem.1]
      have htb : (t : ℝ) < b := by linarith [hmem.2]
      exact mul_nonneg (hφ_nn _) (sub_nonneg.mpr (hlb t ht0 htb))
  have hge0 := (lineInt_re_nonneg hbcs_diff hdiff_nn).1
  have hline_diff : lineInt hdiff = -((δ * ∫ x : ℝ, φ x : ℝ) : ℂ) := by
    dsimp only [hdiff]
    rw [lineInt_add hbcs_φm (hbcs_φ.smul (-(δ : ℂ))), lineInt_smul (-(δ : ℂ)) hbcs_φ,
      hline_m, zero_add, lineInt_ofReal_continuous_compactSupport hφC_cont hφC_supp]
    simp only [φC, integral_complex_ofReal]
    push_cast; ring
  rw [hline_diff, Complex.neg_re, Complex.ofReal_re] at hge0
  linarith [mul_pos hδ_pos hφ_int_pos]

end ErgodicFactorData

/-- **Section 4.5 Haar Rigidity**: For any `ErgodicFactorData` `E`, every nontrivial
character `ψ z` (`z ≠ 0`) has zero integral with respect to `E.μ`. -/
theorem haar_rigidity_of_factor (E : ErgodicFactorData) :
    ∀ z : EAlg, z ≠ 0 → ∫ d, ψ z d ∂E.μ = 0 := by
  have := E.hμ.isProb
  have : IsFiniteMeasure (E.μ.trim E.hmY) := isFiniteMeasure_trim E.hmY
  intro z hz
  have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr fun h ↦ hz (Subtype.ext h)
  have hm0 : E.m z = 0 := by
    rw [E.m_eq_mRad_norm z]
    exact E.mRad_eq_zero_of_pos (norm_mem_FAlg z) hnorm_pos
  have hsq0 : ∫ d, ‖E.μ[ψ z | E.mY] d‖ ^ 2 ∂E.μ = 0 := by
    rwa [← E.m_eq_integral_sq]
  have hint_ce : Integrable (fun d ↦ ‖E.μ[ψ z | E.mY] d‖) E.μ :=
    integrable_condExp.norm
  have hint_sq : Integrable (fun d ↦ ‖E.μ[ψ z | E.mY] d‖ ^ 2) E.μ := by
    refine Integrable.of_bound
      ((stronglyMeasurable_condExp.mono E.hmY).aestronglyMeasurable.norm.pow 2)
      1 ?_
    filter_upwards [E.ae_norm_condExp_psi_le_one z] with d hd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (E.μ[ψ z | E.mY] d)]
  have hcs := ErgodicFactorData.sq_integral_le_integral_sq hint_ce hint_sq
  rw [hsq0] at hcs
  have hnorm_int0 : ∫ d, ‖E.μ[ψ z | E.mY] d‖ ∂E.μ = 0 := by
    have hnn : 0 ≤ ∫ d, ‖E.μ[ψ z | E.mY] d‖ ∂E.μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    nlinarith
  have hle : ‖∫ d, ψ z d ∂E.μ‖ ≤ 0 := by
    rw [← integral_condExp E.hmY]
    exact (norm_integral_le_integral_norm _).trans_eq hnorm_int0
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Corollary: `E.μ` equals the normalized Haar probability measure on `D`. -/
theorem eq_haar_of_factor (E : ErgodicFactorData) :
    E.μ = Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts D) := by
  have := E.hμ.isProb
  refine measure_ext_psi E.μ _ fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz
    have hhaar : (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts D)) Set.univ = 1 :=
      Measure.haarMeasure_self
    simp [ψ_zero, Measure.real_def, hhaar]
  · rw [haar_rigidity_of_factor E z hz, haar_integral_psi_ne_zero hz]

end Erdos706.Ws38
