/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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

public import Green55.Sec1Basic

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/- ### Section 2: Hermitian Matrix Toolbox

Frobenius norm, Euclidean operator norm, Hermitian trace norm, HS-Lipschitz functional calculus,
Powers–Størmer and unitary factor alignment (Appendix C), Weyl's inequality, and rank-1
eigenprojection perturbation (Lemma 5.2). -/

section HermitianMatrixToolbox

open Matrix
open scoped ComplexOrder

/-- Squared Frobenius (Hilbert–Schmidt) norm $\sum_{i,j} |A_{ij}|^2$. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

/-- Frobenius norm $\|A\|_F = \sqrt{\|A\|_F^2}$. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobSq A)

lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobSq (0 : Matrix m n ℂ) = 0 := by
  simp [frobSq]

lemma frobSq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = (Aᴴ * A).trace.re := by
  unfold frobSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]

lemma frobSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq Aᴴ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

lemma frobSq_eq_trace_mul_conjTranspose_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobSq A = (A * Aᴴ).trace.re := by
  rw [← frobSq_conjTranspose A, frobSq_eq_trace_re, conjTranspose_conjTranspose]

lemma frobSq_mul_unitary_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobSq ((U : Matrix m m ℂ) * A) = frobSq A := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ, ← star_eq_conjTranspose, Unitary.coe_star_mul_self,
    Matrix.one_mul]

lemma frobSq_mul_unitary_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    frobSq (A * (U : Matrix n n ℂ)) = frobSq A := by
  rw [← frobSq_conjTranspose, conjTranspose_mul]
  have h : (U : Matrix n n ℂ)ᴴ = ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [h, frobSq_mul_unitary_left, frobSq_conjTranspose]

lemma frobSq_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobSq ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) = frobSq A := by
  have h : (U : Matrix n n ℂ)ᴴ = ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [h, frobSq_mul_unitary_right, frobSq_mul_unitary_left]

lemma frobSq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    frobSq (Matrix.diagonal d) = ∑ i : n, ‖d i‖ ^ 2 := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma frobSq_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    frobSq A = ∑ i : n, (hA.eigenvalues i) ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hstar : (star hA.eigenvectorUnitary : Matrix n n ℂ) = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    rfl
  rw [hstar, frobSq_conj_unitary, frobSq_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq_abs]

lemma frobSq_sub_expand {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobSq (A - B) = frobSq A + frobSq B - 2 * (Aᴴ * B).trace.re := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, frobSq_eq_trace_re]
  have h1 : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B - Aᴴ * B - Bᴴ * A := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h1, trace_sub, trace_sub, trace_add, Complex.sub_re, Complex.sub_re, Complex.add_re]
  have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have : (Bᴴ * A)ᴴ = Aᴴ * B := by simp [conjTranspose_mul]
    rw [← this, trace_conjTranspose, Complex.star_def, Complex.conj_re]
  linarith

lemma norm_trace_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have hsq : ‖(Aᴴ * B).trace‖ ^ 2 ≤ frobSq A * frobSq B := by
    have htr : (Aᴴ * B).trace = ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
      rw [Matrix.trace, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr]
    calc ‖∑ p : m × n, star (A p.1 p.2) * B p.1 p.2‖ ^ 2
        ≤ (∑ p : m × n, ‖star (A p.1 p.2) * B p.1 p.2‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ = (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = frobSq A * frobSq B := by
          simp only [frobSq, Fintype.sum_prod_type]
  have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : frobSq (A + B) = frobSq A + frobSq B + 2 * (Aᴴ * B).trace.re := by
      have := frobSq_sub_expand A (-B)
      simp only [sub_neg_eq_add, Matrix.mul_neg, trace_neg, Complex.neg_re,
        frobSq, Matrix.neg_apply, norm_neg] at this ⊢
      linarith
    have hcs : (Aᴴ * B).trace.re ≤ frobNorm A * frobNorm B :=
      (Complex.re_le_norm _).trans (norm_trace_mul_le_frobNorm A B)
    rw [hexp, add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  rw [frobNorm, ← Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
  exact Real.sqrt_le_sqrt hsq

lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobSq]

lemma frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm frobSq
  have : (∑ i : m, ∑ j : n, ‖(c • A) i j‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma norm_entry_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ frobNorm A := by
  have h1 : ‖A i j‖ ^ 2 ≤ frobSq A := by
    calc ‖A i j‖ ^ 2 ≤ ∑ j' : n, ‖A i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' : n => ‖A i j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : m, ∑ j' : n, ‖A i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' : m => ∑ j' : n, ‖A i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [frobNorm, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt h1

lemma frobNorm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    unfold frobSq
    calc ∑ i : m, ∑ j : n, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : m, ∑ j : n, (∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ‖B t j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ t : k, A i t * B t j‖ ^ 2
              ≤ (∑ t : k, ‖A i t * B t j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
            _ = (∑ t : k, ‖A i t‖ * ‖B t j‖) ^ 2 := by
                congr 1; refine Finset.sum_congr rfl fun t _ => norm_mul _ _
            _ ≤ (∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ‖B t j‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : m, ∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ∑ j : n, ‖B t j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
  rw [frobNorm, frobNorm, frobNorm, ← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt hsq

lemma frobSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hle := norm_entry_le_frobNorm A i j
    rw [frobNorm, h, Real.sqrt_zero] at hle
    exact norm_le_zero_iff.mp hle
  · intro h; subst h; exact frobSq_zero

/-- Euclidean ($\ell^2 \to \ell^2$) operator norm of a complex matrix. -/
noncomputable def opNormM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 A)‖

lemma opNormM_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ opNormM A :=
  norm_nonneg _

lemma opNormM_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    opNormM (0 : Matrix m n ℂ) = 0 := by
  simp [opNormM]

lemma opNormM_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNormM (A + B) ≤ opNormM A + opNormM B := by
  unfold opNormM
  rw [map_add, map_add]
  exact norm_add_le _ _

lemma opNormM_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNormM (-A) = opNormM A := by
  unfold opNormM
  rw [map_neg, map_neg, norm_neg]

lemma opNormM_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNormM (A - B) ≤ opNormM A + opNormM B := by
  rw [sub_eq_add_neg, ← opNormM_neg B]
  exact opNormM_add_le A (-B)

lemma opNormM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) : opNormM (c • A) = ‖c‖ * opNormM A := by
  unfold opNormM
  rw [map_smul, map_smul, norm_smul]

lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ opNormM A * ‖v‖ := by
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 A)) v
  simpa [opNormM, Matrix.toLpLin_apply] using h

lemma opNormM_le_of_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ n, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ C * ‖v‖) :
    opNormM A ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  simpa [Matrix.toLpLin_apply] using h v

lemma opNormM_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    opNormM (A * B) ≤ opNormM A * opNormM B := by
  apply opNormM_le_of_bound (mul_nonneg (opNormM_nonneg A) (opNormM_nonneg B))
  intro v
  calc ‖WithLp.toLp 2 ((A * B) *ᵥ v.ofLp)‖
      = ‖WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ v.ofLp)).ofLp)‖ := by
        rw [Matrix.mulVec_mulVec]
    _ ≤ opNormM A * ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ := norm_toLp_mulVec_le A _
    _ ≤ opNormM A * (opNormM B * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le B v) (opNormM_nonneg A)
    _ = opNormM A * opNormM B * ‖v‖ := by ring

lemma opNormM_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    opNormM (1 : Matrix n n ℂ) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro v
  simp [Matrix.one_mulVec]

lemma opNormM_unitary_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : opNormM (U : Matrix n n ℂ) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro v
  rw [one_mul]
  have hsq : ‖WithLp.toLp 2 ((U : Matrix n n ℂ) *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have htr : ∀ w : n → ℂ, (∑ i : n, ‖w i‖ ^ 2) = (star w ⬝ᵥ w).re := by
      intro w
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    change (∑ i : n, ‖((U : Matrix n n ℂ) *ᵥ v.ofLp) i‖ ^ 2) = ∑ i : n, ‖v.ofLp i‖ ^ 2
    rw [htr, htr, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 ((U : Matrix n n ℂ) *ᵥ v.ofLp)), norm_nonneg v]

lemma opNormM_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNormM A ≤ frobNorm A := by
  apply opNormM_le_of_bound (frobNorm_nonneg A)
  intro v
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ frobSq A * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : m, ‖(A *ᵥ v.ofLp) i‖ ^ 2) ≤ (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec, dotProduct]
    calc ‖∑ j : n, A i j * v.ofLp j‖ ^ 2
        ≤ (∑ j : n, ‖A i j * v.ofLp j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ = (∑ j : n, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hnn := mul_nonneg (frobNorm_nonneg A) (norm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

lemma opNormM_conjTranspose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) : opNormM Mᴴ ≤ opNormM M := by
  apply opNormM_le_of_bound (opNormM_nonneg M)
  intro v
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg (opNormM_nonneg M) (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hinner : (‖w‖ ^ 2 : ℝ) = (inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have h1 : star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = star (Mᴴ *ᵥ v.ofLp) ⬝ᵥ w.ofLp := by
        rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      have h2 : (star (Mᴴ *ᵥ v.ofLp) ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (star ((Mᴴ *ᵥ v.ofLp) j) * (Mᴴ *ᵥ v.ofLp) j).re = ‖(Mᴴ *ᵥ v.ofLp) j‖ ^ 2
        rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have hconj : (v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp)).re = (star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp)).re := by
        have : star (star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) = v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp) := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        rw [← this, Complex.star_def, Complex.conj_re]
      change ‖w‖ ^ 2 = (v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp)).re
      rw [hconj, h1, h2]
    have hcs : ‖w‖ ^ 2 ≤ opNormM M * ‖w‖ * ‖v‖ := by
      calc ‖w‖ ^ 2 = (inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v).re := hinner
        _ ≤ ‖inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v‖ := Complex.re_le_norm _
        _ ≤ ‖WithLp.toLp 2 (M *ᵥ w.ofLp)‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ (opNormM M * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_toLp_mulVec_le M w) (norm_nonneg v)
    nlinarith

lemma opNormM_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : opNormM Aᴴ = opNormM A := by
  have h2 := opNormM_conjTranspose_le Aᴴ
  rw [conjTranspose_conjTranspose] at h2
  exact le_antisymm (opNormM_conjTranspose_le A) h2

lemma frobNorm_mul_le_opNormM {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ opNormM A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ opNormM A ^ 2 * frobSq B := by
    unfold frobSq
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let v : EuclideanSpace ℂ k := WithLp.toLp 2 (fun t => B t j)
    have hv : ‖v‖ ^ 2 = ∑ t : k, ‖B t j‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    have hAv : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 = ∑ i : m, ‖(A * B) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
    have hle := norm_toLp_mulVec_le A v
    rw [← hAv, ← hv]
    have h0 := norm_nonneg (WithLp.toLp 2 (A *ᵥ v.ofLp))
    nlinarith [mul_nonneg (opNormM_nonneg A) (norm_nonneg v)]
  have hnn := mul_nonneg (opNormM_nonneg A) (frobNorm_nonneg B)
  rw [frobNorm, ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

lemma frobNorm_mul_le_frobNorm_opNormM {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * opNormM B := by
  have h1 : frobNorm (A * B) = frobNorm (Bᴴ * Aᴴ) := by
    simp only [frobNorm, ← conjTranspose_mul, frobSq_conjTranspose]
  rw [h1, mul_comm, ← opNormM_conjTranspose B]
  have h2 : frobNorm Aᴴ = frobNorm A := by simp only [frobNorm, frobSq_conjTranspose]
  rw [← h2]
  exact frobNorm_mul_le_opNormM Bᴴ Aᴴ

lemma norm_entry_le_opNormM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ opNormM A := by
  let ej : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    have : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ t : n, ‖Pi.single (M := fun _ => ℂ) j (1 : ℂ) t‖ ^ 2 = 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    nlinarith [norm_nonneg ej]
  have h1 : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ := by
    have hle : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcol : (A *ᵥ ej.ofLp) i = A i j := by simp [ej]
      change ‖A i j‖ ^ 2 ≤ ∑ k : m, ‖(A *ᵥ ej.ofLp) k‖ ^ 2
      rw [← hcol]
      exact Finset.single_le_sum (f := fun k : m => ‖(A *ᵥ ej.ofLp) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j), norm_nonneg (WithLp.toLp 2 (A *ᵥ ej.ofLp))]
  calc ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ := h1
    _ ≤ opNormM A * ‖ej‖ := norm_toLp_mulVec_le A ej
    _ = opNormM A := by rw [hej, mul_one]

lemma abs_eigenvalue_le_opNormM {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ opNormM A := by
  have hv := hA.eigenvectorBasis.orthonormal.1 i
  have hmul := hA.mulVec_eigenvectorBasis i
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖ = |hA.eigenvalues i| := by
    have : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) =
        (hA.eigenvalues i) • (hA.eigenvectorBasis i) := by
      ext k; exact congr_fun hmul k
    rw [this, norm_smul, Real.norm_eq_abs, hv, mul_one]
  calc |hA.eigenvalues i| = ‖WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖ := hnorm.symm
    _ ≤ opNormM A * ‖hA.eigenvectorBasis i‖ := norm_toLp_mulVec_le A _
    _ = opNormM A := by rw [hv, mul_one]

lemma opNormM_hermitian_le_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : n, |hA.eigenvalues i| ≤ C) : opNormM A ≤ C := by
  apply opNormM_le_of_bound hC
  intro v
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    let b := hA.eigenvectorBasis
    have hv_sum : v = ∑ i : n, b.repr v i • b i := (b.sum_repr v).symm
    have hAv : WithLp.toLp 2 (A *ᵥ v.ofLp) =
        ∑ i : n, ((hA.eigenvalues i : ℂ) * b.repr v i) • b i := by
      have h1 : A *ᵥ v.ofLp = ∑ i : n, ((hA.eigenvalues i : ℂ) * b.repr v i) • (b i).ofLp := by
        conv_lhs => rw [hv_sum]
        have hlin : (∑ i : n, b.repr v i • b i).ofLp = ∑ i : n, b.repr v i • (b i).ofLp := by
          ext k; simp
        rw [hlin, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i]
        ext k; simp [b, Complex.real_smul]; ring
      ext k
      have hk := congr_fun h1 k
      simpa using hk
    have hnorm_Av : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 =
        ∑ i : n, (hA.eigenvalues i) ^ 2 * ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map (WithLp.toLp 2 (A *ᵥ v.ofLp)), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAv, b.repr_apply_apply, inner_sum]
      have hterm : ∀ j : n, inner ℂ (b i) (((hA.eigenvalues j : ℂ) * b.repr v j) • b j) =
          if i = j then (hA.eigenvalues j : ℂ) * b.repr v j else 0 := by
        intro j
        rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : n, ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [hnorm_Av, hnorm_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := h i
    have hsqi : (hA.eigenvalues i) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (hA.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right hsqi (sq_nonneg _)
  have hnn := mul_nonneg hC (norm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow]
  exact Real.sqrt_le_sqrt hsq

/- #### Functional calculus helpers & HS-Lipschitz inequality (109) -/

lemma isHermitian_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) :
    (hA.cfc q).IsHermitian := by
  unfold Matrix.IsHermitian.cfc
  rw [Matrix.IsHermitian, ← star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
    star_mul, star_mul, star_star, mul_assoc]
  congr 2
  rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext i j
  simp [Matrix.diagonal_apply]

lemma cfc_mul_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

lemma cfc_add_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_add, Matrix.diagonal_add]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

lemma cfc_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : hA.cfc id = A := by
  unfold Matrix.IsHermitian.cfc
  exact hA.spectral_theorem.symm

lemma cfc_const_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : hA.cfc (fun _ => 1) = 1 := by
  unfold Matrix.IsHermitian.cfc
  have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) = (1 : Matrix n n ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this, map_one]

lemma cfc_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {q : ℝ → ℝ}
    (hq : ∀ i : n, 0 ≤ q (hA.eigenvalues i)) : (hA.cfc q).PosSemidef := by
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ q ∘ hA.eigenvalues) : Matrix n n ℂ).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; simp [hq i]
  have hstar : (star hA.eigenvectorUnitary : Matrix n n ℂ) = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    rfl
  rw [hstar]
  exact hdiag.mul_mul_conjTranspose_same _

lemma opNormM_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ i : n, |q (hA.eigenvalues i)| ≤ C) : opNormM (hA.cfc q) ≤ C := by
  have hcfc : hA.cfc q = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)) *
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  rw [hcfc]
  have hdiag : opNormM (Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ))) ≤ C := by
    apply opNormM_le_of_bound hC
    intro v
    have hsq : ‖WithLp.toLp 2 (Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ)) *ᵥ v.ofLp)‖ ^ 2 ≤
        C ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖(Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ)) *ᵥ v.ofLp) i‖ ^ 2 ≤
        C ^ 2 * ‖v.ofLp i‖ ^ 2
      simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hqi : |q (hA.eigenvalues i)| ^ 2 ≤ C ^ 2 := by
        nlinarith [hq i, abs_nonneg (q (hA.eigenvalues i))]
      exact mul_le_mul_of_nonneg_right hqi (sq_nonneg _)
    have hnn := mul_nonneg hC (norm_nonneg v)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow]
    exact Real.sqrt_le_sqrt hsq
  calc opNormM ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)) *
          ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ))
      ≤ opNormM ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ))) *
        opNormM ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
        opNormM_mul_le _ _
    _ ≤ (opNormM (hA.eigenvectorUnitary : Matrix n n ℂ) *
          opNormM (Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)))) * 1 :=
        mul_le_mul (opNormM_mul_le _ _) (opNormM_unitary_le_one _)
          (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
    _ ≤ (1 * C) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (opNormM_unitary_le_one _) hdiag (opNormM_nonneg _) zero_le_one)
          zero_le_one
    _ = C := by ring

/-- HS-Lipschitz inequality (Equation (109)): for any `L`-Lipschitz scalar function `q`,
$\|q(A) - q(B)\|_F^2 \le L^2 \|A - B\|_F^2$. -/
lemma frobSq_cfc_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hq : ∀ x y, |q x - q y| ≤ L * |x - y|) :
    frobSq (hA.cfc q - hB.cfc q) ≤ L ^ 2 * frobSq (A - B) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix n n ℂ := ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (V : Matrix n n ℂ)
  have hconj : ∀ (f g : ℝ → ℝ),
      frobSq (hA.cfc f - hB.cfc g) =
      ∑ i : n, ∑ j : n, (f (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2 := by
    intro f g
    have h1 : frobSq (hA.cfc f - hB.cfc g) =
        frobSq (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (hA.cfc f - hB.cfc g) * (V : Matrix n n ℂ)) := by
      rw [frobSq_mul_unitary_right, frobSq_mul_unitary_left]
    rw [h1]
    have hmat : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (hA.cfc f - hB.cfc g) *
        (V : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W -
        W * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
      have hU : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self U
      have hV : (star V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self V
      have hleft : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (hA.cfc f * (V : Matrix n n ℂ)) =
          Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
            (star U : Matrix n n ℂ)) * (V : Matrix n n ℂ)) = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
          Matrix.mul_assoc]
        rfl
      have hright : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (hB.cfc g * (V : Matrix n n ℂ)) =
          W * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((V : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hB.eigenvalues) *
            (star V : Matrix n n ℂ)) * (V : Matrix n n ℂ)) = _
        rw [Matrix.mul_assoc ((V : Matrix n n ℂ) * _), hV, Matrix.mul_one, ← Matrix.mul_assoc]
        rfl
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, hleft, hright]
    rw [hmat]
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_comm (W i j), ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hid : frobSq (A - B) =
      ∑ i : n, ∑ j : n, (id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2 := by
    have := hconj id id
    rwa [cfc_id hA, cfc_id hB] at this
  rw [hconj q q, hid, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hij := hq (hA.eigenvalues i) (hB.eigenvalues j)
  have hsq : (q (hA.eigenvalues i) - q (hB.eigenvalues j)) ^ 2 ≤
      L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 := by
    rw [← sq_abs (q _ - q _), ← sq_abs (hA.eigenvalues i - hB.eigenvalues j)]
    have h0 := abs_nonneg (q (hA.eigenvalues i) - q (hB.eigenvalues j))
    have h1 := mul_nonneg hL (abs_nonneg (hA.eigenvalues i - hB.eigenvalues j))
    nlinarith
  calc (q (hA.eigenvalues i) - q (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2
      ≤ L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖W i j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = L ^ 2 * ((id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2) := by
        simp [mul_assoc]

/- #### Hermitian Trace Norm & Appendix C (Lemmas C.1 and C.2) -/

/-- Trace norm of a Hermitian matrix: $\sum_i |\lambda_i(A)|$. -/
noncomputable def traceNormH {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : n, |hA.eigenvalues i|

lemma traceNormH_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ traceNormH hA :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma traceNormH_le_sqrt_mul_frobNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNormH hA ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm A := by
  have hsq : traceNormH hA ^ 2 ≤ (Fintype.card n : ℝ) * frobSq A := by
    unfold traceNormH
    rw [frobSq_isHermitian hA]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : n => (1 : ℝ)) (fun i : n => |hA.eigenvalues i|)
    simpa [sq_abs] using h1
  have hnn := mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) (frobNorm_nonneg A)
  rw [← Real.sqrt_sq (traceNormH_nonneg hA), ← Real.sqrt_sq hnn, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

/-- Dual bound: for any contraction $W$ ($\|W\|_{\mathrm{op}} \le 1$) and Hermitian $A$,
$|\mathrm{Tr}(W A)| \le \|A\|_1$. -/
lemma norm_trace_mul_le_traceNormH {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {W : Matrix n n ℂ} (hW : opNormM W ≤ 1) :
    ‖(W * A).trace‖ ≤ traceNormH hA := by
  let U := hA.eigenvectorUnitary
  let M : Matrix n n ℂ := ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * W * (U : Matrix n n ℂ)
  have htr : (W * A).trace = ∑ i : n, M i i * (hA.eigenvalues i : ℂ) := by
    have h1 : (W * A).trace = (M * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have ha : W * ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ)) =
          (W * (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
          (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      have hb : (star U : Matrix n n ℂ) *
          (W * (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
          M * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
        simp only [M, Unitary.coe_star, Matrix.mul_assoc]
      change (W * ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ))).trace = _
      rw [ha, Matrix.trace_mul_comm, hb]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_diagonal]
  have hM_op : opNormM M ≤ 1 := by
    calc opNormM M ≤ opNormM (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * W) *
            opNormM (U : Matrix n n ℂ) := opNormM_mul_le _ _
      _ ≤ (opNormM ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * opNormM W) * 1 :=
          mul_le_mul (opNormM_mul_le _ _) (opNormM_unitary_le_one U)
            (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (opNormM_unitary_le_one (star U)) hW (opNormM_nonneg _) zero_le_one)
            zero_le_one
      _ = 1 := by ring
  rw [htr]
  calc ‖∑ i : n, M i i * (hA.eigenvalues i : ℂ)‖
      ≤ ∑ i : n, ‖M i i * (hA.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, |hA.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdiag : ‖M i i‖ ≤ 1 := (norm_entry_le_opNormM M i i).trans hM_op
        exact mul_le_of_le_one_left (abs_nonneg _) hdiag

lemma traceNormH_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNormH (hA.add hB) ≤ traceNormH hA + traceNormH hB := by
  let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let W := (hA.add hB).cfc sgn
  have hW_op : opNormM W ≤ 1 := by
    apply opNormM_cfc_le (hA.add hB) sgn zero_le_one
    intro i; dsimp only [sgn]; split_ifs <;> norm_num
  have htr : traceNormH (hA.add hB) = (W * (A + B)).trace.re := by
    have hprod : W * (A + B) = (hA.add hB).cfc (fun x => sgn x * x) := by
      conv_lhs => rw [← cfc_id (hA.add hB)]
      exact cfc_mul_cfc (hA.add hB) sgn id
    rw [hprod]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    unfold traceNormH
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]; exact (Complex.ofReal_re _).symm
    · push Not at h; rw [neg_one_mul, abs_of_neg h]; exact (Complex.ofReal_re _).symm
  rw [htr, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  calc (W * A).trace.re + (W * B).trace.re
      ≤ ‖(W * A).trace‖ + ‖(W * B).trace‖ := add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ traceNormH hA + traceNormH hB :=
        add_le_add (norm_trace_mul_le_traceNormH hA hW_op) (norm_trace_mul_le_traceNormH hB hW_op)

/-- Lemma C.1 (Powers–Størmer square-root inequality): for PSD matrices `M, N`,
$\|M^{1/2} - N^{1/2}\|_F^2 \le \|M - N\|_1$. -/
lemma powers_stormer_frobSq {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    frobSq (hM.1.cfc Real.sqrt - hN.1.cfc Real.sqrt) ≤ traceNormH (hM.1.sub hN.1) := by
  let A := hM.1.cfc Real.sqrt
  let B := hN.1.cfc Real.sqrt
  let S := A - B
  have hA_herm : A.IsHermitian := isHermitian_cfc hM.1 Real.sqrt
  have hB_herm : B.IsHermitian := isHermitian_cfc hN.1 Real.sqrt
  have hS : S.IsHermitian := hA_herm.sub hB_herm
  have hA_psd : A.PosSemidef := cfc_posSemidef hM.1 (fun _ => Real.sqrt_nonneg _)
  have hB_psd : B.PosSemidef := cfc_posSemidef hN.1 (fun _ => Real.sqrt_nonneg _)
  have hA2 : A * A = M := by
    rw [cfc_mul_cfc]
    have hdiag : hM.1.cfc (fun x => Real.sqrt x * Real.sqrt x) = hM.1.cfc id := by
      unfold Matrix.IsHermitian.cfc
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
      · simp [h]
    rw [hdiag, cfc_id]
  have hB2 : B * B = N := by
    rw [cfc_mul_cfc]
    have hdiag : hN.1.cfc (fun x => Real.sqrt x * Real.sqrt x) = hN.1.cfc id := by
      unfold Matrix.IsHermitian.cfc
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hN.eigenvalues_nonneg i)]
      · simp [h]
    rw [hdiag, cfc_id]
  let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let W := hS.cfc sgn
  have hW_op : opNormM W ≤ 1 := by
    apply opNormM_cfc_le hS sgn zero_le_one
    intro i; dsimp only [sgn]; split_ifs <;> norm_num
  have hWS : W * S = hS.cfc abs := by
    conv_lhs => rw [← cfc_id hS]
    rw [cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
    · simp [h]
  have hSW : S * W = hS.cfc abs := by
    conv_lhs => rw [← cfc_id hS]
    rw [cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
    · simp [h]
  have htr_eq : (W * (M - N)).trace = (hS.cfc abs * (A + B)).trace := by
    have hMN : M - N = A * S + S * B := by
      simp only [S, Matrix.mul_sub, Matrix.sub_mul, hA2, hB2]; abel
    rw [hMN, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
    have h1 : (W * (A * S)).trace = (hS.cfc abs * A).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSW]
    have h2 : (W * (S * B)).trace = (hS.cfc abs * B).trace := by
      rw [← Matrix.mul_assoc, hWS]
    rw [h1, h2]
  have hdiag_le : frobSq S ≤ (hS.cfc abs * (A + B)).trace.re := by
    rw [frobSq_isHermitian hS]
    let U := hS.eigenvectorUnitary
    have htr_abs : (hS.cfc abs * (A + B)).trace.re =
        ∑ i : n, |hS.eigenvalues i| *
          (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re := by
      have h1 : (hS.cfc abs * (A + B)).trace =
          (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            ((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ))).trace := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change (((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            (star U : Matrix n n ℂ)) * (A + B)).trace = _
        have ha : ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            (star U : Matrix n n ℂ)) * (A + B) =
            (U : Matrix n n ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
              ((star U : Matrix n n ℂ) * (A + B))) := by simp only [Matrix.mul_assoc]
        rw [ha, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, Matrix.diagonal_mul]
    rw [htr_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag_quad : ∀ (X : Matrix n n ℂ),
        (((star U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)) i i) =
        star (hS.eigenvectorBasis i).ofLp ⬝ᵥ (X *ᵥ (hS.eigenvectorBasis i).ofLp) := by
      intro X
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, U, star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Complex.star_def]
      rw [Finset.sum_comm]
    have hAii : 0 ≤ (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re := by
      rw [hdiag_quad A]; exact hA_psd.re_dotProduct_nonneg _
    have hBii : 0 ≤ (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      rw [hdiag_quad B]; exact hB_psd.re_dotProduct_nonneg _
    have hSii : (((star U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) i i).re = hS.eigenvalues i := by
      have hconj := hS.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hconj
      have := congr_fun (congr_fun hconj i) i
      simpa [U] using congr_arg Complex.re this
    have hadd : (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re =
        (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re +
        (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      simp [Matrix.mul_add, Matrix.add_mul]
    have hsub : (((star U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) i i).re =
        (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re -
        (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      simp [S, Matrix.mul_sub, Matrix.sub_mul]
    have habs_le : |hS.eigenvalues i| ≤
        (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re := by
      rw [hadd, ← hSii, hsub, abs_le]
      constructor <;> linarith
    calc (hS.eigenvalues i) ^ 2 = |hS.eigenvalues i| * |hS.eigenvalues i| := by
          rw [← sq_abs, sq]
      _ ≤ |hS.eigenvalues i| * (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
  calc frobSq S ≤ (hS.cfc abs * (A + B)).trace.re := hdiag_le
    _ = (W * (M - N)).trace.re := by rw [htr_eq]
    _ ≤ ‖(W * (M - N)).trace‖ := Complex.re_le_norm _
    _ ≤ traceNormH (hM.1.sub hN.1) := norm_trace_mul_le_traceNormH (hM.1.sub hN.1) hW_op

/-- Polar unitary maximization: for any square complex matrix `A`, there is a unitary `D`
whose trace pairing $\mathrm{Re}\,\mathrm{Tr}(A D)$ dominates $\mathrm{Re}\,\mathrm{Tr}(A C)$
for every contraction `C` ($\|C\|_{\mathrm{op}} \le 1$). -/
lemma exists_unitary_max_re_trace {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r r ℂ) :
    ∃ D : Matrix.unitaryGroup r ℂ, ∀ C : Matrix r r ℂ, opNormM C ≤ 1 →
      (A * C).trace.re ≤ (A * (D : Matrix r r ℂ)).trace.re := by
  let H := Aᴴ * A
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := hH_psd.1
  let Q := hH.eigenvectorUnitary
  let σ : r → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hAq_inner : ∀ i j : r,
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis i).ofLp))
              (WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)) =
      if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (A *ᵥ (hH.eigenvectorBasis i).ofLp) ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis j).ofLp) = _
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hmul : (Aᴴ * A) *ᵥ (hH.eigenvectorBasis j).ofLp =
        (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      simpa [H, Complex.real_smul] using hH.mulVec_eigenvectorBasis j
    rw [hmul, dotProduct_smul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j]
    split_ifs with h1
    · subst h1; simp
    · simp
  let s : Set r := {i : r | 0 < σ i}
  let v : r → EuclideanSpace ℂ r := fun i =>
    ((σ i)⁻¹ : ℂ) • WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis i).ofLp)
  have horth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right, hAq_inner,
      RCLike.conj_inv, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < σ i := hi
      have hsq : (hH.eigenvalues i : ℝ) = σ i ^ 2 := (Real.sq_sqrt (hH_psd.eigenvalues_nonneg i)).symm
      simp only [↓reduceIte, hsq, Complex.ofReal_pow]
      have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congr_arg Subtype.val h)
      simp [hij, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ r) = Fintype.card r := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let UL : Matrix.unitaryGroup r ℂ :=
    ⟨(EuclideanSpace.basisFun r ℂ).toBasis.toMatrix b.toBasis,
     (EuclideanSpace.basisFun r ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let D : Matrix.unitaryGroup r ℂ := Q * star UL
  refine ⟨D, fun C hC => ?_⟩
  have hAQ : A * (Q : Matrix r r ℂ) = (UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) := by
    ext k j
    have hcol : (A * (Q : Matrix r r ℂ)) k j = (A *ᵥ (hH.eigenvectorBasis j).ofLp) k := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hULcol : ∀ i, (UL : Matrix r r ℂ) k i = (b i).ofLp k := fun i => rfl
    rw [hcol, Matrix.mul_diagonal, hULcol]
    by_cases hpos : 0 < σ j
    · have hbj : b j = v j := hb j hpos
      rw [hbj]
      change (A *ᵥ (hH.eigenvectorBasis j).ofLp) k =
        ((σ j)⁻¹ : ℂ) * (A *ᵥ (hH.eigenvectorBasis j).ofLp) k * (σ j : ℂ)
      have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    · have hσ0 : σ j = 0 := le_antisymm (not_lt.mp hpos) (hσ_nonneg j)
      have hlam0 : hH.eigenvalues j = 0 := by
        have := Real.sq_sqrt (hH_psd.eigenvalues_nonneg j)
        nlinarith [show σ j = 0 from hσ0]
      have hnorm0 : ‖WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)‖ ^ 2 = 0 := by
        have := hAq_inner j j
        rw [ite_eq_left rfl, hlam0, Complex.ofReal_zero, inner_self_eq_norm_sq_to_K] at this
        change ((‖WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)‖ : ℂ) ^ 2) = 0 at this
        rw [← Complex.ofReal_pow, Complex.ofReal_eq_zero] at this
        exact this
      have hvec0 : WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hk0 : (A *ᵥ (hH.eigenvectorBasis j).ofLp) k = 0 := congr_fun (congr_arg WithLp.ofLp hvec0) k
      rw [hk0, hσ0, Complex.ofReal_zero, mul_zero]
  have hAD : A * (D : Matrix r r ℂ) =
      (UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) * (star UL : Matrix r r ℂ) := by
    change A * ((Q : Matrix r r ℂ) * (star UL : Matrix r r ℂ)) = _
    rw [← Matrix.mul_assoc, hAQ]
  have htrD : (A * (D : Matrix r r ℂ)).trace.re = ∑ i : r, σ i := by
    rw [hAD, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  let M : Matrix r r ℂ :=
    ((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
    ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C * (UL : Matrix r r ℂ)
  have htrC : (A * C).trace = ∑ i : r, (σ i : ℂ) * M i i := by
    have hAC : A * C = (A * (D : Matrix r r ℂ)) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D : Matrix r r ℂ), Unitary.coe_mul_star_self,
        Matrix.one_mul]
    have htr1 : (A * C).trace = (Matrix.diagonal (fun i => (σ i : ℂ)) * M).trace := by
      rw [hAC, hAD]
      have ha : ((UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) *
          (star UL : Matrix r r ℂ)) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) =
          (UL : Matrix r r ℂ) * (Matrix.diagonal (fun i => (σ i : ℂ)) *
            ((star UL : Matrix r r ℂ) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C))) := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1
      simp only [M, Unitary.coe_star, Matrix.mul_assoc]
    rw [htr1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hM_op : opNormM M ≤ 1 := by
    have h1 : opNormM (((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
        ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)) ≤ 1 :=
      (opNormM_mul_le _ _).trans <|
        (mul_le_mul (opNormM_unitary_le_one (star UL)) (opNormM_unitary_le_one (star D))
          (opNormM_nonneg _) zero_le_one).trans (by norm_num)
    have h2 : opNormM (((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
        ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) ≤ 1 :=
      (opNormM_mul_le _ _).trans <|
        (mul_le_mul h1 hC (opNormM_nonneg _) zero_le_one).trans (by norm_num)
    exact (opNormM_mul_le _ _).trans <|
      (mul_le_mul h2 (opNormM_unitary_le_one UL) (opNormM_nonneg _) zero_le_one).trans (by norm_num)
  rw [htrD, htrC, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ((σ i : ℂ) * M i i).re ≤ ‖(σ i : ℂ) * M i i‖ := Complex.re_le_norm _
    _ = σ i * ‖M i i‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_nonneg i)]
    _ ≤ σ i * 1 := mul_le_mul_of_nonneg_left ((norm_entry_le_opNormM M i i).trans hM_op) (hσ_nonneg i)
    _ = σ i := mul_one _

/-- Lemma C.2 (Transferring a symmetry to a factor): for `Z : Matrix m r ℂ`, `ρ = Z * Zᴴ`,
and unitary `U`, some unitary `D` satisfies $\|U Z - Z D\|_F^2 \le \|U \rho U^* - \rho\|_1$. -/
lemma exists_unitary_factor_align {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    (Z : Matrix m r ℂ) (U : Matrix.unitaryGroup m ℂ) :
    let ρ := Z * Zᴴ
    let ρ' := (U : Matrix m m ℂ) * ρ * (U : Matrix m m ℂ)ᴴ
    have hρ : ρ.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Z
    have hρ' : ρ'.IsHermitian := by
      show ((U : Matrix m m ℂ) * (Z * Zᴴ) * (U : Matrix m m ℂ)ᴴ).IsHermitian
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hρ.eq]
      simp only [ρ, Matrix.mul_assoc]
    ∃ D : Matrix.unitaryGroup r ℂ,
      frobSq ((U : Matrix m m ℂ) * Z - Z * (D : Matrix r r ℂ)) ≤ traceNormH (hρ'.sub hρ) := by
  intro ρ ρ' hρ hρ'
  have hρ_psd : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have hρ'_psd : ρ'.PosSemidef := hρ_psd.mul_mul_conjTranspose_same (U : Matrix m m ℂ)
  let Q := hρ.eigenvectorUnitary
  let invSqrt : ℝ → ℝ := fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0
  let V : Matrix m r ℂ := hρ.cfc invSqrt * Z
  have hVV : V * Vᴴ = hρ.cfc (fun x => if 0 < x then 1 else 0) := by
    have hV_star : Vᴴ = Zᴴ * hρ.cfc invSqrt := by
      rw [conjTranspose_mul, (isHermitian_cfc hρ invSqrt).eq]
    have hmid : hρ.cfc invSqrt * (ρ * hρ.cfc invSqrt) =
        hρ.cfc invSqrt * (hρ.cfc id * hρ.cfc invSqrt) := by
      rw [cfc_id hρ]
    rw [hV_star, Matrix.mul_assoc, ← Matrix.mul_assoc Z, show Z * Zᴴ = ρ from rfl, hmid,
      cfc_mul_cfc, cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, invSqrt]
      split_ifs with hpos
      · have hne : Real.sqrt (hρ.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsq : Real.sqrt (hρ.eigenvalues i) ^ 2 = hρ.eigenvalues i :=
          Real.sq_sqrt hpos.le
        field_simp
        rw [hsq, div_self hpos.ne']
      · simp
    · simp [hij]
  have hsqrtV : hρ.cfc Real.sqrt * V = Z := by
    have hprojZ : hρ.cfc (fun x => if 0 < x then 1 else 0) * Z = Z := by
      have hker : frobSq ((1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * Z) = 0 := by
        rw [frobSq_eq_trace_mul_conjTranspose_re]
        have hP : (hρ.cfc (fun x => if 0 < x then 1 else 0)).IsHermitian :=
          isHermitian_cfc hρ _
        have h1P : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)).IsHermitian :=
          Matrix.isHermitian_one.sub hP
        rw [conjTranspose_mul, h1P.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Z,
          show Z * Zᴴ = ρ from rfl]
        have hzero : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * ρ = 0 := by
          have h1 : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * ρ =
              (hρ.cfc (fun _ => 1) - hρ.cfc (fun x => if 0 < x then 1 else 0)) * hρ.cfc id := by
            rw [cfc_const_one hρ, cfc_id hρ]
          rw [h1, Matrix.sub_mul, cfc_mul_cfc, cfc_mul_cfc, sub_eq_zero]
          unfold Matrix.IsHermitian.cfc; congr 1; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
            split_ifs with hpos
            · simp
            · have h0 := hρ_psd.eigenvalues_nonneg i
              have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) h0
              simp [heq]
          · simp [hij]
        rw [← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      have hzero := (frobSq_eq_zero_iff _).mp hker
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
      exact hzero.symm
    have hmul : hρ.cfc Real.sqrt * hρ.cfc invSqrt = hρ.cfc (fun x => if 0 < x then 1 else 0) := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, invSqrt]
        split_ifs with hpos
        · simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
        · simp
      · simp [hij]
    rw [← Matrix.mul_assoc, hmul, hprojZ]
  have hV_op : opNormM V ≤ 1 := by
    rw [← opNormM_conjTranspose V]
    apply opNormM_le_of_bound zero_le_one
    intro v
    rw [one_mul]
    have hsq : ‖WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)‖ ^ 2 = (star v.ofLp ⬝ᵥ ((V * Vᴴ) *ᵥ v.ofLp)).re := by
        rw [EuclideanSpace.norm_sq_eq]
        have hdot : (star (Vᴴ *ᵥ v.ofLp) ⬝ᵥ (Vᴴ *ᵥ v.ofLp)).re = ∑ j : r, ‖(Vᴴ *ᵥ v.ofLp) j‖ ^ 2 := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
        change (∑ j : r, ‖(Vᴴ *ᵥ v.ofLp) j‖ ^ 2) = _
        rw [← hdot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      rw [h1, hVV]
      have hle : (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)).re ≤
          ‖v‖ ^ 2 := by
        have hcs : (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)).re ≤
            ‖WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)‖ * ‖v‖ := by
          have := norm_inner_le_norm (𝕜 := ℂ) v (WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))
          rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm] at this
          have hre := Complex.re_le_norm (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))
          linarith [mul_comm ‖v‖ ‖WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)‖]
        have hop : opNormM (hρ.cfc (fun x => if 0 < x then 1 else 0)) ≤ 1 := by
          apply opNormM_cfc_le hρ _ zero_le_one
          intro i; split_ifs <;> norm_num
        have hmv := norm_toLp_mulVec_le (hρ.cfc (fun x => if 0 < x then 1 else 0)) v
        nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))]
      exact hle
    nlinarith [norm_nonneg (WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)), norm_nonneg v]
  let C : Matrix r r ℂ := Vᴴ * (U : Matrix m m ℂ)ᴴ * V
  have hC_op : opNormM C ≤ 1 := by
    have hUh : opNormM (U : Matrix m m ℂ)ᴴ ≤ 1 := by
      rw [opNormM_conjTranspose]; exact opNormM_unitary_le_one U
    have hVh : opNormM Vᴴ ≤ 1 := by rw [opNormM_conjTranspose]; exact hV_op
    calc opNormM C ≤ opNormM (Vᴴ * (U : Matrix m m ℂ)ᴴ) * opNormM V := opNormM_mul_le _ _
      _ ≤ (opNormM Vᴴ * opNormM (U : Matrix m m ℂ)ᴴ) * 1 :=
          mul_le_mul (opNormM_mul_le _ _) hV_op
            (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hVh hUh (opNormM_nonneg _) zero_le_one) zero_le_one
      _ = 1 := by ring
  obtain ⟨D, hD⟩ := exists_unitary_max_re_trace (Zᴴ * (U : Matrix m m ℂ) * Z)
  refine ⟨star D, ?_⟩
  have htr_C : (Zᴴ * (U : Matrix m m ℂ) * Z * C).trace =
      (hρ.cfc Real.sqrt * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
    have hV_star_sqrt : Zᴴ = Vᴴ * hρ.cfc Real.sqrt := by
      rw [← hsqrtV, conjTranspose_mul, (isHermitian_cfc hρ Real.sqrt).eq]
    have hPsqrt : hρ.cfc (fun x => if 0 < x then 1 else 0) * hρ.cfc Real.sqrt = hρ.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        split_ifs with hpos
        · simp
        · have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hρ_psd.eigenvalues_nonneg i)
          simp [heq]
      · simp [hij]
    have hsqrtP : hρ.cfc Real.sqrt * hρ.cfc (fun x => if 0 < x then 1 else 0) = hρ.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        split_ifs with hpos
        · simp
        · have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hρ_psd.eigenvalues_nonneg i)
          simp [heq]
      · simp [hij]
    have hcyc : (Zᴴ * (U : Matrix m m ℂ) * Z * C).trace =
        ((V * Vᴴ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * (V * Vᴴ)) *
          (U : Matrix m m ℂ)ᴴ).trace := by
      rw [hV_star_sqrt, ← hsqrtV, show C = Vᴴ * (U : Matrix m m ℂ)ᴴ * V from rfl]
      have ha : Vᴴ * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * V) *
          (Vᴴ * (U : Matrix m m ℂ)ᴴ * V) =
          (Vᴴ * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * V) *
            Vᴴ * (U : Matrix m m ℂ)ᴴ) * V := by simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [hcyc, hVV, hPsqrt, hsqrtP]
    simp only [Matrix.mul_assoc]
  have hsqrt_sq : hρ.cfc Real.sqrt * hρ.cfc Real.sqrt = ρ := by
    rw [cfc_mul_cfc]
    have : hρ.cfc (fun x => Real.sqrt x * Real.sqrt x) = hρ.cfc id := by
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
        rw [Real.mul_self_sqrt (hρ_psd.eigenvalues_nonneg i)]
      · simp [hij]
    rw [this, cfc_id]
  have hsqrt_ρ' : hρ'.cfc Real.sqrt = (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ := by
    have hS_herm : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (isHermitian_cfc hρ Real.sqrt).eq]
      simp only [Matrix.mul_assoc]
    have hS_psd : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ).PosSemidef :=
      (cfc_posSemidef hρ (fun _ => Real.sqrt_nonneg _)).mul_mul_conjTranspose_same _
    have hsq_eq : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
        ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = ρ' := by
      have hU1 : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := Unitary.coe_star_mul_self U
      calc ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
            ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)
          = (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) *
            hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * hρ.cfc Real.sqrt) * (U : Matrix m m ℂ)ᴴ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ρ' := by rw [hsqrt_sq]
    have huniq : frobSq (hρ'.cfc Real.sqrt - (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = 0 := by
      have hcomm : hρ'.cfc Real.sqrt * hρ'.cfc Real.sqrt = ρ' := by
        rw [cfc_mul_cfc]
        have : hρ'.cfc (fun x => Real.sqrt x * Real.sqrt x) = hρ'.cfc id := by
          unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
            rw [Real.mul_self_sqrt (hρ'_psd.eigenvalues_nonneg i)]
          · simp [hij]
        rw [this, cfc_id]
      let T := hρ'.cfc Real.sqrt - (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ
      have hT : T.IsHermitian := (isHermitian_cfc hρ' Real.sqrt).sub hS_herm
      let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
      let W := hT.cfc sgn
      have hWT : W * T = hT.cfc abs := by
        conv_lhs => rw [← cfc_id hT]
        rw [cfc_mul_cfc]; unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
          split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
        · simp [hij]
      have hTW : T * W = hT.cfc abs := by
        conv_lhs => rw [← cfc_id hT]
        rw [cfc_mul_cfc]; unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
          split_ifs with h0
          · rw [mul_one, abs_of_nonneg h0]
          · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
        · simp [hij]
      have htr0 : (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace = 0 := by
        have hzero : hρ'.cfc Real.sqrt * T + T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = 0 := by
          simp only [T, Matrix.mul_sub, Matrix.sub_mul, hcomm, hsq_eq]; abel
        have h1 : (W * (hρ'.cfc Real.sqrt * T + T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ))).trace =
            (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
          have ha : (W * (hρ'.cfc Real.sqrt * T)).trace = (hT.cfc abs * hρ'.cfc Real.sqrt).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTW]
          have hb : (W * (T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ))).trace =
              (hT.cfc abs * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
            rw [← Matrix.mul_assoc, hWT]
          rw [ha, hb]
        rw [← h1, hzero, Matrix.mul_zero, Matrix.trace_zero]
      have hle0 : frobSq T ≤ 0 := by
        rw [frobSq_isHermitian hT]
        let Ut := hT.eigenvectorUnitary
        have htr_re : (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace.re =
            ∑ i : m, |hT.eigenvalues i| *
              (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
                (Ut : Matrix m m ℂ)) i i).re := by
          let Msum := hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ
          have h1 : (hT.cfc abs * Msum).trace =
              (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                ((star Ut : Matrix m m ℂ) * Msum * (Ut : Matrix m m ℂ))).trace := by
            unfold Matrix.IsHermitian.cfc
            rw [Unitary.conjStarAlgAut_apply]
            change (((Ut : Matrix m m ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                (star Ut : Matrix m m ℂ)) * Msum).trace = _
            have ha : ((Ut : Matrix m m ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                (star Ut : Matrix m m ℂ)) * Msum =
                (Ut : Matrix m m ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                  ((star Ut : Matrix m m ℂ) * Msum)) := by simp only [Matrix.mul_assoc]
            rw [ha, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          change (hT.cfc abs * Msum).trace.re = _
          rw [h1, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.diag_apply, Matrix.diagonal_mul, Msum]
        have hsum0 : (∑ i : m, |hT.eigenvalues i| *
            (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
              (Ut : Matrix m m ℂ)) i i).re) = 0 := by
          rw [← htr_re, htr0, Complex.zero_re]
        rw [← hsum0]
        refine Finset.sum_le_sum fun i _ => ?_
        have hdiag_quad : ∀ (X : Matrix m m ℂ),
            (((star Ut : Matrix m m ℂ) * X * (Ut : Matrix m m ℂ)) i i) =
            star (hT.eigenvectorBasis i).ofLp ⬝ᵥ (X *ᵥ (hT.eigenvectorBasis i).ofLp) := by
          intro X
          simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Ut, star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
            Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Complex.star_def]
          rw [Finset.sum_comm]
        have hA_psd : (hρ'.cfc Real.sqrt).PosSemidef := cfc_posSemidef hρ' (fun _ => Real.sqrt_nonneg _)
        have hAii : 0 ≤ (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hdiag_quad _]; exact hA_psd.re_dotProduct_nonneg _
        have hBii : 0 ≤ (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hdiag_quad _]; exact hS_psd.re_dotProduct_nonneg _
        have hTii : (((star Ut : Matrix m m ℂ) * T * (Ut : Matrix m m ℂ)) i i).re = hT.eigenvalues i := by
          have hconj := hT.conjStarAlgAut_star_eigenvectorUnitary
          rw [Unitary.conjStarAlgAut_star_apply] at hconj
          simpa [Ut] using congr_arg Complex.re (congr_fun (congr_fun hconj i) i)
        have hadd : (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re =
            (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re +
            (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          simp [Matrix.mul_add, Matrix.add_mul]
        have hsub : (((star Ut : Matrix m m ℂ) * T * (Ut : Matrix m m ℂ)) i i).re =
            (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re -
            (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          simp [T, Matrix.mul_sub, Matrix.sub_mul]
        have habs_le : |hT.eigenvalues i| ≤
            (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hadd, ← hTii, hsub, abs_le]; constructor <;> linarith
        calc (hT.eigenvalues i) ^ 2 = |hT.eigenvalues i| * |hT.eigenvalues i| := by rw [← sq_abs, sq]
          _ ≤ _ := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      exact le_antisymm hle0 (frobSq_nonneg T)
    exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp huniq)
  have htr_ρ : frobSq (hρ.cfc Real.sqrt) = ρ.trace.re := by
    rw [frobSq_eq_trace_re, (isHermitian_cfc hρ Real.sqrt).eq, hsqrt_sq]
  have htr_ρ' : frobSq (hρ'.cfc Real.sqrt) = ρ.trace.re := by
    rw [hsqrt_ρ', frobSq_conj_unitary, htr_ρ]
  have hUZ_frob : frobSq ((U : Matrix m m ℂ) * Z) = ρ.trace.re := by
    rw [frobSq_mul_unitary_left, frobSq_eq_trace_mul_conjTranspose_re]
  have hZD_frob : frobSq (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)) = ρ.trace.re := by
    rw [frobSq_mul_unitary_right, frobSq_eq_trace_mul_conjTranspose_re]
  have hcross : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))).trace.re =
      (Zᴴ * (U : Matrix m m ℂ) * Z * (D : Matrix r r ℂ)).trace.re := by
    have hconj : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))).trace.re =
        (((Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ) * ((U : Matrix m m ℂ) * Z)).trace.re := by
      have : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)))ᴴ =
          (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ * ((U : Matrix m m ℂ) * Z) := by
        simp [conjTranspose_mul]
      rw [← this, trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [hconj, conjTranspose_mul]
    have hDstar : (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ = (D : Matrix r r ℂ) := by
      rw [← star_eq_conjTranspose, Unitary.coe_star, star_star]
    rw [hDstar, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hps := powers_stormer_frobSq hρ'_psd hρ_psd
  have hps_expand : frobSq (hρ'.cfc Real.sqrt - hρ.cfc Real.sqrt) =
      2 * ρ.trace.re - 2 * (hρ.cfc Real.sqrt * hρ'.cfc Real.sqrt).trace.re := by
    rw [frobSq_sub_expand, htr_ρ', htr_ρ, (isHermitian_cfc hρ' Real.sqrt).eq,
      Matrix.trace_mul_comm (hρ'.cfc Real.sqrt)]
    ring
  rw [frobSq_sub_expand, hUZ_frob, hZD_frob, hcross]
  have hDC := hD C hC_op
  rw [htr_C, ← hsqrt_ρ'] at hDC
  linarith

/- #### Weyl's Inequality and Rank-1 Eigenprojection Perturbation (Lemma 5.2) -/

/-- Ordered orthonormal eigenvector basis matching `hA.eigenvalues₀`. -/
noncomputable def eigenvec₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
  hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

lemma mulVec_eigenvec₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A *ᵥ (eigenvec₀ hA j).ofLp = (hA.eigenvalues₀ j) • (eigenvec₀ hA j).ofLp := by
  have h := hA.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) j)
  simpa [eigenvec₀, Matrix.IsHermitian.eigenvalues] using h

/-- Weyl's inequality: for Hermitian matrices `H, H'`, the `j`-th sorted eigenvalues differ
by at most $\|H - H'\|_{\mathrm{op}}$. -/
lemma weyl_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (j : Fin (Fintype.card n)) :
    |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| ≤ opNormM (H - H') := by
  have hone_side : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      hA.eigenvalues₀ j - hB.eigenvalues₀ j ≤ opNormM (A - B) := by
    intro A B hA hB
    let v := eigenvec₀ hA
    let w := eigenvec₀ hB
    let E : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.span ℂ ((fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1) '' Set.univ)
    let F : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.span ℂ ((fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1) '' Set.univ)
    have hE_dim : Module.finrank ℂ E = j.1 + 1 := by
      have hind : LinearIndependent ℂ (fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1) :=
        v.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [show E = Submodule.span ℂ (Set.range (fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1)) by
        simp [E]]
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card {i : Fin (Fintype.card n) // i ≤ j} = j.1 + 1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun i : Fin (Fintype.card n) => i ≤ j) = Finset.Iic j := by
          ext i; simp
        rw [this, Fin.card_Iic]
      exact hcard
    have hF_dim : Module.finrank ℂ F = Fintype.card n - j.1 := by
      have hind : LinearIndependent ℂ (fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1) :=
        w.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [show F = Submodule.span ℂ (Set.range (fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1)) by
        simp [F]]
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card {i : Fin (Fintype.card n) // j ≤ i} = Fintype.card n - j.1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun i : Fin (Fintype.card n) => j ≤ i) = Finset.Ici j := by
          ext i; simp
        rw [this, Fin.card_Ici]
      exact hcard
    have hsup_le : Module.finrank ℂ (E ⊔ F : Submodule ℂ (EuclideanSpace ℂ n)) ≤ Fintype.card n := by
      calc Module.finrank ℂ (E ⊔ F : Submodule ℂ (EuclideanSpace ℂ n))
          ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := Submodule.finrank_le _
        _ = Fintype.card n := finrank_euclideanSpace
    have hinf_pos : 0 < Module.finrank ℂ (E ⊓ F : Submodule ℂ (EuclideanSpace ℂ n)) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq E F
      omega
    obtain ⟨⟨x, hxE, hxF⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    have hx_ne : x ≠ 0 := fun h => hx0 (Subtype.ext h)
    let u : EuclideanSpace ℂ n := (‖x‖⁻¹ : ℂ) • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    have huE : u ∈ E := E.smul_mem _ hxE
    have huF : u ∈ F := F.smul_mem _ hxF
    have hquad_A : hA.eigenvalues₀ j ≤ (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re := by
      have hu_rep : u = ∑ i : Fin (Fintype.card n), v.repr u i • v i := (v.sum_repr u).symm
      have hzero : ∀ i : Fin (Fintype.card n), ¬(i ≤ j) → v.repr u i = 0 := by
        intro i hi
        rw [v.repr_apply_apply]
        have horth_E : ∀ y ∈ E, inner ℂ (v i) y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨k, hk⟩, -, rfl⟩
          rw [orthonormal_iff_ite.mp v.orthonormal i k, ite_eq_right]
          intro heq; subst heq; exact hi hk
        exact horth_E u huE
      have hAu : WithLp.toLp 2 (A *ᵥ u.ofLp) =
          ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • v i := by
        have h1 : A *ᵥ u.ofLp =
            ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • (v i).ofLp := by
          conv_lhs => rw [hu_rep]
          have hlin : (∑ i : Fin (Fintype.card n), v.repr u i • v i).ofLp =
              ∑ i : Fin (Fintype.card n), v.repr u i • (v i).ofLp := by ext k; simp
          rw [hlin, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, mulVec_eigenvec₀ hA i]
          ext k; simp [v, Complex.real_smul]; ring
        ext k; simpa using congr_fun h1 k
      have hinner : (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re =
          ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖v.repr u i‖ ^ 2 := by
        have h1 : inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp)) =
            inner ℂ (∑ i : Fin (Fintype.card n), v.repr u i • v i)
              (∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • v i) := by
          rw [← hu_rep, ← hAu]
        rw [h1, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        have hterm : ∀ k, inner ℂ (v.repr u i • v i) (((hA.eigenvalues₀ k : ℂ) * v.repr u k) • v k) =
            if i = k then (hA.eigenvalues₀ k : ℂ) * (star (v.repr u i) * v.repr u k) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp v.orthonormal i k]
          split_ifs
          · simp only [Complex.star_def]; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (star (v.repr u i)), mul_star_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsum1 : ∑ i : Fin (Fintype.card n), ‖v.repr u i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (v.repr u)
        rw [v.repr.norm_map u, hu_norm, one_pow] at this
        exact this.symm
      rw [hinner]
      calc hA.eigenvalues₀ j = ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ j * ‖v.repr u i‖ ^ 2 := by
            rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖v.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ≤ j
            · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hi) (sq_nonneg _)
            · simp [hzero i hi]
    have hquad_B : (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re ≤ hB.eigenvalues₀ j := by
      have hu_rep : u = ∑ i : Fin (Fintype.card n), w.repr u i • w i := (w.sum_repr u).symm
      have hzero : ∀ i : Fin (Fintype.card n), ¬(j ≤ i) → w.repr u i = 0 := by
        intro i hi
        rw [w.repr_apply_apply]
        have horth_F : ∀ y ∈ F, inner ℂ (w i) y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨k, hk⟩, -, rfl⟩
          rw [orthonormal_iff_ite.mp w.orthonormal i k, ite_eq_right]
          intro heq; subst heq; exact hi hk
        exact horth_F u huF
      have hBu : WithLp.toLp 2 (B *ᵥ u.ofLp) =
          ∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • w i := by
        have h1 : B *ᵥ u.ofLp =
            ∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • (w i).ofLp := by
          conv_lhs => rw [hu_rep]
          have hlin : (∑ i : Fin (Fintype.card n), w.repr u i • w i).ofLp =
              ∑ i : Fin (Fintype.card n), w.repr u i • (w i).ofLp := by ext k; simp
          rw [hlin, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, mulVec_eigenvec₀ hB i]
          ext k; simp [w, Complex.real_smul]; ring
        ext k; simpa using congr_fun h1 k
      have hinner : (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re =
          ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ i * ‖w.repr u i‖ ^ 2 := by
        have h1 : inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp)) =
            inner ℂ (∑ i : Fin (Fintype.card n), w.repr u i • w i)
              (∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • w i) := by
          rw [← hu_rep, ← hBu]
        rw [h1, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        have hterm : ∀ k, inner ℂ (w.repr u i • w i) (((hB.eigenvalues₀ k : ℂ) * w.repr u k) • w k) =
            if i = k then (hB.eigenvalues₀ k : ℂ) * (star (w.repr u i) * w.repr u k) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp w.orthonormal i k]
          split_ifs
          · simp only [Complex.star_def]; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (star (w.repr u i)), mul_star_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsum1 : ∑ i : Fin (Fintype.card n), ‖w.repr u i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (w.repr u)
        rw [w.repr.norm_map u, hu_norm, one_pow] at this
        exact this.symm
      rw [hinner]
      calc ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ i * ‖w.repr u i‖ ^ 2
          ≤ ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ j * ‖w.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : j ≤ i
            · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hi) (sq_nonneg _)
            · simp [hzero i hi]
        _ = hB.eigenvalues₀ j := by rw [← Finset.mul_sum, hsum1, mul_one]
    have hdiff : (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re -
        (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re =
        (inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))).re := by
      rw [← Complex.sub_re, ← inner_sub_right]
      congr 2; ext k; simp [Matrix.sub_mulVec]
    calc hA.eigenvalues₀ j - hB.eigenvalues₀ j
        ≤ (inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))).re := by linarith
      _ ≤ ‖inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖WithLp.toLp 2 ((A - B) *ᵥ u.ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (opNormM (A - B) * 1) := by
          rw [hu_norm, one_mul, one_mul]
          simpa [hu_norm] using norm_toLp_mulVec_le (A - B) u
      _ = opNormM (A - B) := by ring
  rw [abs_le]
  constructor
  · have := hone_side hH' hH
    rw [← opNormM_neg (H' - H), neg_sub] at this
    linarith
  · exact hone_side hH hH'

/-- Rank-1 orthogonal projection $v v^*$ onto a unit vector $v$. -/
def rankOneProj {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i k => v i * star (v k)

/-- Rank-1 eigenprojection onto the `j`-th sorted eigenvector of `H`. -/
noncomputable def eigenproj₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) : Matrix n n ℂ :=
  rankOneProj (eigenvec₀ hH j).ofLp

lemma eigenproj₀_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) :
    (eigenproj₀ hH j).IsHermitian := by
  ext i k; simp [eigenproj₀, rankOneProj, mul_comm]

lemma eigenproj₀_opNormM_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) :
    opNormM (eigenproj₀ hH j) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro x
  let v := eigenvec₀ hH j
  have hv : ‖v‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
  have hmul : WithLp.toLp 2 (eigenproj₀ hH j *ᵥ x.ofLp) = (inner ℂ v x) • v := by
    ext k
    simp only [Matrix.mulVec, dotProduct, eigenproj₀, rankOneProj,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v, Pi.star_apply, Complex.star_def]; ring
  rw [hmul, norm_smul, hv, mul_one, one_mul]
  calc ‖inner ℂ v x‖ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [hv, one_mul]

/-- Lemma 5.2 (Davis–Kahan rank-1 eigenprojection perturbation): if eigenvalue `j` of `H`
is separated from all other eigenvalues of `H` by at least `γ > 0`, then
$\|P_j(H) - P_j(H')\|_{\mathrm{op}} \le \frac{8}{\gamma} \|H - H'\|_{\mathrm{op}}$. -/
lemma eigenproj₀_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (j : Fin (Fintype.card n)) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ k : Fin (Fintype.card n), k ≠ j → γ ≤ |hH.eigenvalues₀ k - hH.eigenvalues₀ j|) :
    opNormM (eigenproj₀ hH j - eigenproj₀ hH' j) ≤ 8 * opNormM (H - H') / γ := by
  let P := eigenproj₀ hH j
  let P' := eigenproj₀ hH' j
  by_cases hbig : γ / 4 ≤ opNormM (H - H')
  · have h2 : opNormM (P - P') ≤ 2 := by
      calc opNormM (P - P') ≤ opNormM P + opNormM P' := opNormM_sub_le P P'
        _ ≤ 1 + 1 := add_le_add (eigenproj₀_opNormM_le_one hH j) (eigenproj₀_opNormM_le_one hH' j)
        _ = 2 := by norm_num
    have h8 : 2 ≤ 8 * opNormM (H - H') / γ := by
      rw [le_div_iff₀ hγ]; linarith
    exact h2.trans h8
  · push Not at hbig
    -- Helper: bound `opNormM ((1 - P_B) * P_A)` when `|μ_k - λ_j| ≥ 3γ/4` for all `k ≠ j`.
    have hcross : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
        (∀ k : Fin (Fintype.card n), k ≠ j → 3 * γ / 4 ≤ |hB.eigenvalues₀ k - hA.eigenvalues₀ j|) →
        opNormM ((1 - eigenproj₀ hB j) * eigenproj₀ hA j) ≤ 4 / (3 * γ) * opNormM (A - B) := by
      intro A B hA hB hsep
      let PA := eigenproj₀ hA j
      let QB := 1 - eigenproj₀ hB j
      let lam := hA.eigenvalues₀ j
      apply opNormM_le_of_bound (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (opNormM_nonneg _))
      intro x
      set y : EuclideanSpace ℂ n := WithLp.toLp 2 ((QB * PA) *ᵥ x.ofLp)
      let w := eigenvec₀ hB
      -- `y` is orthogonal to `w j`:
      have hy_j : w.repr y j = 0 := by
        rw [w.repr_apply_apply]
        have hQB : WithLp.toLp 2 (QB *ᵥ (WithLp.toLp 2 (PA *ᵥ x.ofLp)).ofLp) =
            WithLp.toLp 2 (PA *ᵥ x.ofLp) - (inner ℂ (w j) (WithLp.toLp 2 (PA *ᵥ x.ofLp))) • w j := by
          ext k
          simp only [QB, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
          change (PA *ᵥ x.ofLp) k - (eigenproj₀ hB j *ᵥ (PA *ᵥ x.ofLp)) k =
            (PA *ᵥ x.ofLp) k - ((PA *ᵥ x.ofLp) ⬝ᵥ star (w j).ofLp) * (w j).ofLp k
          congr 1
          simp only [eigenproj₀, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [w, Pi.star_apply, Complex.star_def]; ring
        have hy_eq : y = WithLp.toLp 2 (QB *ᵥ (WithLp.toLp 2 (PA *ᵥ x.ofLp)).ofLp) := by
          ext k; simp [y, Matrix.mulVec_mulVec]
        rw [hy_eq, hQB, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, w.orthonormal.1 j]
        simp
      -- Lower bound `‖(B - lam • 1) y‖ ≥ (3γ/4) ‖y‖`:
      have hlow : (3 * γ / 4) * ‖y‖ ≤ ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ := by
        have hsq : (3 * γ / 4) ^ 2 * ‖y‖ ^ 2 ≤ ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ^ 2 := by
          have hy_rep : y = ∑ k : Fin (Fintype.card n), w.repr y k • w k := (w.sum_repr y).symm
          have hBy : WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp) =
              ∑ k : Fin (Fintype.card n), (((hB.eigenvalues₀ k - lam : ℝ) : ℂ) * w.repr y k) • w k := by
            have h1 : (B - (lam : ℂ) • 1) *ᵥ y.ofLp =
                ∑ k : Fin (Fintype.card n), (((hB.eigenvalues₀ k - lam : ℝ) : ℂ) * w.repr y k) • (w k).ofLp := by
              conv_lhs => rw [hy_rep]
              have hlin : (∑ k : Fin (Fintype.card n), w.repr y k • w k).ofLp =
                  ∑ k : Fin (Fintype.card n), w.repr y k • (w k).ofLp := by ext i; simp
              rw [hlin, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                mulVec_eigenvec₀ hB k]
              ext i; simp [Complex.real_smul]; ring
            ext i; simpa using congr_fun h1 i
          have hnorm_By : ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ^ 2 =
              ∑ k : Fin (Fintype.card n), (hB.eigenvalues₀ k - lam) ^ 2 * ‖w.repr y k‖ ^ 2 := by
            rw [← w.repr.norm_map (WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)), EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hBy, w.repr_apply_apply, inner_sum]
            have ht : ∀ t, inner ℂ (w k) ((((hB.eigenvalues₀ t - lam : ℝ) : ℂ) * w.repr y t) • w t) =
                if k = t then (((hB.eigenvalues₀ t - lam : ℝ) : ℂ) * w.repr y t) else 0 := by
              intro t; rw [inner_smul_right, orthonormal_iff_ite.mp w.orthonormal k t]
              split_ifs <;> simp
            simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have hny : ‖y‖ ^ 2 = ∑ k : Fin (Fintype.card n), ‖w.repr y k‖ ^ 2 := by
            rw [← w.repr.norm_map y, EuclideanSpace.norm_sq_eq]
          rw [hnorm_By, hny, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj; simp [hy_j]
          · have hsk := hsep k hkj
            have hsqk : (3 * γ / 4) ^ 2 ≤ (hB.eigenvalues₀ k - lam) ^ 2 := by
              dsimp only [lam]
              rw [← sq_abs (hB.eigenvalues₀ k - hA.eigenvalues₀ j)]
              nlinarith [abs_nonneg (hB.eigenvalues₀ k - hA.eigenvalues₀ j)]
            exact mul_le_mul_of_nonneg_right hsqk (sq_nonneg _)
        nlinarith [norm_nonneg y, norm_nonneg (WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)),
          show 0 ≤ 3 * γ / 4 by linarith]
      -- Commutator identity: `(B - lam • 1) * QB * PA = QB * (B - A) * PA`!
      have hid : (B - (lam : ℂ) • 1) * (QB * PA) = QB * (B - A) * PA := by
        have hB_comm : (B - (lam : ℂ) • 1) * QB = QB * (B - (lam : ℂ) • 1) := by
          have hBP : B * eigenproj₀ hB j = eigenproj₀ hB j * B := by
            have h1 : B * eigenproj₀ hB j = (hB.eigenvalues₀ j : ℂ) • eigenproj₀ hB j := by
              ext i k
              have hcol := congr_fun (mulVec_eigenvec₀ hB j) i
              simp only [Matrix.mul_apply, eigenproj₀, rankOneProj, Matrix.of_apply,
                Matrix.smul_apply, smul_eq_mul]
              calc ∑ t : n, B i t * (w j t * star (w j k))
                  = (∑ t : n, B i t * w j t) * star (w j k) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
                _ = (hB.eigenvalues₀ j : ℂ) * w j i * star (w j k) := by
                    simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using congr_arg (· * star (w j k)) hcol
                _ = _ := by ring
            have h2 : eigenproj₀ hB j * B = (hB.eigenvalues₀ j : ℂ) • eigenproj₀ hB j := by
              have := congr_arg Matrix.conjTranspose h1
              rw [conjTranspose_mul, hB.eq, conjTranspose_smul, (eigenproj₀_isHermitian hB j).eq,
                Complex.star_def, Complex.conj_ofReal] at this
              exact this
            rw [h1, h2]
          simp only [QB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, hBP, smul_sub]
          abel
        have hAPA : (A - (lam : ℂ) • 1) * PA = 0 := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
          ext i k
          have hcol := congr_fun (mulVec_eigenvec₀ hA j) i
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.zero_apply, PA, eigenproj₀, rankOneProj, Matrix.of_apply]
          have hsum : ∑ t : n, A i t * ((eigenvec₀ hA j).ofLp t * star ((eigenvec₀ hA j).ofLp k)) =
              (lam : ℂ) * ((eigenvec₀ hA j).ofLp i * star ((eigenvec₀ hA j).ofLp k)) := by
            calc ∑ t : n, A i t * ((eigenvec₀ hA j).ofLp t * star ((eigenvec₀ hA j).ofLp k))
                = (∑ t : n, A i t * (eigenvec₀ hA j).ofLp t) * star ((eigenvec₀ hA j).ofLp k) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
              _ = (lam : ℂ) * (eigenvec₀ hA j).ofLp i * star ((eigenvec₀ hA j).ofLp k) := by
                  simpa [Matrix.mulVec, dotProduct, Complex.real_smul, lam] using
                    congr_arg (· * star ((eigenvec₀ hA j).ofLp k)) hcol
              _ = _ := by ring
          rw [hsum, sub_self]
        calc (B - (lam : ℂ) • 1) * (QB * PA)
            = ((B - (lam : ℂ) • 1) * QB) * PA := by rw [Matrix.mul_assoc]
          _ = QB * ((B - (lam : ℂ) • 1) * PA) := by rw [hB_comm, Matrix.mul_assoc]
          _ = QB * ((B - A) * PA + (A - (lam : ℂ) • 1) * PA) := by
              congr 1; rw [← Matrix.add_mul]; congr 1; abel
          _ = QB * (B - A) * PA := by rw [hAPA, add_zero, Matrix.mul_assoc]
      have hQB_op : opNormM QB ≤ 1 := by
        apply opNormM_le_of_bound zero_le_one
        intro z
        rw [one_mul]
        have hQz : WithLp.toLp 2 (QB *ᵥ z.ofLp) = z - (inner ℂ (w j) z) • w j := by
          have hsub : QB *ᵥ z.ofLp = z.ofLp - eigenproj₀ hB j *ᵥ z.ofLp := by
            rw [show QB = 1 - eigenproj₀ hB j from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
          rw [hsub]
          ext k
          simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            eigenproj₀, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply,
            EuclideanSpace.inner_eq_star_dotProduct]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [w, Pi.star_apply, Complex.star_def]; ring
        have hsq : ‖WithLp.toLp 2 (QB *ᵥ z.ofLp)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [hQz, norm_sub_sq (𝕜 := ℂ)]
          have hnorm_w : ‖(inner ℂ (w j) z) • w j‖ ^ 2 = ‖inner ℂ (w j) z‖ ^ 2 := by
            rw [norm_smul, w.orthonormal.1 j, mul_one]
          have hre_in : RCLike.re (inner ℂ z ((inner ℂ (w j) z) • w j)) = ‖inner ℂ (w j) z‖ ^ 2 := by
            rw [inner_smul_right, ← inner_conj_symm (w j) z]
            change (star (inner ℂ z (w j)) * inner ℂ z (w j)).re = ‖star (inner ℂ z (w j))‖ ^ 2
            rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re, norm_star]
          rw [hnorm_w, hre_in]
          nlinarith [sq_nonneg ‖inner ℂ (w j) z‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 (QB *ᵥ z.ofLp)), norm_nonneg z]
      have hup : ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ≤ opNormM (A - B) * ‖x‖ := by
        have hy_eq : (B - (lam : ℂ) • 1) *ᵥ y.ofLp = (QB * (B - A) * PA) *ᵥ x.ofLp := by
          change (B - (lam : ℂ) • 1) *ᵥ ((QB * PA) *ᵥ x.ofLp) = _
          rw [Matrix.mulVec_mulVec, hid]
        rw [hy_eq]
        have hop_prod : opNormM (QB * (B - A) * PA) ≤ opNormM (A - B) := by
          have h1 : opNormM (QB * (B - A)) ≤ opNormM (B - A) := by
            calc opNormM (QB * (B - A)) ≤ opNormM QB * opNormM (B - A) := opNormM_mul_le _ _
              _ ≤ 1 * opNormM (B - A) := mul_le_mul_of_nonneg_right hQB_op (opNormM_nonneg _)
              _ = opNormM (B - A) := one_mul _
          calc opNormM (QB * (B - A) * PA)
              ≤ opNormM (QB * (B - A)) * opNormM PA := opNormM_mul_le _ _
            _ ≤ opNormM (B - A) * 1 :=
                mul_le_mul h1 (eigenproj₀_opNormM_le_one hA j) (opNormM_nonneg _) (opNormM_nonneg _)
            _ = opNormM (A - B) := by rw [mul_one, ← opNormM_neg (B - A), neg_sub]
        exact (norm_toLp_mulVec_le _ x).trans (mul_le_mul_of_nonneg_right hop_prod (norm_nonneg x))
      have h3 : (3 * γ / 4) * ‖y‖ ≤ opNormM (A - B) * ‖x‖ := hlow.trans hup
      have hdiv : ‖y‖ ≤ 4 / (3 * γ) * opNormM (A - B) * ‖x‖ := by
        have hpos3 : 0 < 3 * γ / 4 := by linarith
        have := (le_div_iff₀ hpos3).mpr (by linarith : ‖y‖ * (3 * γ / 4) ≤ opNormM (A - B) * ‖x‖)
        calc ‖y‖ ≤ opNormM (A - B) * ‖x‖ / (3 * γ / 4) := this
          _ = 4 / (3 * γ) * opNormM (A - B) * ‖x‖ := by field_simp
      exact hdiv
    have hsep1 : ∀ k, k ≠ j → 3 * γ / 4 ≤ |hH'.eigenvalues₀ k - hH.eigenvalues₀ j| := by
      intro k hkj
      have hw := weyl_eigenvalues₀ hH' hH k
      rw [← opNormM_neg (H' - H), neg_sub] at hw
      have hg := hgap k hkj
      have htri : |hH.eigenvalues₀ k - hH.eigenvalues₀ j| ≤
          |hH'.eigenvalues₀ k - hH.eigenvalues₀ j| + |hH'.eigenvalues₀ k - hH.eigenvalues₀ k| := by
        have : hH.eigenvalues₀ k - hH.eigenvalues₀ j =
            (hH'.eigenvalues₀ k - hH.eigenvalues₀ j) - (hH'.eigenvalues₀ k - hH.eigenvalues₀ k) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    have hsep2 : ∀ k, k ≠ j → 3 * γ / 4 ≤ |hH.eigenvalues₀ k - hH'.eigenvalues₀ j| := by
      intro k hkj
      have hw := weyl_eigenvalues₀ hH hH' j
      have hg := hgap k hkj
      have htri : |hH.eigenvalues₀ k - hH.eigenvalues₀ j| ≤
          |hH.eigenvalues₀ k - hH'.eigenvalues₀ j| + |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| := by
        have : hH.eigenvalues₀ k - hH.eigenvalues₀ j =
            (hH.eigenvalues₀ k - hH'.eigenvalues₀ j) - (hH.eigenvalues₀ j - hH'.eigenvalues₀ j) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    have h1 := hcross hH hH' hsep1
    have h2 := hcross hH' hH hsep2
    rw [← opNormM_neg (H' - H), neg_sub] at h2
    have hdiff_id : P - P' = P * (1 - P') - (1 - P) * P' := by
      simp [Matrix.mul_sub, Matrix.sub_mul]
    have hP1 : opNormM (P * (1 - P')) = opNormM ((1 - P') * P) := by
      rw [← opNormM_conjTranspose (P * (1 - P')), conjTranspose_mul,
        conjTranspose_sub, conjTranspose_one, (eigenproj₀_isHermitian hH j).eq,
        (eigenproj₀_isHermitian hH' j).eq]
    calc opNormM (P - P')
        = opNormM (P * (1 - P') - (1 - P) * P') := by rw [hdiff_id]
      _ ≤ opNormM (P * (1 - P')) + opNormM ((1 - P) * P') := opNormM_sub_le _ _
      _ = opNormM ((1 - P') * P) + opNormM ((1 - P) * P') := by rw [hP1]
      _ ≤ 4 / (3 * γ) * opNormM (H - H') + 4 / (3 * γ) * opNormM (H - H') := add_le_add h1 h2
      _ ≤ 8 * opNormM (H - H') / γ := by
          have hnn := opNormM_nonneg (H - H')
          have heq : 4 / (3 * γ) * opNormM (H - H') + 4 / (3 * γ) * opNormM (H - H') =
              (8 / 3) * (opNormM (H - H') / γ) := by field_simp; ring
          have heq2 : 8 * opNormM (H - H') / γ = 8 * (opNormM (H - H') / γ) := by ring
          rw [heq, heq2]
          exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hnn hγ.le)

end HermitianMatrixToolbox

end Green55
