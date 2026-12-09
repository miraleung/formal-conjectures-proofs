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
import Erdos1062.Ws43.Erdos1062Subspace

/-!
# Successive Minima, LLL-Reduced Bases, and Davenport's Rounding Lemma

This file formalizes Steps (2) and (3) of Theorem 7.1 (the three-place rational Subspace
Theorem) for Erdős Problem 1062:
- Step (2): Euclidean successive minima for full-rank lattices `Γ = B(ℤ^n) ⊂ ℝ^n`,
  non-algorithmic LLL-reduced bases, and the Minkowski-type bounds
  `covol(Γ) / n! ≤ ∏ i, λ_i ≤ 2^(n(n-1)/4) * covol(Γ)`.
- Step (3): Application to the 3-place lattice system `Λ_q` and `T_q`, showing that
  nonzero solutions in the unit box force a successive-minima gap `λ_{k+1} / λ_k > e^(γ q)`
  and constructing an integral basis `h_1, ..., h_d` of `Λ_q` (Davenport's rounding lemma)
  such that every solution lies in `span_ℚ(h_1, ..., h_k)`.
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators Matrix

section Euclidean

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def euclidNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ v

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq v)

lemma euclidNormSq_def {n : ℕ} (v : Fin n → ℝ) :
    euclidNormSq v = ∑ i : Fin n, v i * v i := rfl

lemma euclidNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclidNormSq v := by
  rw [euclidNormSq_def]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma euclidNormSq_eq_zero {n : ℕ} {v : Fin n → ℝ} :
    euclidNormSq v = 0 ↔ v = 0 := by
  rw [euclidNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))]
  simp [funext_iff]

lemma euclidNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {n : ℕ} (v : Fin n → ℝ) : euclidNorm v ^ 2 = euclidNormSq v :=
  Real.sq_sqrt (euclidNormSq_nonneg v)

lemma euclidNorm_eq_zero {n : ℕ} {v : Fin n → ℝ} :
    euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (euclidNormSq_nonneg v), euclidNormSq_eq_zero]

lemma euclidNormSq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    euclidNormSq (c • v) = c ^ 2 * euclidNormSq v := by
  simp only [euclidNormSq_def, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma euclidNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm, euclidNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm]

lemma euclidNormSq_add {n : ℕ} (u v : Fin n → ℝ) :
    euclidNormSq (u + v) = euclidNormSq u + 2 * (u ⬝ᵥ v) + euclidNormSq v := by
  simp only [euclidNormSq_def, dotProduct, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma abs_dotProduct_le_euclidNorm {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ euclidNorm u * euclidNorm v := by
  rw [← Real.sqrt_sq_eq_abs, euclidNorm, euclidNorm, ← Real.sqrt_mul (euclidNormSq_nonneg u)]
  apply Real.sqrt_le_sqrt
  simpa only [dotProduct, euclidNormSq_def, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v

lemma euclidNorm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  rw [← abs_of_nonneg (euclidNorm_nonneg (u + v)),
    ← abs_of_nonneg (add_nonneg (euclidNorm_nonneg u) (euclidNorm_nonneg v)), ← sq_le_sq]
  rw [euclidNorm_sq, euclidNormSq_add]
  have hcs := le_trans (le_abs_self _) (abs_dotProduct_le_euclidNorm u v)
  nlinarith [euclidNorm_sq u, euclidNorm_sq v]

lemma abs_apply_le_euclidNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ euclidNorm v := by
  rw [← Real.sqrt_sq_eq_abs, euclidNorm]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def, sq]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

lemma euclidNorm_le_sqrt_mul_bound {n : ℕ} (v : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i, |v i| ≤ M) :
    euclidNorm v ≤ Real.sqrt n * M := by
  rw [euclidNorm, ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def]
  calc ∑ i : Fin n, v i * v i
      ≤ ∑ _i : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq, ← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = n * M ^ 2 := by simp

end Euclidean

section GramSchmidt

/-- Auxiliary recursive definition for Gram-Schmidt orthogonalization. -/
noncomputable def gsAux {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : ℕ) : Fin n → ℝ :=
  if hi : i < m then
    b ⟨i, hi⟩ - ∑ j ∈ (Finset.range i).attach,
      if hj : j.1 < m then
        let w := gsAux b j.1
        if euclidNormSq w = 0 then 0
        else ((b ⟨i, hi⟩ ⬝ᵥ w) / euclidNormSq w) • w
      else 0
  else 0
termination_by i
decreasing_by
  exact Finset.mem_range.mp j.2

/-- Gram-Schmidt orthogonalization of a tuple `b : Fin m → (Fin n → ℝ)`. -/
noncomputable def gsVec {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) : Fin n → ℝ :=
  gsAux b i.val

/-- Gram-Schmidt coefficient `μ_{i, j}` for `b : Fin m → (Fin n → ℝ)`. -/
noncomputable def gsCoeff {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i j : Fin m) : ℝ :=
  if euclidNormSq (gsVec b j) = 0 then 0
  else (b i ⬝ᵥ gsVec b j) / euclidNormSq (gsVec b j)

lemma gsVec_eq {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    gsVec b i = b i - ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0 := by
  rw [gsVec]
  unfold gsAux
  rw [dite_eq_left i.isLt]
  congr 1
  have hsum : ∑ j ∈ (Finset.range i.val).attach,
      (if hj : j.1 < m then
        let w := gsAux b j.1
        if euclidNormSq w = 0 then 0
        else ((b i ⬝ᵥ w) / euclidNormSq w) • w
      else 0) =
      ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0 := by
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => ⟨j.val, Finset.mem_range.mpr (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj)⟩) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_attach _ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg Subtype.val h)
    · intro ⟨k, hk⟩ _
      have hkm : k < m := lt_trans (Finset.mem_range.mp hk) i.isLt
      refine ⟨⟨k, hkm⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_range.mp hk
    · intro j _
      rw [dite_eq_left j.isLt]
      simp only [gsCoeff, gsVec]
      by_cases h0 : euclidNormSq (gsAux b j.val) = 0
      · simp [h0]
      · simp [h0]
  exact hsum

lemma b_eq_gsVec_add {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    b i = gsVec b i + ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0 := by
  rw [gsVec_eq]
  abel

lemma gsVec_dot_gsVec_of_lt {m n : ℕ} (b : Fin m → (Fin n → ℝ)) :
    ∀ k : ℕ, ∀ i j : Fin m, i.val ≤ k → j < i → gsVec b i ⬝ᵥ gsVec b j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hi hji
    omega
  | succ k ih =>
    intro i j hi hji
    rw [gsVec_eq b i, sub_dotProduct, sum_dotProduct]
    have hsum : (∑ l : Fin m,
        (if l < i then gsCoeff b i l • gsVec b l else 0) ⬝ᵥ gsVec b j) =
        b i ⬝ᵥ gsVec b j := by
      have hterm : ∀ l : Fin m,
          (if l < i then gsCoeff b i l • gsVec b l else 0) ⬝ᵥ gsVec b j =
          if l = j then b i ⬝ᵥ gsVec b j else 0 := by
        intro l
        by_cases hlj : l = j
        · subst hlj
          rw [ite_eq_left hji, ite_eq_left rfl, smul_dotProduct, gsCoeff]
          split_ifs with h0
          · rw [euclidNormSq_eq_zero.mp h0, dotProduct_zero, dotProduct_zero, smul_zero]
          · rw [euclidNormSq] at h0 ⊢
            change ((b i ⬝ᵥ gsVec b l) / (gsVec b l ⬝ᵥ gsVec b l)) *
              (gsVec b l ⬝ᵥ gsVec b l) = b i ⬝ᵥ gsVec b l
            exact div_mul_cancel₀ _ h0
        · rw [ite_eq_right hlj]
          split_ifs with hli
          · rw [smul_dotProduct]
            have hdot : gsVec b l ⬝ᵥ gsVec b j = 0 := by
              rcases lt_or_gt_of_ne hlj with hlt | hgt
              · rw [dotProduct_comm]
                exact ih j l (by omega) hlt
              · exact ih l j (by omega) hgt
            rw [hdot, smul_zero]
          · simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, sub_self]

lemma gsVec_dot_gsVec_ne {m n : ℕ} (b : Fin m → (Fin n → ℝ)) {i j : Fin m} (hij : i ≠ j) :
    gsVec b i ⬝ᵥ gsVec b j = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [dotProduct_comm]
    exact gsVec_dot_gsVec_of_lt b j.val j i (le_refl _) hlt
  · exact gsVec_dot_gsVec_of_lt b i.val i j (le_refl _) hgt

lemma gsVec_mem_span_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) :
    ∀ k : ℕ, ∀ i : Fin m, i.val ≤ k →
      gsVec b i ∈ Submodule.span ℝ (Set.image b { j : Fin m | j ≤ i }) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hi
    rw [gsVec_eq]
    have hsum : (∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (by intro h; exact absurd h (by omega : ¬ j.val < i.val))]
    rw [hsum, sub_zero]
    exact Submodule.subset_span ⟨i, le_refl i, rfl⟩
  | succ k ih =>
    intro i hi
    rw [gsVec_eq]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hji
    · refine Submodule.smul_mem _ _ ?_
      have hj : gsVec b j ∈ Submodule.span ℝ (Set.image b { l : Fin m | l ≤ j }) :=
        ih j (by omega)
      exact Submodule.span_mono (Set.image_mono fun l hl => le_trans hl (le_of_lt hji)) hj
    · exact Submodule.zero_mem _

lemma gsVec_ne_zero_of_linearIndependent {m n : ℕ} {b : Fin m → (Fin n → ℝ)}
    (hb : LinearIndependent ℝ b) (i : Fin m) : gsVec b i ≠ 0 := by
  intro h0
  have hbi : b i ∈ Submodule.span ℝ (Set.image b { j : Fin m | j ≠ i }) := by
    rw [b_eq_gsVec_add b i, h0, zero_add]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hji
    · refine Submodule.smul_mem _ _ ?_
      have hj := gsVec_mem_span_le b j.val j (le_refl _)
      exact Submodule.span_mono (Set.image_mono fun l hl => ne_of_lt (lt_of_le_of_lt hl hji)) hj
    · exact Submodule.zero_mem _
  have hnot := hb.notMem_span_image (Set.notMem_compl_iff.mpr (Set.mem_singleton i))
  exact hnot (by
    convert hbi using 2
    ext v
    simp [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff])

lemma euclidNormSq_gsVec_pos_of_linearIndependent {m n : ℕ} {b : Fin m → (Fin n → ℝ)}
    (hb : LinearIndependent ℝ b) (i : Fin m) : 0 < euclidNormSq (gsVec b i) := by
  refine lt_of_le_of_ne (euclidNormSq_nonneg _) ?_
  intro h
  exact gsVec_ne_zero_of_linearIndependent hb i (euclidNormSq_eq_zero.mp h.symm)

lemma euclidNormSq_gsVec_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    euclidNormSq (gsVec b i) ≤ euclidNormSq (b i) := by
  have hbi := b_eq_gsVec_add b i
  set s := ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0
  have hdot : gsVec b i ⬝ᵥ s = 0 := by
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hji
    · rw [dotProduct_smul, gsVec_dot_gsVec_ne b (ne_of_gt hji), smul_zero]
    · simp
  rw [hbi, euclidNormSq_add, hdot, mul_zero, add_zero]
  linarith [euclidNormSq_nonneg s]

lemma euclidNorm_gsVec_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    euclidNorm (gsVec b i) ≤ euclidNorm (b i) :=
  Real.sqrt_le_sqrt (euclidNormSq_gsVec_le b i)

lemma det_sq_eq_prod_euclidNormSq_gsVec {n : ℕ} (b : Fin n → (Fin n → ℝ)) :
    (Matrix.of b).det ^ 2 = ∏ i : Fin n, euclidNormSq (gsVec b i) := by
  let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i = j then 1 else if j < i then gsCoeff b i j else 0
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_eq_one]
      intro i _
      change L i i = 1
      simp [L]
    · intro i j hij
      have hji : j < i := hij
      change L j i = 0
      simp only [L, ite_eq_right (ne_of_lt hji), ite_eq_right (not_lt.mpr (le_of_lt hji))]
  have hmul : Matrix.of b = L * Matrix.of (gsVec b) := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, L]
    conv_lhs => rw [b_eq_gsVec_add b i]
    simp only [Pi.add_apply, Finset.sum_apply]
    have hterm : ∀ j : Fin n,
        (if i = j then 1 else if j < i then gsCoeff b i j else 0) * gsVec b j k =
        (if j = i then gsVec b i k else 0) +
          (if j < i then gsCoeff b i j * gsVec b j k else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), zero_add]
        split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hdet_eq : (Matrix.of b).det = (Matrix.of (gsVec b)).det := by
    rw [hmul, Matrix.det_mul, hL_det, one_mul]
  have hgram : Matrix.of (gsVec b) * (Matrix.of (gsVec b))ᵀ =
      Matrix.diagonal (fun i => euclidNormSq (gsVec b i)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, euclidNormSq_def]
    · rw [ite_eq_right hij]
      exact gsVec_dot_gsVec_ne b hij
  have hdet_sq : (Matrix.of (gsVec b)).det ^ 2 =
      (Matrix.of (gsVec b) * (Matrix.of (gsVec b))ᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hdet_eq, hdet_sq, hgram, Matrix.det_diagonal]

lemma abs_det_eq_prod_euclidNorm_gsVec {n : ℕ} (b : Fin n → (Fin n → ℝ)) :
    |(Matrix.of b).det| = ∏ i : Fin n, euclidNorm (gsVec b i) := by
  rw [← Real.sqrt_sq_eq_abs, det_sq_eq_prod_euclidNormSq_gsVec]
  simp only [euclidNorm]
  exact Real.sqrt_prod Finset.univ (fun i _ => euclidNormSq_nonneg (gsVec b i))

lemma hadamard_ineq {n : ℕ} (b : Fin n → (Fin n → ℝ)) :
    |(Matrix.of b).det| ≤ ∏ i : Fin n, euclidNorm (b i) := by
  rw [abs_det_eq_prod_euclidNorm_gsVec]
  exact Finset.prod_le_prod₀ (fun i _ => euclidNorm_nonneg _)
    (fun i _ => euclidNorm_gsVec_le b i)

lemma gsVec_mem_span_gsVec_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) :
    ∀ k : ℕ, ∀ i : Fin m, i.val ≤ k →
      b i ∈ Submodule.span ℝ (Set.image (gsVec b) { j : Fin m | j ≤ i }) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hi
    rw [b_eq_gsVec_add b i]
    have hsum : (∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (by intro h; exact absurd h (by omega : ¬ j.val < i.val))]
    rw [hsum, add_zero]
    exact Submodule.subset_span ⟨i, le_refl i, rfl⟩
  | succ k ih =>
    intro i hi
    rw [b_eq_gsVec_add b i]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hji
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, le_of_lt hji, rfl⟩)
    · exact Submodule.zero_mem _

lemma gsVec_map_dot_diff {m n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    gsVec (T ∘ b) i ⬝ᵥ (T (gsVec b i) - gsVec (T ∘ b) i) = 0 := by
  have hmem : T (gsVec b i) - gsVec (T ∘ b) i ∈
      Submodule.span ℝ (Set.image (gsVec (T ∘ b)) { j : Fin m | j < i }) := by
    have h1 : gsVec b i ∈ Submodule.span ℝ (Set.image b { j : Fin m | j ≤ i }) :=
      gsVec_mem_span_le b i.val i (le_refl _)
    have h2 : T (gsVec b i) = (T ∘ b) i -
        ∑ j : Fin m, if j < i then gsCoeff b i j • T (gsVec b j) else 0 := by
      conv_lhs => rw [gsVec_eq b i]
      simp only [map_sub, map_sum, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [h2]
    have h3 : gsVec (T ∘ b) i = (T ∘ b) i -
        ∑ j : Fin m, if j < i then gsCoeff (T ∘ b) i j • gsVec (T ∘ b) j else 0 :=
      gsVec_eq (T ∘ b) i
    rw [h3, sub_sub_sub_cancel_left]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hji
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩)
      · exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hji
      · refine Submodule.smul_mem _ _ ?_
        have hbj := gsVec_mem_span_le b j.val j (le_refl _)
        have hTbj : T (gsVec b j) ∈
            Submodule.span ℝ (Set.image (T ∘ b) { l : Fin m | l ≤ j }) := by
          have := Submodule.apply_mem_span_image_of_mem_span T hbj
          simpa [Set.image_image] using this
        have hsub : Submodule.span ℝ (Set.image (T ∘ b) { l : Fin m | l ≤ j }) ≤
            Submodule.span ℝ (Set.image (gsVec (T ∘ b)) { l : Fin m | l < i }) := by
          rw [Submodule.span_le]
          rintro _ ⟨l, hl, rfl⟩
          have hli : l < i := lt_of_le_of_lt hl hji
          have hmem_l := gsVec_mem_span_gsVec_le (T ∘ b) l.val l (le_refl _)
          exact Submodule.span_mono (Set.image_mono fun r hr => lt_of_le_of_lt hr hli) hmem_l
        exact hsub hTbj
      · exact Submodule.zero_mem _
  have horth : ∀ v ∈ Submodule.span ℝ (Set.image (gsVec (T ∘ b)) { j : Fin m | j < i }),
      gsVec (T ∘ b) i ⬝ᵥ v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, hji, rfl⟩
      exact gsVec_dot_gsVec_ne (T ∘ b) (ne_of_gt hji)
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  exact horth _ hmem

lemma euclidNorm_gsVec_map_le {m n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    {C : ℝ} (hT : ∀ v, euclidNorm (T v) ≤ C * euclidNorm v)
    (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    euclidNorm (gsVec (T ∘ b) i) ≤ C * euclidNorm (gsVec b i) := by
  have h1 : euclidNorm (gsVec (T ∘ b) i) ≤ euclidNorm (T (gsVec b i)) := by
    apply Real.sqrt_le_sqrt
    have hsplit : T (gsVec b i) = gsVec (T ∘ b) i + (T (gsVec b i) - gsVec (T ∘ b) i) := by abel
    conv_rhs => rw [hsplit]
    rw [euclidNormSq_add, gsVec_map_dot_diff T b i, mul_zero, add_zero]
    linarith [euclidNormSq_nonneg (T (gsVec b i) - gsVec (T ∘ b) i)]
  exact le_trans h1 (hT (gsVec b i))

lemma prod_gsVec_map_le {m n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    {C : ℝ} (hT : ∀ v, euclidNorm (T v) ≤ C * euclidNorm v)
    (b : Fin m → (Fin n → ℝ)) :
    ∏ i : Fin m, euclidNorm (gsVec (T ∘ b) i) ≤
      C ^ m * ∏ i : Fin m, euclidNorm (gsVec b i) := by
  calc ∏ i : Fin m, euclidNorm (gsVec (T ∘ b) i)
      ≤ ∏ i : Fin m, (C * euclidNorm (gsVec b i)) :=
        Finset.prod_le_prod₀ (fun i _ => euclidNorm_nonneg _)
          (fun i _ => euclidNorm_gsVec_map_le T hT b i)
    _ = C ^ m * ∏ i : Fin m, euclidNorm (gsVec b i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GramSchmidt

section SuccessiveMinima

/-- Covolume of the full-rank lattice `B(ℤ^n)` in `ℝ^n`. -/
noncomputable def latticeCovol {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  |B.det|

/-- Membership in the lattice `B(ℤ^n)`. -/
def inLattice {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ z : Fin n → ℤ, v = B *ᵥ (fun i => (z i : ℝ))

/-- The `(k + 1)`-th Euclidean successive minimum `λ_{k+1}` of `B(ℤ^n)`. -/
noncomputable def succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  sInf { r : ℝ | ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
    (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧ ∀ j, euclidNorm (v j) ≤ r }

lemma inLattice_col {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    inLattice B (fun i => B i j) := by
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct]

lemma succMin_set_nonempty {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (k : Fin n) :
    { r : ℝ | ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
      (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧
      ∀ j, euclidNorm (v j) ≤ r }.Nonempty := by
  let v : Fin (k.val + 1) → (Fin n → ℝ) :=
    fun j i => B i ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩
  refine ⟨∑ j : Fin (k.val + 1), euclidNorm (v j), v, ?_, ?_, ?_⟩
  · intro j
    exact inLattice_col B ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩
  · have hcols : LinearIndependent ℝ (fun j : Fin n => fun i : Fin n => B i j) := by
      have hdet : (Matrix.of (fun j i : Fin n => B i j)).det ≠ 0 := by
        change Bᵀ.det ≠ 0
        rw [Matrix.det_transpose]
        exact hB.ne_zero
      exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
    have hinj : Function.Injective (fun j : Fin (k.val + 1) =>
        (⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩ : Fin n)) := by
      intro a b h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    exact hcols.comp _ hinj
  · intro j
    exact Finset.single_le_sum (fun l _ => euclidNorm_nonneg (v l)) (Finset.mem_univ j)

lemma succMin_bddBelow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    BddBelow { r : ℝ | ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
      (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧
        ∀ j, euclidNorm (v j) ≤ r } := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, _, _, hv⟩
  exact le_trans (euclidNorm_nonneg (v 0)) (hv 0)

lemma succMin_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    0 ≤ succMin B k := by
  apply Real.sInf_nonneg
  rintro r ⟨v, _, _, hv⟩
  exact le_trans (euclidNorm_nonneg (v 0)) (hv 0)

lemma succMin_le_of_exists {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) {r : ℝ}
    (hr : ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
      (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧ ∀ j, euclidNorm (v j) ≤ r) :
    succMin B k ≤ r :=
  csInf_le (succMin_bddBelow B k) hr

lemma succMin_mono {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂) :
    succMin B k₁ ≤ succMin B k₂ := by
  apply csInf_le_csInf (succMin_bddBelow B k₁) (succMin_set_nonempty B hB k₂)
  rintro r ⟨v, hv_lat, hv_li, hv_norm⟩
  let f : Fin (k₁.val + 1) → Fin (k₂.val + 1) :=
    fun j => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_succ hk)⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  exact ⟨v ∘ f, fun j => hv_lat (f j), hv_li.comp f hf, fun j => hv_norm (f j)⟩

lemma exists_notMem_span_of_linearIndependent {n m k : ℕ} (hm : m ≤ k)
    {w : Fin m → (Fin n → ℝ)}
    {v : Fin (k + 1) → (Fin n → ℝ)} (hv : LinearIndependent ℝ v) :
    ∃ j : Fin (k + 1), v j ∉ Submodule.span ℝ (Set.range w) := by
  by_contra h
  push Not at h
  have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range w) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h j
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range w)) :=
    Submodule.finrank_mono hle
  have hrank_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k + 1 := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hrank_w : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤ m := by
    change Set.finrank ℝ (Set.range w) ≤ m
    simpa [Fintype.card_fin] using finrank_range_le_card (R := ℝ) w
  omega

lemma exists_linearIndependent_lt_succMin_add {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) {ε : ℝ} (hε : 0 < ε) :
    ∀ m : ℕ, ∀ (hm : m ≤ n),
      ∃ w : Fin m → (Fin n → ℝ),
        (∀ j, inLattice B (w j)) ∧ LinearIndependent ℝ w ∧
        ∀ j : Fin m,
          euclidNorm (w j) ≤ succMin B ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ + ε := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨w, hw_lat, hw_li, hw_norm⟩
    let k : Fin n := ⟨m, hm⟩
    have hlt : succMin B k < succMin B k + ε := lt_add_of_pos_right _ hε
    rcases exists_lt_of_csInf_lt (succMin_set_nonempty B hB k) hlt with ⟨r, hr_mem, hr_lt⟩
    rcases hr_mem with ⟨v, hv_lat, hv_li, hv_norm⟩
    rcases exists_notMem_span_of_linearIndependent (le_refl m) hv_li with ⟨j₀, hj₀⟩
    let w' : Fin (m + 1) → (Fin n → ℝ) := Fin.snoc w (v j₀)
    refine ⟨w', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [w'] using hv_lat j₀
      · intro i
        simpa [w'] using hw_lat i
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hsnoc : (∑ i : Fin m, g i.castSucc • w' i.castSucc) +
          g (Fin.last m) • w' (Fin.last m) =
          (∑ i : Fin m, g i.castSucc • w i) + g (Fin.last m) • v j₀ := by
        simp [w']
      rw [hsnoc] at hg
      have hg_last : g (Fin.last m) = 0 := by
        by_contra h0
        have hmem : v j₀ ∈ Submodule.span ℝ (Set.range w) := by
          have heq : v j₀ = (-g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • w i := by
            have h1 : g (Fin.last m) • v j₀ = -∑ i : Fin m, g i.castSucc • w i :=
              eq_neg_of_add_eq_zero_right hg
            calc v j₀ = (g (Fin.last m))⁻¹ • (g (Fin.last m) • v j₀) := by
                  rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
              _ = (g (Fin.last m))⁻¹ • (-∑ i : Fin m, g i.castSucc • w i) := by rw [h1]
              _ = (-g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • w i := by
                  simp [neg_smul, smul_neg]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        exact hj₀ hmem
      rw [hg_last, zero_smul, add_zero] at hg
      have hg_init := (Fintype.linearIndependent_iff.mp hw_li) _ hg
      intro j
      refine Fin.lastCases ?_ ?_ j
      · exact hg_last
      · exact hg_init
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [w', Fin.snoc_last, Fin.val_last]
        exact le_trans (hv_norm j₀) (le_of_lt hr_lt)
      · intro i
        simp only [w', Fin.snoc_castSucc, Fin.val_castSucc]
        exact hw_norm i

lemma latticeCovol_le_prod_succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) :
    latticeCovol B ≤ ∏ k : Fin n, succMin B k := by
  have hε : ∀ ε : ℝ, 0 < ε → latticeCovol B ≤ ∏ k : Fin n, (succMin B k + ε) := by
    intro ε hε
    rcases exists_linearIndependent_lt_succMin_add B hB hε n (le_refl n) with
      ⟨w, hw_lat, hw_li, hw_norm⟩
    choose z hz using hw_lat
    let Z : Matrix (Fin n) (Fin n) ℤ := fun i j => z i j
    have hmat : Matrix.of w = Z.map Int.cast * Bᵀ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Z]
      rw [hz i, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
    have hdet_w : (Matrix.of w).det ≠ 0 := by
      rw [← abs_ne_zero, abs_det_eq_prod_euclidNorm_gsVec]
      exact ne_of_gt (Finset.prod_pos fun i _ =>
        Real.sqrt_pos.mpr (euclidNormSq_gsVec_pos_of_linearIndependent hw_li i))
    have hZdet : (Z.map (Int.cast : ℤ → ℝ)).det = (Z.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det Z).symm
    have hdet_Z : Z.det ≠ 0 := by
      intro h0
      apply hdet_w
      rw [hmat, Matrix.det_mul, hZdet, h0, Int.cast_zero, zero_mul]
    have h1_le : (1 : ℝ) ≤ |(Z.det : ℝ)| := by
      have : (1 : ℤ) ≤ |Z.det| := Int.one_le_abs hdet_Z
      exact_mod_cast this
    calc latticeCovol B = |B.det| := rfl
      _ ≤ |(Z.det : ℝ)| * |B.det| := le_mul_of_one_le_left (abs_nonneg _) h1_le
      _ = |(Matrix.of w).det| := by
        rw [hmat, Matrix.det_mul, Matrix.det_transpose, hZdet, abs_mul]
      _ ≤ ∏ k : Fin n, euclidNorm (w k) := hadamard_ineq w
      _ ≤ ∏ k : Fin n, (succMin B k + ε) := by
        refine Finset.prod_le_prod₀ (fun k _ => euclidNorm_nonneg _) (fun k _ => ?_)
        simpa using hw_norm k
  have htend : Filter.Tendsto (fun ε : ℝ => ∏ k : Fin n, (succMin B k + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ k : Fin n, succMin B k)) := by
    have hcont : Continuous (fun ε : ℝ => ∏ k : Fin n, (succMin B k + ε)) :=
      continuous_finsetProd Finset.univ fun k _ => continuous_const.add continuous_id
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa only [add_zero] using h0
  exact ge_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε_mem => hε ε hε_mem)

lemma latticeCovol_div_factorial_le_prod_succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) :
    latticeCovol B / (Nat.factorial n : ℝ) ≤ ∏ k : Fin n, succMin B k := by
  have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  exact le_trans (div_le_self (abs_nonneg _) hfac) (latticeCovol_le_prod_succMin B hB)

end SuccessiveMinima

section LLLReduction

/-- Frobenius norm of a real matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def frobeniusNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2)

lemma frobeniusNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

lemma euclidNorm_mulVec_le_frobeniusNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    euclidNorm (M *ᵥ v) ≤ frobeniusNorm M * euclidNorm v := by
  rw [euclidNorm, frobeniusNorm, euclidNorm, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (M i j))]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec, ← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (M i) v
  simpa only [dotProduct, euclidNormSq_def, sq] using hcs

lemma exists_embedding_det_ne_zero {n : ℕ} :
    ∀ k : ℕ, ∀ z : Fin k → (Fin n → ℝ), LinearIndependent ℝ z →
      ∃ ι : Fin k ↪ Fin n, (Matrix.of (fun j l => z j (ι l))).det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro z _
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, ?_⟩
    simp
  | succ k ih =>
    intro z hz
    let z' : Fin k → (Fin n → ℝ) := fun j => z j.castSucc
    have hz' : LinearIndependent ℝ z' :=
      hz.comp Fin.castSucc (fun a b h => Fin.castSucc_injective k h)
    rcases ih z' hz' with ⟨ι', hdet'⟩
    let M' : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun j l => z' j (ι' l))
    have hM' : IsUnit M'.det := isUnit_iff_ne_zero.mpr hdet'
    let α : Fin k → ℝ := (M'ᵀ)⁻¹ *ᵥ (fun l => z (Fin.last k) (ι' l))
    have hα : ∀ l : Fin k, ∑ j : Fin k, α j * z' j (ι' l) = z (Fin.last k) (ι' l) := by
      intro l
      have hmul : M'ᵀ *ᵥ α = fun l => z (Fin.last k) (ι' l) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M'ᵀ (by simpa [Matrix.det_transpose] using hM'),
          Matrix.one_mulVec]
      have hl := congrFun hmul l
      simpa [Matrix.mulVec, dotProduct, M', mul_comm] using hl
    have hne : z (Fin.last k) ≠ ∑ j : Fin k, α j • z' j := by
      intro heq
      have h0 : (∑ j : Fin k, α j • z j.castSucc) + (-1 : ℝ) • z (Fin.last k) = 0 := by
        rw [← heq]
        simp
      let g : Fin (k + 1) → ℝ := Fin.snoc α (-1)
      have hg : ∑ j : Fin (k + 1), g j • z j = 0 := by
        rw [Fin.sum_univ_castSucc]
        simpa [g] using h0
      have hg0 := (Fintype.linearIndependent_iff.mp hz) g hg (Fin.last k)
      simp [g] at hg0
    have hex : ∃ c : Fin n, z (Fin.last k) c ≠ ∑ j : Fin k, α j * z' j c := by
      by_contra h
      push Not at h
      apply hne
      ext c
      simpa using h c
    rcases hex with ⟨c, hc⟩
    have hc_notMem : c ∉ Set.range ι' := by
      rintro ⟨l, rfl⟩
      exact hc (hα l).symm
    let ιfun : Fin (k + 1) → Fin n := Fin.snoc ι' c
    have hι_inj : Function.Injective ιfun := by
      intro a b hab
      rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · simp only [ιfun, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (ι'.injective hab)
      · simp only [ιfun, Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact absurd ⟨i, hab⟩ hc_notMem
      · simp only [ιfun, Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact absurd ⟨j, hab.symm⟩ hc_notMem
      · rfl
    refine ⟨⟨ιfun, hι_inj⟩, ?_⟩
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of (fun j l => z j (ιfun l))
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of (Fin.snoc (fun j l => M j.castSucc l)
        (fun l => M (Fin.last k) l - ∑ j : Fin k, α j * M j.castSucc l))
    have hN_det : N.det = M.det := by
      have hrow : N = M.updateRow (Fin.last k)
          (fun l => M (Fin.last k) l - ∑ j : Fin k, α j * M j.castSucc l) := by
        ext i l
        refine Fin.lastCases ?_ ?_ i
        · simp [N]
        · intro j; simp [N]
      rw [hrow]
      have hdet_eq : ∀ s : Finset (Fin k),
          (M.updateRow (Fin.last k)
            (fun l => M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l)).det = M.det := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Matrix.updateRow_eq_self]
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have heq : (fun l => M (Fin.last k) l - (α j * M j.castSucc l +
              ∑ j ∈ s, α j * M j.castSucc l)) =
              (fun l => (M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l) +
                (-α j) * M j.castSucc l) := by
            ext l; ring
          rw [heq]
          let M_s := M.updateRow (Fin.last k)
            (fun l => M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l)
          have h_upd : M.updateRow (Fin.last k)
              (fun l => (M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l) +
                (-α j) * M j.castSucc l) =
              M_s.updateRow (Fin.last k) (M_s (Fin.last k) + (-α j) • M_s j.castSucc) := by
            ext i l
            refine Fin.lastCases ?_ ?_ i
            · simp [M_s, Fin.castSucc_ne_last]
            · intro i'; simp [M_s]
          rw [h_upd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
          have hzero : (M_s.updateRow (Fin.last k) (M_s j.castSucc)).det = 0 :=
            Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last j).symm (by simp)
          rw [hzero, mul_zero, add_zero, Matrix.updateRow_eq_self, ih]
      exact hdet_eq Finset.univ
    have hN_block : N.det = (z (Fin.last k) c - ∑ j : Fin k, α j * z' j c) * M'.det := by
      have hlast : ∀ l : Fin k, N (Fin.last k) l.castSucc = 0 := by
        intro l
        simp only [N, Matrix.of_apply, Fin.snoc_last, M, ιfun, Fin.snoc_castSucc]
        exact sub_eq_zero.mpr (hα l).symm
      have hlast_c : N (Fin.last k) (Fin.last k) =
          z (Fin.last k) c - ∑ j : Fin k, α j * z' j c := by
        simp [N, M, ιfun, z']
      rw [Matrix.det_succ_row N (Fin.last k), Finset.sum_eq_single (Fin.last k)]
      · have hpow : (-1 : ℝ) ^ ((Fin.last k).val + (Fin.last k).val) = 1 := by
          simp [← two_mul, pow_mul]
        have hsub : N.submatrix (Fin.last k).succAbove (Fin.last k).succAbove = M' := by
          ext i l
          simp [N, M, M', ιfun, Fin.succAbove_last, z']
        rw [hpow, one_mul, hlast_c, hsub]
      · intro j _ hj
        rcases Fin.exists_castSucc_eq.mpr hj with ⟨l, rfl⟩
        simp [hlast l]
      · intro h; exact absurd (Finset.mem_univ _) h
    change M.det ≠ 0
    rw [← hN_det, hN_block]
    exact mul_ne_zero (sub_ne_zero.mpr hc) hdet'

lemma gsAux_congr_prefix {m₁ m₂ n : ℕ} (b₁ : Fin m₁ → (Fin n → ℝ))
    (b₂ : Fin m₂ → (Fin n → ℝ)) :
    ∀ k : ℕ,
      (∀ j (hj1 : j < m₁) (hj2 : j < m₂), j ≤ k →
        b₁ ⟨j, hj1⟩ = b₂ ⟨j, hj2⟩) →
      k < m₁ → k < m₂ → gsAux b₁ k = gsAux b₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hagree h1 h2
    unfold gsAux
    rw [dite_eq_left h1, dite_eq_left h2, hagree k h1 h2 (le_refl k)]
    congr 1
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hj1 : j < m₁ := lt_trans hjk h1
    have hj2 : j < m₂ := lt_trans hjk h2
    rw [dite_eq_left hj1, dite_eq_left hj2]
    have hgs : gsAux b₁ j = gsAux b₂ j :=
      ih j hjk (fun l hl1 hl2 hlj => hagree l hl1 hl2 (le_trans hlj (le_of_lt hjk))) hj1 hj2
    rw [hgs]

lemma gsVec_congr_prefix {m₁ m₂ n : ℕ} (b₁ : Fin m₁ → (Fin n → ℝ))
    (b₂ : Fin m₂ → (Fin n → ℝ)) (i₁ : Fin m₁) (i₂ : Fin m₂)
    (hi : i₁.val = i₂.val)
    (hagree : ∀ j (hj1 : j < m₁) (hj2 : j < m₂),
      j ≤ i₁.val → b₁ ⟨j, hj1⟩ = b₂ ⟨j, hj2⟩) :
    gsVec b₁ i₁ = gsVec b₂ i₂ := by
  rw [gsVec, gsVec, ← hi]
  exact gsAux_congr_prefix b₁ b₂ i₁.val hagree i₁.isLt (hi ▸ i₂.isLt)

lemma gsVec_comp_castLE {m n : ℕ} (b : Fin n → (Fin n → ℝ)) (hm : m ≤ n) (j : Fin m) :
    gsVec (fun l : Fin m => b (l.castLE hm)) j = gsVec b (j.castLE hm) :=
  gsVec_congr_prefix _ b j _ rfl (fun _ _ _ _ => rfl)

lemma prod_gsVec_comp_castLE {m n : ℕ} (b : Fin n → (Fin n → ℝ)) (hm : m ≤ n) :
    ∏ j : Fin m, euclidNorm (gsVec (fun l : Fin m => b (l.castLE hm)) j) =
      ∏ j : Fin m, euclidNorm (gsVec b (j.castLE hm)) :=
  Finset.prod_congr rfl fun j _ => congrArg euclidNorm (gsVec_comp_castLE b hm j)

lemma det_map_int_cast {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) :
    (Z.map (Int.cast : ℤ → ℝ)).det = (Z.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det Z).symm

/-- The lattice basis `b_i = B *ᵥ (row_i Z)` of `B(ℤ^n)`. -/
noncomputable def zRowBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ℝ :=
  B *ᵥ (fun j => (Z i j : ℝ))

lemma zRowBasis_linearIndependent {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    LinearIndependent ℝ (zRowBasis B Z) := by
  have hmat : Matrix.of (zRowBasis B Z) = Z.map (Int.cast : ℤ → ℝ) * Bᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, zRowBasis, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    rfl
  have hZdet : (Z.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_int_cast]
    exact_mod_cast hZ.ne_zero
  have hdet : (Matrix.of (zRowBasis B Z)).det ≠ 0 := by
    rw [hmat, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hZdet hB.ne_zero
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- Size-reduction condition: `|μ_{i,j}| ≤ 1 / 2` for all `j < i`. -/
def SizeReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, j < i → |gsCoeff (zRowBasis B Z) i j| ≤ 1 / 2

/-- Lovász condition with parameter `δ = 3 / 4`. -/
def LovaszReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ k : Fin n, ∀ hk : k.val + 1 < n,
    (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z) k) ≤
      euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩ +
        gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k • gsVec (zRowBasis B Z) k)

/-- The LLL potential `D(Z) = ∏_{k} ∏_{j ≤ k} ‖b_j^*‖^2`. -/
noncomputable def lllPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  ∏ k : Fin n, ∏ j : Fin (k.val + 1),
    euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩)

lemma lllPotential_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    0 < lllPotential B Z := by
  have hli := zRowBasis_linearIndependent B hB Z hZ
  exact Finset.prod_pos fun k _ => Finset.prod_pos fun j _ =>
    euclidNormSq_gsVec_pos_of_linearIndependent hli _

lemma euclidNorm_proj_le {n m : ℕ} (ι : Fin m ↪ Fin n) (v : Fin n → ℝ) :
    euclidNorm (fun l => v (ι l)) ≤ euclidNorm v := by
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def, euclidNormSq_def]
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      ∀ b ∈ Finset.univ, ι a = ι b → a = b :=
    fun a _ b _ h => ι.injective h
  calc ∑ l : Fin m, v (ι l) * v (ι l)
      = ∑ i ∈ Finset.image ι Finset.univ, v i * v i := by
        symm
        exact Finset.sum_image hinj
    _ ≤ ∑ i : Fin n, v i * v i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_self_nonneg (v i))

lemma prod_gsVec_int_ge_one {m n : ℕ} (z : Fin m → (Fin n → ℤ))
    (hz : LinearIndependent ℝ (fun j i => (z j i : ℝ))) :
    (1 : ℝ) ≤ ∏ j : Fin m, euclidNorm (gsVec (fun j i => (z j i : ℝ)) j) := by
  let zR : Fin m → (Fin n → ℝ) := fun j i => (z j i : ℝ)
  rcases exists_embedding_det_ne_zero m zR hz with ⟨ι, hdet⟩
  let M_int : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun j l => z j (ι l))
  have hM_eq : Matrix.of (fun j l => zR j (ι l)) = M_int.map (Int.cast : ℤ → ℝ) := rfl
  have hM_int_det : M_int.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hM_eq, det_map_int_cast, h0, Int.cast_zero]
  have h1_le : (1 : ℝ) ≤ |(Matrix.of (fun j l => zR j (ι l))).det| := by
    rw [hM_eq, det_map_int_cast]
    have : (1 : ℤ) ≤ |M_int.det| := Int.one_le_abs hM_int_det
    exact_mod_cast this
  let π : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v l => v (ι l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_le : ∀ v, euclidNorm (π v) ≤ 1 * euclidNorm v := by
    intro v; rw [one_mul]; exact euclidNorm_proj_le ι v
  calc (1 : ℝ) ≤ |(Matrix.of (fun j l => zR j (ι l))).det| := h1_le
    _ = ∏ j : Fin m, euclidNorm (gsVec (π ∘ zR) j) :=
        abs_det_eq_prod_euclidNorm_gsVec (π ∘ zR)
    _ ≤ 1 ^ m * ∏ j : Fin m, euclidNorm (gsVec zR j) :=
        prod_gsVec_map_le π hπ_le zR
    _ = ∏ j : Fin m, euclidNorm (gsVec zR j) := by simp

lemma prod_gsVec_inv_mul_ge {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (C : ℝ) (hCB : frobeniusNorm B⁻¹ ≤ C) (z : Fin m → (Fin n → ℤ))
    (hz : LinearIndependent ℝ (fun j i => (z j i : ℝ)))
    (b : Fin m → (Fin n → ℝ)) (hb : ∀ j, b j = B *ᵥ (fun i => (z j i : ℝ))) :
    (1 : ℝ) ≤ C ^ m * ∏ j : Fin m, euclidNorm (gsVec b j) := by
  have h1 := prod_gsVec_int_ge_one z hz
  let Tinv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => B⁻¹ *ᵥ v
      map_add' := fun u v => Matrix.mulVec_add B⁻¹ u v
      map_smul' := fun c v => Matrix.mulVec_smul B⁻¹ c v }
  have hTinv_le : ∀ v, euclidNorm (Tinv v) ≤ C * euclidNorm v := fun v =>
    le_trans (euclidNorm_mulVec_le_frobeniusNorm B⁻¹ v)
      (mul_le_mul_of_nonneg_right hCB (euclidNorm_nonneg v))
  have hz_eq : Tinv ∘ b = fun j i => (z j i : ℝ) := by
    ext j l
    dsimp [Tinv]
    rw [hb j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
  calc (1 : ℝ) ≤ ∏ j : Fin m, euclidNorm (gsVec (fun j i => (z j i : ℝ)) j) := h1
    _ = ∏ j : Fin m, euclidNorm (gsVec (Tinv ∘ b) j) := by rw [hz_eq]
    _ ≤ C ^ m * ∏ j : Fin m, euclidNorm (gsVec b j) :=
        prod_gsVec_map_le Tinv hTinv_le b

lemma linearIndependent_int_cast_of_isUnit {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ)
    (hZ : IsUnit Z.det) :
    LinearIndependent ℝ (fun i j : Fin n => (Z i j : ℝ)) := by
  have hZdet : (Z.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_int_cast]
    exact_mod_cast hZ.ne_zero
  exact Matrix.linearIndependent_rows_of_det_ne_zero hZdet

lemma prod_gsVec_ge_of_isUnit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) (k : Fin n)
    (C : ℝ) (hC_pos : 0 < C) (hCB : frobeniusNorm B⁻¹ ≤ C) :
    (C ^ (k.val + 1))⁻¹ ≤ ∏ j : Fin (k.val + 1),
      euclidNorm (gsVec (zRowBasis B Z) (j.castLE k.isLt)) := by
  have hli_Z := linearIndependent_int_cast_of_isUnit Z hZ
  have hz_li : LinearIndependent ℝ
      (fun (j : Fin (k.val + 1)) l => (Z (j.castLE k.isLt) l : ℝ)) :=
    hli_Z.comp (Fin.castLE k.isLt) (Fin.castLE_injective k.isLt)
  have h2 := prod_gsVec_inv_mul_ge B hB C hCB
    (fun j l => Z (j.castLE k.isLt) l) hz_li
    (fun j => zRowBasis B Z (j.castLE k.isLt)) (fun _ => rfl)
  rw [prod_gsVec_comp_castLE (zRowBasis B Z) k.isLt] at h2
  rw [inv_le_iff_one_le_mul₀ (pow_pos hC_pos _)]
  rwa [mul_comm] at h2

lemma lllPotential_lower_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    let C := max 1 (frobeniusNorm B⁻¹)
    ((C ^ (n * (n + 1))) ^ 2)⁻¹ ≤ lllPotential B Z := by
  intro C
  have hC : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hCB : frobeniusNorm B⁻¹ ≤ C := le_max_right 1 _
  have hprod_sq : ∀ k : Fin n,
      ((C ^ (k.val + 1)) ^ 2)⁻¹ ≤ ∏ j : Fin (k.val + 1),
        euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩) := by
    intro k
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hC_pos.le _))
      (prod_gsVec_ge_of_isUnit B hB Z hZ k C hC_pos hCB) 2
    rw [inv_pow, ← Finset.prod_pow] at hsq
    refine le_trans hsq (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
    exact euclidNorm_sq _
  have hC_ge_one : ∀ k : Fin n, ((C ^ (n + 1)) ^ 2)⁻¹ ≤ ((C ^ (k.val + 1)) ^ 2)⁻¹ := by
    intro k
    rw [inv_le_inv₀ (pow_pos (pow_pos hC_pos _) _) (pow_pos (pow_pos hC_pos _) _)]
    exact pow_le_pow_left₀ (pow_nonneg hC_pos.le _)
      (pow_le_pow_right₀ hC (Nat.succ_le_succ (le_of_lt k.isLt))) 2
  calc ((C ^ (n * (n + 1))) ^ 2)⁻¹
      = ∏ _k : Fin n, ((C ^ (n + 1)) ^ 2)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp only [inv_pow, ← pow_mul]
        congr 2; ring
    _ ≤ ∏ k : Fin n, ((C ^ (k.val + 1)) ^ 2)⁻¹ :=
        Finset.prod_le_prod₀ (fun k _ => inv_nonneg.mpr (sq_nonneg _)) (fun k _ => hC_ge_one k)
    _ ≤ lllPotential B Z :=
        Finset.prod_le_prod₀ (fun k _ => inv_nonneg.mpr (sq_nonneg _)) (fun k _ => hprod_sq k)

/-- Elementary row operation `row i ← row i + c • row j` on an integer matrix. -/
def addRow {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Z.updateRow i (Z i + c • Z j)

lemma det_addRow {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hij : j ≠ i) (c : ℤ) :
    (addRow Z i j c).det = Z.det := by
  rw [addRow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hzero : (Z.updateRow i (Z j)).det = 0 :=
    Matrix.det_zero_of_row_eq hij.symm (by simp [hij])
  rw [hzero, mul_zero, add_zero, Matrix.updateRow_eq_self]

lemma zRowBasis_addRow_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) :
    zRowBasis B (addRow Z i j c) i = zRowBasis B Z i + (c : ℝ) • zRowBasis B Z j := by
  ext l
  simp only [zRowBasis, addRow, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
    Int.cast_add, Int.cast_mul, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma zRowBasis_addRow_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) {l : Fin n} (hl : l ≠ i) :
    zRowBasis B (addRow Z i j c) l = zRowBasis B Z l := by
  ext r
  simp [zRowBasis, addRow, Matrix.updateRow_ne hl]

lemma span_gsVec_proj_eq {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m)
    {v : Fin n → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i })) :
    v = ∑ r : Fin m, if r < i then
      (if euclidNormSq (gsVec b r) = 0 then 0
        else (v ⬝ᵥ gsVec b r) / euclidNormSq (gsVec b r)) • gsVec b r else 0 := by
  set s := ∑ r : Fin m, if r < i then
    (if euclidNormSq (gsVec b r) = 0 then 0
      else (v ⬝ᵥ gsVec b r) / euclidNormSq (gsVec b r)) • gsVec b r else 0
  set u := v - s
  have hu_mem : u ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i }) := by
    refine Submodule.sub_mem _ hv ?_
    change (∑ r : Fin m, _) ∈ _
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hri : r < i
    · rw [ite_eq_left hri]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hri, rfl⟩)
    · rw [ite_eq_right hri]
      exact (Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i })).zero_mem
  have hu_orth : ∀ r : Fin m, r < i → u ⬝ᵥ gsVec b r = 0 := by
    intro r hri
    rw [show u = v - s from rfl, sub_dotProduct, sum_dotProduct]
    have hterm : ∀ l : Fin m,
        (if l < i then (if euclidNormSq (gsVec b l) = 0 then 0
          else (v ⬝ᵥ gsVec b l) / euclidNormSq (gsVec b l)) • gsVec b l else 0) ⬝ᵥ
          gsVec b r =
        if l = r then v ⬝ᵥ gsVec b r else 0 := by
      intro l
      by_cases hlr : l = r
      · subst hlr
        rw [ite_eq_left hri, ite_eq_left rfl, smul_dotProduct]
        split_ifs with h0
        · rw [euclidNormSq_eq_zero.mp h0, dotProduct_zero, dotProduct_zero, smul_zero]
        · rw [euclidNormSq] at h0 ⊢
          change ((v ⬝ᵥ gsVec b l) / (gsVec b l ⬝ᵥ gsVec b l)) *
            (gsVec b l ⬝ᵥ gsVec b l) = v ⬝ᵥ gsVec b l
          exact div_mul_cancel₀ _ h0
      · rw [ite_eq_right hlr]
        by_cases hli : l < i
        · rw [ite_eq_left hli, smul_dotProduct, gsVec_dot_gsVec_ne b hlr, smul_zero]
        · rw [ite_eq_right hli, zero_dotProduct]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact sub_self _
  have hu_dot : ∀ w ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i }),
      u ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨r, hri, rfl⟩
      exact hu_orth r hri
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  exact sub_eq_zero.mp (euclidNormSq_eq_zero.mp (hu_dot u hu_mem))

lemma gsVec_addRow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    {i j : Fin n} (hji : j < i) (c : ℤ) :
    ∀ l : Fin n, gsVec (zRowBasis B (addRow Z i j c)) l = gsVec (zRowBasis B Z) l := by
  intro l
  have hstrong : ∀ k : ℕ, ∀ l : Fin n, l.val ≤ k →
      gsVec (zRowBasis B (addRow Z i j c)) l = gsVec (zRowBasis B Z) l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      have hl0 : l.val = 0 := Nat.eq_zero_of_le_zero hl
      have hli : l ≠ i := by
        intro h
        rw [h] at hl0
        omega
      rw [gsVec_eq, gsVec_eq, zRowBasis_addRow_ne B Z i j c hli]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hml
      · exfalso; omega
      · rfl
    | succ k ih =>
      intro l hl
      have hprev : ∀ m : Fin n, m < l →
          gsVec (zRowBasis B (addRow Z i j c)) m = gsVec (zRowBasis B Z) m :=
        fun m hml => ih m (by omega)
      by_cases hli : l = i
      · subst hli
        set b := zRowBasis B Z
        set b' := zRowBasis B (addRow Z l j c)
        have hb' : b' l = b l + (c : ℝ) • b j := zRowBasis_addRow_self B Z l j c
        have hmem : (c : ℝ) • b j ∈
            Submodule.span ℝ (Set.image (gsVec b) { r : Fin n | r < l }) := by
          refine Submodule.smul_mem _ _ ?_
          have hbj := gsVec_mem_span_gsVec_le b j.val j (le_refl _)
          exact Submodule.span_mono (Set.image_mono fun r hr => lt_of_le_of_lt hr hji) hbj
        have hproj := span_gsVec_proj_eq b l hmem
        rw [gsVec_eq b' l, gsVec_eq b l, hb']
        have hsum_eq : (∑ m : Fin n, if m < l then gsCoeff b' l m • gsVec b' m else 0) =
            (∑ m : Fin n, if m < l then gsCoeff b l m • gsVec b m else 0) +
              (c : ℝ) • b j := by
          conv_rhs => rw [hproj, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hml : m < l
          · rw [ite_eq_left hml, ite_eq_left hml, ite_eq_left hml, hprev m hml]
            dsimp only [gsCoeff]
            rw [hprev m hml, hb', add_dotProduct]
            by_cases h0 : euclidNormSq (gsVec b m) = 0
            · simp [h0]
            · simp [h0, add_div, add_smul]
          · rw [ite_eq_right hml, ite_eq_right hml, ite_eq_right hml, add_zero]
        rw [hsum_eq]
        abel
      · rw [gsVec_eq, gsVec_eq, zRowBasis_addRow_ne B Z i j c hli]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hml
        · rw [hprev m hml, gsCoeff, gsCoeff, hprev m hml, zRowBasis_addRow_ne B Z i j c hli]
        · rfl
  exact hstrong l.val l (le_refl _)

lemma gsCoeff_addRow_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) {i j : Fin n} (hji : j < i) (c : ℤ) :
    gsCoeff (zRowBasis B (addRow Z i j c)) i j = gsCoeff (zRowBasis B Z) i j + (c : ℝ) := by
  have hli := zRowBasis_linearIndependent B hB Z hZ
  have hne : euclidNormSq (gsVec (zRowBasis B Z) j) ≠ 0 :=
    ne_of_gt (euclidNormSq_gsVec_pos_of_linearIndependent hli j)
  have hgs : gsVec (zRowBasis B (addRow Z i j c)) j = gsVec (zRowBasis B Z) j :=
    gsVec_addRow B Z hji c j
  rw [gsCoeff, gsCoeff, hgs, ite_eq_right hne, ite_eq_right hne, zRowBasis_addRow_self, add_dotProduct,
    smul_dotProduct, add_div]
  have hbj : zRowBasis B Z j ⬝ᵥ gsVec (zRowBasis B Z) j =
      euclidNormSq (gsVec (zRowBasis B Z) j) := by
    conv_lhs => rw [b_eq_gsVec_add (zRowBasis B Z) j]
    rw [add_dotProduct, sum_dotProduct]
    have hsum : (∑ r : Fin n, (if r < j then
        gsCoeff (zRowBasis B Z) j r • gsVec (zRowBasis B Z) r else 0) ⬝ᵥ
        gsVec (zRowBasis B Z) j) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hrj
      · rw [smul_dotProduct, gsVec_dot_gsVec_ne _ (ne_of_lt hrj), smul_zero]
      · rw [zero_dotProduct]
    rw [hsum, add_zero, euclidNormSq]
  rw [hbj, smul_eq_mul, mul_div_cancel_right₀ _ hne]

lemma gsCoeff_addRow_gt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    {i j m : Fin n} (hji : j < i) (hjm : j < m) (c : ℤ) :
    gsCoeff (zRowBasis B (addRow Z i j c)) i m = gsCoeff (zRowBasis B Z) i m := by
  have hgs : gsVec (zRowBasis B (addRow Z i j c)) m = gsVec (zRowBasis B Z) m :=
    gsVec_addRow B Z hji c m
  rw [gsCoeff, gsCoeff, hgs, zRowBasis_addRow_self, add_dotProduct, smul_dotProduct]
  have hdot : zRowBasis B Z j ⬝ᵥ gsVec (zRowBasis B Z) m = 0 := by
    have hbj := gsVec_mem_span_gsVec_le (zRowBasis B Z) j.val j (le_refl _)
    generalize zRowBasis B Z j = v at hbj ⊢
    induction hbj using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨r, hrj, rfl⟩
      exact gsVec_dot_gsVec_ne _ (ne_of_lt (lt_of_le_of_lt hrj hjm))
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  rw [hdot, smul_zero, add_zero]

lemma gsCoeff_addRow_of_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ)
    {i j l m : Fin n} (hji : j < i) (hli : l ≠ i) (c : ℤ) :
    gsCoeff (zRowBasis B (addRow Z i j c)) l m = gsCoeff (zRowBasis B Z) l m := by
  rw [gsCoeff, gsCoeff, gsVec_addRow B Z hji c m, zRowBasis_addRow_ne B Z i j c hli]

lemma exists_sizeReduced_row {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (i : Fin n) :
    ∀ s : ℕ, s ≤ i.val →
      ∀ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det →
        (∀ l m : Fin n, l < i → m < l → |gsCoeff (zRowBasis B Z) l m| ≤ 1 / 2) →
        (∀ m : Fin n, m < i → s ≤ m.val → |gsCoeff (zRowBasis B Z) i m| ≤ 1 / 2) →
        ∃ Z' : Matrix (Fin n) (Fin n) ℤ, Z'.det = Z.det ∧
          (∀ l, gsVec (zRowBasis B Z') l = gsVec (zRowBasis B Z) l) ∧
          (∀ l m : Fin n, l < i → m < l → |gsCoeff (zRowBasis B Z') l m| ≤ 1 / 2) ∧
          (∀ m : Fin n, m < i → |gsCoeff (zRowBasis B Z') i m| ≤ 1 / 2) := by
  intro s
  induction s with
  | zero =>
    intro _ Z hZ hprev hcurr
    exact ⟨Z, rfl, fun _ => rfl, hprev, fun m hm => hcurr m hm (Nat.zero_le _)⟩
  | succ s ih =>
    intro hs Z hZ hprev hcurr
    let j : Fin n := ⟨s, by omega⟩
    have hji : j < i := by show s < i.val; omega
    let c : ℤ := -round (gsCoeff (zRowBasis B Z) i j)
    let Z₁ := addRow Z i j c
    have hdet1 : Z₁.det = Z.det := det_addRow Z (ne_of_lt hji) c
    have hZ1 : IsUnit Z₁.det := hdet1 ▸ hZ
    have hgs1 : ∀ l, gsVec (zRowBasis B Z₁) l = gsVec (zRowBasis B Z) l :=
      gsVec_addRow B Z hji c
    have hprev1 : ∀ l m : Fin n, l < i → m < l →
        |gsCoeff (zRowBasis B Z₁) l m| ≤ 1 / 2 := by
      intro l m hli hml
      rw [gsCoeff_addRow_of_ne B Z hji (ne_of_lt hli) c]
      exact hprev l m hli hml
    have hcurr1 : ∀ m : Fin n, m < i → s ≤ m.val →
        |gsCoeff (zRowBasis B Z₁) i m| ≤ 1 / 2 := by
      intro m hmi hm_ge
      by_cases hmj : m = j
      · subst hmj
        rw [gsCoeff_addRow_self B hB Z hZ hji c]
        simp only [c, Int.cast_neg, ← sub_eq_add_neg]
        exact abs_sub_round _
      · have hjm : j < m := by
          show s < m.val
          have : m.val ≠ s := fun h => hmj (Fin.ext h)
          omega
        rw [gsCoeff_addRow_gt B Z hji hjm c]
        exact hcurr m hmi hjm
    rcases ih (by omega) Z₁ hZ1 hprev1 hcurr1 with ⟨Z', hdet', hgs', hprev', hcurr'⟩
    exact ⟨Z', hdet'.trans hdet1, fun l => (hgs' l).trans (hgs1 l), hprev', hcurr'⟩

lemma exists_sizeReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    ∃ Z' : Matrix (Fin n) (Fin n) ℤ, Z'.det = Z.det ∧
      (∀ l, gsVec (zRowBasis B Z') l = gsVec (zRowBasis B Z) l) ∧
      SizeReduced B Z' := by
  have hstrong : ∀ s : ℕ, s ≤ n →
      ∀ Z₀ : Matrix (Fin n) (Fin n) ℤ, IsUnit Z₀.det →
        (∀ l m : Fin n, l.val < n - s → m < l →
          |gsCoeff (zRowBasis B Z₀) l m| ≤ 1 / 2) →
        ∃ Z' : Matrix (Fin n) (Fin n) ℤ, Z'.det = Z₀.det ∧
          (∀ l, gsVec (zRowBasis B Z') l = gsVec (zRowBasis B Z₀) l) ∧
          SizeReduced B Z' := by
    intro s
    induction s with
    | zero =>
      intro _ Z₀ _ hred
      refine ⟨Z₀, rfl, fun _ => rfl, fun i j hji => hred i j (by omega) hji⟩
    | succ s ih =>
      intro hs Z₀ hZ₀ hprev
      let i : Fin n := ⟨n - (s + 1), by omega⟩
      have hprev_i : ∀ l m : Fin n, l < i → m < l →
          |gsCoeff (zRowBasis B Z₀) l m| ≤ 1 / 2 :=
        fun l m hli hml => hprev l m hli hml
      have hcurr_i : ∀ m : Fin n, m < i → i.val ≤ m.val →
          |gsCoeff (zRowBasis B Z₀) i m| ≤ 1 / 2 :=
        fun m hmi hmge => absurd hmi (not_lt.mpr hmge)
      rcases exists_sizeReduced_row B hB i i.val (le_refl _) Z₀ hZ₀ hprev_i hcurr_i with
        ⟨Z₁, hdet1, hgs1, hprev1, hcurr1⟩
      have hZ1 : IsUnit Z₁.det := hdet1 ▸ hZ₀
      have hprev_next : ∀ l m : Fin n, l.val < n - s → m < l →
          |gsCoeff (zRowBasis B Z₁) l m| ≤ 1 / 2 := by
        intro l m hls hml
        by_cases hli : l < i
        · exact hprev1 l m hli hml
        · have hle : l = i := by
            apply Fin.ext
            show l.val = n - (s + 1)
            have : ¬ l.val < n - (s + 1) := hli
            omega
          subst hle
          exact hcurr1 m hml
      rcases ih (by omega) Z₁ hZ1 hprev_next with ⟨Z', hdet', hgs', hred'⟩
      exact ⟨Z', hdet'.trans hdet1, fun l => (hgs' l).trans (hgs1 l), hred'⟩
  exact hstrong n (le_refl _) Z hZ (fun l _ hl => absurd hl (by omega))

def swapRows {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (hk : k.val + 1 < n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Z.submatrix (Equiv.swap k ⟨k.val + 1, hk⟩) id

lemma det_swapRows {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (hk : k.val + 1 < n) :
    (swapRows Z k hk).det = -Z.det := by
  rw [swapRows, Matrix.det_permute]
  have hne : k ≠ ⟨k.val + 1, hk⟩ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rw [Equiv.Perm.sign_swap hne]
  simp

lemma zRowBasis_swapRows {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) (l : Fin n) :
    zRowBasis B (swapRows Z k hk) l = zRowBasis B Z (Equiv.swap k ⟨k.val + 1, hk⟩ l) := by
  ext j
  simp [zRowBasis, swapRows, Matrix.submatrix_apply]

lemma gsVec_swapRows_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) {l : Fin n} (hl : l < k) :
    gsVec (zRowBasis B (swapRows Z k hk)) l = gsVec (zRowBasis B Z) l := by
  refine gsVec_congr_prefix (zRowBasis B (swapRows Z k hk)) (zRowBasis B Z) l l rfl
    (fun m hm1 hm2 hml => ?_)
  rw [zRowBasis_swapRows]
  have hm_ne_k : (⟨m, hm1⟩ : Fin n) ≠ k := ne_of_lt (lt_of_le_of_lt hml hl)
  have hm_ne_k1 : (⟨m, hm1⟩ : Fin n) ≠ ⟨k.val + 1, hk⟩ := fun h => by
    have h1 : m < k.val := lt_of_le_of_lt hml hl
    have h2 : m = k.val + 1 := congrArg Fin.val h
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hm_ne_k hm_ne_k1]

lemma gsVec_eq_of_span_eq {m n : ℕ} (b b' : Fin m → Fin n → ℝ) (l : Fin m)
    (hbl : b' l = b l)
    (hspan_b : Submodule.span ℝ (Set.image b { r : Fin m | r < l }) =
      Submodule.span ℝ (Set.image b' { r : Fin m | r < l })) :
    gsVec b' l = gsVec b l := by
  have hspan_gs : Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < l }) =
      Submodule.span ℝ (Set.image (gsVec b') { r : Fin m | r < l }) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, hrl, rfl⟩
      have hr_b : gsVec b r ∈ Submodule.span ℝ (Set.image b { s : Fin m | s < l }) := by
        have hle : Submodule.span ℝ (Set.image b { s : Fin m | s ≤ r }) ≤
            Submodule.span ℝ (Set.image b { s : Fin m | s < l }) :=
          Submodule.span_le.mpr fun _ ⟨s, (hs : s ≤ r), h⟩ =>
            h ▸ Submodule.subset_span ⟨s, lt_of_le_of_lt hs hrl, rfl⟩
        exact hle (gsVec_mem_span_le b r.val r (le_refl _))
      rw [hspan_b] at hr_b
      have hb'_gs : Submodule.span ℝ (Set.image b' { s : Fin m | s < l }) ≤
          Submodule.span ℝ (Set.image (gsVec b') { s : Fin m | s < l }) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, hsl, rfl⟩
        have hle : Submodule.span ℝ (Set.image (gsVec b') { t : Fin m | t ≤ s }) ≤
            Submodule.span ℝ (Set.image (gsVec b') { t : Fin m | t < l }) :=
          Submodule.span_le.mpr fun _ ⟨t, (ht : t ≤ s), h⟩ =>
            h ▸ Submodule.subset_span ⟨t, lt_of_le_of_lt ht hsl, rfl⟩
        exact hle (gsVec_mem_span_gsVec_le b' s.val s (le_refl _))
      exact hb'_gs hr_b
    · rintro _ ⟨r, hrl, rfl⟩
      have hr_b' : gsVec b' r ∈ Submodule.span ℝ (Set.image b' { s : Fin m | s < l }) := by
        have hle : Submodule.span ℝ (Set.image b' { s : Fin m | s ≤ r }) ≤
            Submodule.span ℝ (Set.image b' { s : Fin m | s < l }) :=
          Submodule.span_le.mpr fun _ ⟨s, (hs : s ≤ r), h⟩ =>
            h ▸ Submodule.subset_span ⟨s, lt_of_le_of_lt hs hrl, rfl⟩
        exact hle (gsVec_mem_span_le b' r.val r (le_refl _))
      rw [← hspan_b] at hr_b'
      have hb_gs : Submodule.span ℝ (Set.image b { s : Fin m | s < l }) ≤
          Submodule.span ℝ (Set.image (gsVec b) { s : Fin m | s < l }) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, hsl, rfl⟩
        have hle : Submodule.span ℝ (Set.image (gsVec b) { t : Fin m | t ≤ s }) ≤
            Submodule.span ℝ (Set.image (gsVec b) { t : Fin m | t < l }) :=
          Submodule.span_le.mpr fun _ ⟨t, (ht : t ≤ s), h⟩ =>
            h ▸ Submodule.subset_span ⟨t, lt_of_le_of_lt ht hsl, rfl⟩
        exact hle (gsVec_mem_span_gsVec_le b s.val s (le_refl _))
      exact hb_gs hr_b'
  have hsub_mem : ∀ (v : Fin m → Fin n → ℝ) (i : Fin m),
      v i - gsVec v i ∈ Submodule.span ℝ (Set.image (gsVec v) { r : Fin m | r < i }) := by
    intro v i
    have heq : v i - gsVec v i =
        ∑ r : Fin m, if r < i then gsCoeff v i r • gsVec v r else 0 := by
      rw [gsVec_eq v i]; abel
    rw [heq]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hri : r < i
    · rw [ite_eq_left hri]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hri, rfl⟩)
    · rw [ite_eq_right hri]; exact Submodule.zero_mem _
  have hu_mem : gsVec b' l - gsVec b l ∈
      Submodule.span ℝ (Set.image (gsVec b') { r : Fin m | r < l }) := by
    have h1 := hsub_mem b' l
    have h2 := hsub_mem b l
    rw [hspan_gs] at h2
    have hsub : (b l - gsVec b l) - (b' l - gsVec b' l) = gsVec b' l - gsVec b l := by
      rw [hbl]; abel
    rw [← hsub]
    exact Submodule.sub_mem _ h2 h1
  have hu_orth : ∀ w ∈ Submodule.span ℝ (Set.image (gsVec b') { r : Fin m | r < l }),
      (gsVec b' l - gsVec b l) ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨r, hrl, rfl⟩
      have h1 : gsVec b' l ⬝ᵥ gsVec b' r = 0 := gsVec_dot_gsVec_ne b' (ne_of_gt hrl)
      have hr_in : gsVec b' r ∈
          Submodule.span ℝ (Set.image (gsVec b) { s : Fin m | s < l }) := by
        rw [hspan_gs]; exact Submodule.subset_span ⟨r, hrl, rfl⟩
      have h2 : gsVec b l ⬝ᵥ gsVec b' r = 0 := by
        generalize gsVec b' r = y at hr_in ⊢
        induction hr_in using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨s, hsl, rfl⟩
          exact gsVec_dot_gsVec_ne b (ne_of_gt hsl)
        | zero => exact dotProduct_zero _
        | add a c _ _ ha hc => rw [dotProduct_add, ha, hc, add_zero]
        | smul a c _ hc => rw [dotProduct_smul, hc, smul_zero]
      rw [sub_dotProduct, h1, h2, sub_zero]
    | zero => exact dotProduct_zero _
    | add a c _ _ ha hc => rw [dotProduct_add, ha, hc, add_zero]
    | smul a c _ hc => rw [dotProduct_smul, hc, smul_zero]
  have hu0 : euclidNormSq (gsVec b' l - gsVec b l) = 0 := by
    rw [euclidNormSq_def]
    exact hu_orth _ hu_mem
  exact sub_eq_zero.mp (euclidNormSq_eq_zero.mp hu0)

lemma gsVec_swapRows_gt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) {l : Fin n} (hl : k.val + 1 < l.val) :
    gsVec (zRowBasis B (swapRows Z k hk)) l = gsVec (zRowBasis B Z) l := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hbl : b' l = b l := by
    dsimp only [b, b']
    rw [zRowBasis_swapRows]
    have hl_ne_k : l ≠ k := fun h => by have := congrArg Fin.val h; omega
    have hl_ne_k1 : l ≠ k₁ := fun h => by
      have := congrArg Fin.val h
      simp [k₁] at this
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hl_ne_k hl_ne_k1]
  have hswap_lt : ∀ m : Fin n, m < l → Equiv.swap k k₁ m < l := by
    intro m hml
    by_cases hmk : m = k
    · subst hmk
      rw [Equiv.swap_apply_left]
      exact hl
    · by_cases hmk1 : m = k₁
      · subst hmk1; simp only [Equiv.swap_apply_right]; show k.val < l.val; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hmk hmk1]; exact hml
  have hspan_b : Submodule.span ℝ (Set.image b { m : Fin n | m < l }) =
      Submodule.span ℝ (Set.image b' { m : Fin n | m < l }) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨m, hml, rfl⟩
      refine Submodule.subset_span ⟨Equiv.swap k k₁ m, hswap_lt m hml, ?_⟩
      dsimp only [b, b']
      rw [zRowBasis_swapRows, Equiv.swap_apply_self]
    · rintro _ ⟨m, hml, rfl⟩
      refine Submodule.subset_span ⟨Equiv.swap k k₁ m, hswap_lt m hml, ?_⟩
      dsimp only [b, b']
      rw [zRowBasis_swapRows]
  exact gsVec_eq_of_span_eq b b' l hbl hspan_b

lemma gsVec_swapRows_k {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) :
    gsVec (zRowBasis B (swapRows Z k hk)) k =
      gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩ +
        gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k • gsVec (zRowBasis B Z) k := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hbk' : b' k = b k₁ := by
    dsimp only [b, b']
    rw [zRowBasis_swapRows, Equiv.swap_apply_left]
  have hgs_lt : ∀ m : Fin n, m < k → gsVec b' m = gsVec b m :=
    fun m hm => gsVec_swapRows_lt B Z k hk hm
  have hcoeff_lt : ∀ m : Fin n, m < k → gsCoeff b' k m = gsCoeff b k₁ m := by
    intro m hm
    rw [gsCoeff, gsCoeff, hbk', hgs_lt m hm]
  rw [gsVec_eq b' k]
  have hsum1 : (∑ m : Fin n, if m < k then gsCoeff b' k m • gsVec b' m else 0) =
      ∑ m : Fin n, if m < k then gsCoeff b k₁ m • gsVec b m else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [hcoeff_lt m hm, hgs_lt m hm]
    · rfl
  rw [hsum1, hbk']
  conv_lhs => rw [b_eq_gsVec_add b k₁]
  have hsum2 : (∑ m : Fin n, if m < k₁ then gsCoeff b k₁ m • gsVec b m else 0) =
      (∑ m : Fin n, if m < k then gsCoeff b k₁ m • gsVec b m else 0) +
        gsCoeff b k₁ k • gsVec b k := by
    have hsplit : (∑ m : Fin n, if m = k then gsCoeff b k₁ k • gsVec b k else 0) =
        gsCoeff b k₁ k • gsVec b k := by
      simp
    have hsum_eq : (∑ m : Fin n, if m < k₁ then gsCoeff b k₁ m • gsVec b m else 0) =
        ∑ m : Fin n, ((if m < k then gsCoeff b k₁ m • gsVec b m else 0) +
          (if m = k then gsCoeff b k₁ k • gsVec b k else 0)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmk : m < k
      · have hmk1 : m < k₁ := lt_trans hmk (by show k.val < k.val + 1; omega)
        have hne : m ≠ k := ne_of_lt hmk
        rw [ite_eq_left hmk1, ite_eq_left hmk, ite_eq_right hne, add_zero]
      · by_cases hmeq : m = k
        · subst hmeq
          have hmk1 : m < k₁ := by show m.val < m.val + 1; omega
          rw [ite_eq_left hmk1, ite_eq_right hmk, ite_eq_left rfl, zero_add]
        · have hmk1 : ¬ (m < k₁) := by
            show ¬ (m.val < k.val + 1)
            have h1 : ¬ (m.val < k.val) := hmk
            have h2 : m.val ≠ k.val := fun h => hmeq (Fin.ext h)
            omega
          rw [ite_eq_right hmk1, ite_eq_right hmk, ite_eq_right hmeq, add_zero]
    rw [hsum_eq, Finset.sum_add_distrib, hsplit]
  rw [hsum2]
  abel

lemma euclidNormSq_gsVec_swapRows_k {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (hk : k.val + 1 < n) :
    euclidNormSq (gsVec (zRowBasis B (swapRows Z k hk)) k) =
      euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) +
        (gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k) ^ 2 *
          euclidNormSq (gsVec (zRowBasis B Z) k) := by
  let b := zRowBasis B Z
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  rw [gsVec_swapRows_k B Z k hk]
  conv_lhs => rw [euclidNormSq]
  have hne : k₁ ≠ k := fun h => by
    have := congrArg Fin.val h
    simp [k₁] at this
  have hdot : gsVec b k₁ ⬝ᵥ gsVec b k = 0 := gsVec_dot_gsVec_ne b hne
  have hdot' : gsVec b k ⬝ᵥ gsVec b k₁ = 0 := by
    rw [dotProduct_comm]
    exact hdot
  dsimp only [b, k₁] at hdot hdot' ⊢
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, hdot, hdot', smul_zero, add_zero, zero_add]
  simp only [smul_eq_mul]
  rw [← euclidNormSq, ← euclidNormSq]
  ring

lemma euclidNormSq_gsVec_swapRows_prod {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (k : Fin n) (hk : k.val + 1 < n) :
    euclidNormSq (gsVec (zRowBasis B (swapRows Z k hk)) k) *
      euclidNormSq (gsVec (zRowBasis B (swapRows Z k hk)) ⟨k.val + 1, hk⟩) =
      euclidNormSq (gsVec (zRowBasis B Z) k) *
        euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hli := zRowBasis_linearIndependent B hB Z hZ
  have hli' := zRowBasis_linearIndependent B hB (swapRows Z k hk)
    (by rw [det_swapRows]; exact hZ.neg)
  have hN0_pos : 0 < euclidNormSq (gsVec b k) := euclidNormSq_gsVec_pos_of_linearIndependent hli k
  have hN1_pos : 0 < euclidNormSq (gsVec b k₁) :=
    euclidNormSq_gsVec_pos_of_linearIndependent hli k₁
  have hN'0_pos : 0 < euclidNormSq (gsVec b' k) :=
    euclidNormSq_gsVec_pos_of_linearIndependent hli' k
  let μ := gsCoeff b k₁ k
  let ν := gsCoeff b' k₁ k
  have hbk1' : b' k₁ = b k := by
    dsimp only [b, b']
    rw [zRowBasis_swapRows, Equiv.swap_apply_right]
  have hgs_lt : ∀ m : Fin n, m < k → gsVec b' m = gsVec b m :=
    fun m hm => gsVec_swapRows_lt B Z k hk hm
  have hcoeff_lt : ∀ m : Fin n, m < k → gsCoeff b' k₁ m = gsCoeff b k m := by
    intro m hm
    rw [gsCoeff, gsCoeff, hbk1', hgs_lt m hm]
  have hgs_k1' : gsVec b' k₁ = gsVec b k - ν • gsVec b' k := by
    rw [gsVec_eq b' k₁, hbk1']
    have hsum1 : (∑ m : Fin n, if m < k₁ then gsCoeff b' k₁ m • gsVec b' m else 0) =
        (∑ m : Fin n, if m < k then gsCoeff b k m • gsVec b m else 0) + ν • gsVec b' k := by
      have hsplit : (∑ m : Fin n, if m = k then ν • gsVec b' k else 0) =
          ν • gsVec b' k := by
        simp
      have hsum_eq : (∑ m : Fin n, if m < k₁ then gsCoeff b' k₁ m • gsVec b' m else 0) =
          ∑ m : Fin n, ((if m < k then gsCoeff b k m • gsVec b m else 0) +
            (if m = k then ν • gsVec b' k else 0)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmk : m < k
        · have hmk1 : m < k₁ := lt_trans hmk (by show k.val < k.val + 1; omega)
          have hne : m ≠ k := ne_of_lt hmk
          rw [ite_eq_left hmk1, ite_eq_left hmk, ite_eq_right hne, add_zero, hcoeff_lt m hmk, hgs_lt m hmk]
        · by_cases hmeq : m = k
          · subst hmeq
            have hmk1 : m < k₁ := by show m.val < m.val + 1; omega
            rw [ite_eq_left hmk1, ite_eq_right hmk, ite_eq_left rfl, zero_add]
          · have hmk1 : ¬ (m < k₁) := by
              show ¬ (m.val < k.val + 1)
              have h1 : ¬ (m.val < k.val) := hmk
              have h2 : m.val ≠ k.val := fun h => hmeq (Fin.ext h)
              omega
            rw [ite_eq_right hmk1, ite_eq_right hmk, ite_eq_right hmeq, add_zero]
      rw [hsum_eq, Finset.sum_add_distrib, hsplit]
    rw [hsum1]
    conv_lhs => rw [b_eq_gsVec_add b k]
    abel
  have hdot_b : b k ⬝ᵥ gsVec b' k = μ * euclidNormSq (gsVec b k) := by
    dsimp only [b, b']
    rw [gsVec_swapRows_k B Z k hk]
    conv_lhs => rw [b_eq_gsVec_add (zRowBasis B Z) k]
    have hsum0 : (∑ m : Fin n, if m < k then
        gsCoeff (zRowBasis B Z) k m • gsVec (zRowBasis B Z) m else 0) ⬝ᵥ
        (gsVec (zRowBasis B Z) k₁ + μ • gsVec (zRowBasis B Z) k) = 0 := by
      rw [sum_dotProduct]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hmk
      · rw [smul_dotProduct, dotProduct_add, dotProduct_smul,
          gsVec_dot_gsVec_ne _ (ne_of_lt (lt_trans hmk (by show k.val < k.val + 1; omega))),
          gsVec_dot_gsVec_ne _ (ne_of_lt hmk), smul_zero, add_zero, smul_zero]
      · rw [zero_dotProduct]
    rw [add_dotProduct, hsum0, add_zero, dotProduct_add, dotProduct_smul]
    have hkk1 : gsVec (zRowBasis B Z) k ⬝ᵥ gsVec (zRowBasis B Z) k₁ = 0 :=
      gsVec_dot_gsVec_ne _ (fun h => by have := congrArg Fin.val h; simp [k₁] at this)
    dsimp only [μ, b]
    rw [hkk1, zero_add, smul_eq_mul, ← euclidNormSq]
  have hν : ν = μ * euclidNormSq (gsVec b k) / euclidNormSq (gsVec b' k) := by
    dsimp [ν, gsCoeff]
    rw [ite_eq_right (ne_of_gt hN'0_pos), hbk1', hdot_b]
  have hN'0 : euclidNormSq (gsVec b' k) =
      euclidNormSq (gsVec b k₁) + μ ^ 2 * euclidNormSq (gsVec b k) :=
    euclidNormSq_gsVec_swapRows_k B Z k hk
  have hgs_k1'' : gsVec b' k₁ =
      (1 - ν * μ) • gsVec b k + (-ν) • gsVec b k₁ := by
    rw [hgs_k1']
    dsimp only [b, b']
    rw [gsVec_swapRows_k B Z k hk]
    ext j
    simp [sub_eq_add_neg]
    ring
  have hN'1 : euclidNormSq (gsVec b' k₁) =
      (1 - ν * μ) ^ 2 * euclidNormSq (gsVec b k) + ν ^ 2 * euclidNormSq (gsVec b k₁) := by
    rw [hgs_k1'']
    conv_lhs => rw [euclidNormSq]
    have hkk1 : gsVec b k ⬝ᵥ gsVec b k₁ = 0 :=
      gsVec_dot_gsVec_ne b (fun h => by have := congrArg Fin.val h; simp [k₁] at this)
    have hk1k : gsVec b k₁ ⬝ᵥ gsVec b k = 0 := by rw [dotProduct_comm]; exact hkk1
    dsimp only [b, k₁] at hkk1 hk1k ⊢
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hkk1, hk1k, mul_zero, add_zero, zero_add]
    rw [← euclidNormSq, ← euclidNormSq]
    ring
  have hN'0_ne : euclidNormSq (gsVec b' k) ≠ 0 := ne_of_gt hN'0_pos
  rw [hN'1, hν]
  field_simp
  rw [hN'0]
  ring

lemma lllPotential_swapRows_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) (k : Fin n) (hk : k.val + 1 < n)
    (hfail : euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) +
      (gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k) ^ 2 *
        euclidNormSq (gsVec (zRowBasis B Z) k) <
      (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z) k)) :
    lllPotential B (swapRows Z k hk) < (3 / 4 : ℝ) * lllPotential B Z := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hN'0 : euclidNormSq (gsVec b' k) < (3 / 4 : ℝ) * euclidNormSq (gsVec b k) := by
    rw [euclidNormSq_gsVec_swapRows_k]
    exact hfail
  have hprod_eq := euclidNormSq_gsVec_swapRows_prod B hB Z hZ k hk
  have hli := zRowBasis_linearIndependent B hB Z hZ
  have hli' := zRowBasis_linearIndependent B hB (swapRows Z k hk)
    (by rw [det_swapRows]; exact hZ.neg)
  have hN0_pos : 0 < euclidNormSq (gsVec b k) := euclidNormSq_gsVec_pos_of_linearIndependent hli k
  have hN'0_pos : 0 < euclidNormSq (gsVec b' k) :=
    euclidNormSq_gsVec_pos_of_linearIndependent hli' k
  have hother : ∀ i : Fin n, i ≠ k → i ≠ k₁ →
      (euclidNormSq (gsVec b' i)) ^ (n - i.val) = (euclidNormSq (gsVec b i)) ^ (n - i.val) := by
    intro i hik hik1
    by_cases hlt : i < k
    · rw [gsVec_swapRows_lt B Z k hk hlt]
    · have hgt : k.val + 1 < i.val := by
        have h1 : ¬ (i.val < k.val) := hlt
        have h2 : i.val ≠ k.val := fun h => hik (Fin.ext h)
        have h3 : i.val ≠ k.val + 1 := fun h => hik1 (Fin.ext h)
        omega
      rw [gsVec_swapRows_gt B Z k hk hgt]
  have hpair : (euclidNormSq (gsVec b' k)) ^ (n - k.val) *
      (euclidNormSq (gsVec b' k₁)) ^ (n - k₁.val) <
      (3 / 4 : ℝ) * ((euclidNormSq (gsVec b k)) ^ (n - k.val) *
        (euclidNormSq (gsVec b k₁)) ^ (n - k₁.val)) := by
    have hk_pow : n - k.val = (n - k₁.val) + 1 := by
      show n - k.val = (n - (k.val + 1)) + 1
      omega
    rw [hk_pow, pow_succ', pow_succ', mul_assoc (euclidNormSq (gsVec b' k)),
      ← mul_pow, mul_assoc (euclidNormSq (gsVec b k)), ← mul_pow, hprod_eq]
    have hpow_pos : 0 < (euclidNormSq (gsVec b k) * euclidNormSq (gsVec b k₁)) ^ (n - k₁.val) :=
      pow_pos (mul_pos hN0_pos (euclidNormSq_gsVec_pos_of_linearIndependent hli k₁)) _
    nlinarith
  have hk_ne_k1 : k ≠ k₁ := fun h => by have := congrArg Fin.val h; simp [k₁] at this
  let D : Matrix (Fin n) (Fin n) ℤ → Fin n → ℝ := fun M m =>
    ∏ j : Fin (m.val + 1),
      euclidNormSq (gsVec (zRowBasis B M) ⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩)
  have hD_pos : ∀ M : Matrix (Fin n) (Fin n) ℤ, IsUnit M.det → ∀ m : Fin n, 0 < D M m := by
    intro M hM m
    have hliM := zRowBasis_linearIndependent B hB M hM
    exact Finset.prod_pos fun j _ => euclidNormSq_gsVec_pos_of_linearIndependent hliM _
  have hD_lt : ∀ m : Fin n, m < k → D (swapRows Z k hk) m = D Z m := by
    intro m hmk
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj_lt : (⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩ : Fin n) < k :=
      lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hmk
    rw [gsVec_swapRows_lt B Z k hk hj_lt]
  have hD_k : D (swapRows Z k hk) k < (3 / 4 : ℝ) * D Z k := by
    let Z' := swapRows Z k hk
    have hZ' : IsUnit Z'.det := by rw [det_swapRows]; exact hZ.neg
    have hliZ' := zRowBasis_linearIndependent B hB Z' hZ'
    have hD_split : ∀ M : Matrix (Fin n) (Fin n) ℤ,
        D M k = (∏ j : Fin k.val,
          euclidNormSq (gsVec (zRowBasis B M) ⟨j.val, lt_trans j.isLt k.isLt⟩)) *
          euclidNormSq (gsVec (zRowBasis B M) k) := by
      intro M
      dsimp only [D]
      rw [Fin.prod_univ_castSucc]
      congr 1
    rw [hD_split Z', hD_split Z]
    have hpref_eq : (∏ j : Fin k.val,
          euclidNormSq (gsVec (zRowBasis B Z') ⟨j.val, lt_trans j.isLt k.isLt⟩)) =
        ∏ j : Fin k.val,
          euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_trans j.isLt k.isLt⟩) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj_lt : (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin n) < k := j.isLt
      rw [gsVec_swapRows_lt B Z k hk hj_lt]
    have hpref_pos : 0 < ∏ j : Fin k.val,
        euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_trans j.isLt k.isLt⟩) :=
      Finset.prod_pos fun j _ => euclidNormSq_gsVec_pos_of_linearIndependent hli _
    rw [hpref_eq]
    have hN'0' : euclidNormSq (gsVec (zRowBasis B Z') k) <
        (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z) k) := hN'0
    nlinarith
  have hD_gt : ∀ m : Fin n, k < m → D (swapRows Z k hk) m = D Z m := by
    intro m hkm
    have hm_ge : k.val + 1 ≤ m.val := hkm
    let jk : Fin (m.val + 1) := ⟨k.val, by omega⟩
    let jk1 : Fin (m.val + 1) := ⟨k.val + 1, by omega⟩
    have hjk_ne : jk ≠ jk1 := fun h => by
      have := congrArg Fin.val h
      simp [jk, jk1] at this
    have hsplit : ∀ M : Matrix (Fin n) (Fin n) ℤ,
        D M m = (euclidNormSq (gsVec (zRowBasis B M) k) *
          euclidNormSq (gsVec (zRowBasis B M) k₁)) *
          ∏ j ∈ (Finset.univ.erase jk).erase jk1,
            euclidNormSq (gsVec (zRowBasis B M) ⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩) := by
      intro M
      dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jk)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase jk) _
        (Finset.mem_erase.mpr ⟨hjk_ne.symm, Finset.mem_univ jk1⟩)]
      have heq_k : (⟨jk.val, lt_of_lt_of_le jk.isLt m.isLt⟩ : Fin n) = k := rfl
      have heq_k1 : (⟨jk1.val, lt_of_lt_of_le jk1.isLt m.isLt⟩ : Fin n) = k₁ := rfl
      rw [heq_k, heq_k1]
      ring
    rw [hsplit (swapRows Z k hk), hsplit Z, hprod_eq]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have hne_k : j.val ≠ k.val := fun h => hj.2.1 (Fin.ext h)
    have hne_k1 : j.val ≠ k.val + 1 := fun h => hj.1 (Fin.ext h)
    by_cases hj_lt : j.val < k.val
    · rw [gsVec_swapRows_lt B Z k hk hj_lt]
    · have hj_gt : k.val + 1 < j.val := by omega
      rw [gsVec_swapRows_gt B Z k hk hj_gt]
  have hpot_split : ∀ M : Matrix (Fin n) (Fin n) ℤ,
      lllPotential B M = D M k * ∏ m ∈ Finset.univ.erase k, D M m := by
    intro M
    dsimp only [lllPotential, D]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest_eq : ∏ m ∈ Finset.univ.erase k, D (swapRows Z k hk) m =
      ∏ m ∈ Finset.univ.erase k, D Z m := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ k := (Finset.mem_erase.mp hm).1
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · exact hD_lt m hlt
    · exact absurd rfl hne
    · exact hD_gt m hgt
  have hrest_pos : 0 < ∏ m ∈ Finset.univ.erase k, D Z m :=
    Finset.prod_pos fun m _ => hD_pos Z hZ m
  rw [hpot_split (swapRows Z k hk), hpot_split Z, hrest_eq]
  nlinarith

lemma exists_lllReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det ∧ SizeReduced B Z ∧ LovaszReduced B Z := by
  let C : ℝ := max 1 (frobeniusNorm B⁻¹)
  let P_min : ℝ := ((C ^ (n * (n + 1))) ^ 2)⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hP_min_pos : 0 < P_min := inv_pos.mpr (pow_pos (pow_pos hC_pos _) _)
  have hP_min : ∀ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det → P_min ≤ lllPotential B Z :=
    fun Z hZ => lllPotential_lower_bound B hB Z hZ
  have hstep : ∀ m : ℕ, ∀ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det →
      lllPotential B Z < (4 / 3 : ℝ) ^ m * P_min →
      ∃ Z' : Matrix (Fin n) (Fin n) ℤ,
        IsUnit Z'.det ∧ SizeReduced B Z' ∧ LovaszReduced B Z' := by
    intro m
    induction m with
    | zero =>
      intro Z hZ hlt
      exfalso
      have hge := hP_min Z hZ
      rw [pow_zero, one_mul] at hlt
      linarith
    | succ m ih =>
      intro Z hZ hlt
      rcases exists_sizeReduced B hB Z hZ with ⟨Z₁, hdet1, hgs1, hred1⟩
      have hZ1 : IsUnit Z₁.det := hdet1 ▸ hZ
      have hpot1 : lllPotential B Z₁ = lllPotential B Z := by
        dsimp only [lllPotential]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        rw [hgs1 ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩]
      by_cases hlov : LovaszReduced B Z₁
      · exact ⟨Z₁, hZ1, hred1, hlov⟩
      · simp only [LovaszReduced, not_forall, not_le] at hlov
        rcases hlov with ⟨k, hk, hfail⟩
        let Z₂ := swapRows Z₁ k hk
        have hZ2 : IsUnit Z₂.det := by rw [det_swapRows]; exact hZ1.neg
        have hfail' : euclidNormSq (gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩) +
            (gsCoeff (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ k) ^ 2 *
              euclidNormSq (gsVec (zRowBasis B Z₁) k) <
            (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z₁) k) := by
          have horth :
              gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ ⬝ᵥ gsVec (zRowBasis B Z₁) k = 0 :=
            gsVec_dot_gsVec_ne _ (fun h => by have := congrArg Fin.val h; simp at this)
          have horth' : gsVec (zRowBasis B Z₁) k ⬝ᵥ
              gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ = 0 := by
            rw [dotProduct_comm]; exact horth
          have heq_norm : euclidNormSq (gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ +
              gsCoeff (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ k • gsVec (zRowBasis B Z₁) k) =
              euclidNormSq (gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩) +
              (gsCoeff (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ k) ^ 2 *
                euclidNormSq (gsVec (zRowBasis B Z₁) k) := by
            rw [euclidNormSq]
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, horth, horth', mul_zero, add_zero, zero_add]
            rw [← euclidNormSq, ← euclidNormSq]
            ring
          linarith
        have hpot2 : lllPotential B Z₂ < (3 / 4 : ℝ) * lllPotential B Z₁ :=
          lllPotential_swapRows_lt B hB Z₁ hZ1 k hk hfail'
        have hlt2 : lllPotential B Z₂ < (4 / 3 : ℝ) ^ m * P_min := by
          rw [hpot1] at hpot2
          rw [pow_succ'] at hlt
          nlinarith
        exact ih Z₂ hZ2 hlt2
  have hZ_one : IsUnit (1 : Matrix (Fin n) (Fin n) ℤ).det := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < P_min / (lllPotential B 1 + 1) by
    exact div_pos hP_min_pos (by linarith [lllPotential_pos B hB 1 hZ_one]))
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hm' : lllPotential B 1 < (4 / 3 : ℝ) ^ m * P_min := by
    have hpos : 0 < lllPotential B 1 + 1 := by linarith [lllPotential_pos B hB 1 hZ_one]
    have h1 : (3 / 4 : ℝ) ^ m * (lllPotential B 1 + 1) < P_min := (lt_div_iff₀ hpos).mp hm
    have h2 : lllPotential B 1 < (lllPotential B 1 + 1) := by linarith
    have h3 : (3 / 4 : ℝ) ^ m * lllPotential B 1 < P_min := by
      have : 0 < (3 / 4 : ℝ) ^ m := pow_pos (by norm_num) m
      nlinarith
    have hinv : (4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) ^ m * lllPotential B 1) = lllPotential B 1 := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [← hinv]
    exact mul_lt_mul_of_pos_left h3 (pow_pos (by norm_num) m)
  exact hstep m 1 hZ_one hm'

end LLLReduction

section SuccessiveMinimaUpper

lemma euclidNormSq_gsVec_le_two_mul_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hred : SizeReduced B Z) (hlov : LovaszReduced B Z)
    (k : Fin n) (hk : k.val + 1 < n) :
    euclidNormSq (gsVec (zRowBasis B Z) k) ≤
      2 * euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) := by
  let b := zRowBasis B Z
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have h1 := hlov k hk
  have horth : gsVec b k₁ ⬝ᵥ gsVec b k = 0 :=
    gsVec_dot_gsVec_ne b (fun h => by have := congrArg Fin.val h; simp [k₁] at this)
  have horth' : gsVec b k ⬝ᵥ gsVec b k₁ = 0 := by rw [dotProduct_comm]; exact horth
  have h1_eq : euclidNormSq (gsVec b k₁ + gsCoeff b k₁ k • gsVec b k) =
      euclidNormSq (gsVec b k₁) + (gsCoeff b k₁ k) ^ 2 * euclidNormSq (gsVec b k) := by
    rw [euclidNormSq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth, horth', mul_zero, add_zero, zero_add]
    rw [← euclidNormSq, ← euclidNormSq]
    ring
  have h2 : |gsCoeff b k₁ k| ≤ 1 / 2 := hred k₁ k (by show k.val < k.val + 1; omega)
  have hsq : (gsCoeff b k₁ k) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp h2]
  have hN0 : 0 ≤ euclidNormSq (gsVec b k) := euclidNormSq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hsq hN0
  dsimp only [b, k₁] at h1_eq hmul
  linarith

lemma euclidNormSq_gsVec_le_pow_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) :
    ∀ s : ℕ, ∀ j i : Fin n, i.val = j.val + s →
      euclidNormSq (gsVec (zRowBasis B Z) j) ≤
        (2 : ℝ) ^ s * euclidNormSq (gsVec (zRowBasis B Z) i) := by
  intro s
  induction s with
  | zero =>
    intro j i hij
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | succ s ih =>
    intro j i hij
    have hi'_lt : j.val + s < n := by omega
    let i' : Fin n := ⟨j.val + s, hi'_lt⟩
    have h1 := ih j i' rfl
    have h2 := euclidNormSq_gsVec_le_two_mul_succ B Z hred hlov i'
      (by show j.val + s + 1 < n; omega)
    have hi_eq : (⟨i'.val + 1, by show j.val + s + 1 < n; omega⟩ : Fin n) = i :=
      Fin.ext (by show j.val + s + 1 = i.val; omega)
    rw [hi_eq] at h2
    rw [pow_succ']
    linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)]

lemma sum_quarter_pow_le (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 / 4 : ℝ) * (2 : ℝ) ^ (k - m) ≤ (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hsub : ∀ m : ℕ, k + 1 - (m + 1) = k - m := fun m => Nat.succ_sub_succ k m
    simp only [Nat.sub_zero, hsub]
    rw [pow_succ' (2 : ℝ) k]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    linarith

lemma euclidNormSq_b_le_pow_gsVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hred : SizeReduced B Z) (hlov : LovaszReduced B Z)
    (i : Fin n) :
    euclidNormSq (zRowBasis B Z i) ≤
      (2 : ℝ) ^ i.val * euclidNormSq (gsVec (zRowBasis B Z) i) := by
  let b := zRowBasis B Z
  have heq : b i = gsVec b i + ∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0 :=
    b_eq_gsVec_add b i
  have hnorm : euclidNormSq (b i) =
      euclidNormSq (gsVec b i) +
        ∑ m : Fin n, if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m) else 0 := by
    conv_lhs => rw [heq, euclidNormSq]
    have horth1 : gsVec b i ⬝ᵥ
        (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) = 0 := by
      rw [dotProduct_comm, sum_dotProduct]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : m < i
      · rw [ite_eq_left hmi, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hmi), smul_zero]
      · rw [ite_eq_right hmi, zero_dotProduct]
    have horth2 : (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) ⬝ᵥ
        gsVec b i = 0 := by
      rw [dotProduct_comm]
      exact horth1
    have horth3 : (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) ⬝ᵥ
        (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) =
        ∑ m : Fin n, if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m) else 0 := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmi : m < i
      · rw [ite_eq_left hmi, smul_dotProduct, dotProduct_comm (gsVec b m), sum_dotProduct]
        have hinner : (∑ r : Fin n,
            (if r < i then gsCoeff b i r • gsVec b r else 0) ⬝ᵥ gsVec b m) =
            gsCoeff b i m * euclidNormSq (gsVec b m) := by
          have hterm : ∀ r : Fin n,
              (if r < i then gsCoeff b i r • gsVec b r else 0) ⬝ᵥ gsVec b m =
              if r = m then gsCoeff b i m * euclidNormSq (gsVec b m) else 0 := by
            intro r
            by_cases hrm : r = m
            · subst hrm
              rw [ite_eq_left hmi, ite_eq_left rfl, smul_dotProduct, smul_eq_mul]
              rw [← euclidNormSq]
            · rw [ite_eq_right hrm]
              by_cases hri : r < i
              · rw [ite_eq_left hri, smul_dotProduct, gsVec_dot_gsVec_ne b hrm, smul_zero]
              · rw [ite_eq_right hri, zero_dotProduct]
          simp_rw [hterm]
          simp
        rw [hinner, smul_eq_mul, ite_eq_left hmi]
        ring
      · rw [ite_eq_right hmi, zero_dotProduct, ite_eq_right hmi]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2, horth3]
    rw [← euclidNormSq]
    ring
  rw [hnorm]
  have hterm_le : ∀ m : Fin n,
      (if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m) else 0) ≤
      (if m < i then ((1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m.val)) * euclidNormSq (gsVec b i)
        else 0) := by
    intro m
    by_cases hmi : m < i
    · rw [ite_eq_left hmi, ite_eq_left hmi]
      have h1 : (gsCoeff b i m) ^ 2 ≤ 1 / 4 := by
        nlinarith [abs_le.mp (hred i m hmi)]
      have h2 := euclidNormSq_gsVec_le_pow_mul B Z hred hlov (i.val - m.val) m i (by
        show i.val = m.val + (i.val - m.val); omega)
      have h2' : 0 ≤ euclidNormSq (gsVec b m) := euclidNormSq_nonneg _
      have h1' : 0 ≤ (1 / 4 : ℝ) := by norm_num
      nlinarith
    · rw [ite_eq_right hmi, ite_eq_right hmi]
  have hsum_le : (∑ m : Fin n, if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m)
      else 0) ≤
      (∑ m : Fin n, if m < i then (1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m.val) else 0) *
        euclidNormSq (gsVec b i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hmi : m < i
    · have htm := hterm_le m
      rw [ite_eq_left hmi, ite_eq_left hmi] at htm ⊢
      exact htm
    · rw [ite_eq_right hmi, ite_eq_right hmi, zero_mul]
  have hsum_range :
      (∑ m : Fin n, if m < i then (1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m.val) else 0) =
      ∑ m ∈ Finset.range i.val, (1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun m _ => m.val)
      (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun m₁ _ m₂ _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      (fun _ _ => rfl)
  have hpow := sum_quarter_pow_le i.val
  rw [hsum_range] at hsum_le
  have hN_nonneg : 0 ≤ euclidNormSq (gsVec b i) := euclidNormSq_nonneg _
  nlinarith

lemma succMin_le_lll_gsVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) (k : Fin n) :
    succMin B k ≤ (Real.sqrt 2) ^ k.val * euclidNorm (gsVec (zRowBasis B Z) k) := by
  let b := zRowBasis B Z
  let w : Fin (k.val + 1) → (Fin n → ℝ) := fun j => b (Fin.castLE (by omega) j)
  have hw_lat : ∀ j : Fin (k.val + 1), inLattice B (w j) :=
    fun j => ⟨Z (Fin.castLE (by omega) j), rfl⟩
  have hli : LinearIndependent ℝ w :=
    (zRowBasis_linearIndependent B hB Z hZ).comp (Fin.castLE (by omega))
      (Fin.castLE_injective _)
  have hw_bound : ∀ j : Fin (k.val + 1),
      euclidNorm (w j) ≤ (Real.sqrt 2) ^ k.val * euclidNorm (gsVec b k) := by
    intro j
    let j' : Fin n := Fin.castLE (by omega) j
    have hj'_le : j'.val ≤ k.val := by show j.val ≤ k.val; omega
    have h1 := euclidNormSq_b_le_pow_gsVec B Z hred hlov j'
    have h2 := euclidNormSq_gsVec_le_pow_mul B Z hred hlov (k.val - j'.val) j' k (by
      show k.val = j'.val + (k.val - j'.val); omega)
    have hsq_le : euclidNormSq (b j') ≤ (2 : ℝ) ^ k.val * euclidNormSq (gsVec b k) := by
      calc euclidNormSq (b j')
          ≤ (2 : ℝ) ^ j'.val * euclidNormSq (gsVec b j') := h1
        _ ≤ (2 : ℝ) ^ j'.val * ((2 : ℝ) ^ (k.val - j'.val) * euclidNormSq (gsVec b k)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ k.val * euclidNormSq (gsVec b k) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj'_le]
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ k.val) = (Real.sqrt 2) ^ k.val := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) k.val)]
      congr 1
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [← euclidNorm, Real.sqrt_mul (pow_nonneg (by norm_num) _), hsqrt_pow,
      ← euclidNorm] at hsqrt
    exact hsqrt
  exact succMin_le_of_exists B k ⟨w, hw_lat, hli, hw_bound⟩

/-- Step 2 upper bound (Minkowski / LLL): the product of the Euclidean successive minima of a
full-rank lattice `B(Z^n)` is at most `(sqrt 2)^(n*(n-1)/2) * latticeCovol B`. -/
theorem prod_succMin_le_lll_covol {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det) :
    ∏ k : Fin n, succMin B k ≤ (Real.sqrt 2) ^ (n * (n - 1) / 2) * latticeCovol B := by
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced B hB
  let b := zRowBasis B Z
  have hprod_le : ∏ k : Fin n, succMin B k ≤
      ∏ k : Fin n, ((Real.sqrt 2) ^ k.val * euclidNorm (gsVec b k)) := by
    refine Finset.prod_le_prod₀ (fun k _ => succMin_nonneg B k) ?_
    intro k _
    exact succMin_le_lll_gsVec B hB Z hZ hred hlov k
  rw [Finset.prod_mul_distrib] at hprod_le
  have hpow_sum : (∏ k : Fin n, (Real.sqrt 2) ^ k.val) = (Real.sqrt 2) ^ (n * (n - 1) / 2) := by
    clear hprod_le b Z hZ hred hlov B hB
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc (fun k : Fin (m + 1) => (Real.sqrt 2) ^ k.val)]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, ← pow_add]
      congr 1
      have hmul : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rcases t with _ | t
          · simp
          · have h1 : (t + 1 + (t + 1)) * (t + 1 + (t + 1) - 1) / 2 =
                (t + 1) * (2 * t + 1) := by
              rw [show t + 1 + (t + 1) = 2 * (t + 1) by ring,
                show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
                Nat.mul_assoc, Nat.mul_div_right _ (by norm_num)]
            have h2 : (t + 1 + (t + 1) + 1) * (t + 1 + (t + 1)) / 2 =
                (2 * t + 3) * (t + 1) := by
              rw [show t + 1 + (t + 1) = 2 * (t + 1) by ring,
                show 2 * (t + 1) + 1 = 2 * t + 3 by ring,
                Nat.mul_comm _ (2 * (t + 1)), Nat.mul_assoc,
                Nat.mul_div_right _ (by norm_num), Nat.mul_comm]
            rw [h1, h2]
            ring
        · have h1 : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
            rw [show 2 * t + 1 - 1 = 2 * t by omega, Nat.mul_comm _ (2 * t), Nat.mul_assoc,
              Nat.mul_div_right _ (by norm_num), Nat.mul_comm]
          have h2 : (2 * t + 1 + 1) * (2 * t + 1) / 2 = (t + 1) * (2 * t + 1) := by
            rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, Nat.mul_assoc,
              Nat.mul_div_right _ (by norm_num)]
          rw [h1, h2]
          ring
      simpa [Nat.add_sub_cancel] using hmul
  have hdet_b : ∏ k : Fin n, euclidNorm (gsVec b k) = latticeCovol B := by
    rw [← abs_det_eq_prod_euclidNorm_gsVec b]
    have hb_eq : Matrix.of b = (Z.map Int.cast) * Bᵀ := by
      ext i j
      dsimp [b, zRowBasis]
      simp [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hb_eq, Matrix.det_mul, Matrix.det_transpose, abs_mul, det_map_int_cast]
    have hZabs : |(Z.det : ℝ)| = 1 := by
      rcases Int.isUnit_iff.mp hZ with h | h <;> simp [h]
    rw [hZabs, one_mul, latticeCovol]
  rw [hpow_sum, hdet_b] at hprod_le
  exact hprod_le

end SuccessiveMinimaUpper

section Step3GapAndDavenport

/-- Exponent `u_i = ceil(-c_{2,i} * q / log 2)_+` for the `2`-adic congruence. -/
noncomputable def uExp {d : ℕ} (c2 : Fin d → ℝ) (q : ℝ) (i : Fin d) : ℕ :=
  Nat.ceil (-c2 i * q / Real.log 2)

/-- Exponent `v_i = ceil(-c_{3,i} * q / log 3)_+` for the `3`-adic congruence. -/
noncomputable def vExp {d : ℕ} (c3 : Fin d → ℝ) (q : ℝ) (i : Fin d) : ℕ :=
  Nat.ceil (-c3 i * q / Real.log 3)

/-- Membership in the congruence lattice `Lambda_q`. -/
def LambdaMem {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ) (x : Fin d → ℤ) : Prop :=
  ∀ i : Fin d, ((2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i) ∣ x i

/-- Diagonal integer matrix `diag(2^{u_i} * 3^{v_i})` generating `Lambda_q` from `Z^d`. -/
noncomputable def DqInt {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.diagonal (fun i => (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i)

/-- The rescaled linear map `T_q(x)_i = exp(-c_{infty,i} * q) * (Ax)_i`. -/
noncomputable def TqMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (cInf : Fin d → ℝ) (q : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => Real.exp (-cInf i * q)) * A.map Rat.cast

/-- Basis matrix `B_q = T_q * D_q` of the lattice `T_q(Lambda_q)`. -/
noncomputable def BqMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (cInf c2 c3 : Fin d → ℝ)
    (q : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  TqMat A cInf q * (DqInt c2 c3 q).map Int.cast

lemma det_TqMat_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf : Fin d → ℝ) (q : ℝ) : (TqMat A cInf q).det ≠ 0 := by
  rw [TqMat, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Real.exp_ne_zero _) ?_
  have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
    simpa using ((Rat.castHom ℝ).map_det A).symm
  rw [hmap]
  exact Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA)

lemma isUnit_det_BqMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (q : ℝ) : IsUnit (BqMat A cInf c2 c3 q).det := by
  rw [BqMat, Matrix.det_mul]
  refine IsUnit.mul (Ne.isUnit (det_TqMat_ne_zero A hA cInf q)) ?_
  rw [det_map_int_cast, DqInt, Matrix.det_diagonal]
  refine Ne.isUnit (Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))

lemma lambdaMem_iff_exists_mulVec {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ) (x : Fin d → ℤ) :
    LambdaMem c2 c3 q x ↔ ∃ y : Fin d → ℤ, x = DqInt c2 c3 q *ᵥ y := by
  constructor
  · intro hx
    choose y hy using hx
    refine ⟨y, ?_⟩
    ext i
    simp [DqInt, Matrix.mulVec_diagonal, hy i]
  · rintro ⟨y, rfl⟩ i
    refine ⟨y i, ?_⟩
    simp [DqInt, Matrix.mulVec_diagonal]

lemma covol_BqMat_ge {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (_hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) {q : ℝ} (_hq : 0 ≤ q) :
    |(A.det : ℝ)| * Real.exp (ρ * q) ≤ latticeCovol (BqMat A cInf c2 c3 q) := by
  rw [latticeCovol, BqMat, TqMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    det_map_int_cast, DqInt, Matrix.det_diagonal]
  have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
    simpa using ((Rat.castHom ℝ).map_det A).symm
  rw [hmap, abs_mul, abs_mul]
  have hprod1_pos : 0 < ∏ i : Fin d, Real.exp (-cInf i * q) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  have hprod2_pos : (0 : ℝ) < ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i :
      ℤ) : ℝ) := by
    push_cast
    refine Finset.prod_pos fun i _ => mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  rw [abs_of_pos hprod1_pos, abs_of_pos hprod2_pos]
  have h2_ge : ∀ i : Fin d, Real.exp (-c2 i * q) ≤ (2 : ℝ) ^ uExp c2 q i := by
    intro i
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil : -c2 i * q / Real.log 2 ≤ (uExp c2 q i : ℝ) := Nat.le_ceil _
    have hmul : -c2 i * q ≤ (uExp c2 q i : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hceil
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp
  have h3_ge : ∀ i : Fin d, Real.exp (-c3 i * q) ≤ (3 : ℝ) ^ vExp c3 q i := by
    intro i
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hceil : -c3 i * q / Real.log 3 ≤ (vExp c3 q i : ℝ) := Nat.le_ceil _
    have hmul : -c3 i * q ≤ (vExp c3 q i : ℝ) * Real.log 3 := (div_le_iff₀ hlog3).mp hceil
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp
  have hprod_ge : Real.exp (ρ * q) ≤
      (∏ i : Fin d, Real.exp (-cInf i * q)) *
        ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    have hexp_eq : Real.exp (ρ * q) =
        ∏ i : Fin d, Real.exp (-(cInf i + c2 i + c3 i) * q) := by
      rw [← Real.exp_sum]
      congr 1
      have hneg : ∑ i : Fin d, -(cInf i + c2 i + c3 i) * q =
          -(∑ i : Fin d, (cInf i + c2 i + c3 i)) * q := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hneg, hsum]
      ring
    rw [hexp_eq]
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    have h1 : Real.exp (-(cInf i + c2 i + c3 i) * q) =
        Real.exp (-cInf i * q) * (Real.exp (-c2 i * q) * Real.exp (-c3 i * q)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact mul_le_mul (h2_ge i) (h3_ge i) (Real.exp_pos _).le (pow_nonneg (by norm_num) _)
  have hAabs : 0 ≤ |(A.det : ℝ)| := abs_nonneg _
  calc |(A.det : ℝ)| * Real.exp (ρ * q)
      ≤ |(A.det : ℝ)| * ((∏ i : Fin d, Real.exp (-cInf i * q)) *
          ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge hAabs
    _ = (∏ i : Fin d, Real.exp (-cInf i * q)) * |(A.det : ℝ)| *
          ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ) := by
        ring

/-- Step 3 (Gap): for large `q`, if `Lambda_q` contains a nonzero vector in the unit box
`||T_q(x)||_infty ≤ 1`, then the successive minima of `T_q(Lambda_q)` exhibit a gap
`lambda_{k+1} / lambda_k > exp(gamma * q)` with `lambda_{k+1} > sqrt d * (sqrt 2)^(d - 1)`. -/
theorem step3_succMin_gap {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) :
    ∃ q₀ : ℝ, 0 ≤ q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      (∃ x : Fin d → ℤ, x ≠ 0 ∧ LambdaMem c2 c3 q x ∧
        ∀ i : Fin d, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1) →
      ∃ k : Fin (d - 1),
        Real.exp (ρ / (2 * (d : ℝ) * ((d : ℝ) - 1)) * q) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ /
            succMin (BqMat A cInf c2 c3 q) ⟨k.val, by omega⟩ ∧
        Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ := by
  let T : ℝ := Real.sqrt d * (Real.sqrt 2) ^ (d - 1)
  let M : ℝ := T ^ (d - 1) * Real.sqrt d / |(A.det : ℝ)|
  let q₀ : ℝ := max 0 (2 * Real.log (M + 1) / ρ + 1)
  refine ⟨q₀, le_max_left _ _, fun q hq hx => ?_⟩
  have hq_nonneg : 0 ≤ q := le_trans (le_max_left _ _) hq
  have hq_gt : 2 * Real.log (M + 1) / ρ < q := by
    have := le_trans (le_max_right 0 (2 * Real.log (M + 1) / ρ + 1)) hq
    linarith
  rcases hx with ⟨x, hx_ne, hx_mem, hx_box⟩
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨y, rfl⟩ := (lambdaMem_iff_exists_mulVec c2 c3 q x).mp hx_mem
  let v : Fin d → ℝ := TqMat A cInf q *ᵥ (fun j => ((DqInt c2 c3 q *ᵥ y) j : ℝ))
  have hv_lat : inLattice Bq v := by
    refine ⟨y, ?_⟩
    dsimp only [v, Bq]
    rw [BqMat, ← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [DqInt, Matrix.mulVec_diagonal]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hTq_det : (TqMat A cInf q).det ≠ 0 := det_TqMat_ne_zero A hA cInf q
    have hvec_eq : (fun j => ((DqInt c2 c3 q *ᵥ y) j : ℝ)) = 0 := by
      have hmul : TqMat A cInf q *ᵥ (fun j => ((DqInt c2 c3 q *ᵥ y) j : ℝ)) = 0 := hv0
      have hinv := congrArg ((TqMat A cInf q)⁻¹ *ᵥ ·) hmul
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hTq_det)] using hinv
    apply hx_ne
    ext j
    have := congrFun hvec_eq j
    exact Int.cast_eq_zero.mp this
  have hv_norm : euclidNorm v ≤ Real.sqrt d := by
    have h := euclidNorm_le_sqrt_mul_bound v (by norm_num : (0 : ℝ) ≤ 1) hx_box
    simpa [mul_one] using h
  have hlam1_le : succMin Bq ⟨0, by omega⟩ ≤ Real.sqrt d := by
    have hli : LinearIndependent ℝ (fun (_ : Fin 1) => v) :=
      linearIndependent_unique_iff.mpr hv_ne
    exact succMin_le_of_exists Bq ⟨0, by omega⟩
      ⟨fun _ => v, fun _ => hv_lat, hli, fun _ => hv_norm⟩
  have hcovol_le : |(A.det : ℝ)| * Real.exp (ρ * q) ≤ ∏ i : Fin d, succMin Bq i :=
    le_trans (covol_BqMat_ge A hA cInf c2 c3 hc2 hc3 ρ hsum hq_nonneg)
      (latticeCovol_le_prod_succMin Bq hBq)
  have hprod_le : ∏ i : Fin d, succMin Bq i ≤
      Real.sqrt d * (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    refine mul_le_mul hlam1_le ?_ (Finset.prod_nonneg fun i _ => succMin_nonneg Bq i)
      (Real.sqrt_nonneg _)
    have hle_last : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
        succMin Bq i ≤ succMin Bq ⟨d - 1, by omega⟩ := fun i _ =>
      succMin_mono Bq hBq (show i ≤ ⟨d - 1, by omega⟩ by
        change i.val ≤ d - 1; omega)
    have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), succMin Bq i
        ≤ ∏ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
            succMin Bq ⟨d - 1, by omega⟩ :=
          Finset.prod_le_prod₀ (fun i _ => succMin_nonneg Bq i) hle_last
      _ = (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) := by
          rw [Finset.prod_const, hcard]
  have hA_pos : 0 < |(A.det : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA))
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  let γ : ℝ := ρ / (2 * (d : ℝ) * ((d : ℝ) - 1))
  have hγ_pos : 0 < γ := by
    have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd2 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact div_pos hρ (mul_pos (mul_pos (by norm_num) hd1) hd2)
  have hM_lt : M < Real.exp ((ρ / 2) * q) := by
    have h1 : Real.log (M + 1) < (ρ / 2) * q := by
      have := (div_lt_iff₀ hρ).mp hq_gt
      linarith
    have h2 : M + 1 < Real.exp ((ρ / 2) * q) := by
      have hM_nonneg : 0 ≤ M := by
        refine div_nonneg (mul_nonneg (pow_nonneg ?_ _) hd_pos.le) hA_pos.le
        exact mul_nonneg hd_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
      rw [← Real.exp_log (by linarith : 0 < M + 1)]
      exact Real.exp_lt_exp.mpr h1
    linarith
  have hpow_lt : (T * Real.exp (((d : ℝ) - 1) * γ * q)) ^ (d - 1) <
      (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) := by
    have h_exp_prod :
        Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) * Real.exp ((ρ / 2) * q) ≤
        Real.exp (ρ * q) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hγ_eq : ((d : ℝ) - 1) * γ = ρ / (2 * (d : ℝ)) := by
        dsimp [γ]
        field_simp
      rw [mul_left_comm, hγ_eq]
      have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h_le : ((d : ℝ) - 1) * (ρ / (2 * (d : ℝ))) ≤ ρ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (by linarith)) (by norm_num)]
        nlinarith [show (0 : ℝ) < ρ from hρ]
      have h_le_q := mul_le_mul_of_nonneg_right h_le hq_nonneg
      linarith [show ρ / (2 * (d : ℝ)) * (((d : ℝ) - 1) * q) =
        ((d : ℝ) - 1) * (ρ / (2 * (d : ℝ))) * q by ring]
    have h_lhs : (T * Real.exp (((d : ℝ) - 1) * γ * q)) ^ (d - 1) =
        T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [this]
    rw [h_lhs]
    have h_num : T ^ (d - 1) * Real.sqrt d / |(A.det : ℝ)| < Real.exp ((ρ / 2) * q) := hM_lt
    have h_num2 : T ^ (d - 1) * Real.sqrt d < |(A.det : ℝ)| * Real.exp ((ρ / 2) * q) :=
      (div_lt_iff₀ hA_pos).mp h_num |>.trans_eq (mul_comm _ _)
    have h_exp_pos : 0 < Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) := Real.exp_pos _
    have h_step1 : T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) *
        Real.sqrt d < |(A.det : ℝ)| * Real.exp (ρ * q) := by
      calc T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) * Real.sqrt d
          = (T ^ (d - 1) * Real.sqrt d) *
              Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) := by ring
        _ < (|(A.det : ℝ)| * Real.exp ((ρ / 2) * q)) *
              Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) :=
            mul_lt_mul_of_pos_right h_num2 h_exp_pos
        _ = |(A.det : ℝ)| * (Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) *
              Real.exp ((ρ / 2) * q)) := by ring
        _ ≤ |(A.det : ℝ)| * Real.exp (ρ * q) :=
            mul_le_mul_of_nonneg_left h_exp_prod hA_pos.le
    have h_step2 : T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) *
        Real.sqrt d < Real.sqrt d * (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) :=
      lt_of_lt_of_le (lt_of_lt_of_le h_step1 hcovol_le) hprod_le
    rw [mul_comm _ (Real.sqrt d)] at h_step2
    exact lt_of_mul_lt_mul_left h_step2 hd_pos.le
  have hlast_gt : T * Real.exp (((d : ℝ) - 1) * γ * q) < succMin Bq ⟨d - 1, by omega⟩ :=
    lt_of_pow_lt_pow_left₀ (d - 1) (succMin_nonneg Bq _) hpow_lt
  have hT_nonneg : 0 ≤ T := mul_nonneg hd_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
  have hexp_ge1 : 1 ≤ Real.exp (((d : ℝ) - 1) * γ * q) := by
    refine Real.one_le_exp ?_
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact mul_nonneg (mul_nonneg this hγ_pos.le) hq_nonneg
  have hlast_gt_T : T < succMin Bq ⟨d - 1, by omega⟩ := by
    have h1 : T * 1 ≤ T * Real.exp (((d : ℝ) - 1) * γ * q) :=
      mul_le_mul_of_nonneg_left hexp_ge1 hT_nonneg
    linarith
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => succMin Bq i ≤ T)
  have h0_mem : (⟨0, by omega⟩ : Fin d) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpow_ge1 : 1 ≤ (Real.sqrt 2) ^ (d - 1) := one_le_pow₀ hsqrt2_ge1
    calc succMin Bq ⟨0, by omega⟩ ≤ Real.sqrt d := hlam1_le
      _ = Real.sqrt d * 1 := (mul_one _).symm
      _ ≤ Real.sqrt d * (Real.sqrt 2) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge1 hd_pos.le
  let m : Fin d := S.max' ⟨⟨0, by omega⟩, h0_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨⟨0, by omega⟩, h0_mem⟩
  have hm_le_T : succMin Bq m ≤ T := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_last : m.val < d - 1 := by
    have hm_lt : m.val < d := m.isLt
    by_contra hge
    have hm_eq : m = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm_eq] at hm_le_T
    linarith
  have hgt_T : ∀ j : Fin d, m < j → T < succMin Bq j := by
    intro j hmj
    by_contra hjle
    push Not at hjle
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle⟩
    have := Finset.le_max' S j hj_mem
    exact absurd (lt_of_lt_of_le hmj this) (lt_irrefl _)
  by_contra hno
  push Not at hno
  have hno' : ∀ k : Fin (d - 1), m.val ≤ k.val →
      succMin Bq ⟨k.val + 1, by have := k.isLt; omega⟩ ≤
        Real.exp (γ * q) * succMin Bq ⟨k.val, by have := k.isLt; omega⟩ := by
    intro k hk
    have hk_lt : k.val < d - 1 := k.isLt
    have hT_succ : T < succMin Bq ⟨k.val + 1, by omega⟩ := hgt_T ⟨k.val + 1, by omega⟩ (by
      show m.val < k.val + 1; omega)
    have hpos_k : 0 ≤ succMin Bq ⟨k.val, by omega⟩ := succMin_nonneg Bq _
    have hk0 : succMin Bq ⟨k.val, by omega⟩ ≠ 0 := by
      intro hzero
      have hprod_zero : (∏ i : Fin d, succMin Bq i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨k.val, by omega⟩ : Fin d)) hzero
      rw [hprod_zero] at hcovol_le
      have hpos_covol : 0 < |(A.det : ℝ)| * Real.exp (ρ * q) :=
        mul_pos hA_pos (Real.exp_pos _)
      linarith
    have hkpos : 0 < succMin Bq ⟨k.val, by omega⟩ := lt_of_le_of_ne hpos_k (Ne.symm hk0)
    have hle_div : succMin Bq ⟨k.val + 1, by omega⟩ / succMin Bq ⟨k.val, by omega⟩ ≤
        Real.exp (γ * q) :=
      not_lt.mp fun hlt => absurd (hno k hlt) (not_le.mpr hT_succ)
    exact (div_le_iff₀ hkpos).mp hle_div
  have htele : ∀ s : ℕ, ∀ hs : m.val + s ≤ d - 1,
      succMin Bq ⟨m.val + s, by omega⟩ ≤
        Real.exp ((s : ℝ) * γ * q) * succMin Bq m := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      have h1 := hno' ⟨m.val + s, by omega⟩ (by simp)
      have h2 := ih (by omega)
      have h_eq1 : (⟨m.val + s + 1, by omega⟩ : Fin d) = ⟨m.val + (s + 1), by omega⟩ :=
        Fin.ext (by ring)
      rw [h_eq1] at h1
      calc succMin Bq ⟨m.val + (s + 1), by omega⟩
          ≤ Real.exp (γ * q) * succMin Bq ⟨m.val + s, by omega⟩ := h1
        _ ≤ Real.exp (γ * q) * (Real.exp ((s : ℝ) * γ * q) * succMin Bq m) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (((s + 1 : ℕ) : ℝ) * γ * q) * succMin Bq m := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
  have hlast_le := htele (d - 1 - m.val) (by omega)
  have hlast_eq : (⟨m.val + (d - 1 - m.val), by omega⟩ : Fin d) =
      ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hlast_eq] at hlast_le
  have hexp_le : Real.exp (((d - 1 - m.val : ℕ) : ℝ) * γ * q) ≤
      Real.exp (((d : ℝ) - 1) * γ * q) := by
    refine Real.exp_le_exp.mpr ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hγ_pos.le) hq_nonneg
    have hle_nat : (d - 1 - m.val : ℕ) ≤ d - 1 := Nat.sub_le _ _
    have hle_real : ((d - 1 - m.val : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    have hd1 : 1 ≤ d := by omega
    rwa [Nat.cast_sub hd1, Nat.cast_one] at hle_real
  have hcontra : succMin Bq ⟨d - 1, by omega⟩ ≤
      T * Real.exp (((d : ℝ) - 1) * γ * q) := by
    calc succMin Bq ⟨d - 1, by omega⟩
        ≤ Real.exp (((d - 1 - m.val : ℕ) : ℝ) * γ * q) * succMin Bq m := hlast_le
      _ ≤ Real.exp (((d : ℝ) - 1) * γ * q) * T :=
          mul_le_mul hexp_le hm_le_T (succMin_nonneg Bq _) (Real.exp_pos _).le
      _ = T * Real.exp (((d : ℝ) - 1) * γ * q) := mul_comm _ _
  linarith

/-- Step 3 (Davenport's rounding lemma): if `k < d - 1` satisfies
`sqrt d * (sqrt 2)^(d - 1) < lambda_{k+1}(T_q(Lambda_q))`, then there is an integral basis
`h_1, ..., h_d` of `Lambda_q` (from an LLL-reduced basis of `T_q(Lambda_q)`) such that every
`x in Lambda_q` with `||T_q(x)||_infty ≤ 1` lies in `span_Q(h_1, ..., h_k)`. -/
theorem step3_davenport_rounding {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (q : ℝ)
    (k : Fin (d - 1))
    (hgap : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
      succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩) :
    ∃ h : Fin d → (Fin d → ℤ),
      (∀ i, LambdaMem c2 c3 q (h i)) ∧
      LinearIndependent ℚ (fun i r => (h i r : ℚ)) ∧
      (∀ x : Fin d → ℤ, LambdaMem c2 c3 q x →
        (∀ i : Fin d, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1) →
        (fun r => (x r : ℚ)) ∈ Submodule.span ℚ
          (Set.image (fun j : Fin (k.val + 1) =>
            fun r => (h ⟨j.val, by omega⟩ r : ℚ)) Set.univ)) := by
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced Bq hBq
  let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
  refine ⟨h, fun i => (lambdaMem_iff_exists_mulVec c2 c3 q (h i)).mpr ⟨Z i, rfl⟩, ?_, ?_⟩
  · have hZ_q : IsUnit (Z.map (Int.cast : ℤ → ℚ)).det := by
      have hdet : (Z.map (Int.cast : ℤ → ℚ)).det = (Z.det : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det Z).symm
      rw [hdet]
      rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hDq_q : IsUnit ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ)).det := by
      have hdet : ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ)).det =
          ((DqInt c2 c3 q).det : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det (DqInt c2 c3 q)).symm
      rw [hdet, DqInt, Matrix.det_diagonal]
      refine Ne.isUnit (Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))
    let Mq : Matrix (Fin d) (Fin d) ℚ :=
      (Z.map (Int.cast : ℤ → ℚ)) * ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ))ᵀ
    have hMq_det : Mq.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (IsUnit.ne_zero hZ_q) (IsUnit.ne_zero hDq_q)
    have hli : LinearIndependent ℚ Mq := Matrix.linearIndependent_rows_of_det_ne_zero hMq_det
    have hrow : ∀ i : Fin d, Mq i = (fun r => (h i r : ℚ)) := by
      intro i
      ext r
      simp [Mq, h, DqInt, Matrix.mul_apply, Matrix.mulVec_diagonal, Matrix.diagonal_apply, mul_comm]
    have hMq_eq : (fun i r => (h i r : ℚ)) = Mq := (funext hrow).symm
    rwa [hMq_eq]
  · intro x hx_mem hx_box
    obtain ⟨y, rfl⟩ := (lambdaMem_iff_exists_mulVec c2 c3 q x).mp hx_mem
    let z : Fin d → ℤ := Z.det • (Zᵀ.adjugate *ᵥ y)
    have hz_eq : Zᵀ *ᵥ z = y := by
      have h1 : Zᵀ * Zᵀ.adjugate = Z.det • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        rw [Matrix.mul_adjugate, Matrix.det_transpose]
      calc Zᵀ *ᵥ z
          = Z.det • (Zᵀ *ᵥ (Zᵀ.adjugate *ᵥ y)) := by
              dsimp only [z]
              rw [Matrix.mulVec_smul]
        _ = Z.det • ((Zᵀ * Zᵀ.adjugate) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = (Z.det * Z.det) • y := by
            rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
        _ = y := by
            rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hx_sum : DqInt c2 c3 q *ᵥ y = ∑ i : Fin d, z i • h i := by
      ext r
      have hy_r : y r = ∑ i : Fin d, Z i r * z i := by
        have := congrFun hz_eq r
        simpa [Matrix.mulVec, dotProduct] using this.symm
      simp only [h, DqInt, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    let b := zRowBasis Bq Z
    have hb_eq : ∀ i : Fin d, b i = TqMat A cInf q *ᵥ (fun r => (h i r : ℝ)) := by
      intro i
      dsimp only [b, zRowBasis, Bq]
      rw [BqMat, ← Matrix.mulVec_mulVec]
      congr 1
      ext r
      simp [h, DqInt, Matrix.mulVec_diagonal]
    let v : Fin d → ℝ := TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ))
    have hv_sum : v = ∑ i : Fin d, (z i : ℝ) • b i := by
      have hcast : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) =
          ∑ i : Fin d, (z i : ℝ) • (fun r => (h i r : ℝ)) := by
        ext r
        have := congrFun hx_sum r
        simp [this]
      rw [show v = TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) from rfl, hcast,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hb_eq i]
    have hv_norm : euclidNorm v ≤ Real.sqrt d := by
      have h1 := euclidNorm_le_sqrt_mul_bound v (by norm_num : (0 : ℝ) ≤ 1) hx_box
      simpa [mul_one] using h1
    have hgs_gt : ∀ i : Fin d, k.val < i.val → Real.sqrt d < euclidNorm (gsVec b i) := by
      intro i hi
      have h1 : succMin Bq ⟨k.val + 1, by omega⟩ ≤ succMin Bq i :=
        succMin_mono Bq hBq (show (⟨k.val + 1, by omega⟩ : Fin d) ≤ i by
          change k.val + 1 ≤ i.val; omega)
      have h2 : succMin Bq i ≤ (Real.sqrt 2) ^ i.val * euclidNorm (gsVec b i) :=
        succMin_le_lll_gsVec Bq hBq Z hZ hred hlov i
      have h3 : (Real.sqrt 2) ^ i.val ≤ (Real.sqrt 2) ^ (d - 1) := by
        refine pow_le_pow_right₀ ?_ (by omega)
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h4 : (Real.sqrt 2) ^ i.val * euclidNorm (gsVec b i) ≤
          (Real.sqrt 2) ^ (d - 1) * euclidNorm (gsVec b i) :=
        mul_le_mul_of_nonneg_right h3 (euclidNorm_nonneg _)
      have h5 : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          (Real.sqrt 2) ^ (d - 1) * euclidNorm (gsVec b i) :=
        lt_of_lt_of_le hgap (le_trans h1 (le_trans h2 h4))
      have hpow_pos : 0 < (Real.sqrt 2) ^ (d - 1) :=
        pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
      nlinarith
    have hz_zero : ∀ t : ℕ, ∀ i : Fin d, i.val + t = d - 1 → k.val < i.val → z i = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro i hit hki
        have hv_trunc : v = ∑ j : Fin d, if j ≤ i then (z j : ℝ) • b j else 0 := by
          rw [hv_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j ≤ i
          · rw [ite_eq_left hji]
          · rw [ite_eq_right hji]
            have hij : i < j := not_le.mp hji
            have hj_gt : k.val < j.val := lt_trans hki hij
            have ht' : d - 1 - j.val < t := by
              have : i.val < j.val := hij
              omega
            have hj_zero : z j = 0 := ih (d - 1 - j.val) ht' j (by omega) hj_gt
            simp [hj_zero]
        have hdot : v ⬝ᵥ gsVec b i = (z i : ℝ) * euclidNormSq (gsVec b i) := by
          rw [hv_trunc, sum_dotProduct]
          have hterm : ∀ j : Fin d,
              (if j ≤ i then (z j : ℝ) • b j else 0) ⬝ᵥ gsVec b i =
              if j = i then (z i : ℝ) * euclidNormSq (gsVec b i) else 0 := by
            intro j
            by_cases hji : j = i
            · subst hji
              rw [ite_eq_left (le_refl _), ite_eq_left rfl, smul_dotProduct, smul_eq_mul]
              congr 1
              conv_lhs => rw [b_eq_gsVec_add b j]
              rw [add_dotProduct, sum_dotProduct]
              have h0 : (∑ r : Fin d, (if r < j then gsCoeff b j r • gsVec b r else 0) ⬝ᵥ
                  gsVec b j) = 0 := by
                refine Finset.sum_eq_zero fun r _ => ?_
                by_cases hrj : r < j
                · rw [ite_eq_left hrj, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hrj), smul_zero]
                · rw [ite_eq_right hrj, zero_dotProduct]
              rw [h0, add_zero]
              rfl
            · rw [ite_eq_right hji]
              by_cases hjle : j ≤ i
              · rw [ite_eq_left hjle, smul_dotProduct]
                have hjlt : j < i := lt_of_le_of_ne hjle hji
                have hbj : b j ∈
                    Submodule.span ℝ (Set.image (gsVec b) { r : Fin d | r ≤ j }) :=
                  gsVec_mem_span_gsVec_le b j.val j (le_refl _)
                have hdot0 : b j ⬝ᵥ gsVec b i = 0 := by
                  generalize b j = w at hbj ⊢
                  induction hbj using Submodule.span_induction with
                  | mem u hu =>
                    rcases hu with ⟨r, hrj, rfl⟩
                    exact gsVec_dot_gsVec_ne b (ne_of_lt (lt_of_le_of_lt hrj hjlt))
                  | zero => exact zero_dotProduct _
                  | add a c _ _ ha hc => rw [add_dotProduct, ha, hc, add_zero]
                  | smul a c _ hc => rw [smul_dotProduct, hc, smul_zero]
                rw [hdot0, smul_zero]
              · rw [ite_eq_right hjle, zero_dotProduct]
          simp_rw [hterm]
          simp
        have hcs := abs_dotProduct_le_euclidNorm v (gsVec b i)
        rw [hdot, abs_mul, abs_of_nonneg (euclidNormSq_nonneg _),
          ← euclidNorm_sq] at hcs
        have hgs_pos : 0 < euclidNorm (gsVec b i) := lt_trans (Real.sqrt_pos.mpr (by
          exact_mod_cast (by omega : 0 < d))) (hgs_gt i hki)
        have h_lt : |(z i : ℝ)| * (euclidNorm (gsVec b i) * euclidNorm (gsVec b i)) <
            euclidNorm (gsVec b i) * euclidNorm (gsVec b i) := by
          have h1 : |(z i : ℝ)| * (euclidNorm (gsVec b i) ^ 2) ≤
              Real.sqrt d * euclidNorm (gsVec b i) :=
            le_trans hcs (mul_le_mul_of_nonneg_right hv_norm hgs_pos.le)
          have h2 : Real.sqrt d * euclidNorm (gsVec b i) <
              euclidNorm (gsVec b i) * euclidNorm (gsVec b i) :=
            mul_lt_mul_of_pos_right (hgs_gt i hki) hgs_pos
          linarith [show euclidNorm (gsVec b i) ^ 2 =
            euclidNorm (gsVec b i) * euclidNorm (gsVec b i) from sq _]
        have hsq_pos : 0 < euclidNorm (gsVec b i) * euclidNorm (gsVec b i) :=
          mul_pos hgs_pos hgs_pos
        have hz_abs : |(z i : ℝ)| < 1 := by nlinarith
        have hz_int : |z i| < 1 := by exact_mod_cast hz_abs
        have hz_bnd := abs_lt.mp hz_int
        omega
    have hx_rat : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℚ)) =
        ∑ i : Fin d, if i.val ≤ k.val then (z i : ℚ) • (fun r => (h i r : ℚ)) else 0 := by
      ext r
      have := congrFun hx_sum r
      simp only [this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hik : i.val ≤ k.val
      · rw [ite_eq_left hik]
        rfl
      · rw [ite_eq_right hik]
        have hki : k.val < i.val := by omega
        have hzi : z i = 0 := hz_zero (d - 1 - i.val) i (by omega) hki
        simp [hzi]
    rw [hx_rat]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.val ≤ k.val
    · rw [ite_eq_left hik]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨i.val, by omega⟩, Set.mem_univ _, rfl⟩
    · rw [ite_eq_right hik]
      exact Submodule.zero_mem _

end Step3GapAndDavenport

end Erdos1062
