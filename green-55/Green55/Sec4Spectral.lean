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

public import Green55.Sec3Cocycle

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/- ### Section 4: Spectral Spaces & Pivoted Gram-Schmidt Coordinates

We construct the diagonal Hermitian positive-semidefinite operator `A_mat f z`, select a
spectral cutoff `λ ∈ [δ/8, δ/4]` avoiding `spec(A_mat f z)` via finite pigeonhole, approximate
the kernel entries `N * P_mat f λ z i j` by a finite `M × M` matrix formula `(108)–(110)`,
and construct exact orthonormal bases with rectangular step approximants via deterministic
`r`-step Pivoted Gram-Schmidt (replacing Gaussian combinations and polar decomposition).
-/

section SpectralSpaces

open scoped Matrix ComplexOrder

/- #### 4.1 General Helpers: Step Tuples, Matrix Sampling, CFC Identities, Projections -/

lemma isStep_pi {G ι α : Type*} [Fintype ι] [Nonempty G] {L : ℕ}
    {F : ι → G × G → α} (hF : ∀ i, IsStep L (F i)) :
    IsStep (L ^ Fintype.card ι) (fun z i => F i z) := by
  classical
  choose P Q T hT using hF
  let e : (ι → Fin L) ≃ Fin (L ^ Fintype.card ι) :=
    (Fintype.equivFin (ι → Fin L)).trans
      (finCongr (by simp [Fintype.card_fin]))
  refine ⟨fun a => e (fun i => P i a), fun b => e (fun i => Q i b),
    fun u v i => T i (e.symm u i) (e.symm v i), fun a b => ?_⟩
  ext i
  simp only [Equiv.symm_apply_apply]
  exact hT i a b

/-- Sampling a Hilbert-space average of matrix-valued functions (`Lemma 2.2` for matrices). -/
lemma hilbert_sample_matrix {Ω α m n : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α] [Nonempty α]
    [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (M : Ω → α → Matrix m n ℂ) {B : ℝ} (hB : 0 < B)
    (hM : ravg (fun ω => ravg (fun a => frobSq (M ω a))) ≤ B ^ 2)
    {q : ℕ} (hq : 0 < q) :
    ∃ s : Fin q → Ω,
      ravg (fun a : α =>
        frobSq ((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
          Matrix.of (fun i k => avg (fun ω => M ω a i k)))) ≤ B ^ 2 / (q : ℝ) := by
  have hc_pos : (0 : ℝ) < (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by
    positivity
  let cR : ℝ := Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) / B
  have hcR_pos : 0 < cR := div_pos (Real.sqrt_pos.mpr hc_pos) hB
  have hcR_sq : cR ^ 2 = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) / B ^ 2 := by
    dsimp only [cR]
    rw [div_pow, Real.sq_sqrt hc_pos.le]
  let X : Ω → (α × m × n) → ℂ := fun ω p => (cR : ℂ) * M ω p.1 p.2.1 p.2.2
  have hX_norm : ∀ ω : Ω, ravg (fun p : α × m × n => ‖X ω p‖ ^ 2) =
      (B ^ 2)⁻¹ * ravg (fun a => frobSq (M ω a)) := by
    intro ω
    rw [ravg_prod]
    have hinner : ∀ a : α, ravg (fun p : m × n => ‖X ω (a, p)‖ ^ 2) =
        (B ^ 2)⁻¹ * frobSq (M ω a) := by
      intro a
      rw [ravg_prod]
      unfold ravg frobSq
      simp only [X, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcR_pos.le, mul_pow,
        ← Finset.mul_sum]
      rw [hcR_sq]
      field_simp [hc_pos.ne', hB.ne']
    simp_rw [hinner, ravg_const_mul]
  have hX : ravg (fun ω => ravg (fun p : α × m × n => ‖X ω p‖ ^ 2)) ≤ 1 := by
    have h1 : ∀ ω, ravg (fun p : α × m × n => ‖X ω p‖ ^ 2) =
        (B ^ 2)⁻¹ * ravg (fun a => frobSq (M ω a)) := by
      intro ω
      have := hX_norm ω
      simpa using this
    simp_rw [h1, ravg_const_mul]
    calc (B ^ 2)⁻¹ * ravg (fun ω => ravg (fun a => frobSq (M ω a)))
        ≤ (B ^ 2)⁻¹ * B ^ 2 := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hB.ne')
  obtain ⟨s, hs⟩ := hilbert_sample X hX hq
  refine ⟨s, ?_⟩
  have heq : ravg (fun p : α × m × n =>
      ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) p) - avg (fun ω => X ω p)‖ ^ 2) =
      (B ^ 2)⁻¹ * ravg (fun a : α =>
        frobSq ((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
          Matrix.of (fun i k => avg (fun ω => M ω a i k)))) := by
    rw [ravg_prod]
    have hinner : ∀ a : α, ravg (fun p : m × n =>
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (a, p)) - avg (fun ω => X ω (a, p))‖ ^ 2) =
        (B ^ 2)⁻¹ * frobSq ((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
          Matrix.of (fun i k => avg (fun ω => M ω a i k))) := by
      intro a
      rw [ravg_prod]
      unfold ravg frobSq
      have hentry : ∀ i k,
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (a, i, k)) - avg (fun ω => X ω (a, i, k))‖ ^ 2 =
          cR ^ 2 * ‖((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
            Matrix.of (fun i' k' => avg (fun ω => M ω a i' k'))) i k‖ ^ 2 := by
        intro i k
        have hfac : (q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) (a, i, k)) - avg (fun ω => X ω (a, i, k)) =
            (cR : ℂ) * (((q : ℂ)⁻¹ • (∑ j : Fin q, M (s j) a) -
              Matrix.of (fun i' k' => avg (fun ω => M ω a i' k'))) i k) := by
          simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
            smul_eq_mul, avg_const_mul, ← Finset.mul_sum]
          ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcR_pos.le, mul_pow]
      simp_rw [hentry, ← Finset.mul_sum]
      rw [hcR_sq]
      field_simp [hc_pos.ne', hB.ne']
    simp_rw [hinner, ravg_const_mul]
  rw [heq] at hs
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg B)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hB.ne'), one_mul, ← div_eq_mul_inv] at hmul
  exact hmul

/-- Finite-pigeonhole grid threshold avoiding a finite list of real values per point. -/
lemma exists_grid_avoiding {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {a b : ℝ} (hab : a < b) (Q : ℕ) (hQ : 0 < Q)
    (m : ℕ) (Y : Ω → Fin m → ℝ) :
    let v := (b - a) / (2 * (Q : ℝ))
    ∃ k : Fin Q,
      let t := a + (2 * (k.val : ℝ) + 1) * v
      a ≤ t ∧ t ≤ b ∧
      ravg (fun ω => if ∃ j : Fin m, |Y ω j - t| ≤ v / 2 then (1 : ℝ) else 0) ≤
        (m : ℝ) / (Q : ℝ) := by
  classical
  intro v
  have hv_pos : 0 < v := by
    dsimp only [v]; positivity
  let grid : Fin Q → ℝ := fun k => a + (2 * (k.val : ℝ) + 1) * v
  have hgrid_mem : ∀ k : Fin Q, a ≤ grid k ∧ grid k ≤ b := by
    intro k
    have hk_lt : (k.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast k.isLt
    constructor
    · dsimp only [grid]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    · dsimp only [grid, v]
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      have : (2 * (k.val : ℝ) + 1) * ((b - a) / (2 * (Q : ℝ))) ≤
          (2 * (Q : ℝ)) * ((b - a) / (2 * (Q : ℝ))) := by
        apply mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
  -- Each real number `y` falls in at most one interval `[grid k - v/2, grid k + v/2]`.
  have hdisj : ∀ y : ℝ, ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    by_cases hex : ∃ k : Fin Q, |y - grid k| ≤ v / 2
    · obtain ⟨k0, hk0⟩ := hex
      calc ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0)
          = if |y - grid k0| ≤ v / 2 then 1 else 0 := by
            refine Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun h => absurd (Finset.mem_univ k0) h)
            rw [ite_eq_right]
            intro hk
            have hdiff : 2 * v ≤ |grid k - grid k0| := by
              have hne_val : k.val ≠ k0.val := fun h => hne (Fin.ext h)
              have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k0.val : ℝ)| := by
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (k.val : ℝ) + 1 ≤ (k0.val : ℝ) := by exact_mod_cast hlt
                  rw [abs_of_neg (by linarith)]; linarith
                · have : (k0.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
                  rw [abs_of_pos (by linarith)]; linarith
              have hgd : grid k - grid k0 = (2 * v) * ((k.val : ℝ) - (k0.val : ℝ)) := by
                dsimp only [grid]; ring
              rw [hgd, abs_mul, abs_of_pos (by linarith)]
              nlinarith
            have htri : |grid k - grid k0| ≤ |y - grid k| + |y - grid k0| := by
              have : grid k - grid k0 = (y - grid k0) - (y - grid k) := by ring
              rw [this]
              linarith [abs_sub (y - grid k0) (y - grid k)]
            linarith
        _ = 1 := ite_eq_left hk0
        _ ≤ 1 := le_rfl
    · push Not at hex
      have : ∀ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) = 0 :=
        fun k => ite_eq_right (not_le.mpr (hex k))
      simp [this]
  have havg_le : ravg (fun k : Fin Q =>
      ravg (fun ω => if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)) ≤
      (m : ℝ) / (Q : ℝ) := by
    rw [ravg_comm]
    calc ravg (fun ω => ravg (fun k : Fin Q =>
            if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0))
        ≤ ravg (fun _ : Ω => (m : ℝ) / (Q : ℝ)) := by
          refine ravg_mono fun ω => ?_
          unfold ravg
          rw [Fintype.card_fin, show (m : ℝ) / (Q : ℝ) = (Q : ℝ)⁻¹ * (m : ℝ) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ k : Fin Q, (if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)
              ≤ ∑ k : Fin Q, ∑ j : Fin m, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun k _ => ?_
                split_ifs with h
                · obtain ⟨j0, hj0⟩ := h
                  calc (1 : ℝ) = if |Y ω j0 - grid k| ≤ v / 2 then 1 else 0 := (ite_eq_left hj0).symm
                    _ ≤ ∑ j : Fin m, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                        Finset.single_le_sum
                          (f := fun j : Fin m => if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
                · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
            _ = ∑ j : Fin m, ∑ k : Fin Q, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                Finset.sum_comm
            _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => hdisj (Y ω j)
            _ = (m : ℝ) := by simp
      _ = (m : ℝ) / (Q : ℝ) := ravg_const _
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  obtain ⟨k, hk⟩ := exists_of_ravg_le havg_le
  exact ⟨k, (hgrid_mem k).1, (hgrid_mem k).2, hk⟩

/-- Action of `hA.cfc q` on any eigenvector of `A` with real eigenvalue `μ`. -/
lemma cfc_mulVec_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) {μ : ℝ} {v : n → ℂ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    hA.cfc q *ᵥ v = (q μ : ℂ) • v := by
  let b := hA.eigenvectorBasis
  let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hv_sum : v = ∑ i : n, b.repr vE i • (b i).ofLp := by
    have h1 := (b.sum_repr vE).symm
    ext k
    have hk := congr_arg (fun x : EuclideanSpace ℂ n => x.ofLp k) h1
    simpa [vE] using hk
  have hcomp_zero : ∀ i : n, hA.eigenvalues i ≠ μ → b.repr vE i = 0 := by
    intro i hne
    have h1 : b.repr vE i = inner ℂ (b i) vE := b.repr_apply_apply vE i
    have h2 : inner ℂ (b i) vE = star (b i).ofLp ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h3 : ((hA.eigenvalues i : ℂ) - (μ : ℂ)) * (star (b i).ofLp ⬝ᵥ v) = 0 := by
      have hAi : A *ᵥ (b i).ofLp = (hA.eigenvalues i : ℂ) • (b i).ofLp := by
        have := hA.mulVec_eigenvectorBasis i
        ext k; simpa [b, Complex.real_smul] using congr_fun this k
      have hstar : star (A *ᵥ (b i).ofLp) ⬝ᵥ v = star (b i).ofLp ⬝ᵥ (A *ᵥ v) := by
        rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
      have hl : star (A *ᵥ (b i).ofLp) ⬝ᵥ v = (hA.eigenvalues i : ℂ) * (star (b i).ofLp ⬝ᵥ v) := by
        rw [hAi, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
      have hr : star (b i).ofLp ⬝ᵥ (A *ᵥ v) = (μ : ℂ) * (star (b i).ofLp ⬝ᵥ v) := by
        rw [hv, dotProduct_smul, smul_eq_mul]
      rw [hl, hr] at hstar
      linear_combination hstar
    rw [h1, h2]
    rcases mul_eq_zero.mp h3 with hsub | hdot
    · exfalso; apply hne
      have : (hA.eigenvalues i : ℂ) = (μ : ℂ) := sub_eq_zero.mp hsub
      exact Complex.ofReal_injective this
    · exact hdot
  have hcfc_basis : ∀ i : n, hA.cfc q *ᵥ (b i).ofLp = (q (hA.eigenvalues i) : ℂ) • (b i).ofLp := by
    intro i
    have hU_col : ∀ k, (hA.eigenvectorUnitary : Matrix n n ℂ) k i = (b i).ofLp k := by
      intro k; rfl
    have hU_mul : ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *ᵥ
        (b i).ofLp = Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j
      rw [Matrix.mulVec, dotProduct]
      have hstar : ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j =
          fun k => star ((b j).ofLp k) := by
        ext k; rfl
      have hsum : ∑ k : n, ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j k *
          (b i).ofLp k = inner ℂ (b j) (b i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm]; rfl
      rw [hsum, orthonormal_iff_ite.mp b.orthonormal j i, Pi.single_apply]
    have hcfc_eq : hA.cfc q = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun j => (q (hA.eigenvalues j) : ℂ)) *
        ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
    rw [hcfc_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mul]
    have hdiag : Matrix.diagonal (fun j => (q (hA.eigenvalues j) : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) i (1 : ℂ) =
        (q (hA.eigenvalues i) : ℂ) • Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j; rw [Matrix.mulVec_diagonal]; simp [Pi.single_apply]; split_ifs with h <;> simp [h]
    rw [hdiag, Matrix.mulVec_smul]
    congr 1; ext k; simp [Matrix.mulVec_single]; exact hU_col k
  conv_lhs => rw [hv_sum]
  rw [Matrix.mulVec_sum]
  conv_rhs => rw [hv_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, hcfc_basis i, smul_smul, smul_smul]
  by_cases hμ : hA.eigenvalues i = μ
  · rw [hμ, mul_comm]
  · rw [hcomp_zero i hμ, mul_zero, zero_mul]

/-- Two matrices agreeing on an orthonormal basis of `A` are equal. -/
lemma matrix_eq_of_mulVec_eigenvectorBasis {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {M N : Matrix m n ℂ}
    (h : ∀ i : n, M *ᵥ (hA.eigenvectorBasis i).ofLp = N *ᵥ (hA.eigenvectorBasis i).ofLp) :
    M = N := by
  have hvec : ∀ v : n → ℂ, M *ᵥ v = N *ᵥ v := by
    intro v
    let b := hA.eigenvectorBasis
    let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hv_sum : v = ∑ i : n, b.repr vE i • (b i).ofLp := by
      have h1 := (b.sum_repr vE).symm
      ext k
      have hk := congr_arg (fun x : EuclideanSpace ℂ n => x.ofLp k) h1
      simpa [vE] using hk
    rw [hv_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h i]
  ext i j
  have := congr_fun (hvec (Pi.single (M := fun _ => ℂ) j (1 : ℂ))) i
  simpa using this

/-- Unitary conjugation commutes with Hermitian functional calculus. -/
lemma cfc_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ)
    (hUAU : ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).IsHermitian) (q : ℝ → ℝ) :
    hUAU.cfc q = (U : Matrix n n ℂ) * hA.cfc q * (U : Matrix n n ℂ)ᴴ := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hUAU
  intro i
  set v := (hUAU.eigenvectorBasis i).ofLp
  set μ := hUAU.eigenvalues i
  have hv : ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) *ᵥ v = (μ : ℂ) • v := by
    have := hUAU.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hw : A *ᵥ ((U : Matrix n n ℂ)ᴴ *ᵥ v) = (μ : ℂ) • ((U : Matrix n n ℂ)ᴴ *ᵥ v) := by
    have h1 := congr_arg ((U : Matrix n n ℂ)ᴴ *ᵥ ·) hv
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hUU, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  rw [cfc_mulVec_of_mulVec_eq hUAU q hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hA q hw,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]

/-- Singular-value functional calculus identity (Equation (108)):
`χ(Bᴴ B) = Bᴴ ψ(B Bᴴ) B` when `χ(s) = s * ψ(s)`. -/
lemma cfc_conjTranspose_mul_self {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α β ℂ) (ψ : ℝ → ℝ)
    (hA : (Bᴴ * B).IsHermitian) (hK : (B * Bᴴ).IsHermitian) :
    hA.cfc (fun s => s * ψ s) = Bᴴ * hK.cfc ψ * B := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hA
  intro i
  set v := (hA.eigenvectorBasis i).ofLp
  set μ := hA.eigenvalues i
  have hv : (Bᴴ * B) *ᵥ v = (μ : ℂ) • v := by
    have := hA.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hBv : (B * Bᴴ) *ᵥ (B *ᵥ v) = (μ : ℂ) • (B *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rw [cfc_mulVec_of_mulVec_eq hA _ hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hK ψ hBv,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul]
  push_cast; rw [mul_comm]

/-- Dual singular-value functional calculus identity (Equation (110)):
`ψ(T Tᴴ) = T ϕ(Tᴴ T) Tᴴ` when `ψ(s) = s * ϕ(s)`. -/
lemma cfc_mul_conjTranspose_self {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : Matrix α β ℂ) (ϕ : ℝ → ℝ)
    (hK : (T * Tᴴ).IsHermitian) (hD : (Tᴴ * T).IsHermitian) :
    hK.cfc (fun s => s * ϕ s) = T * hD.cfc ϕ * Tᴴ := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hK
  intro i
  set v := (hK.eigenvectorBasis i).ofLp
  set μ := hK.eigenvalues i
  have hv : (T * Tᴴ) *ᵥ v = (μ : ℂ) • v := by
    have := hK.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hTv : (Tᴴ * T) *ᵥ (Tᴴ *ᵥ v) = (μ : ℂ) • (Tᴴ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rw [cfc_mulVec_of_mulVec_eq hK _ hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hD ϕ hTv,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul]
  push_cast; rw [mul_comm]

/-- Congruence of `hA.cfc` on the spectrum of `A`. -/
lemma cfc_congr_on_spec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {q₁ q₂ : ℝ → ℝ}
    (h : ∀ i : n, q₁ (hA.eigenvalues i) = q₂ (hA.eigenvalues i)) :
    hA.cfc q₁ = hA.cfc q₂ := by
  unfold Matrix.IsHermitian.cfc
  congr 2; ext i; simp [h i]

/-- Nearest unitary matrix to `M` via `exists_unitary_max_re_trace`. -/
noncomputable def nearestUnitary {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℂ) : Matrix.unitaryGroup r ℂ :=
  star (Classical.choose (exists_unitary_max_re_trace M))

lemma frobNorm_nearestUnitary_sub_le {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℂ) (W : Matrix.unitaryGroup r ℂ) :
    frobNorm ((nearestUnitary M : Matrix r r ℂ) - (W : Matrix r r ℂ)) ≤
      2 * frobNorm (M - (W : Matrix r r ℂ)) := by
  let U0 := nearestUnitary M
  have hmax : ∀ U : Matrix.unitaryGroup r ℂ,
      ((U : Matrix r r ℂ)ᴴ * M).trace.re ≤ ((U0 : Matrix r r ℂ)ᴴ * M).trace.re := by
    intro U
    have hspec := Classical.choose_spec (exists_unitary_max_re_trace M)
    have hop : opNormM ((star U : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) ≤ 1 :=
      opNormM_unitary_le_one (star U)
    have h1 := hspec ((star U : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) hop
    have hU0_star : (U0 : Matrix r r ℂ)ᴴ =
        ((Classical.choose (exists_unitary_max_re_trace M) : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) := by
      have hss : star U0 = Classical.choose (exists_unitary_max_re_trace M) := star_star _
      exact congr_arg (fun V : Matrix.unitaryGroup r ℂ => (V : Matrix r r ℂ)) hss
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm ((U0 : Matrix r r ℂ)ᴴ) M, hU0_star]
    exact h1
  have hexp : ∀ U : Matrix.unitaryGroup r ℂ,
      frobSq ((U : Matrix r r ℂ) - M) =
      frobSq (U : Matrix r r ℂ) + frobSq M - 2 * ((U : Matrix r r ℂ)ᴴ * M).trace.re := by
    intro U
    rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      ← frobSq_eq_trace_re, ← frobSq_eq_trace_re]
    have htr_symm : (Mᴴ * (U : Matrix r r ℂ)).trace.re = ((U : Matrix r r ℂ)ᴴ * M).trace.re := by
      have hc : (Mᴴ * (U : Matrix r r ℂ))ᴴ = (U : Matrix r r ℂ)ᴴ * M := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← hc, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    linarith
  have hU0_sq : frobSq (U0 : Matrix r r ℂ) = frobSq (W : Matrix r r ℂ) := by
    rw [frobSq_eq_trace_re, frobSq_eq_trace_re]
    have h1 : (U0 : Matrix r r ℂ)ᴴ * (U0 : Matrix r r ℂ) = 1 := Unitary.coe_star_mul_self U0
    have h2 : (W : Matrix r r ℂ)ᴴ * (W : Matrix r r ℂ) = 1 := Unitary.coe_star_mul_self W
    rw [h1, h2]
  have hle_sq : frobSq ((U0 : Matrix r r ℂ) - M) ≤ frobSq ((W : Matrix r r ℂ) - M) := by
    rw [hexp U0, hexp W, hU0_sq]
    linarith [hmax W]
  have hle_norm : frobNorm ((U0 : Matrix r r ℂ) - M) ≤ frobNorm (M - (W : Matrix r r ℂ)) := by
    have hrev : frobSq ((W : Matrix r r ℂ) - M) = frobSq (M - (W : Matrix r r ℂ)) := by
      have : (W : Matrix r r ℂ) - M = -(M - (W : Matrix r r ℂ)) := by abel
      rw [this]; unfold frobSq; simp only [Matrix.neg_apply, norm_neg]
    rw [hrev] at hle_sq
    exact Real.sqrt_le_sqrt hle_sq
  have htri : frobNorm ((U0 : Matrix r r ℂ) - (W : Matrix r r ℂ)) ≤
      frobNorm ((U0 : Matrix r r ℂ) - M) + frobNorm (M - (W : Matrix r r ℂ)) := by
    have hsplit : (U0 : Matrix r r ℂ) - (W : Matrix r r ℂ) =
        ((U0 : Matrix r r ℂ) - M) + (M - (W : Matrix r r ℂ)) := by abel
    rw [hsplit]
    exact frobNorm_add_le _ _
  linarith

/-- Radial projection of a complex vector onto the closed Euclidean ball of radius `R ≥ 0`. -/
noncomputable def projBall {r : Type*} [Fintype r] (R : ℝ) (v : r → ℂ) : r → ℂ :=
  let nv := Real.sqrt (∑ k : r, ‖v k‖ ^ 2)
  if nv ≤ R then v else ((R / nv : ℝ) : ℂ) • v

lemma projBall_norm_sq_le {r : Type*} [Fintype r] {R : ℝ} (hR : 0 ≤ R) (v : r → ℂ) :
    ∑ k : r, ‖projBall R v k‖ ^ 2 ≤ R ^ 2 := by
  dsimp only [projBall]
  set nv := Real.sqrt (∑ k : r, ‖v k‖ ^ 2)
  have hnv0 : 0 ≤ nv := Real.sqrt_nonneg _
  have hnv_sq : nv ^ 2 = ∑ k : r, ‖v k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  split_ifs with hle
  · rw [← hnv_sq]; nlinarith
  · push Not at hle
    have hnv_pos : 0 < nv := lt_of_le_of_lt hR hle
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hR hnv_pos.le), mul_pow, ← Finset.mul_sum, ← hnv_sq]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnv_pos.ne')]

lemma projBall_sub_sq_le {r : Type*} [Fintype r] {R : ℝ} (hR : 0 ≤ R)
    (v w : r → ℂ) (hw : ∑ k : r, ‖w k‖ ^ 2 ≤ R ^ 2) :
    ∑ k : r, ‖projBall R v k - w k‖ ^ 2 ≤ ∑ k : r, ‖v k - w k‖ ^ 2 := by
  dsimp only [projBall]
  set nv := Real.sqrt (∑ k : r, ‖v k‖ ^ 2)
  have hnv_sq : nv ^ 2 = ∑ k : r, ‖v k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  split_ifs with hle
  · exact le_rfl
  · push Not at hle
    have hnv_pos : 0 < nv := lt_of_le_of_lt hR hle
    set c : ℝ := R / nv
    have hc0 : 0 ≤ c := div_nonneg hR hnv_pos.le
    have hc1 : c < 1 := (div_lt_one hnv_pos).mpr hle
    have hexp : ∀ t : ℝ, ∑ k : r, ‖(t : ℂ) * v k - w k‖ ^ 2 =
        t ^ 2 * nv ^ 2 - 2 * t * (∑ k : r, (v k * star (w k)).re) + ∑ k : r, ‖w k‖ ^ 2 := by
      intro t
      have hpt : ∀ k : r, ‖(t : ℂ) * v k - w k‖ ^ 2 =
          t ^ 2 * ‖v k‖ ^ 2 - 2 * t * (v k * star (w k)).re + ‖w k‖ ^ 2 := by
        intro k
        rw [norm_sub_sq (𝕜 := ℂ), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hin : RCLike.re (inner ℂ ((t : ℂ) * v k) (w k)) = t * (v k * star (w k)).re := by
          change (w k * star ((t : ℂ) * v k)).re = t * (v k * star (w k)).re
          have hc' : star ((t : ℂ) * v k * star (w k)) = w k * star ((t : ℂ) * v k) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hc', Complex.star_def, Complex.conj_re, mul_assoc, Complex.re_ofReal_mul]
        rw [hin]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnv_sq]
    have hcs : ∑ k : r, (v k * star (w k)).re ≤ nv * R := by
      have h1 : ∑ k : r, (v k * star (w k)).re ≤ ∑ k : r, ‖v k‖ * ‖w k‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc (v k * star (w k)).re ≤ ‖v k * star (w k)‖ := Complex.re_le_norm _
          _ = ‖v k‖ * ‖w k‖ := by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset r) (fun k => ‖v k‖) (fun k => ‖w k‖)
      rw [← hnv_sq] at h2
      have h3 : (∑ k : r, ‖v k‖ * ‖w k‖) ^ 2 ≤ (nv * R) ^ 2 := by
        calc (∑ k : r, ‖v k‖ * ‖w k‖) ^ 2 ≤ nv ^ 2 * ∑ k : r, ‖w k‖ ^ 2 := h2
          _ ≤ nv ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = (nv * R) ^ 2 := by ring
      have hsum_nn : 0 ≤ ∑ k : r, ‖v k‖ * ‖w k‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_nonneg hnv_pos.le hR]
    have hL := hexp c
    have hR' := hexp 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at hR'
    change ∑ k : r, ‖(c : ℂ) * v k - w k‖ ^ 2 ≤ ∑ k : r, ‖v k - w k‖ ^ 2
    rw [hL, hR']
    have hcnv : c * nv = R := div_mul_cancel₀ R hnv_pos.ne'
    have hdiff : (1 - c) * ((1 + c) * nv ^ 2 - 2 * ∑ k : r, (v k * star (w k)).re) ≥ 0 := by
      apply mul_nonneg (by linarith)
      have : (1 + c) * nv ^ 2 = nv ^ 2 + nv * R := by nlinarith [hcnv]
      nlinarith [hcs, hle, hnv_pos]
    nlinarith

/- #### 4.2 The Diagonal Positive-Semidefinite Operator `A_mat f z` -/

/-- The kernel `w_t(a, b) = E_{c, s} star(ρ_t(c, b)) * star(ρ_t(a, s)) * ρ_t(c, s)`. -/
noncomputable def wKer {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (t : G) (z : G × G) : ℂ :=
  avg (fun p : G × G =>
    star (multiplicativeDerivative (t, t) f (p.1, z.2)) *
    star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
    multiplicativeDerivative (t, t) f (p.1, p.2))

/-- Feature vector `ξ_{z, i}(c, s)` whose Gram matrix is `A_mat f z`. -/
noncomputable def xiVec {G : Type*} [AddCommGroup G]
    (f : G × G → ℂ) (z : G × G) (i : G) (p : G × G) : ℂ :=
  f (p.1 + i, z.2 + i) * f (z.1 + i, p.2 + i) * star (f (p.1 + i, p.2 + i))

/-- Rescaled matrix `B_mat f z : Matrix (G × G) G ℂ` satisfying `B_matᴴ * B_mat = A_mat`. -/
noncomputable def B_mat {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : Matrix (G × G) G ℂ :=
  fun p i =>
    ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) * xiVec f z i p

/-- Diagonal Hermitian PSD operator `A_mat f z (i, j) = |G|⁻¹ * w_{j - i}(z + (i, i))`. -/
noncomputable def A_mat {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : Matrix G G ℂ :=
  fun i j => ((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i))

/-- Conjugate diagonal vector `v_z(i) = |G|^{-1/2} * star(f(z + (i, i)))`. -/
noncomputable def vVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : G → ℂ :=
  fun i => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) * star (f (z + (i, i)))

/-- Unitary shift matrix `(shiftMat h *ᵥ v) i = v (i + h)`. -/
def shiftMat {G : Type*} [AddCommGroup G] [DecidableEq G] (h : G) : Matrix G G ℂ :=
  fun i j => if j = i + h then 1 else 0

lemma shiftMat_mem_unitary {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) : shiftMat h ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, shiftMat]
  rw [Finset.sum_eq_single (i + h)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : i + h ≠ j + h := fun heq => hij (add_right_cancel heq)
      simp [hij, hne]
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

def shiftU {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : G) :
    Matrix.unitaryGroup G ℂ :=
  ⟨shiftMat h, shiftMat_mem_unitary h⟩

lemma shiftMat_mulVec {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) (v : G → ℂ) (i : G) : (shiftMat h *ᵥ v) i = v (i + h) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i + h)]
  · simp [shiftMat]
  · intro k _ hk; simp [shiftMat, hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma shiftMat_add {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h k : G) : shiftMat (h + k) = shiftMat h * shiftMat k := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i + h)]
  · simp [shiftMat, add_assoc]
  · intro t _ ht; simp [shiftMat, ht]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma wKer_eq_avg_xiVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) (i j : G) :
    wKer f (j - i) (z + (i, i)) = avg (fun p : G × G => star (xiVec f z i p) * xiVec f z j p) := by
  unfold wKer
  let e : (G × G) ≃ (G × G) :=
    { toFun := fun p => (p.1 + i, p.2 + i)
      invFun := fun p => (p.1 - i, p.2 - i)
      left_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
      right_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
  rw [← avg_equiv e]
  refine avg_congr fun ⟨c, s⟩ => ?_
  have hj1 : c + i + (j - i) = c + j := by abel
  have hj2 : s + i + (j - i) = s + j := by abel
  have hj3 : z.1 + i + (j - i) = z.1 + j := by abel
  have hj4 : z.2 + i + (j - i) = z.2 + j := by abel
  simp only [e, Equiv.coe_fn_mk, multiplicativeDerivative, xiVec, Prod.mk_add_mk,
    Prod.fst_add, Prod.snd_add, star_mul', star_star, hj1, hj2, hj3, hj4]
  ring

lemma A_mat_eq_B_conjTranspose_mul_B {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) :
    A_mat f z = (B_mat f z)ᴴ * B_mat f z := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext i j
  rw [A_mat, wKer_eq_avg_xiVec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, B_mat, avg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
  have hfac : ∀ p : G × G,
      (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (starRingEnd ℂ) (xiVec f z i p) *
      ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        xiVec f z j p) =
      (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (xiVec f z i p) * xiVec f z j p) := by
    intro p
    have hsq : ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hNpos.le]
      field_simp [hNpos.ne']
    have hsqC : ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (starRingEnd ℂ) (xiVec f z i p) *
          ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            xiVec f z j p)
        = ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (xiVec f z i p) * xiVec f z j p) := by ring
      _ = _ := by rw [hsqC]
  simp_rw [hfac, ← Finset.mul_sum]
  push_cast; ring

lemma A_mat_posSemidef {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) : (A_mat f z).PosSemidef := by
  rw [A_mat_eq_B_conjTranspose_mul_B]
  exact Matrix.posSemidef_conjTranspose_mul_self (B_mat f z)

lemma A_mat_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) : (A_mat f z).IsHermitian :=
  (A_mat_posSemidef f z).isHermitian

lemma norm_xiVec_le_one {G : Type*} [AddCommGroup G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) (p : G × G) :
    ‖xiVec f z i p‖ ≤ 1 := by
  simp only [xiVec, norm_mul, norm_star]
  exact mul_le_one_of_le_one (mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)

lemma norm_wKer_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t : G) (z : G × G) :
    ‖wKer f t z‖ ≤ 1 := by
  unfold wKer
  calc ‖avg _‖ ≤ ravg (fun p : G × G =>
        ‖star (multiplicativeDerivative (t, t) f (p.1, z.2)) *
          star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
          multiplicativeDerivative (t, t) f (p.1, p.2)‖) := norm_avg_le _
    _ ≤ ravg (fun _ : G × G => (1 : ℝ)) := ravg_mono fun p => by
        have hmd : ∀ w, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
          simp only [multiplicativeDerivative, norm_mul, norm_star]
          exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
        simp only [norm_mul, norm_star]
        exact mul_le_one_of_le_one (mul_le_one_of_le_one (hmd _) (norm_nonneg _) (hmd _)) (norm_nonneg _) (hmd _)
    _ = 1 := ravg_const _

lemma A_mat_trace_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    ∑ i : G, (A_mat_isHermitian f z).eigenvalues i ≤ 1 := by
  have htr : ∑ i : G, (A_mat_isHermitian f z).eigenvalues i = (A_mat f z).trace.re := by
    have h1 := (A_mat_isHermitian f z).trace_eq_sum_eigenvalues
    rw [h1, Complex.re_sum]
    simp
  rw [htr, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  calc ∑ i : G, (A_mat f z i i).re
      ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [A_mat]
        rw [show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
        have hle : (wKer f (i - i) (z + (i, i))).re ≤ 1 :=
          (Complex.re_le_norm _).trans (norm_wKer_le_one hf _ _)
        nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ by positivity]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma A_mat_eigenvalues_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (z : G × G) (i : G) :
    0 ≤ (A_mat_isHermitian f z).eigenvalues i :=
  (A_mat_posSemidef f z).eigenvalues_nonneg i

lemma A_mat_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G × G → ℂ) (z : G × G) (h : G) :
    A_mat f (z + (h, h)) = shiftMat h * A_mat f z * (shiftMat h)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (j + h)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i + h)]
    · simp only [shiftMat, Matrix.conjTranspose_apply, ↓reduceIte, one_mul, mul_one, star_one, A_mat]
      have h1 : (j + h) - (i + h) = j - i := by abel
      have h2 : z + (i + h, i + h) = z + (h, h) + (i, i) := by
        ext <;> simp <;> abel
      rw [h1, h2]
    · intro k _ hk; simp [shiftMat, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; simp [shiftMat, Matrix.conjTranspose_apply, hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma vVec_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G × G → ℂ) (z : G × G) (h : G) :
    vVec f (z + (h, h)) = shiftMat h *ᵥ vVec f z := by
  ext i
  rw [shiftMat_mulVec]
  simp only [vVec]
  have h1 : z + (h, h) + (i, i) = z + (i + h, i + h) := by ext <;> simp <;> abel
  rw [h1]

lemma vVec_norm_sq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    ∑ i : G, ‖vVec f z i‖ ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : G, ‖vVec f z i‖ ^ 2 ≤ (Fintype.card G : ℝ)⁻¹ := by
    intro i
    simp only [vVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (Fintype.card G : ℝ))⁻¹),
      norm_star, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    have : ‖f (z + (i, i))‖ ^ 2 ≤ 1 := by nlinarith [hf (z + (i, i)), norm_nonneg (f (z + (i, i)))]
    nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ by positivity]
  calc ∑ i : G, ‖vVec f z i‖ ^ 2 ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']

lemma ravg_vVec_A_mat {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) :
    ravg (fun z : G × G => (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re) = cubeAvg f := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ z : G × G,
      star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z) =
      avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) := by
    intro z
    rw [dotProduct]
    unfold avg A_mat vVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      have : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
      exact_mod_cast this
    have hj : z + (i, i) + (j - i, j - i) = z + (j, j) := by ext <;> simp
    simp only [multiplicativeDerivative, hj, Complex.star_def]
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * f (z + (i, i)) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i)) *
            ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (f (z + (j, j)))))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) *
          (f (z + (i, i)) * (starRingEnd ℂ) (f (z + (j, j))) * wKer f (j - i) (z + (i, i))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  have h1 : ravg (fun z : G × G => (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re) =
      (avg (fun z : G × G => avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))))).re := by
    rw [← avg_re]; congr 1; exact avg_congr hpt
  rw [h1, avg_comm]
  have hshift : ∀ i : G,
      avg (fun z : G × G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) =
      avg (fun t : G => avg (fun z : G × G =>
        multiplicativeDerivative (t, t) f z * wKer f t z)) := by
    intro i
    rw [avg_add_right (i, i) (fun z : G × G => avg (fun j : G =>
      multiplicativeDerivative (j - i, j - i) f z * wKer f (j - i) z))]
    rw [avg_comm]
    let e : G ≃ G := Equiv.subRight i
    rw [← avg_equiv e.symm]
    refine avg_congr fun t => ?_
    simp [e]
  simp_rw [hshift, avg_const]
  rw [avg_re]
  unfold cubeAvg
  simp_rw [boxNorm4_eq_boxNorm4']
  refine ravg_congr fun t => ?_
  unfold boxNorm4' wKer
  congr 1
  rw [avg_prod, avg_prod]
  refine avg_congr fun a => ?_
  rw [avg_prod]
  conv_lhs =>
    arg 1; intro b; rw [avg_prod, ← avg_const_mul]
    arg 1; intro c; rw [← avg_const_mul]
  rw [avg_comm]
  refine avg_congr fun c => ?_
  rw [avg_prod]
  refine avg_congr fun b => ?_
  refine avg_congr fun s => ?_
  ring

/- #### 4.3 Spectral Projection `P_mat` and Ramp Approximations -/

/-- Spectral projection of `A_mat f z` onto eigenvalues strictly greater than `lam`. -/
noncomputable def P_mat {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : Matrix G G ℂ :=
  (A_mat_isHermitian f z).cfc (fun s => if lam < s then (1 : ℝ) else 0)

lemma P_mat_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : (P_mat f lam z).IsHermitian :=
  isHermitian_cfc _ _

lemma P_mat_mul_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : P_mat f lam z * P_mat f lam z = P_mat f lam z := by
  unfold P_mat
  rw [cfc_mul_cfc]
  congr 1; ext s; split_ifs <;> simp

lemma P_mat_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) (h : G) :
    P_mat f lam (z + (h, h)) = shiftMat h * P_mat f lam z * (shiftMat h)ᴴ := by
  unfold P_mat
  have htr := A_mat_translate f z h
  have h1 := cfc_conj_unitary (A_mat_isHermitian f z) (shiftU h)
    (by change (shiftMat h * A_mat f z * (shiftMat h)ᴴ).IsHermitian
        rw [← htr]; exact A_mat_isHermitian f (z + (h, h)))
    (fun s => if lam < s then (1 : ℝ) else 0)
  have heq : (A_mat_isHermitian f (z + (h, h))).cfc (fun s => if lam < s then (1 : ℝ) else 0) =
      (show (shiftMat h * A_mat f z * (shiftMat h)ᴴ).IsHermitian by
        rw [← htr]; exact A_mat_isHermitian f (z + (h, h))).cfc
        (fun s => if lam < s then (1 : ℝ) else 0) := by
    congr!
  rw [heq]; exact h1

lemma P_mat_trace_eq_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    (P_mat f lam z).trace =
      ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℂ) := by
  unfold P_mat Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hcyc : (((A_mat_isHermitian f z).eigenvectorUnitary : Matrix G G ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ (fun s => if lam < s then (1 : ℝ) else 0) ∘
        (A_mat_isHermitian f z).eigenvalues) *
      (star (A_mat_isHermitian f z).eigenvectorUnitary : Matrix G G ℂ)).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ (fun s => if lam < s then (1 : ℝ) else 0) ∘
        (A_mat_isHermitian f z).eigenvalues)).trace := by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hcyc, Matrix.trace_diagonal]
  simp only [Function.comp_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma P_mat_rank_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) :
    ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ) ≤
      lam⁻¹ := by
  have hsum : lam * ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ) ≤
      ∑ i : G, (A_mat_isHermitian f z).eigenvalues i := by
    calc lam * ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i), lam := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i),
            (A_mat_isHermitian f z).eigenvalues i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i :=
          Finset.sum_le_univ_sum_of_nonneg (A_mat_eigenvalues_nonneg f z)
  have h1 := hsum.trans (A_mat_trace_le_one hf z)
  calc ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ)
      = lam⁻¹ * (lam * _) := by field_simp [hlam.ne']
    _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ := mul_one _

lemma P_mat_diag_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i : G) :
    (Fintype.card G : ℝ) * (P_mat f lam z i i).re ≤ lam⁻¹ := by
  have hpsd : ((A_mat_isHermitian f z).cfc
      (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0)).PosSemidef := by
    apply cfc_posSemidef
    intro k
    have hk := A_mat_eigenvalues_nonneg f z k
    split_ifs with hlt
    · have : 1 ≤ lam⁻¹ * (A_mat_isHermitian f z).eigenvalues k := by
        rw [← inv_mul_cancel₀ hlam.ne']
        exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hlam.le)
      linarith
    · nlinarith [inv_nonneg.mpr hlam.le]
  have hmat : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) =
      ((lam⁻¹ : ℝ) : ℂ) • A_mat f z - P_mat f lam z := by
    have hsub : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) +
        P_mat f lam z = ((lam⁻¹ : ℝ) : ℂ) • A_mat f z := by
      unfold P_mat
      rw [cfc_add_cfc]
      have hsimp : (fun s => (lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) +
          if lam < s then (1 : ℝ) else 0) = fun s => lam⁻¹ * s := by ext s; ring
      rw [hsimp]
      have hconst : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s) =
          (A_mat_isHermitian f z).cfc (fun _ => lam⁻¹) * (A_mat_isHermitian f z).cfc id := by
        rw [cfc_mul_cfc]; rfl
      rw [hconst, cfc_id]
      have hc : (A_mat_isHermitian f z).cfc (fun _ => lam⁻¹) = ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix G G ℂ) := by
        unfold Matrix.IsHermitian.cfc
        have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => lam⁻¹) ∘ (A_mat_isHermitian f z).eigenvalues) =
            ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix G G ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [this, map_smul, map_one]
      rw [hc, Matrix.smul_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq hsub
  have hdiag_nn : 0 ≤ ((((lam⁻¹ : ℝ) : ℂ) • A_mat f z - P_mat f lam z) i i).re := by
    rw [← hmat]
    have hq := hpsd.re_dotProduct_nonneg (Pi.single (M := fun _ => ℂ) i (1 : ℂ))
    have hval : star (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ⬝ᵥ
        ((A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) *ᵥ
          Pi.single (M := fun _ => ℂ) i (1 : ℂ)) =
        ((A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0)) i i := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hval] at hq
    exact hq
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, A_mat] at hdiag_nn
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (wKer f (i - i) (z + (i, i))).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_wKer_le_one hf _ _)
  have hP_le : (P_mat f lam z i i).re ≤ lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1) := by
    have : lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * (wKer f (i - i) (z + (i, i))).re) ≤
        lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    have hinvC : (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (i - i) (z + (i, i))).re =
        (Fintype.card G : ℝ)⁻¹ * (wKer f (i - i) (z + (i, i))).re := by
      rw [show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hinvC] at hdiag_nn
    linarith
  calc (Fintype.card G : ℝ) * (P_mat f lam z i i).re
      ≤ (Fintype.card G : ℝ) * (lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1)) :=
        mul_le_mul_of_nonneg_left hP_le hNpos.le
    _ = lam⁻¹ := by field_simp [hNpos.ne']

lemma ravg_P_mat_vVec_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    cubeAvg f - lam ≤ ravg (fun z : G × G => ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2) := by
  have hpt : ∀ z : G × G,
      (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re ≤
      lam + ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2 := by
    intro z
    have hle1 : (A_mat f z).PosSemidef := A_mat_posSemidef f z
    have hev_le : ∀ k : G, (A_mat_isHermitian f z).eigenvalues k ≤ 1 := by
      intro k
      calc (A_mat_isHermitian f z).eigenvalues k
          ≤ ∑ j : G, (A_mat_isHermitian f z).eigenvalues j :=
            Finset.single_le_sum (fun j _ => A_mat_eigenvalues_nonneg f z j) (Finset.mem_univ k)
        _ ≤ 1 := A_mat_trace_le_one hf z
    have hpsd : ((A_mat_isHermitian f z).cfc
        (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s)).PosSemidef := by
      apply cfc_posSemidef; intro k
      have hk1 := hev_le k
      split_ifs with hlt <;> linarith
    have hmat : (A_mat_isHermitian f z).cfc (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s) =
        (lam : ℂ) • (1 : Matrix G G ℂ) + P_mat f lam z - A_mat f z := by
      have h1 : (A_mat_isHermitian f z).cfc (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s) +
          A_mat f z = (lam : ℂ) • (1 : Matrix G G ℂ) + P_mat f lam z := by
        conv_lhs => arg 2; rw [← cfc_id (A_mat_isHermitian f z)]
        rw [cfc_add_cfc]
        have hsimp : (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s + id s) =
            fun s => lam + if lam < s then (1 : ℝ) else 0 := by ext s; simp
        rw [hsimp, ← cfc_add_cfc]
        congr 1
        unfold Matrix.IsHermitian.cfc
        have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => lam) ∘ (A_mat_isHermitian f z).eigenvalues) =
            (lam : ℂ) • (1 : Matrix G G ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [this, map_smul, map_one]
      exact eq_sub_of_add_eq h1
    have hre := hpsd.re_dotProduct_nonneg (vVec f z)
    rw [hmat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul] at hre
    have hv_ip : (star (vVec f z) ⬝ᵥ vVec f z).re = ∑ i : G, ‖vVec f z i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hP_ip : (star (vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z)).re =
        ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2 := by
      have h1 : star (vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z) =
          star (P_mat f lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z) := by
        rw [Matrix.star_mulVec, (P_mat_isHermitian f lam z).eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, P_mat_mul_self]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hv_ip, hP_ip] at hre
    have hv1 := vVec_norm_sq_le_one hf z
    nlinarith
  have havg := ravg_mono hpt
  rw [ravg_vVec_A_mat, ravg_add, ravg_const] at havg
  linarith

/-- Spectral cutoff lemma via finite pigeonhole on `[δ/8, δ/4]`. -/
lemma exists_spectral_cutoff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (Q : ℕ) (hQ : 0 < Q) :
    let v := δ / (16 * (Q : ℝ))
    ∃ lam : ℝ, δ / 8 ≤ lam ∧ lam ≤ δ / 4 ∧
      ravg (fun z : G × G =>
        if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - lam| ≤ v / 2 then (1 : ℝ) else 0) ≤
      16 / (δ * (Q : ℝ)) := by
  classical
  intro v
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  let grid : Fin Q → ℝ := fun k => δ / 8 + (2 * (k.val : ℝ) + 1) * v
  have hgrid_mem : ∀ k : Fin Q, δ / 8 ≤ grid k ∧ grid k ≤ δ / 4 := by
    intro k
    have hk_lt : (k.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast k.isLt
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    constructor
    · dsimp only [grid]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    · dsimp only [grid, v]
      have : (2 * (k.val : ℝ) + 1) * (δ / (16 * (Q : ℝ))) ≤
          (2 * (Q : ℝ)) * (δ / (16 * (Q : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
      have h2 : (2 * (Q : ℝ)) * (δ / (16 * (Q : ℝ))) = δ / 8 := by field_simp [hQpos.ne']; ring
      linarith
  have hdisj : ∀ y : ℝ, ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    by_cases hex : ∃ k : Fin Q, |y - grid k| ≤ v / 2
    · obtain ⟨k0, hk0⟩ := hex
      calc ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0)
          = if |y - grid k0| ≤ v / 2 then 1 else 0 := by
            refine Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun h => absurd (Finset.mem_univ k0) h)
            rw [ite_eq_right]; intro hk
            have hdiff : 2 * v ≤ |grid k - grid k0| := by
              have hne_val : k.val ≠ k0.val := fun h => hne (Fin.ext h)
              have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k0.val : ℝ)| := by
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (k.val : ℝ) + 1 ≤ (k0.val : ℝ) := by exact_mod_cast hlt
                  rw [abs_of_neg (by linarith)]; linarith
                · have : (k0.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
                  rw [abs_of_pos (by linarith)]; linarith
              have hgd : grid k - grid k0 = (2 * v) * ((k.val : ℝ) - (k0.val : ℝ)) := by
                dsimp only [grid]; ring
              rw [hgd, abs_mul, abs_of_pos (by linarith)]
              nlinarith
            have htri : |grid k - grid k0| ≤ |y - grid k| + |y - grid k0| := by
              have : grid k - grid k0 = (y - grid k0) - (y - grid k) := by ring
              rw [this]; linarith [abs_sub (y - grid k0) (y - grid k)]
            linarith
        _ = 1 := ite_eq_left hk0
        _ ≤ 1 := le_rfl
    · push Not at hex
      have : ∀ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) = 0 :=
        fun k => ite_eq_right (not_le.mpr (hex k))
      simp [this]
  have hv_le : v / 2 ≤ δ / 16 := by
    dsimp only [v]
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have : δ / (16 * (Q : ℝ)) ≤ δ / 16 := by
      apply div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
    linarith
  have havg_le : ravg (fun k : Fin Q => ravg (fun z : G × G =>
      if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0)) ≤
      16 / (δ * (Q : ℝ)) := by
    rw [ravg_comm]
    calc ravg (fun z => ravg (fun k : Fin Q =>
            if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0))
        ≤ ravg (fun _ : G × G => 16 / (δ * (Q : ℝ))) := by
          refine ravg_mono fun z => ?_
          unfold ravg; rw [Fintype.card_fin]
          set big := Finset.univ.filter (fun i : G => δ / 16 ≤ (A_mat_isHermitian f z).eigenvalues i)
          have hbig_card : (big.card : ℝ) ≤ 16 / δ := by
            have hsum : (δ / 16) * (big.card : ℝ) ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i := by
              calc (δ / 16) * (big.card : ℝ) = ∑ _i ∈ big, (δ / 16) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                _ ≤ ∑ i ∈ big, (A_mat_isHermitian f z).eigenvalues i :=
                    Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
                _ ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i :=
                    Finset.sum_le_univ_sum_of_nonneg (A_mat_eigenvalues_nonneg f z)
            have h1 := hsum.trans (A_mat_trace_le_one hf z)
            rw [le_div_iff₀ hδ]; linarith
          have hsum_k : ∑ k : Fin Q,
              (if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤
              (big.card : ℝ) := by
            calc ∑ k : Fin Q, (if ∃ i : G, |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                ≤ ∑ k : Fin Q, ∑ i ∈ big,
                    (if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  split_ifs with h
                  · obtain ⟨i0, hi0⟩ := h
                    have hi0_big : i0 ∈ big := by
                      rw [Finset.mem_filter]
                      refine ⟨Finset.mem_univ _, ?_⟩
                      have hgk := (hgrid_mem k).1
                      have hlo := (abs_le.mp hi0).1
                      linarith
                    calc (1 : ℝ) = if |(A_mat_isHermitian f z).eigenvalues i0 - grid k| ≤ v / 2 then 1 else 0 :=
                          (ite_eq_left hi0).symm
                      _ ≤ ∑ i ∈ big, (if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                          Finset.single_le_sum
                            (f := fun i : G => if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                            (fun i _ => by split_ifs <;> norm_num) hi0_big
                  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
              _ = ∑ i ∈ big, ∑ k : Fin Q,
                    (if |(A_mat_isHermitian f z).eigenvalues i - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                  Finset.sum_comm
              _ ≤ ∑ _i ∈ big, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdisj _
              _ = (big.card : ℝ) := by simp
          calc (Q : ℝ)⁻¹ * ∑ k : Fin Q, _
              ≤ (Q : ℝ)⁻¹ * (big.card : ℝ) := mul_le_mul_of_nonneg_left hsum_k (by positivity)
            _ ≤ (Q : ℝ)⁻¹ * (16 / δ) := mul_le_mul_of_nonneg_left hbig_card (by positivity)
            _ = 16 / (δ * (Q : ℝ)) := by ring
      _ = 16 / (δ * (Q : ℝ)) := ravg_const _
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  obtain ⟨k, hk⟩ := exists_of_ravg_le havg_le
  exact ⟨grid k, (hgrid_mem k).1, (hgrid_mem k).2, hk⟩

/- #### 4.4 Smooth Ramp Functions and Finite Matrix Approximation to `N * P_mat` -/

/-- Piecewise-linear ramp from `0` on `(-∞, lam - r0]` to `1` on `[lam + r0, ∞)`. -/
noncomputable def chiRamp (lam r0 s : ℝ) : ℝ :=
  if s ≤ lam - r0 then 0
  else if lam + r0 ≤ s then 1
  else (s - (lam - r0)) / (2 * r0)

noncomputable def psiRamp (lam r0 s : ℝ) : ℝ :=
  if s ≤ lam - r0 then 0 else chiRamp lam r0 s / s

noncomputable def phiRamp (lam r0 s : ℝ) : ℝ :=
  if s ≤ lam - r0 then 0 else chiRamp lam r0 s / s ^ 2

lemma chiRamp_bounds (lam : ℝ) {r0 : ℝ} (hr0 : 0 < r0) (s : ℝ) :
    0 ≤ chiRamp lam r0 s ∧ chiRamp lam r0 s ≤ 1 := by
  unfold chiRamp
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith

lemma chiRamp_eq_max_min {lam r0 : ℝ} (hr0 : 0 < r0) (s : ℝ) :
    chiRamp lam r0 s = max 0 (min 1 ((s - (lam - r0)) / (2 * r0))) := by
  have hr2 : 0 < 2 * r0 := by positivity
  unfold chiRamp
  split_ifs with h1 h2
  · have hle : (s - (lam - r0)) / (2 * r0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr2.le
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  · have hge : 1 ≤ (s - (lam - r0)) / (2 * r0) := (one_le_div hr2).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right zero_le_one]
  · push Not at h1 h2
    have h0 : 0 ≤ (s - (lam - r0)) / (2 * r0) := div_nonneg (by linarith) hr2.le
    have hle1 : (s - (lam - r0)) / (2 * r0) ≤ 1 := (div_le_one hr2).mpr (by linarith)
    rw [min_eq_right hle1, max_eq_right h0]

lemma chiRamp_lip {lam r0 : ℝ} (hr0 : 0 < r0) (x y : ℝ) :
    |chiRamp lam r0 x - chiRamp lam r0 y| ≤ (2 * r0)⁻¹ * |x - y| := by
  have hr2 : 0 < 2 * r0 := by positivity
  rw [chiRamp_eq_max_min hr0 x, chiRamp_eq_max_min hr0 y,
    max_comm (0 : ℝ), max_comm (0 : ℝ), min_comm (1 : ℝ), min_comm (1 : ℝ)]
  have h1 : |max (min ((x - (lam - r0)) / (2 * r0)) (1 : ℝ)) (0 : ℝ) -
      max (min ((y - (lam - r0)) / (2 * r0)) (1 : ℝ)) (0 : ℝ)| ≤
      |min ((x - (lam - r0)) / (2 * r0)) (1 : ℝ) - min ((y - (lam - r0)) / (2 * r0)) (1 : ℝ)| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |min ((x - (lam - r0)) / (2 * r0)) (1 : ℝ) - min ((y - (lam - r0)) / (2 * r0)) (1 : ℝ)| ≤
      |(x - (lam - r0)) / (2 * r0) - (y - (lam - r0)) / (2 * r0)| := by
    have hmin : ∀ p q c : ℝ, |min p c - min q c| ≤ |p - q| := by
      intro p q c
      rcases le_total p c with h1 | h1 <;> rcases le_total q c with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · simp only [min_eq_left h1, min_eq_right h2]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp only [min_eq_right h1, min_eq_left h2]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right h1, min_eq_right h2]
    exact hmin _ _ _
  have h3 : (x - (lam - r0)) / (2 * r0) - (y - (lam - r0)) / (2 * r0) = (2 * r0)⁻¹ * (x - y) := by
    field_simp [hr2.ne']; ring
  rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hr2)] at h2
  exact h1.trans h2

lemma psiRamp_lip {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0) (x y : ℝ) :
    |psiRamp lam r0 x - psiRamp lam r0 y| ≤
      ((2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹) * |x - y| := by
  set a := lam - r0
  set L := (2 * r0 * a)⁻¹ + (a ^ 2)⁻¹
  have hL0 : 0 ≤ L := by positivity
  have hstep : ∀ u v : ℝ, u ≤ v → |psiRamp lam r0 u - psiRamp lam r0 v| ≤ L * (v - u) := by
    intro u v huv
    by_cases hv : v ≤ lam - r0
    · have hu : u ≤ lam - r0 := huv.trans hv
      simp only [psiRamp, ite_eq_left hu, ite_eq_left hv, sub_self, abs_zero]
      exact mul_nonneg hL0 (by linarith)
    · push Not at hv
      by_cases hu : u ≤ lam - r0
      · simp only [psiRamp, ite_eq_left hu, ite_eq_right (not_le.mpr hv), zero_sub, abs_neg]
        have hcb := chiRamp_bounds lam hr0 v
        have hca : chiRamp lam r0 a = 0 := by simp [chiRamp, a]
        have hclip := chiRamp_lip (lam := lam) hr0 v a
        rw [hca, sub_zero, abs_of_nonneg hcb.1, abs_of_pos (by linarith : 0 < v - a)] at hclip
        rw [abs_of_nonneg (div_nonneg hcb.1 (by linarith))]
        calc chiRamp lam r0 v / v
            ≤ chiRamp lam r0 v / a := div_le_div_of_nonneg_left hcb.1 hlo hv.le
          _ ≤ ((2 * r0)⁻¹ * (v - a)) / a := div_le_div_of_nonneg_right hclip hlo.le
          _ = (2 * r0 * a)⁻¹ * (v - a) := by field_simp [hr0.ne', hlo.ne']
          _ ≤ L * (v - a) := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith [show (0 : ℝ) ≤ (a ^ 2)⁻¹ by positivity]) (by linarith)
          _ ≤ L * (v - u) := mul_le_mul_of_nonneg_left (by linarith) hL0
      · push Not at hu
        simp only [psiRamp, ite_eq_right (not_le.mpr hu), ite_eq_right (not_le.mpr hv)]
        have hu0 : 0 < u := lt_trans hlo hu
        have hv0 : 0 < v := lt_trans hlo hv
        have hdiff : chiRamp lam r0 u / u - chiRamp lam r0 v / v =
            (chiRamp lam r0 u - chiRamp lam r0 v) / u + chiRamp lam r0 v * (v - u) / (u * v) := by
          field_simp [hu0.ne', hv0.ne']; ring
        rw [hdiff]
        have hcb := chiRamp_bounds lam hr0 v
        have hclip := chiRamp_lip (lam := lam) hr0 u v
        rw [abs_sub_comm u v, abs_of_nonneg (by linarith : 0 ≤ v - u)] at hclip
        calc |(chiRamp lam r0 u - chiRamp lam r0 v) / u + chiRamp lam r0 v * (v - u) / (u * v)|
            ≤ |(chiRamp lam r0 u - chiRamp lam r0 v) / u| + |chiRamp lam r0 v * (v - u) / (u * v)| :=
              abs_add_le _ _
          _ = |chiRamp lam r0 u - chiRamp lam r0 v| / u + chiRamp lam r0 v * (v - u) / (u * v) := by
              rw [abs_div, abs_of_pos hu0, abs_of_nonneg (div_nonneg (mul_nonneg hcb.1 (by linarith)) (mul_pos hu0 hv0).le)]
          _ ≤ ((2 * r0)⁻¹ * (v - u)) / a + (1 * (v - u)) / (a ^ 2) := by
              have h1 : |chiRamp lam r0 u - chiRamp lam r0 v| / u ≤ ((2 * r0)⁻¹ * (v - u)) / a :=
                (div_le_div_of_nonneg_right hclip hu0.le).trans
                  (div_le_div_of_nonneg_left (by positivity) hlo hu.le)
              have h2 : chiRamp lam r0 v * (v - u) / (u * v) ≤ (1 * (v - u)) / (a ^ 2) := by
                have hnum : chiRamp lam r0 v * (v - u) ≤ 1 * (v - u) :=
                  mul_le_mul_of_nonneg_right hcb.2 (by linarith)
                have hden : a ^ 2 ≤ u * v := by nlinarith
                exact (div_le_div_of_nonneg_right hnum (mul_pos hu0 hv0).le).trans
                  (div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hlo) hden)
              linarith
          _ = L * (v - u) := by dsimp only [L]; field_simp [hr0.ne', hlo.ne']
  rcases le_total x y with hxy | hyx
  · rw [show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    exact hstep x y hxy
  · rw [abs_sub_comm (psiRamp lam r0 x), show |x - y| = x - y by exact abs_of_nonneg (by linarith)]
    exact hstep y x hyx

lemma phiRamp_lip {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0) (x y : ℝ) :
    |phiRamp lam r0 x - phiRamp lam r0 y| ≤
      ((2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹) * |x - y| := by
  set a := lam - r0
  set L := (2 * r0 * a ^ 2)⁻¹ + 2 * (a ^ 3)⁻¹
  have hL0 : 0 ≤ L := by positivity
  have hstep : ∀ u v : ℝ, u ≤ v → |phiRamp lam r0 u - phiRamp lam r0 v| ≤ L * (v - u) := by
    intro u v huv
    by_cases hv : v ≤ lam - r0
    · have hu : u ≤ lam - r0 := huv.trans hv
      simp only [phiRamp, ite_eq_left hu, ite_eq_left hv, sub_self, abs_zero]
      exact mul_nonneg hL0 (by linarith)
    · push Not at hv
      by_cases hu : u ≤ lam - r0
      · simp only [phiRamp, ite_eq_left hu, ite_eq_right (not_le.mpr hv), zero_sub, abs_neg]
        have hcb := chiRamp_bounds lam hr0 v
        have hca : chiRamp lam r0 a = 0 := by simp [chiRamp, a]
        have hclip := chiRamp_lip (lam := lam) hr0 v a
        rw [hca, sub_zero, abs_of_nonneg hcb.1, abs_of_pos (by linarith : 0 < v - a)] at hclip
        rw [abs_of_nonneg (div_nonneg hcb.1 (sq_nonneg v))]
        calc chiRamp lam r0 v / v ^ 2
            ≤ chiRamp lam r0 v / a ^ 2 := div_le_div_of_nonneg_left hcb.1 (sq_pos_of_pos hlo) (by nlinarith)
          _ ≤ ((2 * r0)⁻¹ * (v - a)) / a ^ 2 := div_le_div_of_nonneg_right hclip (sq_nonneg a)
          _ = (2 * r0 * a ^ 2)⁻¹ * (v - a) := by field_simp [hr0.ne', hlo.ne']
          _ ≤ L * (v - a) := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith [show (0 : ℝ) ≤ 2 * (a ^ 3)⁻¹ by positivity]) (by linarith)
          _ ≤ L * (v - u) := mul_le_mul_of_nonneg_left (by linarith) hL0
      · push Not at hu
        simp only [phiRamp, ite_eq_right (not_le.mpr hu), ite_eq_right (not_le.mpr hv)]
        have hu0 : 0 < u := lt_trans hlo hu
        have hv0 : 0 < v := lt_trans hlo hv
        have hdiff : chiRamp lam r0 u / u ^ 2 - chiRamp lam r0 v / v ^ 2 =
            (chiRamp lam r0 u - chiRamp lam r0 v) / u ^ 2 +
            chiRamp lam r0 v * (v - u) * (v + u) / (u ^ 2 * v ^ 2) := by
          field_simp [hu0.ne', hv0.ne']; ring
        rw [hdiff]
        have hcb := chiRamp_bounds lam hr0 v
        have hclip := chiRamp_lip (lam := lam) hr0 u v
        rw [abs_sub_comm u v, abs_of_nonneg (by linarith : 0 ≤ v - u)] at hclip
        have hfrac : (v + u) / (u ^ 2 * v ^ 2) ≤ 2 / a ^ 3 := by
          have hau2 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hlo.le hu.le 2
          have hav2 : a ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hlo.le hv.le 2
          have h1 : 1 / (u ^ 2 * v) ≤ 1 / a ^ 3 :=
            div_le_div_of_nonneg_left zero_le_one (pow_pos hlo 3)
              (by calc a ^ 3 = a ^ 2 * a := by ring
                    _ ≤ u ^ 2 * v := mul_le_mul hau2 hv.le hlo.le (sq_nonneg u))
          have h2 : 1 / (u * v ^ 2) ≤ 1 / a ^ 3 :=
            div_le_div_of_nonneg_left zero_le_one (pow_pos hlo 3)
              (by calc a ^ 3 = a * a ^ 2 := by ring
                    _ ≤ u * v ^ 2 := mul_le_mul hu.le hav2 (sq_nonneg a) hu0.le)
          have hsplit : (v + u) / (u ^ 2 * v ^ 2) = 1 / (u ^ 2 * v) + 1 / (u * v ^ 2) := by
            field_simp [hu0.ne', hv0.ne']
          calc (v + u) / (u ^ 2 * v ^ 2) = 1 / (u ^ 2 * v) + 1 / (u * v ^ 2) := hsplit
            _ ≤ 1 / a ^ 3 + 1 / a ^ 3 := add_le_add h1 h2
            _ = 2 / a ^ 3 := by ring
        calc |(chiRamp lam r0 u - chiRamp lam r0 v) / u ^ 2 +
                chiRamp lam r0 v * (v - u) * (v + u) / (u ^ 2 * v ^ 2)|
            ≤ |(chiRamp lam r0 u - chiRamp lam r0 v) / u ^ 2| +
              |chiRamp lam r0 v * (v - u) * (v + u) / (u ^ 2 * v ^ 2)| := abs_add_le _ _
          _ = |chiRamp lam r0 u - chiRamp lam r0 v| / u ^ 2 +
              chiRamp lam r0 v * (v - u) * ((v + u) / (u ^ 2 * v ^ 2)) := by
              rw [abs_div, abs_of_pos (sq_pos_of_pos hu0),
                abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hcb.1 (by linarith)) (by linarith)) (by positivity)),
                mul_div_assoc]
          _ ≤ ((2 * r0)⁻¹ * (v - u)) / a ^ 2 + (1 * (v - u)) * (2 / a ^ 3) := by
              have h1 : |chiRamp lam r0 u - chiRamp lam r0 v| / u ^ 2 ≤ ((2 * r0)⁻¹ * (v - u)) / a ^ 2 :=
                (div_le_div_of_nonneg_right hclip (sq_nonneg u)).trans
                  (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlo) (pow_le_pow_left₀ hlo.le hu.le 2))
              have h2 : chiRamp lam r0 v * (v - u) * ((v + u) / (u ^ 2 * v ^ 2)) ≤
                  (1 * (v - u)) * (2 / a ^ 3) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcb.2 (by linarith)) hfrac
                  (div_nonneg (by linarith) (by positivity)) (by linarith)
              linarith
          _ = L * (v - u) := by dsimp only [L]; field_simp [hr0.ne', hlo.ne']
  rcases le_total x y with hxy | hyx
  · rw [show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    exact hstep x y hxy
  · rw [abs_sub_comm (phiRamp lam r0 x), show |x - y| = x - y by exact abs_of_nonneg (by linarith)]
    exact hstep y x hyx

lemma chiRamp_eq_mul_psiRamp {lam r0 : ℝ} (hlo : 0 < lam - r0) (s : ℝ) :
    chiRamp lam r0 s = s * psiRamp lam r0 s := by
  unfold psiRamp
  split_ifs with h
  · simp [chiRamp, h]
  · push Not at h
    have hs : s ≠ 0 := (lt_trans hlo h).ne'
    field_simp [hs]

lemma psiRamp_eq_mul_phiRamp {lam r0 : ℝ} (hlo : 0 < lam - r0) (s : ℝ) :
    psiRamp lam r0 s = s * phiRamp lam r0 s := by
  unfold psiRamp phiRamp
  split_ifs with h
  · simp
  · push Not at h
    have hs : s ≠ 0 := (lt_trans hlo h).ne'
    field_simp [hs]

/-- Finite `M × M` matrix `D_samp` of sampled kernel entries (Equation (110)). -/
noncomputable def D_samp {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) : Matrix (Fin M) (Fin M) ℂ :=
  fun ℓ ℓ' => ((M : ℝ)⁻¹ : ℂ) * wKer f (ns ℓ' - ns ℓ) (z + (ns ℓ, ns ℓ))

/-- Sampled column vector `a_samp` for index `i : G` (Equation (110)). -/
noncomputable def a_samp {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) (i : G) : Fin M → ℂ :=
  fun ℓ => ((Real.sqrt (M : ℝ))⁻¹ : ℝ) * wKer f (i - ns ℓ) (z + (ns ℓ, ns ℓ))

/-- Matrix `T_samp : Matrix (G × G) (Fin M) ℂ` whose `T_sampᴴ * T_samp = D_samp`. -/
noncomputable def T_samp {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ}
    (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) : Matrix (G × G) (Fin M) ℂ :=
  fun p ℓ => ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) * xiVec f z (ns ℓ) p

lemma D_samp_eq_T_conjTranspose_mul_T {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) :
    D_samp f ns z = (T_samp f ns z)ᴴ * T_samp f ns z := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext ℓ ℓ'
  rw [D_samp, wKer_eq_avg_xiVec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, T_samp, avg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
  have hfac : ∀ p : G × G,
      (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
      ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * xiVec f z (ns ℓ') p) =
      (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z (ns ℓ') p) := by
    intro p
    have hsq : ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (M : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hMpos.le]
      field_simp [hMpos.ne', hNpos.ne']
    have hsqC : ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
          ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * xiVec f z (ns ℓ') p)
        = ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z (ns ℓ') p) := by ring
      _ = _ := by rw [hsqC]
  simp_rw [hfac, ← Finset.mul_sum]
  push_cast; ring

lemma D_samp_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (z : G × G) :
    (D_samp f ns z).IsHermitian := by
  rw [D_samp_eq_T_conjTranspose_mul_T hM]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian

/-- Finite matrix approximation `(110)` to the rescaled projection entry `|G| * P_mat f lam z i j`. -/
noncomputable def approxPEntry {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (lam r0 : ℝ)
    (z : G × G) (i j : G) : ℂ :=
  star (a_samp f ns z i) ⬝ᵥ ((D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) *ᵥ a_samp f ns z j)

/-- Bilinear operator-norm bound `‖star u ⬝ᵥ (X *ᵥ v)‖ ≤ ‖u‖₂ * opNormM X * ‖v‖₂`. -/
lemma norm_star_dotProduct_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (u : m → ℂ) (X : Matrix m n ℂ) (v : n → ℂ) :
    ‖star u ⬝ᵥ (X *ᵥ v)‖ ≤ ‖WithLp.toLp 2 u‖ * opNormM X * ‖WithLp.toLp 2 v‖ := by
  have hin : star u ⬝ᵥ (X *ᵥ v) = inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 (X *ᵥ v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hin]
  calc ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 (X *ᵥ v))‖
      ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (X *ᵥ v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 u‖ * (opNormM X * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le X _) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 u‖ * opNormM X * ‖WithLp.toLp 2 v‖ := by ring

/-- Existence of `M` sample indices `ns` whose finite kernel formula approximates `|G| * P_mat`
uniformly in `(i, j)` off the spectral gap bad set (Equations (108)–(110)). -/
lemma exists_kernel_sample_approx {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0) {M : ℕ} (hM : 0 < M) :
    let Lψ := (2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹
    ∃ ns : Fin M → G,
      ravg (fun z : G × G =>
        frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)) ≤ (M : ℝ)⁻¹ ∧
      ∀ z : G × G, (∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0) →
        ∀ i j : G,
          ‖(Fintype.card G : ℂ) * P_mat f lam z i j - approxPEntry hM f ns lam r0 z i j‖ ≤
            Lψ * frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) := by
  intro Lψ
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Write `B_mat z * (B_mat z)ᴴ = avg_{i : G} Y_i(z)` where `Y_i(z)` has `frobSq ≤ 1`.
  let Y : G → (G × G) → Matrix (G × G) (G × G) ℂ := fun i z p q =>
    (((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z i p * star (xiVec f z i q))
  have hY_frob : ∀ i z, frobSq (Y i z) ≤ 1 := by
    intro i z
    unfold frobSq Y
    have hpt : ∀ p q : G × G,
        ‖(((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z i p * star (xiVec f z i q))‖ ^ 2 ≤
        ((Fintype.card G : ℝ) ^ 2)⁻¹ ^ 2 := by
      intro p q
      rw [norm_mul, norm_mul, norm_star]
      have h1 : ‖xiVec f z i p‖ * ‖xiVec f z i q‖ ≤ 1 :=
        mul_le_one_of_le_one (norm_xiVec_le_one hf _ _ _) (norm_nonneg _) (norm_xiVec_le_one hf _ _ _)
      have h1sq : (‖xiVec f z i p‖ * ‖xiVec f z i q‖) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (norm_nonneg (xiVec f z i p)) (norm_nonneg (xiVec f z i q))]
      have h2 : ‖(((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
        rw [show (((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) = ((((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2, mul_pow]
      nlinarith [sq_nonneg ((Fintype.card G : ℝ) ^ 2)⁻¹]
    calc ∑ p : G × G, ∑ q : G × G, ‖Y i z p q‖ ^ 2
        ≤ ∑ _p : G × G, ∑ _q : G × G, ((Fintype.card G : ℝ) ^ 2)⁻¹ ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpt p q
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
            Nat.cast_mul]
          field_simp [hNpos.ne']
  have hY_avg : ravg (fun i : G => ravg (fun z : G × G => frobSq (Y i z))) ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow]
    exact (ravg_mono fun i => (ravg_mono fun z => hY_frob i z).trans (ravg_const 1).le).trans
      (ravg_const 1).le
  obtain ⟨ns, hns⟩ := hilbert_sample_matrix Y zero_lt_one hY_avg hM
  have hK_eq : ∀ z, Matrix.of (fun p q => avg (fun i => Y i z p q)) = B_mat f z * (B_mat f z)ᴴ := by
    intro z; ext p q
    simp only [Matrix.of_apply, avg, Y, Matrix.mul_apply, Matrix.conjTranspose_apply, B_mat,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hNpos.le]; field_simp [hNpos.ne']
    have hsqC : ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsq
    calc ((Fintype.card G : ℂ))⁻¹ * ((((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z i p * (starRingEnd ℂ) (xiVec f z i q)))
        = (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            (xiVec f z i p * (starRingEnd ℂ) (xiVec f z i q)) := by push_cast; ring
      _ = ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
            (xiVec f z i p * (starRingEnd ℂ) (xiVec f z i q)) := by rw [hsqC]
      _ = _ := by ring
  have hK'_eq : ∀ z, (M : ℂ)⁻¹ • (∑ j : Fin M, Y (ns j) z) = T_samp f ns z * (T_samp f ns z)ᴴ := by
    intro z; ext p q
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, T_samp, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hsq : ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (M : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hMpos.le]; field_simp [hMpos.ne', hNpos.ne']
    have hsqC : ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsq
    calc (M : ℂ)⁻¹ * ((((Fintype.card G : ℝ) ^ 2)⁻¹ : ℂ) * (xiVec f z (ns ℓ) p * (starRingEnd ℂ) (xiVec f z (ns ℓ) q)))
        = (((M : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            (xiVec f z (ns ℓ) p * (starRingEnd ℂ) (xiVec f z (ns ℓ) q)) := by push_cast; ring
      _ = ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
            (xiVec f z (ns ℓ) p * (starRingEnd ℂ) (xiVec f z (ns ℓ) q)) := by rw [hsqC]
      _ = _ := by ring
  refine ⟨ns, ?_, ?_⟩
  · have heq : ∀ z, frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) =
        frobSq ((M : ℂ)⁻¹ • (∑ j : Fin M, Y (ns j) z) - Matrix.of (fun p q => avg (fun i => Y i z p q))) := by
      intro z
      rw [hK_eq z, hK'_eq z]
      have : B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ =
          -(T_samp f ns z * (T_samp f ns z)ᴴ - B_mat f z * (B_mat f z)ᴴ) := by abel
      rw [this]; unfold frobSq; simp only [Matrix.neg_apply, norm_neg]
    simp_rw [heq]; simpa using hns
  · intro z hgap i j
    -- Off the gap bad set, `P_mat f lam z = (A_mat_isHermitian f z).cfc (chiRamp lam r0)`.
    have hP_chi : P_mat f lam z = (A_mat_isHermitian f z).cfc (chiRamp lam r0) := by
      apply cfc_congr_on_spec
      intro k
      have hk := hgap k
      unfold chiRamp
      by_cases hlt : lam < (A_mat_isHermitian f z).eigenvalues k
      · have hgt : lam + r0 ≤ (A_mat_isHermitian f z).eigenvalues k := by
          rw [abs_of_pos (by linarith)] at hk; linarith
        have hnot : ¬ (A_mat_isHermitian f z).eigenvalues k ≤ lam - r0 := by linarith
        simp [hlt, hgt, hnot]
      · have hle : (A_mat_isHermitian f z).eigenvalues k ≤ lam - r0 := by
          rw [abs_of_nonpos (by linarith)] at hk; linarith
        simp [hlt, hle]
    let Kz := B_mat f z * (B_mat f z)ᴴ
    let Kz' := T_samp f ns z * (T_samp f ns z)ᴴ
    have hKz : Kz.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose (B_mat f z)).isHermitian
    have hKz' : Kz'.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose (T_samp f ns z)).isHermitian
    have hA_B : A_mat f z = (B_mat f z)ᴴ * B_mat f z := A_mat_eq_B_conjTranspose_mul_B f z
    have hchi_K : (A_mat_isHermitian f z).cfc (chiRamp lam r0) =
        (B_mat f z)ᴴ * hKz.cfc (psiRamp lam r0) * B_mat f z := by
      have hfn : chiRamp lam r0 = fun s => s * psiRamp lam r0 s := by
        ext s; exact chiRamp_eq_mul_psiRamp hlo s
      rw [hfn]
      have h1 := cfc_conjTranspose_mul_self (B_mat f z) (psiRamp lam r0)
        (by rw [← hA_B]; exact A_mat_isHermitian f z) hKz
      have heq : (A_mat_isHermitian f z).cfc (fun s => s * psiRamp lam r0 s) =
          (show ((B_mat f z)ᴴ * B_mat f z).IsHermitian by rw [← hA_B]; exact A_mat_isHermitian f z).cfc
            (fun s => s * psiRamp lam r0 s) := by congr!
      rw [heq]; exact h1
    have hpsi_K' : hKz'.cfc (psiRamp lam r0) =
        T_samp f ns z * (D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) * (T_samp f ns z)ᴴ := by
      have hfn : psiRamp lam r0 = fun s => s * phiRamp lam r0 s := by
        ext s; exact psiRamp_eq_mul_phiRamp hlo s
      rw [hfn]
      have hD_T := D_samp_eq_T_conjTranspose_mul_T hM f ns z
      have h1 := cfc_mul_conjTranspose_self (T_samp f ns z) (phiRamp lam r0) hKz'
        (by rw [← hD_T]; exact D_samp_isHermitian hM f ns z)
      have heq : (D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) =
          (show ((T_samp f ns z)ᴴ * T_samp f ns z).IsHermitian by
            rw [← hD_T]; exact D_samp_isHermitian hM f ns z).cfc (phiRamp lam r0) := by congr!
      rw [heq]; exact h1
    -- Define normalized vectors `xi_i_n = |G|⁻¹ • xiVec f z i` of Euclidean norm `≤ 1`.
    let xN : G → (G × G) → ℂ := fun k p => ((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p
    have hxN_norm : ∀ k : G, ‖WithLp.toLp 2 (xN k)‖ ≤ 1 := by
      intro k
      have hsq : ‖WithLp.toLp 2 (xN k)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ p : G × G, ‖((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p‖ ^ 2 ≤ 1
        calc ∑ p : G × G, ‖((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p‖ ^ 2
            ≤ ∑ _p : G × G, ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [norm_mul, show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
              have h1 := norm_xiVec_le_one hf z k p
              have h1sq : ‖xiVec f z k p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (xiVec f z k p)]
              nlinarith [sq_nonneg (Fintype.card G : ℝ)⁻¹]
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
              field_simp [hNpos.ne']
      nlinarith [norm_nonneg (WithLp.toLp 2 (xN k))]
    have hT_xN : ∀ k : G, (T_samp f ns z)ᴴ *ᵥ xN k = a_samp f ns z k := by
      intro k; ext ℓ
      rw [Matrix.mulVec, dotProduct, a_samp, wKer_eq_avg_xiVec]
      simp only [Matrix.conjTranspose_apply, T_samp, xN, avg, star_mul', Complex.star_def,
        Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
      have hpt : ∀ p : G × G,
          (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p) =
          (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * ((((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℂ) *
            ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z k p)) := by
        intro p
        have hsc : (Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ)⁻¹ =
            (Real.sqrt (M : ℝ))⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
          field_simp [hMpos.ne', hNpos.ne']
        have hscC : ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) * ((Fintype.card G : ℝ)⁻¹ : ℂ) =
            ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)) * (((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℂ) := by
          exact_mod_cast hsc
        calc (((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xiVec f z (ns ℓ) p) *
              (((Fintype.card G : ℝ)⁻¹ : ℂ) * xiVec f z k p)
            = ((((Real.sqrt (M : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * ((Fintype.card G : ℝ)⁻¹ : ℂ)) *
              ((starRingEnd ℂ) (xiVec f z (ns ℓ) p) * xiVec f z k p) := by ring
          _ = _ := by rw [hscC]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      push_cast; ring
    have hP_ip : (Fintype.card G : ℂ) * P_mat f lam z i j =
        star (xN i) ⬝ᵥ (hKz.cfc (psiRamp lam r0) *ᵥ xN j) := by
      rw [hP_chi, hchi_K]
      have hcol : ∀ k p, B_mat f z p k = ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) * xN k p := by
        intro k p; simp only [B_mat, xN]
        have : (Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ =
            (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ)⁻¹ := mul_inv _ _
        rw [this]; push_cast; ring
      simp_rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hcol i p, hcol j q, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (Fintype.card G : ℝ) * ((Real.sqrt (Fintype.card G : ℝ))⁻¹ *
          (Real.sqrt (Fintype.card G : ℝ))⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
      have hsqC : (Fintype.card G : ℂ) * ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) = 1 := by exact_mod_cast hsq
      calc (Fintype.card G : ℂ) *
            (((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (xN i p)) *
              hKz.cfc (psiRamp lam r0) p q *
              ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * xN j q))
          = ((Fintype.card G : ℂ) * ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ))) *
            ((starRingEnd ℂ) (xN i p) * (hKz.cfc (psiRamp lam r0) p q * xN j q)) := by ring
        _ = (starRingEnd ℂ) (xN i p) * (hKz.cfc (psiRamp lam r0) p q * xN j q) := by rw [hsqC, one_mul]
    have hA_ip : approxPEntry hM f ns lam r0 z i j =
        star (xN i) ⬝ᵥ (hKz'.cfc (psiRamp lam r0) *ᵥ xN j) := by
      unfold approxPEntry
      rw [hpsi_K', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT_xN j, ← hT_xN i,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [hP_ip, hA_ip, ← dotProduct_sub, ← Matrix.sub_mulVec]
    set D_psi : Matrix (G × G) (G × G) ℂ := hKz.cfc (psiRamp lam r0) - hKz'.cfc (psiRamp lam r0)
    have hcs : ‖star (xN i) ⬝ᵥ (D_psi *ᵥ xN j)‖ ≤ opNormM D_psi := by
      have h1 := norm_star_dotProduct_mulVec_le (xN i) D_psi (xN j)
      calc ‖star (xN i) ⬝ᵥ (D_psi *ᵥ xN j)‖
          ≤ ‖WithLp.toLp 2 (xN i)‖ * opNormM D_psi * ‖WithLp.toLp 2 (xN j)‖ := h1
        _ ≤ 1 * opNormM D_psi * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hxN_norm i) (opNormM_nonneg _))
              (hxN_norm j) (norm_nonneg _) (mul_nonneg zero_le_one (opNormM_nonneg _))
        _ = opNormM D_psi := by ring
    have hLψ0 : 0 ≤ Lψ := by dsimp only [Lψ]; positivity
    have hlip := frobSq_cfc_sub_le hKz hKz' hLψ0 (psiRamp_lip hr0 hlo)
    have hfrob : frobNorm D_psi ≤ Lψ * frobNorm (Kz - Kz') := by
      rw [frobNorm, frobNorm, ← Real.sqrt_sq hLψ0, ← Real.sqrt_mul (sq_nonneg Lψ)]
      exact Real.sqrt_le_sqrt hlip
    exact hcs.trans ((opNormM_le_frobNorm _).trans hfrob)

/-- Sensitivity of `approxPEntry` to perturbing the underlying `wKer` values (using Hermitian
symmetrization of the perturbed `M × M` matrix `D'`). -/
noncomputable def approxPEntryRaw {M : ℕ}
    (D : Matrix (Fin M) (Fin M) ℂ) (ai aj : Fin M → ℂ) (lam r0 : ℝ) : ℂ :=
  let DH := ((1 / 2 : ℝ) : ℂ) • (D + Dᴴ)
  have hDH : DH.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  star ai ⬝ᵥ (hDH.cfc (phiRamp lam r0) *ᵥ aj)

lemma approxPEntryRaw_eq_approxPEntry {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {M : ℕ} (hM : 0 < M) (f : G × G → ℂ) (ns : Fin M → G) (lam r0 : ℝ) (z : G × G) (i j : G) :
    approxPEntryRaw (D_samp f ns z) (a_samp f ns z i) (a_samp f ns z j) lam r0 =
    approxPEntry hM f ns lam r0 z i j := by
  unfold approxPEntryRaw approxPEntry
  have hH := D_samp_isHermitian hM f ns z
  have hDH : ((1 / 2 : ℝ) : ℂ) • (D_samp f ns z + (D_samp f ns z)ᴴ) = D_samp f ns z := by
    rw [hH.eq]; ext a b; simp; ring
  congr!

lemma norm_approxPEntryRaw_sub_le {M : ℕ} (hM : 0 < M)
    {lam r0 : ℝ} (hr0 : 0 < r0) (hlo : 0 < lam - r0)
    (D D' : Matrix (Fin M) (Fin M) ℂ) (hD : D.IsHermitian)
    (ai ai' aj aj' : Fin M → ℂ)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hai : ∀ ℓ, ‖ai ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹)
    (haj : ∀ ℓ, ‖aj ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹)
    (hDD' : ∀ ℓ ℓ', ‖D' ℓ ℓ' - D ℓ ℓ'‖ ≤ (M : ℝ)⁻¹ * ε)
    (hai' : ∀ ℓ, ‖ai' ℓ - ai ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε)
    (haj' : ∀ ℓ, ‖aj' ℓ - aj ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε) :
    let Lϕ := (2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹
    let Mϕ := ((lam - r0) ^ 2)⁻¹
    ‖approxPEntryRaw D' ai' aj' lam r0 - approxPEntryRaw D ai aj lam r0‖ ≤
      (Lϕ + Mϕ * (2 + ε)) * ε := by
  intro Lϕ Mϕ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let DH' : Matrix (Fin M) (Fin M) ℂ := ((1 / 2 : ℝ) : ℂ) • (D' + D'ᴴ)
  have hDH' : DH'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hDH_eq : ((1 / 2 : ℝ) : ℂ) • (D + Dᴴ) = D := by
    rw [hD.eq]; ext a b; simp; ring
  have h1 : approxPEntryRaw D ai aj lam r0 = star ai ⬝ᵥ (hD.cfc (phiRamp lam r0) *ᵥ aj) := by
    unfold approxPEntryRaw; congr!
  have h2 : approxPEntryRaw D' ai' aj' lam r0 = star ai' ⬝ᵥ (hDH'.cfc (phiRamp lam r0) *ᵥ aj') := rfl
  rw [h1, h2]
  have hvec_norm : ∀ (v : Fin M → ℂ) (c : ℝ), 0 ≤ c → (∀ ℓ, ‖v ℓ‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * c) →
      ‖WithLp.toLp 2 v‖ ≤ c := by
    intro v c hc hv
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ ℓ : Fin M, ‖v ℓ‖ ^ 2
          ≤ ∑ _ℓ : Fin M, (M : ℝ)⁻¹ * c ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            have := hv ℓ
            have hinv : ((Real.sqrt (M : ℝ))⁻¹ * c) ^ 2 = (M : ℝ)⁻¹ * c ^ 2 := by
              rw [mul_pow, inv_pow, Real.sq_sqrt hMpos.le]
            rw [← hinv]; nlinarith [norm_nonneg (v ℓ)]
        _ = c ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hni : ‖WithLp.toLp 2 ai‖ ≤ 1 := hvec_norm ai 1 zero_le_one (fun ℓ => by simpa using hai ℓ)
  have hnj : ‖WithLp.toLp 2 aj‖ ≤ 1 := hvec_norm aj 1 zero_le_one (fun ℓ => by simpa using haj ℓ)
  have hndi : ‖WithLp.toLp 2 (ai' - ai)‖ ≤ ε := hvec_norm (ai' - ai) ε hε0 hai'
  have hndj : ‖WithLp.toLp 2 (aj' - aj)‖ ≤ ε := hvec_norm (aj' - aj) ε hε0 haj'
  have hni' : ‖WithLp.toLp 2 ai'‖ ≤ 1 + ε := by
    have : WithLp.toLp 2 ai' = WithLp.toLp 2 ai + WithLp.toLp 2 (ai' - ai) := by
      ext ℓ; simp
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have hfrob_D : frobNorm (DH' - D) ≤ ε := by
    have hsq : frobSq (DH' - D) ≤ ε ^ 2 := by
      unfold frobSq
      calc ∑ ℓ : Fin M, ∑ ℓ' : Fin M, ‖(DH' - D) ℓ ℓ'‖ ^ 2
          ≤ ∑ _ℓ : Fin M, ∑ _ℓ' : Fin M, ((M : ℝ)⁻¹ * ε) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun ℓ' _ => ?_
            have hent : (DH' - D) ℓ ℓ' = ((1 / 2 : ℝ) : ℂ) * ((D' ℓ ℓ' - D ℓ ℓ') + star (D' ℓ' ℓ - D ℓ' ℓ)) := by
              have hDsym : star (D ℓ' ℓ) = D ℓ ℓ' := by
                have := congr_fun (congr_fun hD.eq ℓ) ℓ'
                simpa [Matrix.conjTranspose_apply] using this
              simp only [DH', Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
                Matrix.conjTranspose_apply, smul_eq_mul, star_sub, hDsym]
              push_cast; ring
            have hn : ‖(DH' - D) ℓ ℓ'‖ ≤ (M : ℝ)⁻¹ * ε := by
              rw [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              have hstar_le : ‖star (D' ℓ' ℓ - D ℓ' ℓ)‖ ≤ (M : ℝ)⁻¹ * ε := by
                rw [norm_star]; exact hDD' ℓ' ℓ
              have htri := (norm_add_le _ _).trans (add_le_add (hDD' ℓ ℓ') hstar_le)
              linarith
            nlinarith [norm_nonneg ((DH' - D) ℓ ℓ'), show (0 : ℝ) ≤ (M : ℝ)⁻¹ * ε by positivity]
        _ = ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
    rw [frobNorm, ← Real.sqrt_sq hε0]; exact Real.sqrt_le_sqrt hsq
  have hop_diff : opNormM (hDH'.cfc (phiRamp lam r0) - hD.cfc (phiRamp lam r0)) ≤ Lϕ * ε := by
    have hLϕ0 : 0 ≤ Lϕ := by dsimp only [Lϕ]; positivity
    have h1 := frobSq_cfc_sub_le hDH' hD hLϕ0 (phiRamp_lip hr0 hlo)
    have hfrob : frobNorm (hDH'.cfc (phiRamp lam r0) - hD.cfc (phiRamp lam r0)) ≤ Lϕ * frobNorm (DH' - D) := by
      rw [frobNorm, frobNorm, ← Real.sqrt_sq hLϕ0, ← Real.sqrt_mul (sq_nonneg Lϕ)]
      exact Real.sqrt_le_sqrt h1
    exact (opNormM_le_frobNorm _).trans (hfrob.trans (mul_le_mul_of_nonneg_left hfrob_D hLϕ0))
  have hop_D' : opNormM (hDH'.cfc (phiRamp lam r0)) ≤ Mϕ := by
    apply opNormM_cfc_le hDH' (phiRamp lam r0) (by dsimp only [Mϕ]; positivity)
    intro k
    unfold phiRamp
    split_ifs with h
    · rw [abs_zero]; dsimp only [Mϕ]; positivity
    · push Not at h
      have hcb := chiRamp_bounds lam hr0 (hDH'.eigenvalues k)
      rw [abs_of_nonneg (div_nonneg hcb.1 (sq_nonneg _))]
      simpa [Mϕ, one_div] using (div_le_div_of_nonneg_right hcb.2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlo) (by nlinarith))
  have hop_D : opNormM (hD.cfc (phiRamp lam r0)) ≤ Mϕ := by
    apply opNormM_cfc_le hD (phiRamp lam r0) (by dsimp only [Mϕ]; positivity)
    intro k
    unfold phiRamp
    split_ifs with h
    · rw [abs_zero]; dsimp only [Mϕ]; positivity
    · push Not at h
      have hcb := chiRamp_bounds lam hr0 (hD.eigenvalues k)
      rw [abs_of_nonneg (div_nonneg hcb.1 (sq_nonneg _))]
      simpa [Mϕ, one_div] using (div_le_div_of_nonneg_right hcb.2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlo) (by nlinarith))
  let ΦD := hD.cfc (phiRamp lam r0)
  let ΦD' := hDH'.cfc (phiRamp lam r0)
  have htele : star ai' ⬝ᵥ (ΦD' *ᵥ aj') - star ai ⬝ᵥ (ΦD *ᵥ aj) =
      star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj)) +
      star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj) +
      star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj) := by
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, star_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [htele]
  have ht1 : ‖star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj))‖ ≤ (1 + ε) * Mϕ * ε :=
    (norm_star_dotProduct_mulVec_le _ _ _).trans (mul_le_mul (mul_le_mul hni' hop_D' (opNormM_nonneg _) (by linarith))
      hndj (norm_nonneg _) (mul_nonneg (by linarith) (by dsimp only [Mϕ]; positivity)))
  have ht2 : ‖star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj)‖ ≤ ε * Mϕ * 1 :=
    (norm_star_dotProduct_mulVec_le _ _ _).trans (mul_le_mul (mul_le_mul hndi hop_D' (opNormM_nonneg _) hε0)
      hnj (norm_nonneg _) (mul_nonneg hε0 (by dsimp only [Mϕ]; positivity)))
  have ht3 : ‖star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj)‖ ≤ 1 * (Lϕ * ε) * 1 :=
    (norm_star_dotProduct_mulVec_le _ _ _).trans (mul_le_mul (mul_le_mul hni hop_diff (opNormM_nonneg _) zero_le_one)
      hnj (norm_nonneg _) (mul_nonneg zero_le_one (by dsimp only [Lϕ]; positivity)))
  calc ‖star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj)) + star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj) +
          star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj)‖
      ≤ ‖star ai' ⬝ᵥ (ΦD' *ᵥ (aj' - aj))‖ + ‖star (ai' - ai) ⬝ᵥ (ΦD' *ᵥ aj)‖ +
        ‖star ai ⬝ᵥ ((ΦD' - ΦD) *ᵥ aj)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1 + ε) * Mϕ * ε + ε * Mϕ * 1 + 1 * (Lϕ * ε) * 1 := by linarith
    _ = (Lϕ + Mϕ * (2 + ε)) * ε := by ring

/- #### 4.5 Deterministic Pivoted Gram-Schmidt and Lipschitz Stability -/

/-- Gram inner product `⟨u, e_j⟩_G = ∑ a, star (u a) * G a j`. -/
def gsInner {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (u : Fin J → ℂ) (j : Fin J) : ℂ :=
  ∑ a : Fin J, star (u a) * G a j

/-- Residual squared norm of column `j` after `s` orthogonalization steps. -/
noncomputable def gsResidVal {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ)
    (α : ℕ → Fin J → ℂ) (s : ℕ) (j : Fin J) : ℝ :=
  (G j j).re - ∑ t ∈ Finset.range s, ‖gsInner G (α t) j‖ ^ 2

/-- First index `j : Fin J` with `τ s < gsResidVal G α s j`, or `none`. -/
noncomputable def gsPickPivot {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ)
    (α : ℕ → Fin J → ℂ) (τ : ℕ → ℝ) (s : ℕ) : Option (Fin J) :=
  (List.finRange J).find? (fun j => @decide (τ s < gsResidVal G α s j) (Classical.propDecidable _))

/-- Run `k` steps of pivoted Gram-Schmidt on Gram matrix `G` with thresholds `τ`. -/
noncomputable def gsRun {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) :
    ℕ → (ℕ → Fin J → ℂ)
  | 0 => fun _ _ => 0
  | k + 1 =>
    let α := gsRun G τ k
    match gsPickPivot G α τ k with
    | none => α
    | some j0 =>
      let invNorm : ℂ := ((Real.sqrt (gsResidVal G α k j0))⁻¹ : ℝ)
      let vec : Fin J → ℂ := fun m =>
        invNorm * ((if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range k, gsInner G (α t) j0 * α t m)
      fun s => if s = k then vec else α s

/-- The `s`-th coefficient vector produced by pivoted Gram-Schmidt. -/
noncomputable def gsCoeff {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ) :
    Fin J → ℂ :=
  gsRun G τ (s + 1) s

/-- The pivot selected at step `s`. -/
noncomputable def gsPivot {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ) :
    Option (Fin J) :=
  gsPickPivot G (gsRun G τ s) τ s

/-- The residual squared norm of column `j` at step `s`. -/
noncomputable def gsResid {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ)
    (j : Fin J) : ℝ :=
  gsResidVal G (gsRun G τ s) s j

lemma gsRun_eq_of_ge {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {k s : ℕ} (h : k ≤ s) : gsRun G τ k s = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gsRun]
    have hne : s ≠ k := by omega
    cases gsPickPivot G (gsRun G τ k) τ k with
    | none => exact ih (by omega)
    | some j0 => simp [hne, ih (by omega)]

lemma gsRun_step_of_lt {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {k t : ℕ} (ht : t < k) : gsRun G τ (k + 1) t = gsRun G τ k t := by
  simp only [gsRun]
  have hne : t ≠ k := by omega
  cases gsPickPivot G (gsRun G τ k) τ k with
  | none => rfl
  | some j0 => simp [hne]

lemma gsRun_eq_gsCoeff_of_lt {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {k s : ℕ} (hs : s < k) : gsRun G τ k s = gsCoeff G τ s := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · rw [gsRun_step_of_lt G τ hlt, ih hlt]
    · subst heq; rfl

lemma gsResid_eq_gsResidVal_gsCoeff {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    (s : ℕ) (j : Fin J) :
    gsResid G τ s j = gsResidVal G (gsCoeff G τ) s j := by
  unfold gsResid gsResidVal
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [gsRun_eq_gsCoeff_of_lt G τ (Finset.mem_range.mp ht)]

lemma gsCoeff_eq_none {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) {s : ℕ}
    (h : gsPivot G τ s = none) : gsCoeff G τ s = 0 := by
  unfold gsCoeff gsRun
  dsimp only
  unfold gsPivot at h
  rw [h]
  exact gsRun_eq_of_ge G τ le_rfl

lemma gsCoeff_eq_some {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) {s : ℕ}
    {j0 : Fin J} (h : gsPivot G τ s = some j0) :
    gsCoeff G τ s = fun m =>
      (((Real.sqrt (gsResid G τ s j0))⁻¹ : ℝ) : ℂ) *
        ((if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range s, gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m) := by
  conv_lhs =>
    unfold gsCoeff gsRun
    dsimp only
    rw [show gsPickPivot G (gsRun G τ s) τ s = some j0 from h]
  ext m
  simp only [↓reduceIte]
  congr 2
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [gsRun_eq_gsCoeff_of_lt G τ (Finset.mem_range.mp ht)]

lemma gsPivot_eq_some_gt {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {s : ℕ} {j0 : Fin J} (h : gsPivot G τ s = some j0) :
    τ s < gsResid G τ s j0 := by
  have h1 := List.find?_some h
  exact of_decide_eq_true h1

lemma gsPivot_eq_none_le {J : ℕ} (G : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ)
    {s : ℕ} (h : gsPivot G τ s = none) (j : Fin J) :
    gsResid G τ s j ≤ τ s := by
  have h1 := List.find?_eq_none.mp h j (List.mem_finRange j)
  have h2 : ¬ (τ s < gsResid G τ s j) := by
    intro hlt
    exact h1 (decide_eq_true hlt)
  linarith

lemma gsPivot_congr {J : ℕ} (G G' : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (s : ℕ)
    (h : ∀ j : Fin J, τ s < gsResid G' τ s j ↔ τ s < gsResid G τ s j) :
    gsPivot G' τ s = gsPivot G τ s := by
  unfold gsPivot gsPickPivot
  congr 1; funext j
  change decide (τ s < gsResid G' τ s j) = decide (τ s < gsResid G τ s j)
  by_cases hj : τ s < gsResid G τ s j
  · have hj' : τ s < gsResid G' τ s j := (h j).mpr hj
    rw [decide_eq_true hj, decide_eq_true hj']
  · have hj' : ¬ (τ s < gsResid G' τ s j) := fun h' => hj ((h j).mp h')
    rw [decide_eq_false hj, decide_eq_false hj']

/-- Helper: `|1/√x - 1/√y| ≤ 16 * |x - y|` for `x, y ≥ 1/8`. -/
lemma abs_inv_sqrt_sub_le {x y : ℝ} (hx : 1 / 8 ≤ x) (hy : 1 / 8 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ 16 * |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hden_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
  have hid : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have hsq : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 = y - x := by
      rw [Real.sq_sqrt hy0.le, Real.sq_sqrt hx0.le]
    have hfac : (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) = y - x := by
      nlinarith
    field_simp [hsx.ne', hsy.ne', (show Real.sqrt x + Real.sqrt y ≠ 0 by positivity)]
    linarith
  rw [hid, abs_div, abs_sub_comm y x, abs_of_pos hden_pos]
  have hsx_lo : 1 / 4 ≤ Real.sqrt x := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsy_lo : 1 / 4 ≤ Real.sqrt y := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_lo : 1 / 16 ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    have h1 : 1 / 8 ≤ Real.sqrt x * Real.sqrt y := by
      have : Real.sqrt (1 / 8) * Real.sqrt (1 / 8) ≤ Real.sqrt x * Real.sqrt y :=
        mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by norm_num)] at this
      exact this
    have h2 : 1 / 2 ≤ Real.sqrt x + Real.sqrt y := by linarith
    nlinarith
  calc |x - y| / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))
      ≤ |x - y| / (1 / 16) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_lo
    _ = 16 * |x - y| := by ring

/-- Exact orthonormality and completeness of pivoted Gram-Schmidt when the sampled columns
approximate an orthogonal projection `P` of rank `m ≤ r` within Frobenius distance `1/2`. -/
lemma pivotedGS_orthonormal {H : Type*} [Fintype H] [DecidableEq H]
    {J r m : ℕ} (hJ : 0 < J) (hm_le : m ≤ r)
    (P : Matrix H H ℂ) (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hP_tr : P.trace = (m : ℂ))
    (c : Fin J → H → ℂ) (hc_ran : ∀ j, P *ᵥ c j = c j)
    (hframe : frobNorm (((J : ℝ)⁻¹ : ℂ) • (∑ j : Fin J, Matrix.vecMulVec (c j) (star (c j))) - P) ≤ 1 / 2)
    (τ : ℕ → ℝ) (hτ_lo : ∀ s < r, 1 / 8 ≤ τ s) (hτ_hi : ∀ s < r, τ s ≤ 1 / 4) :
    let G : Matrix (Fin J) (Fin J) ℂ := fun a b => star (c a) ⬝ᵥ c b
    let e : ℕ → H → ℂ := fun s => ∑ a : Fin J, gsCoeff G τ s a • c a
    (∀ s < r, (gsPivot G τ s).isSome ↔ s < m) ∧
    (∀ s < m, star (e s) ⬝ᵥ e s = 1) ∧
    (∀ s < r, m ≤ s → e s = 0) ∧
    (∀ s < r, ∀ t < r, s ≠ t → star (e s) ⬝ᵥ e t = 0) ∧
    (∀ s < r, P *ᵥ e s = e s) ∧
    (∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s)) = P) := by
  intro G e
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have he_ran : ∀ s : ℕ, P *ᵥ e s = e s := by
    intro s; dsimp only [e]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, hc_ran a]
  have hgsInner_eq : ∀ (u : Fin J → ℂ) (j : Fin J),
      gsInner G u j = star (∑ a : Fin J, u a • c a) ⬝ᵥ c j := by
    intro u j
    unfold gsInner
    simp only [G, dotProduct, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  -- Helper: given `k ≤ r` such that for `t < k`, `e t` are orthonormal if `t < m` and `0` if `m ≤ t`,
  -- compute `gsResid G τ k j = ∑ x, ‖w_j x‖^2` and show `Q = P - ∑_{t < min k m} e_t e_tᴴ` satisfies
  -- `w_j = Q *ᵥ c j`.
  have hstep_ind : ∀ k ≤ r,
      (∀ s < k, (gsPivot G τ s).isSome ↔ s < m) ∧
      (∀ s < k, s < m → star (e s) ⬝ᵥ e s = 1) ∧
      (∀ s < k, m ≤ s → e s = 0) ∧
      (∀ s < k, ∀ t < k, s ≠ t → star (e s) ⬝ᵥ e t = 0) := by
    intro k hk_le
    induction k with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨hpiv_lt, hnorm_lt, hzero_lt, horth_lt⟩ := ih (by omega)
      -- Define orthogonal projection onto orthogonal complement of `e 0, ..., e (k-1)` inside `Ran P`.
      let Q : Matrix H H ℂ := P - ∑ t ∈ Finset.range k, Matrix.vecMulVec (e t) (star (e t))
      have he_ip : ∀ s < k, ∀ t < k,
          star (e s) ⬝ᵥ e t = if s = t then (if s < m then (1 : ℂ) else 0) else 0 := by
        intro s hs t ht
        by_cases hst : s = t
        · subst hst; rw [ite_eq_left rfl]
          by_cases hsm : s < m
          · rw [ite_eq_left hsm]; exact hnorm_lt s hs hsm
          · rw [ite_eq_right hsm, hzero_lt s hs (by omega)]; simp
        · rw [ite_eq_right hst]; exact horth_lt s hs t ht hst
      have hQ_mulVec_c : ∀ j : Fin J, Q *ᵥ c j =
          c j - ∑ t ∈ Finset.range k, (star (e t) ⬝ᵥ c j) • e t := by
        intro j; ext x
        simp only [Q, Matrix.sub_mulVec, hc_ran j, Matrix.sum_mulVec, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc]
        rw [← Finset.mul_sum]; ring
      have hQ_herm : Q.IsHermitian := by
        unfold Q Matrix.IsHermitian
        rw [Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hQ_idem : Q * Q = Q := by
        have hP_e : ∀ t ∈ Finset.range k,
            P * Matrix.vecMulVec (e t) (star (e t)) = Matrix.vecMulVec (e t) (star (e t)) := by
          intro t _; ext a b
          rw [Matrix.mul_apply]
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, ← Finset.sum_mul]
          have := congr_fun (he_ran t) a
          simp only [Matrix.mulVec, dotProduct] at this
          exact congr_arg (· * star (e t b)) this
        have he_P : ∀ t ∈ Finset.range k,
            Matrix.vecMulVec (e t) (star (e t)) * P = Matrix.vecMulVec (e t) (star (e t)) := by
          intro t ht
          have h1 := congr_arg Matrix.conjTranspose (hP_e t ht)
          have hsym : ∀ v : H → ℂ, (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
            intro v; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
          rw [Matrix.conjTranspose_mul, hP_herm.eq, hsym] at h1
          exact h1
        have hee : ∀ s ∈ Finset.range k, ∀ t ∈ Finset.range k,
            Matrix.vecMulVec (e s) (star (e s)) * Matrix.vecMulVec (e t) (star (e t)) =
            if s = t then Matrix.vecMulVec (e s) (star (e s)) else 0 := by
          intro s hs t ht; ext a b
          rw [Matrix.mul_apply]
          have hmul : ∑ x : H, Matrix.vecMulVec (e s) (star (e s)) a x *
              Matrix.vecMulVec (e t) (star (e t)) x b =
              e s a * (star (e s) ⬝ᵥ e t) * star (e t b) := by
            simp only [Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_; ring
          rw [hmul, he_ip s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht)]
          split_ifs with hst hsm
          · subst hst; simp [Matrix.vecMulVec_apply]
          · subst hst; simp [hzero_lt s (Finset.mem_range.mp hs) (by omega)]
          · simp
        unfold Q
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_idem,
          Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl hP_e, Finset.sum_congr rfl he_P]
        have hsum_sq : (∑ s ∈ Finset.range k, Matrix.vecMulVec (e s) (star (e s))) *
            (∑ t ∈ Finset.range k, Matrix.vecMulVec (e t) (star (e t))) =
            ∑ s ∈ Finset.range k, Matrix.vecMulVec (e s) (star (e s)) := by
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Matrix.mul_sum, Finset.sum_congr rfl (fun t ht => hee s hs t ht)]
          simp [hs]
        rw [hsum_sq]; abel
      have hQ_P : Q * P = Q := by
        unfold Q
        rw [Matrix.sub_mul, hP_idem, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : P * Matrix.vecMulVec (e t) (star (e t)) = Matrix.vecMulVec (e t) (star (e t)) := by
          ext a b; rw [Matrix.mul_apply]
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, ← Finset.sum_mul]
          have := congr_fun (he_ran t) a
          simp only [Matrix.mulVec, dotProduct] at this
          exact congr_arg (· * star (e t b)) this
        have h2 := congr_arg Matrix.conjTranspose h1
        have hsym : ∀ v : H → ℂ, (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
          intro v; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        rw [Matrix.conjTranspose_mul, hP_herm.eq, hsym] at h2
        exact h2
      have hQ_tr : Q.trace = ((m - min k m : ℕ) : ℂ) := by
        unfold Q
        rw [Matrix.trace_sub, hP_tr, Matrix.trace_sum]
        have htr_e : ∀ t ∈ Finset.range k, (Matrix.vecMulVec (e t) (star (e t))).trace =
            if t < m then (1 : ℂ) else 0 := by
          intro t ht
          have h1 : (Matrix.vecMulVec (e t) (star (e t))).trace = star (e t) ⬝ᵥ e t := by
            simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
          rw [h1]
          by_cases htm : t < m
          · rw [ite_eq_left htm]; exact hnorm_lt t (Finset.mem_range.mp ht) htm
          · rw [ite_eq_right htm, hzero_lt t (Finset.mem_range.mp ht) (by omega)]; simp
        rw [Finset.sum_congr rfl htr_e]
        have hcnt : ∑ t ∈ Finset.range k, (if t < m then (1 : ℂ) else 0) = ((min k m : ℕ) : ℂ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfilt : (Finset.range k).filter (fun t => t < m) = Finset.range (min k m) := by
            ext t; simp
          rw [hfilt, Finset.card_range]
        rw [hcnt, Nat.cast_sub (Nat.min_le_right k m)]
      -- Show `gsResid G τ k j = ∑ x, ‖(Q *ᵥ c j) x‖^2`.
      have hresid_eq : ∀ j : Fin J, gsResid G τ k j = ∑ x : H, ‖(Q *ᵥ c j) x‖ ^ 2 := by
        intro j
        rw [gsResid_eq_gsResidVal_gsCoeff]
        have hnorm_sq : (∑ x : H, ‖(Q *ᵥ c j) x‖ ^ 2 : ℝ) = (star (Q *ᵥ c j) ⬝ᵥ (Q *ᵥ c j)).re := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
        rw [hnorm_sq]
        have hquad : star (Q *ᵥ c j) ⬝ᵥ (Q *ᵥ c j) =
            star (c j) ⬝ᵥ c j - ∑ t ∈ Finset.range k, ((‖star (e t) ⬝ᵥ c j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.star_mulVec, hQ_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            hQ_idem, hQ_mulVec_c j, dotProduct_sub, dotProduct_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [dotProduct_smul, smul_eq_mul]
          have hconj : star (c j) ⬝ᵥ e t = star (star (e t) ⬝ᵥ c j) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
          rw [hconj, mul_star_self_eq_norm_sq]
        rw [hquad, Complex.sub_re, Complex.re_sum]
        unfold gsResidVal
        simp only [G, Complex.ofReal_re]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hgsInner_eq]
      -- Now split on `k < m` vs `m ≤ k`.
      by_cases hkm : k < m
      · -- Case `k < m`: average of `gsResid G τ k j` is `≥ 1/2 > τ k`, so `gsPivot G τ k = some j0`.
        have htr_ge : (1 : ℝ) ≤ ((m - min k m : ℕ) : ℝ) := by
          have : 1 ≤ m - min k m := by omega
          exact_mod_cast this
        have hfrobQ : frobNorm Q = Real.sqrt ((m - min k m : ℕ) : ℝ) := by
          rw [frobNorm, frobSq_eq_trace_re, hQ_herm.eq, hQ_idem, hQ_tr, Complex.natCast_re]
        let S : Matrix H H ℂ := ((J : ℝ)⁻¹ : ℂ) • ∑ j : Fin J, Matrix.vecMulVec (c j) (star (c j))
        have havg_resid : (J : ℝ)⁻¹ * ∑ j : Fin J, gsResid G τ k j = (Q * S).trace.re := by
          simp_rw [hresid_eq]
          have hpt : ∀ j : Fin J, ∑ x : H, ‖(Q *ᵥ c j) x‖ ^ 2 =
              (Q * Matrix.vecMulVec (c j) (star (c j))).trace.re := by
            intro j
            have h1 : (Q * Matrix.vecMulVec (c j) (star (c j))).trace =
                star (c j) ⬝ᵥ (Q *ᵥ c j) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
                Pi.star_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              ring
            have h2 : star (c j) ⬝ᵥ (Q *ᵥ c j) = star (Q *ᵥ c j) ⬝ᵥ (Q *ᵥ c j) := by
              rw [Matrix.star_mulVec, hQ_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                hQ_idem]
            rw [h1, h2, dotProduct, Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
          simp_rw [hpt]
          simp only [S, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
            Matrix.trace_sum]
          rw [show ((J : ℝ)⁻¹ : ℂ) = (((J : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
            Complex.re_sum]
        have htr_lower : (1 / 2 : ℝ) ≤ (Q * S).trace.re := by
          have hsplit : (Q * S).trace.re = Q.trace.re + (Q * (S - P)).trace.re := by
            have : Q * S = Q + Q * (S - P) := by rw [Matrix.mul_sub, hQ_P]; abel
            rw [this, Matrix.trace_add, Complex.add_re]
          rw [hsplit, hQ_tr, Complex.natCast_re]
          have hcs : |(Q * (S - P)).trace.re| ≤ frobNorm Q * frobNorm (S - P) := by
            have h1 : (Q * (S - P)).trace = (Qᴴ * (S - P)).trace := by rw [hQ_herm.eq]
            rw [h1]
            exact (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_frobNorm Q (S - P))
          have hbound : |(Q * (S - P)).trace.re| ≤ (1 / 2 : ℝ) * ((m - min k m : ℕ) : ℝ) := by
            have hsq_le : Real.sqrt ((m - min k m : ℕ) : ℝ) ≤ ((m - min k m : ℕ) : ℝ) := by
              have hnn : (0 : ℝ) ≤ ((m - min k m : ℕ) : ℝ) := Nat.cast_nonneg _
              conv_rhs => rw [← Real.sqrt_sq hnn]
              exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (m - min k m))
            calc |(Q * (S - P)).trace.re| ≤ frobNorm Q * frobNorm (S - P) := hcs
              _ ≤ frobNorm Q * (1 / 2) := mul_le_mul_of_nonneg_left hframe (frobNorm_nonneg _)
              _ = (1 / 2) * Real.sqrt ((m - min k m : ℕ) : ℝ) := by rw [hfrobQ]; ring
              _ ≤ (1 / 2) * ((m - min k m : ℕ) : ℝ) := by linarith
          linarith [(abs_le.mp hbound).1]
        have hex : ∃ j : Fin J, τ k < gsResid G τ k j := by
          by_contra hno; push Not at hno
          have hsum_le : ∑ j : Fin J, gsResid G τ k j ≤ (J : ℝ) * τ k := by
            calc ∑ j : Fin J, gsResid G τ k j ≤ ∑ _j : Fin J, τ k := Finset.sum_le_sum fun j _ => hno j
              _ = (J : ℝ) * τ k := by simp
          have havg_le : (J : ℝ)⁻¹ * ∑ j : Fin J, gsResid G τ k j ≤ τ k := by
            calc (J : ℝ)⁻¹ * ∑ j : Fin J, gsResid G τ k j
                ≤ (J : ℝ)⁻¹ * ((J : ℝ) * τ k) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = τ k := by field_simp [hJpos.ne']
          have hτk := hτ_hi k (by omega)
          linarith
        have hpiv_some : (gsPivot G τ k).isSome := by
          cases hp : gsPivot G τ k with
          | some j0 => rfl
          | none =>
            obtain ⟨j, hj⟩ := hex
            exact absurd (gsPivot_eq_none_le G τ hp j) (not_le.mpr hj)
        obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.mp hpiv_some
        have hpos_res : 0 < gsResid G τ k j0 := lt_of_lt_of_le (by linarith [hτ_lo k (by omega)])
          (gsPivot_eq_some_gt G τ hj0).le
        -- Show `e k = ((Real.sqrt (gsResid G τ k j0))⁻¹ : ℂ) • (Q *ᵥ c j0)`.
        have hek_eq : e k = (((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) • (Q *ᵥ c j0) := by
          dsimp only [e]
          rw [gsCoeff_eq_some G τ hj0, hQ_mulVec_c j0]
          ext x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single j0]
            · simp
            · intro a _ ha; simp [ha]
            · intro hm; exact absurd (Finset.mem_univ j0) hm
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hgsInner_eq]
            simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_; ring
        have hek_norm : star (e k) ⬝ᵥ e k = 1 := by
          rw [hek_eq, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hqq : star (Q *ᵥ c j0) ⬝ᵥ (Q *ᵥ c j0) = ((gsResid G τ k j0 : ℝ) : ℂ) := by
            rw [hresid_eq j0, dotProduct, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq]
          rw [hqq]
          have hreal : (Real.sqrt (gsResid G τ k j0))⁻¹ * ((Real.sqrt (gsResid G τ k j0))⁻¹ *
              gsResid G τ k j0) = 1 := by
            rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos_res.le, inv_mul_cancel₀ hpos_res.ne']
          exact_mod_cast hreal
        have hek_orth : ∀ t < k, star (e t) ⬝ᵥ e k = 0 := by
          intro t ht
          rw [hek_eq, dotProduct_smul, smul_eq_mul]
          have hQt : star (e t) ⬝ᵥ (Q *ᵥ c j0) = 0 := by
            rw [hQ_mulVec_c j0, dotProduct_sub, dotProduct_sum]
            have hsum : ∑ s ∈ Finset.range k, star (e t) ⬝ᵥ ((star (e s) ⬝ᵥ c j0) • e s) =
                star (e t) ⬝ᵥ c j0 := by
              rw [Finset.sum_eq_single t]
              · rw [dotProduct_smul, smul_eq_mul, hnorm_lt t ht (by omega), mul_one]
              · intro s hs hst
                rw [dotProduct_smul, smul_eq_mul, horth_lt t ht s (Finset.mem_range.mp hs) (Ne.symm hst), mul_zero]
              · intro hm; exact absurd (Finset.mem_range.mpr ht) hm
            rw [hsum, sub_self]
          rw [hQt, mul_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hpiv_lt s hlt
          · subst heq; exact ⟨fun _ => hkm, fun _ => hpiv_some⟩
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hnorm_lt s hlt hsm
          · subst heq; exact hek_norm
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hzero_lt s hlt hsm
          · omega
        · intro s hs t ht hst
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | hseq
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htlt | hteq
            · exact horth_lt s hslt t htlt hst
            · subst hteq; exact hek_orth s hslt
          · subst s
            have htlt : t < k := by omega
            have hconj : star (e k) ⬝ᵥ e t = star (star (e t) ⬝ᵥ e k) := by
              simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
            rw [hconj, hek_orth t htlt, star_zero]
      · -- Case `m ≤ k`: `Q` has trace `0`, so `Q = 0`, `gsResid G τ k j = 0 < τ k`, `gsPivot = none`.
        have hQ_zero : Q = 0 := by
          have hf0 : frobSq Q = 0 := by
            rw [frobSq_eq_trace_re, hQ_herm.eq, hQ_idem, hQ_tr]
            have : m - min k m = 0 := by omega
            simp [this]
          exact (frobSq_eq_zero_iff Q).mp hf0
        have hpiv_none : gsPivot G τ k = none := by
          cases hp : gsPivot G τ k with
          | none => rfl
          | some j0 =>
            have hgt := gsPivot_eq_some_gt G τ hp
            have h0 : gsResid G τ k j0 = 0 := by rw [hresid_eq j0, hQ_zero]; simp
            have hτ := hτ_lo k (by omega)
            linarith
        have hek_zero : e k = 0 := by
          dsimp only [e]; rw [gsCoeff_eq_none G τ hpiv_none]; simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hpiv_lt s hlt
          · subst heq; simp [hpiv_none, hkm]
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hnorm_lt s hlt hsm
          · omega
        · intro s hs hsm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hzero_lt s hlt hsm
          · subst heq; exact hek_zero
        · intro s hs t ht hst
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | hseq
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htlt | hteq
            · exact horth_lt s hslt t htlt hst
            · subst hteq; simp [hek_zero]
          · subst hseq; simp [hek_zero]
  obtain ⟨hpiv, hnorm, hzero, horth⟩ := hstep_ind r le_rfl
  refine ⟨hpiv, fun s hs => hnorm s (lt_of_lt_of_le hs hm_le) hs, hzero, horth,
    fun s _ => he_ran s, ?_⟩
  -- Finally, `Q_m = P - ∑_{s < m} e_s e_sᴴ` is Hermitian idempotent of trace `0`, hence `0`.
  let Qm : Matrix H H ℂ := P - ∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s))
  have hQm_herm : Qm.IsHermitian := by
    unfold Qm Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hQm_idem : Qm * Qm = Qm := by
    have hP_e : ∀ t ∈ Finset.range m,
        P * Matrix.vecMulVec (e t) (star (e t)) = Matrix.vecMulVec (e t) (star (e t)) := by
      intro t _; ext a b; rw [Matrix.mul_apply]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, ← Finset.sum_mul]
      have := congr_fun (he_ran t) a
      simp only [Matrix.mulVec, dotProduct] at this
      exact congr_arg (· * star (e t b)) this
    have he_P : ∀ t ∈ Finset.range m,
        Matrix.vecMulVec (e t) (star (e t)) * P = Matrix.vecMulVec (e t) (star (e t)) := by
      intro t ht
      have h1 := congr_arg Matrix.conjTranspose (hP_e t ht)
      have hsym : ∀ v : H → ℂ, (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
        intro v; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [Matrix.conjTranspose_mul, hP_herm.eq, hsym] at h1
      exact h1
    have hee : ∀ s ∈ Finset.range m, ∀ t ∈ Finset.range m,
        Matrix.vecMulVec (e s) (star (e s)) * Matrix.vecMulVec (e t) (star (e t)) =
        if s = t then Matrix.vecMulVec (e s) (star (e s)) else 0 := by
      intro s hs t ht; ext a b; rw [Matrix.mul_apply]
      have hmul : ∑ x : H, Matrix.vecMulVec (e s) (star (e s)) a x *
          Matrix.vecMulVec (e t) (star (e t)) x b =
          e s a * (star (e s) ⬝ᵥ e t) * star (e t b) := by
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_; ring
      rw [hmul]
      by_cases hst : s = t
      · subst hst; rw [ite_eq_left rfl, hnorm s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm_le) (Finset.mem_range.mp hs)]
        simp [Matrix.vecMulVec_apply]
      · rw [ite_eq_right hst, horth s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm_le)
          t (lt_of_lt_of_le (Finset.mem_range.mp ht) hm_le) hst]; simp
    unfold Qm
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_idem,
      Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl hP_e, Finset.sum_congr rfl he_P]
    have hsum_sq : (∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s))) *
        (∑ t ∈ Finset.range m, Matrix.vecMulVec (e t) (star (e t))) =
        ∑ s ∈ Finset.range m, Matrix.vecMulVec (e s) (star (e s)) := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Matrix.mul_sum, Finset.sum_congr rfl (fun t ht => hee s hs t ht)]
      simp [hs]
    rw [hsum_sq]; abel
  have hQm_tr : Qm.trace = 0 := by
    unfold Qm
    rw [Matrix.trace_sub, hP_tr, Matrix.trace_sum]
    have h1 : ∀ s ∈ Finset.range m, (Matrix.vecMulVec (e s) (star (e s))).trace = 1 := by
      intro s hs
      have : (Matrix.vecMulVec (e s) (star (e s))).trace = star (e s) ⬝ᵥ e s := by
        simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [this]; exact hnorm s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm_le) (Finset.mem_range.mp hs)
    rw [Finset.sum_congr rfl h1]; simp
  have hQm_zero : Qm = 0 := (frobSq_eq_zero_iff Qm).mp (by
    rw [frobSq_eq_trace_re, hQm_herm.eq, hQm_idem, hQm_tr]; simp)
  exact (sub_eq_zero.mp hQm_zero).symm

/-- Lipschitz stability and identical pivot selection for `r`-step pivoted Gram-Schmidt.
The constants `A, C, D > 0` depend only on `(B, J, r)`. -/
lemma pivotedGS_lipschitz {B : ℝ} (hB : 1 ≤ B) (J r : ℕ) :
    ∃ (A C D : ℝ), 0 < A ∧ 0 < C ∧ 0 < D ∧
      ∀ (G G' : Matrix (Fin J) (Fin J) ℂ) (τ : ℕ → ℝ) (η ε : ℝ),
        (∀ s < r, 1 / 8 ≤ τ s) →
        (∀ i j, ‖G i j‖ ≤ B) →
        0 ≤ ε → ε ≤ 1 →
        (∀ i j, ‖G' i j - G i j‖ ≤ ε) →
        0 < η → D * ε < η →
        (∀ s < r, ∀ j : Fin J, η ≤ |gsResid G τ s j - τ s|) →
        (∀ s < r, ∑ j : Fin J, ‖gsCoeff G τ s j‖ ≤ A) ∧
        (∀ s < r, gsPivot G' τ s = gsPivot G τ s) ∧
        (∀ s < r, ∑ j : Fin J, ‖gsCoeff G' τ s j - gsCoeff G τ s j‖ ≤ C * ε) := by
  induction r with
  | zero =>
    exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩⟩
  | succ k ih =>
    obtain ⟨Ak, Ck, Dk, hAk, hCk, hDk, hih⟩ := ih
    -- Explicit step constants depending only on `(B, k, Ak, Ck, Dk)`.
    let L_in : ℝ := Ak + Ck * (B + 1)
    let D_res : ℝ := 1 + (k : ℝ) * (2 * Ak * B + L_in) * L_in
    let D_next : ℝ := max Dk (2 * D_res)
    let M_β : ℝ := 1 + (k : ℝ) * Ak * B * Ak
    let A_next : ℝ := max Ak (4 * M_β)
    let L_β : ℝ := (k : ℝ) * (L_in * Ak + (Ak * B + L_in) * Ck)
    let C_step : ℝ := 4 * L_β + 16 * D_res * M_β
    let C_next : ℝ := max Ck C_step
    have hLin : 0 < L_in := by dsimp only [L_in]; positivity
    have hDres : 0 < D_res := by dsimp only [D_res]; positivity
    have hMβ : 0 < M_β := by dsimp only [M_β]; positivity
    refine ⟨A_next, C_next, D_next, lt_of_lt_of_le hAk (le_max_left _ _),
      lt_of_lt_of_le hCk (le_max_left _ _), lt_of_lt_of_le hDk (le_max_left _ _), ?_⟩
    intro G G' τ η ε hτ hGB hε0 hε1 hGG' hη hDε hgap
    have hDkε : Dk * ε < η := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0) hDε
    obtain ⟨hA_lt, hpiv_lt, hC_lt⟩ := hih G G' τ η ε
      (fun s hs => hτ s (by omega)) hGB hε0 hε1 hGG' hη hDkε (fun s hs => hgap s (by omega))
    have hG'B : ∀ i j, ‖G' i j‖ ≤ B + 1 := fun i j => by
      have : G' i j = G i j + (G' i j - G i j) := by ring
      rw [this]; exact (norm_add_le _ _).trans (by linarith [hGB i j, hGG' i j])
    -- Bound `gsInner` and its perturbation for `t < k`.
    have hin_bound : ∀ t < k, ∀ j : Fin J, ‖gsInner G (gsCoeff G τ t) j‖ ≤ Ak * B := by
      intro t ht j
      unfold gsInner
      calc ‖∑ a : Fin J, star (gsCoeff G τ t a) * G a j‖
          ≤ ∑ a : Fin J, ‖star (gsCoeff G τ t a) * G a j‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin J, ‖gsCoeff G τ t a‖ * B := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left (hGB a j) (norm_nonneg _)
        _ = (∑ a : Fin J, ‖gsCoeff G τ t a‖) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ Ak * B := mul_le_mul_of_nonneg_right (hA_lt t ht) (by linarith)
    have hin_diff : ∀ t < k, ∀ j : Fin J,
        ‖gsInner G' (gsCoeff G' τ t) j - gsInner G (gsCoeff G τ t) j‖ ≤ L_in * ε := by
      intro t ht j
      unfold gsInner
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ a : Fin J, (star (gsCoeff G' τ t a) * G' a j - star (gsCoeff G τ t a) * G a j)‖
          ≤ ∑ a : Fin J, ‖star (gsCoeff G' τ t a) * G' a j - star (gsCoeff G τ t a) * G a j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a : Fin J, (‖gsCoeff G τ t a‖ * ε + ‖gsCoeff G' τ t a - gsCoeff G τ t a‖ * (B + 1)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have htel : star (gsCoeff G' τ t a) * G' a j - star (gsCoeff G τ t a) * G a j =
                star (gsCoeff G τ t a) * (G' a j - G a j) +
                star (gsCoeff G' τ t a - gsCoeff G τ t a) * G' a j := by
              rw [star_sub]; ring
            rw [htel]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hGG' a j) (norm_nonneg _)
            · rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hG'B a j) (norm_nonneg _)
        _ = (∑ a : Fin J, ‖gsCoeff G τ t a‖) * ε +
            (∑ a : Fin J, ‖gsCoeff G' τ t a - gsCoeff G τ t a‖) * (B + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ Ak * ε + (Ck * ε) * (B + 1) :=
            add_le_add (mul_le_mul_of_nonneg_right (hA_lt t ht) hε0)
              (mul_le_mul_of_nonneg_right (hC_lt t ht) (by linarith))
        _ = L_in * ε := by dsimp only [L_in]; ring
    -- Bound residual perturbation at step `k`.
    have hres_diff : ∀ j : Fin J, |gsResid G' τ k j - gsResid G τ k j| ≤ D_res * ε := by
      intro j
      rw [gsResid_eq_gsResidVal_gsCoeff, gsResid_eq_gsResidVal_gsCoeff]
      unfold gsResidVal
      have hre : |(G' j j).re - (G j j).re| ≤ ε := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (hGG' j j)
      have hsum_diff : |∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
          ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| ≤
          (k : ℝ) * (2 * Ak * B + L_in) * L_in * ε := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ t ∈ Finset.range k, (‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 - ‖gsInner G (gsCoeff G τ t) j‖ ^ 2)|
            ≤ ∑ t ∈ Finset.range k, |‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 - ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range k, (2 * Ak * B + L_in) * (L_in * ε) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htlt : t < k := Finset.mem_range.mp ht
              have ha := hin_bound t htlt j
              have hd := hin_diff t htlt j
              have hab : |‖gsInner G' (gsCoeff G' τ t) j‖ - ‖gsInner G (gsCoeff G τ t) j‖| ≤ L_in * ε :=
                (abs_norm_sub_norm_le _ _).trans hd
              have hsum_n : ‖gsInner G' (gsCoeff G' τ t) j‖ + ‖gsInner G (gsCoeff G τ t) j‖ ≤
                  2 * Ak * B + L_in := by
                have h1 : ‖gsInner G' (gsCoeff G' τ t) j‖ ≤ ‖gsInner G (gsCoeff G τ t) j‖ + L_in * ε := by
                  linarith [(abs_le.mp hab).2]
                have h2 : L_in * ε ≤ L_in := by nlinarith
                linarith
              have hfac : |‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 - ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| =
                  (‖gsInner G' (gsCoeff G' τ t) j‖ + ‖gsInner G (gsCoeff G τ t) j‖) *
                  |‖gsInner G' (gsCoeff G' τ t) j‖ - ‖gsInner G (gsCoeff G τ t) j‖| := by
                rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              rw [hfac]
              exact mul_le_mul hsum_n hab (abs_nonneg _) (by positivity)
          _ = (k : ℝ) * (2 * Ak * B + L_in) * L_in * ε := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hsplit : (G' j j).re - ∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
          ((G j j).re - ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2) =
          ((G' j j).re - (G j j).re) -
          (∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
            ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2) := by ring
      rw [hsplit]
      calc |((G' j j).re - (G j j).re) - (∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
              ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2)|
          ≤ |(G' j j).re - (G j j).re| + |∑ t ∈ Finset.range k, ‖gsInner G' (gsCoeff G' τ t) j‖ ^ 2 -
              ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j‖ ^ 2| := abs_sub _ _
        _ ≤ ε + (k : ℝ) * (2 * Ak * B + L_in) * L_in * ε := add_le_add hre hsum_diff
        _ = D_res * ε := by dsimp only [D_res]; ring
    -- Identical pivot selection at step `k`.
    have hpiv_k : gsPivot G' τ k = gsPivot G τ k := by
      apply gsPivot_congr
      intro j
      have hdiff_lt : |gsResid G' τ k j - gsResid G τ k j| < η := by
        have h2 : 2 * D_res * ε < η :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hε0) hDε
        linarith [hres_diff j, mul_nonneg hDres.le hε0]
      have hgj := hgap k (Nat.lt_succ_self k) j
      have hbd := abs_lt.mp hdiff_lt
      constructor
      · intro h'
        by_contra hle; push Not at hle
        rw [abs_of_nonpos (by linarith)] at hgj
        linarith
      · intro h
        rw [abs_of_pos (by linarith)] at hgj
        linarith
    -- Bound `∑ j, ‖gsCoeff G τ k j‖` and `∑ j, ‖gsCoeff G' τ k j - gsCoeff G τ k j‖`.
    have hAk_and_Ck : (∑ m : Fin J, ‖gsCoeff G τ k m‖ ≤ A_next) ∧
        (∑ m : Fin J, ‖gsCoeff G' τ k m - gsCoeff G τ k m‖ ≤ C_next * ε) := by
      cases hp : gsPivot G τ k with
      | none =>
        have hp' : gsPivot G' τ k = none := by rw [hpiv_k, hp]
        rw [gsCoeff_eq_none G τ hp, gsCoeff_eq_none G' τ hp']
        simp only [Pi.zero_apply, sub_self, norm_zero, Finset.sum_const_zero]
        exact ⟨le_trans hAk.le (le_max_left _ _), mul_nonneg (le_trans hCk.le (le_max_left _ _)) hε0⟩
      | some j0 =>
        have hp' : gsPivot G' τ k = some j0 := by rw [hpiv_k, hp]
        have hres_lo : 1 / 8 ≤ gsResid G τ k j0 := le_trans (hτ k (Nat.lt_succ_self k))
          (gsPivot_eq_some_gt G τ hp).le
        have hres'_lo : 1 / 8 ≤ gsResid G' τ k j0 := le_trans (hτ k (Nat.lt_succ_self k))
          (gsPivot_eq_some_gt G' τ hp').le
        have hinv_le : (Real.sqrt (gsResid G τ k j0))⁻¹ ≤ 4 := by
          have hs : (1 / 4 : ℝ) ≤ Real.sqrt (gsResid G τ k j0) := by
            rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
            exact Real.sqrt_le_sqrt (by linarith)
          exact (inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)).mpr (by linarith)
        have hinv'_le : (Real.sqrt (gsResid G' τ k j0))⁻¹ ≤ 4 := by
          have hs : (1 / 4 : ℝ) ≤ Real.sqrt (gsResid G' τ k j0) := by
            rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
            exact Real.sqrt_le_sqrt (by linarith)
          exact (inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)).mpr (by linarith)
        let β : Fin J → ℂ := fun m =>
          (if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range k, gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m
        let β' : Fin J → ℂ := fun m =>
          (if m = j0 then (1 : ℂ) else 0) -
          ∑ t ∈ Finset.range k, gsInner G' (gsCoeff G' τ t) j0 * gsCoeff G' τ t m
        have hβ_sum : ∑ m : Fin J, ‖β m‖ ≤ M_β := by
          calc ∑ m : Fin J, ‖β m‖
              ≤ ∑ m : Fin J, (‖if m = j0 then (1 : ℂ) else 0‖ +
                  ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j0‖ * ‖gsCoeff G τ t m‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun t _ => by rw [norm_mul])))
            _ = (∑ m : Fin J, ‖if m = j0 then (1 : ℂ) else 0‖) +
                ∑ t ∈ Finset.range k, ‖gsInner G (gsCoeff G τ t) j0‖ * (∑ m : Fin J, ‖gsCoeff G τ t m‖) := by
                rw [Finset.sum_add_distrib, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
            _ ≤ 1 + ∑ _t ∈ Finset.range k, (Ak * B) * Ak := by
                have h1 : ∑ m : Fin J, ‖if m = j0 then (1 : ℂ) else 0‖ = 1 := by
                  rw [Finset.sum_eq_single j0]
                  · simp
                  · intro m _ hm; simp [hm]
                  · intro h; exact absurd (Finset.mem_univ j0) h
                rw [h1]
                refine add_le_add le_rfl (Finset.sum_le_sum fun t ht => ?_)
                exact mul_le_mul (hin_bound t (Finset.mem_range.mp ht) j0)
                  (hA_lt t (Finset.mem_range.mp ht)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            _ = M_β := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [M_β]; ring
        have hβ_diff : ∑ m : Fin J, ‖β' m - β m‖ ≤ L_β * ε := by
          calc ∑ m : Fin J, ‖β' m - β m‖
              ≤ ∑ m : Fin J, ∑ t ∈ Finset.range k,
                  (‖gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0‖ * ‖gsCoeff G τ t m‖ +
                    ‖gsInner G' (gsCoeff G' τ t) j0‖ * ‖gsCoeff G' τ t m - gsCoeff G τ t m‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hsub : β' m - β m = -∑ t ∈ Finset.range k,
                    (gsInner G' (gsCoeff G' τ t) j0 * gsCoeff G' τ t m -
                      gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m) := by
                  dsimp only [β, β']; rw [Finset.sum_sub_distrib]; ring
                rw [hsub, norm_neg]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
                have htel : gsInner G' (gsCoeff G' τ t) j0 * gsCoeff G' τ t m -
                    gsInner G (gsCoeff G τ t) j0 * gsCoeff G τ t m =
                    (gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0) * gsCoeff G τ t m +
                    gsInner G' (gsCoeff G' τ t) j0 * (gsCoeff G' τ t m - gsCoeff G τ t m) := by ring
                rw [htel]
                exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ = ∑ t ∈ Finset.range k,
                  (‖gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0‖ * (∑ m : Fin J, ‖gsCoeff G τ t m‖) +
                    ‖gsInner G' (gsCoeff G' τ t) j0‖ * (∑ m : Fin J, ‖gsCoeff G' τ t m - gsCoeff G τ t m‖)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ ∑ _t ∈ Finset.range k, ((L_in * ε) * Ak + (Ak * B + L_in) * (Ck * ε)) := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htlt : t < k := Finset.mem_range.mp ht
                have hin' : ‖gsInner G' (gsCoeff G' τ t) j0‖ ≤ Ak * B + L_in := by
                  have h1 : gsInner G' (gsCoeff G' τ t) j0 = gsInner G (gsCoeff G τ t) j0 +
                      (gsInner G' (gsCoeff G' τ t) j0 - gsInner G (gsCoeff G τ t) j0) := by ring
                  rw [h1]
                  have hle1 : L_in * ε ≤ L_in := by nlinarith
                  exact (norm_add_le _ _).trans (by linarith [hin_bound t htlt j0, hin_diff t htlt j0])
                exact add_le_add
                  (mul_le_mul (hin_diff t htlt j0) (hA_lt t htlt) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
                  (mul_le_mul hin' (hC_lt t htlt) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
            _ = L_β * ε := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [L_β]; ring
        constructor
        · rw [gsCoeff_eq_some G τ hp]
          calc ∑ m : Fin J, ‖(((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) * β m‖
              = (Real.sqrt (gsResid G τ k j0))⁻¹ * ∑ m : Fin J, ‖β m‖ := by
                simp_rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Finset.mul_sum]
            _ ≤ 4 * M_β := mul_le_mul hinv_le hβ_sum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
            _ ≤ A_next := le_max_right _ _
        · rw [gsCoeff_eq_some G τ hp, gsCoeff_eq_some G' τ hp']
          have hinv_diff : |(Real.sqrt (gsResid G' τ k j0))⁻¹ - (Real.sqrt (gsResid G τ k j0))⁻¹| ≤
              16 * D_res * ε :=
            (abs_inv_sqrt_sub_le hres'_lo hres_lo).trans (by linarith [hres_diff j0])
          calc ∑ m : Fin J, ‖(((Real.sqrt (gsResid G' τ k j0))⁻¹ : ℝ) : ℂ) * β' m -
                  (((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) * β m‖
              ≤ ∑ m : Fin J, (4 * ‖β' m - β m‖ + (16 * D_res * ε) * ‖β m‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have htel : (((Real.sqrt (gsResid G' τ k j0))⁻¹ : ℝ) : ℂ) * β' m -
                    (((Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ) * β m =
                    (((Real.sqrt (gsResid G' τ k j0))⁻¹ : ℝ) : ℂ) * (β' m - β m) +
                    ((((Real.sqrt (gsResid G' τ k j0))⁻¹ - (Real.sqrt (gsResid G τ k j0))⁻¹ : ℝ) : ℂ)) * β m := by
                  push_cast; ring
                rw [htel]
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                  exact mul_le_mul_of_nonneg_right hinv'_le (norm_nonneg _)
                · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right hinv_diff (norm_nonneg _)
            _ = 4 * (∑ m : Fin J, ‖β' m - β m‖) + (16 * D_res * ε) * (∑ m : Fin J, ‖β m‖) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 4 * (L_β * ε) + (16 * D_res * ε) * M_β :=
                add_le_add (mul_le_mul_of_nonneg_left hβ_diff (by norm_num))
                  (mul_le_mul_of_nonneg_left hβ_sum (by positivity))
            _ = C_step * ε := by dsimp only [C_step]; ring
            _ ≤ C_next * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε0
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact (hA_lt s hlt).trans (le_max_left _ _)
      · subst heq; exact hAk_and_Ck.1
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact hpiv_lt s hlt
      · subst heq; exact hpiv_k
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact (hC_lt s hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0)
      · subst heq; exact hAk_and_Ck.2

/- #### 4.6 `DiagonalData` Package and Active Nondegeneracy (Lemma 3.2) -/

/-- Spectral coordinate package on diagonal orbits (Lemma 3.1 + Equations (14)–(15)). -/
structure DiagonalData {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (δ : ℝ) (r L : ℕ) (ζ : ℝ) where
  lam : ℝ
  hlam_lo : δ / 8 ≤ lam
  hlam_hi : lam ≤ δ / 4
  m_rank : G → ℕ
  hm_rank_le : ∀ d, m_rank d ≤ r
  U : G × G → Matrix G (Fin r) ℂ
  hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z
  hU_act : ∀ z, (U z)ᴴ * U z =
    Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0)
  u : G × G → Fin r → ℂ
  hu_def : ∀ z, u z = (U z)ᴴ *ᵥ vVec f z
  ℓ : G × G → Fin r → ℂ
  hℓ_def : ∀ z k, ℓ z k = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k
  σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ
  hσ_def : ∀ h z, (σ h z : Matrix (Fin r) (Fin r) ℂ) =
    (U (z + (h, h)))ᴴ * shiftMat h * U z +
      (1 - Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0))
  Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ
  hΦ_def : ∀ z, Φ z = σ z.2 (z.1 - z.2, 0)
  u0 : G → Fin r → ℂ
  hu0_def : ∀ d, u0 d = u (d, 0)
  ℓ_tilde : G × G → Fin r → ℂ
  hℓ_tilde_step : IsStep L ℓ_tilde
  hℓ_tilde_norm : ∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2
  hℓ_tilde_err : ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2) ≤ ζ ^ 2
  σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ
  hσ_tilde_step : ∀ h, IsStep L (σ_tilde h)
  hσ_tilde_err : ∀ h, ravg (fun z : G × G =>
    frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2

/-- Active-coordinate projection `P_act(d) = diag(1_{k < m_rank d})`. -/
def DiagonalData.P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun k : Fin r => if k.val < D.m_rank d then (1 : ℂ) else 0)

lemma DiagonalData.P_act_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    (D.P_act d).IsHermitian := by
  ext i j
  simp only [DiagonalData.P_act, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · simp [hij, Ne.symm hij]

lemma DiagonalData.P_act_mul_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    D.P_act d * D.P_act d = D.P_act d := by
  unfold DiagonalData.P_act
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> simp

lemma DiagonalData.U_mul_P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.U z * D.P_act (z.1 - z.2) = D.U z := by
  have h0 : frobSq (D.U z - D.U z * D.P_act (z.1 - z.2)) = 0 := by
    rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      (D.P_act_isHermitian _).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : (D.U z)ᴴ * D.U z = D.P_act (z.1 - z.2) := D.hU_act z
    have h2 : (D.U z)ᴴ * (D.U z * D.P_act (z.1 - z.2)) = D.P_act (z.1 - z.2) := by
      rw [← Matrix.mul_assoc, h1, D.P_act_mul_self]
    have h3 : D.P_act (z.1 - z.2) * (D.U z)ᴴ * D.U z = D.P_act (z.1 - z.2) := by
      rw [Matrix.mul_assoc, h1, D.P_act_mul_self]
    have h4 : D.P_act (z.1 - z.2) * (D.U z)ᴴ * (D.U z * D.P_act (z.1 - z.2)) = D.P_act (z.1 - z.2) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.U z)ᴴ, h1, D.P_act_mul_self, D.P_act_mul_self]
    rw [h1, h2, h3, h4]; simp
  exact (sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)).symm

lemma DiagonalData.P_mat_mul_U {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    P_mat f D.lam z * D.U z = D.U z := by
  rw [← D.hU_proj z, Matrix.mul_assoc, D.hU_act z]
  exact D.U_mul_P_act z

lemma DiagonalData.U_mul_σ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) = shiftMat h * D.U z := by
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  rw [D.hσ_def h z, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
  have hinact : D.U (z + (h, h)) - D.U (z + (h, h)) * D.P_act (z.1 - z.2) = 0 := by
    rw [← hd, D.U_mul_P_act (z + (h, h)), sub_self]
  change D.U (z + (h, h)) * ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z) +
    (D.U (z + (h, h)) - D.U (z + (h, h)) * D.P_act (z.1 - z.2)) = shiftMat h * D.U z
  rw [hinact, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.hU_proj (z + (h, h)),
    P_mat_translate, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (shiftMat h)ᴴ, show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
    Matrix.one_mul, Matrix.mul_assoc (shiftMat h), D.P_mat_mul_U z]

lemma DiagonalData.σ_comm_P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2) =
      D.P_act (z.1 - z.2) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) := by
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  have hPU : D.P_act (z.1 - z.2) * (D.U (z + (h, h)))ᴴ = (D.U (z + (h, h)))ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (h, h)))
    rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd] at h1
    exact h1
  rw [D.hσ_def h z]
  change ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z + (1 - D.P_act (z.1 - z.2))) * D.P_act (z.1 - z.2) =
    D.P_act (z.1 - z.2) * ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z + (1 - D.P_act (z.1 - z.2)))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    D.P_act_mul_self, sub_self, add_zero, add_zero,
    Matrix.mul_assoc, Matrix.mul_assoc, D.U_mul_P_act z,
    ← Matrix.mul_assoc (D.P_act _), ← Matrix.mul_assoc (D.P_act _), hPU, Matrix.mul_assoc]

lemma DiagonalData.σ_cocycle {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h k : G) (z : G × G) :
    D.σ h (z + (k, k)) * D.σ k z = D.σ (h + k) z := by
  apply Subtype.ext
  have hd : (z + (k, k)).1 - (z + (k, k)).2 = z.1 - z.2 := by simp
  have hz : z + (k, k) + (h, h) = z + (h + k, h + k) := by ext <;> dsimp <;> abel
  have hPU_hk : D.P_act (z.1 - z.2) * (D.U (z + (h + k, h + k)))ᴴ = (D.U (z + (h + k, h + k)))ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (h + k, h + k)))
    have hd2 : (z + (h + k, h + k)).1 - (z + (h + k, h + k)).2 = z.1 - z.2 := by simp
    rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd2] at h1
    exact h1
  have hU_k_P : (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z * (1 - D.P_act (z.1 - z.2)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc ((D.U (z + (k, k)))ᴴ * shiftMat k),
      D.U_mul_P_act z, sub_self]
  change (D.σ h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) * (D.σ k z : Matrix (Fin r) (Fin r) ℂ) =
    (D.σ (h + k) z : Matrix (Fin r) (Fin r) ℂ)
  rw [D.hσ_def h (z + (k, k)), D.hσ_def k z, D.hσ_def (h + k) z, hz]
  change ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k)) + (1 - D.P_act ((z + (k, k)).1 - (z + (k, k)).2))) *
      ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z + (1 - D.P_act (z.1 - z.2))) =
    (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z + (1 - D.P_act (z.1 - z.2))
  rw [hd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h11 : ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) *
      ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z) =
      (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z := by
    calc ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) *
          ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z)
        = (D.U (z + (h + k, h + k)))ᴴ * shiftMat h * (D.U (z + (k, k)) * (D.U (z + (k, k)))ᴴ) *
            shiftMat k * D.U z := by simp only [Matrix.mul_assoc]
      _ = (D.U (z + (h + k, h + k)))ᴴ * shiftMat h * P_mat f D.lam (z + (k, k)) * shiftMat k * D.U z := by
          rw [D.hU_proj]
      _ = (D.U (z + (h + k, h + k)))ᴴ * (shiftMat h * shiftMat k) * (P_mat f D.lam z * D.U z) := by
          rw [P_mat_translate]
          have hss : (shiftMat k)ᴴ * shiftMat k = 1 := Unitary.coe_star_mul_self (shiftU k)
          calc (D.U (z + (h + k, h + k)))ᴴ * shiftMat h *
                (shiftMat k * P_mat f D.lam z * (shiftMat k)ᴴ) * shiftMat k * D.U z
              = (D.U (z + (h + k, h + k)))ᴴ * (shiftMat h * shiftMat k) * P_mat f D.lam z *
                  ((shiftMat k)ᴴ * shiftMat k) * D.U z := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hss, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z := by
          rw [D.P_mat_mul_U z, ← shiftMat_add h k]
  have h12 : ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) * (1 - D.P_act (z.1 - z.2)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h), ← hd, D.U_mul_P_act, sub_self]
  have h21 : (1 - D.P_act (z.1 - z.2)) * ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z) = 0 := by
    have hPU_k : D.P_act (z.1 - z.2) * (D.U (z + (k, k)))ᴴ = (D.U (z + (k, k)))ᴴ := by
      have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (k, k)))
      rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd] at h1
      exact h1
    calc (1 - D.P_act (z.1 - z.2)) * ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z)
        = (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z -
            D.P_act (z.1 - z.2) * (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z := by
          rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPU_k, sub_self]
  have h22 : (1 - D.P_act (z.1 - z.2)) * (1 - D.P_act (z.1 - z.2)) = 1 - D.P_act (z.1 - z.2) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, D.P_act_mul_self]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel
  rw [h11, h12, h21, h22, add_zero, zero_add]

lemma DiagonalData.Φ_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.Φ (z + (h, h)) = D.σ h z * D.Φ z := by
  rw [D.hΦ_def (z + (h, h)), D.hΦ_def z]
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
  have hadd : (z + (h, h)).2 = h + z.2 := by simp [add_comm]
  rw [hd, hadd, ← D.σ_cocycle h z.2 (z.1 - z.2, 0), hz]

lemma DiagonalData.u_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.u (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u z := by
  rw [D.hu_def (z + (h, h)), D.hu_def z, vVec_translate, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hsig : (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (D.U z)ᴴ = (D.U (z + (h, h)))ᴴ * shiftMat h := by
    have h2 : D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) = shiftMat h * D.U z := D.U_mul_σ h z
    have h3 : (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * (D.U (z + (h, h)))ᴴ = (D.U z)ᴴ * (shiftMat h)ᴴ := by
      rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_mul]
    have h4 := congr_arg (fun M => (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * M * shiftMat h) h3
    rw [← Matrix.mul_assoc (D.σ h z : Matrix (Fin r) (Fin r) ℂ),
      show (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 from
        Unitary.coe_mul_star_self (D.σ h z),
      Matrix.one_mul,
      Matrix.mul_assoc (D.σ h z : Matrix (Fin r) (Fin r) ℂ), Matrix.mul_assoc (D.U z)ᴴ,
      show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
      Matrix.mul_one] at h4
    exact h4.symm
  exact hsig.symm

lemma DiagonalData.u_eq_Φ_mulVec_u0 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.u z = (D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2) := by
  have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
  rw [D.hΦ_def z, D.hu0_def, ← D.u_translate z.2 (z.1 - z.2, 0), hz]

lemma DiagonalData.u_active {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.P_act (z.1 - z.2) *ᵥ D.u z = D.u z := by
  rw [D.hu_def z, Matrix.mulVec_mulVec]
  congr 1
  have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act z)
  rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq] at h1
  exact h1

lemma DiagonalData.u_norm_sq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    ∑ k : Fin r, ‖D.u z k‖ ^ 2 ≤ 1 := by
  have h1 : (∑ k : Fin r, ‖D.u z k‖ ^ 2 : ℝ) = ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 := by
    have hl : (∑ k : Fin r, ‖D.u z k‖ ^ 2 : ℝ) = (star (D.u z) ⬝ᵥ D.u z).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hr : (∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 : ℝ) =
        (star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hl, hr]; congr 1
    rw [D.hu_def z, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, D.hU_proj z,
      Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, P_mat_mul_self]
  rw [h1]
  have hP_le : ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 ≤ ∑ i : G, ‖vVec f z i‖ ^ 2 := by
    have hpsd : ((A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0)).PosSemidef := by
      apply cfc_posSemidef; intro k; split_ifs <;> norm_num
    have hmat : (A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0) =
        1 - P_mat f D.lam z := by
      have hadd : (A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0) +
          P_mat f D.lam z = 1 := by
        unfold P_mat; rw [cfc_add_cfc]
        have : (fun s => 1 - (if D.lam < s then (1 : ℝ) else 0) + (if D.lam < s then (1 : ℝ) else 0)) =
            fun _ => (1 : ℝ) := by ext s; ring
        rw [this, cfc_const_one]
      exact eq_sub_of_add_eq hadd
    have hre := hpsd.re_dotProduct_nonneg (vVec f z)
    rw [hmat, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re] at hre
    have hv : (star (vVec f z) ⬝ᵥ vVec f z).re = ∑ i : G, ‖vVec f z i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hPv : (star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re =
        ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 := by
      have : star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) =
          star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) := by
        rw [Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, P_mat_mul_self]
      rw [this, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    linarith
  exact hP_le.trans (vVec_norm_sq_le_one hf z)

lemma DiagonalData.ℓ_norm_sq_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 ≤ D.lam⁻¹ := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have h1 : ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f D.lam z 0 0).re := by
    have hP00 : P_mat f D.lam z 0 0 = ∑ k : Fin r, D.U z 0 k * star (D.U z 0 k) := by
      rw [← D.hU_proj z, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [hP00, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.hℓ_def z k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hNpos.le, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [h1]
  exact P_mat_diag_le hf hlam z 0

lemma DiagonalData.corr_f_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) :
    cubeAvg f - D.lam ≤ ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam0 : 0 ≤ D.lam := le_trans (by positivity) D.hlam_lo
  have hpt : ∀ z : G × G, ∑ k : Fin r, D.ℓ z k * D.u z k =
      (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (P_mat f D.lam z *ᵥ vVec f z) 0 := by
    intro z
    rw [← D.hU_proj z, ← Matrix.mulVec_mulVec, ← D.hu_def z, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.hℓ_def z k]; ring
  have havg_eq : ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) =
      ravg (fun z : G × G => ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2) := by
    have hshift : ∀ i : G,
        ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) =
        ravg (fun z : G × G => ((Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) := by
      intro i
      rw [← ravg_add_right (i, i) (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)]
      refine ravg_congr fun z => ?_
      rw [hpt (z + (i, i)), P_mat_translate, vVec_translate, Matrix.mulVec_mulVec,
        Matrix.mul_assoc _ (shiftMat i)ᴴ,
        show (shiftMat i)ᴴ * shiftMat i = 1 from Unitary.coe_star_mul_self (shiftU i),
        Matrix.mul_one, ← Matrix.mulVec_mulVec, shiftMat_mulVec, zero_add]
      have hfz : f (z + (i, i)) = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * star (vVec f z i) := by
        simp only [vVec, star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        have hsc : (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne'
        rw [← mul_assoc, hsc, one_mul]
      rw [hfz]
      have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
          (Fintype.card G : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hNpos.le
      have hmul : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * star (vVec f z i) *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (P_mat f D.lam z *ᵥ vVec f z) i) =
          ((Fintype.card G : ℝ) : ℂ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i) := by
        calc _ = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
              (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i) := by ring
          _ = _ := by rw [hsqC]; push_cast; rfl
      rw [hmul, Complex.re_ofReal_mul]
    calc ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)
        = ravg (fun _i : G => ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)) :=
          (ravg_const _).symm
      _ = ravg (fun i : G => ravg (fun z : G × G =>
            (Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) :=
          ravg_congr hshift
      _ = ravg (fun z : G × G => ravg (fun i : G =>
            (Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) :=
          ravg_comm _
      _ = ravg (fun z : G × G => ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2) := by
          refine ravg_congr fun z => ?_
          unfold ravg
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
          have h1 : (∑ i : G, (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re) =
              (star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re := by
            rw [dotProduct, Complex.re_sum]; rfl
          have h2 : star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) =
              star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) := by
            rw [Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec, P_mat_mul_self]
          rw [h1, h2, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [havg_eq]
  exact ravg_P_mat_vVec_ge hf hlam0

/-- Cross-version of `ravg_vVec_A_mat`: `E_z Re ⟨v_g(z), A_f(z) v_g(z)⟩ = E_t Re E_z Δ_t g(z) w_f(t, z)`. -/
lemma ravg_vVec_A_mat_cross {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f g : G × G → ℂ) :
    ravg (fun z : G × G => (star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z)).re) =
      ravg (fun t : G => (avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g z * wKer f t z)).re) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ z : G × G,
      star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z) =
      avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) := by
    intro z
    rw [dotProduct]
    unfold avg A_mat vVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      have : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
      exact_mod_cast this
    have hj : z + (i, i) + (j - i, j - i) = z + (j, j) := by ext <;> simp
    simp only [multiplicativeDerivative, hj, Complex.star_def]
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * g (z + (i, i)) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i)) *
            ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (g (z + (j, j)))))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) *
          (g (z + (i, i)) * (starRingEnd ℂ) (g (z + (j, j))) * wKer f (j - i) (z + (i, i))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  have h1 : ravg (fun z : G × G => (star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z)).re) =
      (avg (fun z : G × G => avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))))).re := by
    rw [← avg_re]; congr 1; exact avg_congr hpt
  rw [h1, avg_comm]
  have hshift : ∀ i : G,
      avg (fun z : G × G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) =
      avg (fun t : G => avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g z * wKer f t z)) := by
    intro i
    rw [avg_add_right (i, i) (fun z : G × G => avg (fun j : G =>
      multiplicativeDerivative (j - i, j - i) g z * wKer f (j - i) z))]
    rw [avg_comm]
    let e : G ≃ G := Equiv.subRight i
    rw [← avg_equiv e.symm]
    refine avg_congr fun t => ?_
    simp [e]
  simp_rw [hshift, avg_const]
  rw [avg_re]

lemma boxNorm4'_star {G : Type*} [Fintype G] [Nonempty G] (h : G × G → ℂ) :
    boxNorm4' (fun z => star (h z)) = boxNorm4' h := by
  unfold boxNorm4'
  have hconj : avg (fun w : G × G × G × G =>
        star (h (w.1, w.2.2.1)) * star (star (h (w.1, w.2.2.2))) *
        star (star (h (w.2.1, w.2.2.1))) * star (h (w.2.1, w.2.2.2))) =
      star (avg (fun w : G × G × G × G =>
        h (w.1, w.2.2.1) * star (h (w.1, w.2.2.2)) *
        star (h (w.2.1, w.2.2.1)) * h (w.2.1, w.2.2.2))) := by
    unfold avg
    simp only [star_mul', Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
  rw [hconj, Complex.star_def, Complex.conj_re]

/-- Lemma 3.2 (Nondegeneracy of the active space): every active equivariant 1-bounded vector field
`F` produces a 1-bounded scalar function `g(z) = λ ℓ(z) F(z)` with `cubeAvg g ≥ λ^{12} ‖F‖₂⁸`. -/
lemma DiagonalData.active_nondegeneracy {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (F : G × G → Fin r → ℂ)
    (hF_norm : ∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1)
    (hF_act : ∀ z, D.P_act (z.1 - z.2) *ᵥ F z = F z)
    (hF_equiv : ∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) :
    let g : G × G → ℂ := fun z => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k
    (∀ z, ‖g z‖ ≤ 1) ∧
    D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤ cubeAvg g := by
  intro g
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hlam1 : D.lam ≤ 1 := le_trans D.hlam_hi (by linarith)
  have hg_bound : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    have hcs : ‖∑ k : Fin r, D.ℓ z k * F z k‖ ^ 2 ≤
        (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖F z k‖ ^ 2) := by
      have h1 : ‖∑ k : Fin r, D.ℓ z k * F z k‖ ≤ ∑ k : Fin r, ‖D.ℓ z k‖ * ‖F z k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin r => ‖D.ℓ z k‖)
        (fun k : Fin r => ‖F z k‖)
      nlinarith [norm_nonneg (∑ k : Fin r, D.ℓ z k * F z k)]
    have hℓ := D.ℓ_norm_sq_le hf hδ z
    have hF := hF_norm z
    have hsq : ‖g z‖ ^ 2 ≤ 1 := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_pow]
      have hprod : (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖F z k‖ ^ 2) ≤ D.lam⁻¹ * 1 :=
        mul_le_mul hℓ hF (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.mpr hlam.le)
      have hle : D.lam ^ 2 * ‖∑ k : Fin r, D.ℓ z k * F z k‖ ^ 2 ≤ D.lam ^ 2 * D.lam⁻¹ :=
        mul_le_mul_of_nonneg_left (hcs.trans (by linarith)) (sq_nonneg _)
      have hsimp : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hlam.ne']
      linarith
    nlinarith [norm_nonneg (g z)]
  refine ⟨hg_bound, ?_⟩
  -- Let `g' = star ∘ g`, so `vVec g' z = D.lam • (D.U z *ᵥ F z)`.
  let g' : G × G → ℂ := fun z => star (g z)
  have hvg' : ∀ z : G × G, vVec g' z = (D.lam : ℂ) • (D.U z *ᵥ F z) := by
    intro z; ext h
    simp only [vVec, g', g, star_star, Pi.smul_apply, smul_eq_mul]
    rw [hF_equiv h z]
    have hsum : ∑ k : Fin r, D.ℓ (z + (h, h)) k * ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) k =
        (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (D.U z *ᵥ F z) h := by
      have h1 : ∑ k : Fin r, D.ℓ (z + (h, h)) k * ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) k =
          (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
            ((D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ)) *ᵥ F z) 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [D.hℓ_def (z + (h, h)) k]; ring
      rw [h1, D.U_mul_σ h z, ← Matrix.mulVec_mulVec, shiftMat_mulVec, zero_add]
    rw [hsum]
    have hsc : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr hNpos).ne'
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
          ((D.lam : ℂ) * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (D.U z *ᵥ F z) h))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
          ((D.lam : ℂ) * (D.U z *ᵥ F z) h) := by ring
      _ = (D.lam : ℂ) * (D.U z *ᵥ F z) h := by rw [hsc, one_mul]
  -- Lower bound: `D.lam ^ 3 * ∑ k, ‖F z k‖^2 ≤ Re ⟨vVec g' z, A_mat f z *ᵥ vVec g' z⟩`.
  have hlower : ∀ z : G × G,
      D.lam ^ 3 * (∑ k : Fin r, ‖F z k‖ ^ 2) ≤ (star (vVec g' z) ⬝ᵥ (A_mat f z *ᵥ vVec g' z)).re := by
    intro z
    have hpsd : ((A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0)).PosSemidef := by
      apply cfc_posSemidef; intro k
      have hk := A_mat_eigenvalues_nonneg f z k
      split_ifs with hlt <;> linarith
    have hmat : (A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0) =
        A_mat f z - (D.lam : ℂ) • P_mat f D.lam z := by
      have hadd : (A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0) +
          (D.lam : ℂ) • P_mat f D.lam z = A_mat f z := by
        have hc : (D.lam : ℂ) • P_mat f D.lam z =
            (A_mat_isHermitian f z).cfc (fun s => D.lam * if D.lam < s then (1 : ℝ) else 0) := by
          unfold P_mat
          have h1 : (A_mat_isHermitian f z).cfc (fun s => D.lam * if D.lam < s then (1 : ℝ) else 0) =
              (A_mat_isHermitian f z).cfc (fun _ => D.lam) *
                (A_mat_isHermitian f z).cfc (fun s => if D.lam < s then (1 : ℝ) else 0) := by
            rw [cfc_mul_cfc]
          rw [h1]
          have h2 : (A_mat_isHermitian f z).cfc (fun _ => D.lam) = (D.lam : ℂ) • (1 : Matrix G G ℂ) := by
            unfold Matrix.IsHermitian.cfc
            have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => D.lam) ∘ (A_mat_isHermitian f z).eigenvalues) =
                (D.lam : ℂ) • (1 : Matrix G G ℂ) := by
              ext a b; by_cases h : a = b <;> simp [h]
            rw [this, map_smul, map_one]
          rw [h2, Matrix.smul_mul, Matrix.one_mul]
        rw [hc, cfc_add_cfc]
        have : (fun s => s - D.lam * (if D.lam < s then (1 : ℝ) else 0) +
            D.lam * (if D.lam < s then (1 : ℝ) else 0)) = id := by ext s; simp
        rw [this, cfc_id]
      exact eq_sub_of_add_eq hadd
    have hre := hpsd.re_dotProduct_nonneg (vVec g' z)
    rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hre
    have hPv : P_mat f D.lam z *ᵥ vVec g' z = vVec g' z := by
      rw [hvg' z, Matrix.mulVec_smul, Matrix.mulVec_mulVec, D.P_mat_mul_U z]
    have hv_norm : (star (vVec g' z) ⬝ᵥ vVec g' z).re = D.lam ^ 2 * ∑ k : Fin r, ‖F z k‖ ^ 2 := by
      rw [hvg' z, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hUF : star (D.U z *ᵥ F z) ⬝ᵥ (D.U z *ᵥ F z) = star (F z) ⬝ᵥ F z := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, D.hU_act z]
        change star (F z) ⬝ᵥ (D.P_act (z.1 - z.2) *ᵥ F z) = star (F z) ⬝ᵥ F z
        rw [hF_act z]
      rw [hUF, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq]
      congr 1
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hPv, hv_norm] at hre
    linarith
  have hstep1 : D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) ≤
      ravg (fun t : G => (avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g' z * wKer f t z)).re) := by
    rw [← ravg_vVec_A_mat_cross, ← ravg_const_mul]
    exact ravg_mono hlower
  -- Upper bound for each `t`: `‖avg_z Δ_t g'(z) wKer f t z‖^4 ≤ boxNorm4' (Δ_t g)`.
  have hupper : ∀ t : G,
      ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4 ≤
        boxNorm4' (multiplicativeDerivative (t, t) g) := by
    intro t
    have hmd_f : ∀ w : G × G, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
      simp only [multiplicativeDerivative, norm_mul, norm_star]
      exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
    have hsplit : avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z) =
        avg (fun p : G × G => multiplicativeDerivative (t, t) f p *
          avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))) := by
      unfold wKer
      conv_lhs =>
        arg 1; intro z; rw [← avg_const_mul]
      rw [avg_comm]
      refine avg_congr fun p => ?_
      rw [← avg_const_mul]
      refine avg_congr fun z => ?_; ring
    have h1 : ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ≤
        ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖) := by
      rw [hsplit]
      exact (norm_avg_le _).trans (ravg_mono fun p => by
        rw [norm_mul]
        calc ‖multiplicativeDerivative (t, t) f p‖ * _
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (hmd_f p) (norm_nonneg _)
          _ = _ := one_mul _)
    have hpt4 : ∀ p : G × G,
        ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖ ^ 4 ≤
        boxNorm4' (multiplicativeDerivative (t, t) g) := by
      intro p
      have hbox_eq : boxNorm4' (multiplicativeDerivative (t, t) g') =
          boxNorm4' (multiplicativeDerivative (t, t) g) := by
        have hfn : multiplicativeDerivative (t, t) g' = fun z => star (multiplicativeDerivative (t, t) g z) := by
          ext z; simp [multiplicativeDerivative, g', star_mul']
        rw [hfn, boxNorm4'_star]
      rw [← hbox_eq]
      have hassoc : avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2)))) =
          avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))) :=
        avg_congr fun z => by ring
      rw [hassoc]
      exact norm_avg_mul_prod_pow_four_le_boxNorm4'
        (multiplicativeDerivative (t, t) g')
        (u := fun a => star (multiplicativeDerivative (t, t) f (a, p.2)))
        (v := fun b => star (multiplicativeDerivative (t, t) f (p.1, b)))
        (fun a => by rw [norm_star]; exact hmd_f _)
        (fun b => by rw [norm_star]; exact hmd_f _)
    have havg_pow4 : ∀ (Y : G × G → ℝ), (∀ p, 0 ≤ Y p) → (ravg Y) ^ 4 ≤ ravg (fun p => (Y p) ^ 4) := by
      intro Y hY
      have h1' := ravg_sq_le_ravg_sq Y
      have h2' := ravg_sq_le_ravg_sq (fun p => (Y p) ^ 2)
      have hnn : 0 ≤ (ravg Y) ^ 2 := sq_nonneg _
      calc (ravg Y) ^ 4 = ((ravg Y) ^ 2) ^ 2 := by ring
        _ ≤ (ravg (fun p => (Y p) ^ 2)) ^ 2 := by nlinarith
        _ ≤ ravg (fun p => ((Y p) ^ 2) ^ 2) := h2'
        _ = ravg (fun p => (Y p) ^ 4) := ravg_congr fun p => by ring
    have hnn1 : 0 ≤ ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
        (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
          star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖) :=
      ravg_nonneg fun _ => norm_nonneg _
    calc ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4
        ≤ (ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖)) ^ 4 :=
          pow_le_pow_left₀ hnn1 h1 4
      _ ≤ ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖ ^ 4) :=
          havg_pow4 _ (fun _ => norm_nonneg _)
      _ ≤ ravg (fun _ : G × G => boxNorm4' (multiplicativeDerivative (t, t) g)) := ravg_mono hpt4
      _ = boxNorm4' (multiplicativeDerivative (t, t) g) := ravg_const _
  -- Combine `hstep1` and `hupper` using Jensen for `x^4` over `t : G`.
  have hlhs_nn : 0 ≤ D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) :=
    mul_nonneg (pow_nonneg hlam.le 3) (ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle_norm : D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) ≤
      ravg (fun t : G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖) :=
    hstep1.trans (ravg_mono fun t => Complex.re_le_norm _)
  have hpow4_t : (ravg (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖)) ^ 4 ≤
      ravg (fun t : G => ‖avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4) := by
    have h1' := ravg_sq_le_ravg_sq (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖)
    have h2' := ravg_sq_le_ravg_sq (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 2)
    calc (ravg _) ^ 4 = ((ravg _) ^ 2) ^ 2 := by ring
      _ ≤ (ravg (fun t => _ ^ 2)) ^ 2 := by nlinarith [sq_nonneg (ravg (fun t : G =>
          ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖))]
      _ ≤ ravg (fun t => (_ ^ 2) ^ 2) := h2'
      _ = ravg (fun t => _ ^ 4) := ravg_congr fun _ => by ring
  calc D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4
      = (D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 := by ring
    _ ≤ (ravg (fun t : G => ‖avg (fun z : G × G =>
          multiplicativeDerivative (t, t) g' z * wKer f t z)‖)) ^ 4 :=
        pow_le_pow_left₀ hlhs_nn hle_norm 4
    _ ≤ ravg (fun t : G => ‖avg (fun z : G × G =>
          multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4) := hpow4_t
    _ ≤ ravg (fun t : G => boxNorm4' (multiplicativeDerivative (t, t) g)) := ravg_mono hupper
    _ = cubeAvg g := by unfold cubeAvg; exact ravg_congr fun t => (boxNorm4_eq_boxNorm4' _).symm

/- #### 4.7 Existence of Spectral Coordinates (Lemma 3.1 + Appendix B) -/

/-- Exact rank of `P_mat f lam z` depends only on the diagonal `d = z.1 - z.2`. -/
lemma P_mat_card_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) (h : G) :
    (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f (z + (h, h))).eigenvalues i)).card =
    (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card := by
  have htr : (P_mat f lam (z + (h, h))).trace = (P_mat f lam z).trace := by
    rw [P_mat_translate, Matrix.trace_mul_cycle,
      show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h), Matrix.one_mul]
  rw [P_mat_trace_eq_card, P_mat_trace_eq_card] at htr
  exact Nat.cast_injective htr

/-- Fallback orthonormal frame `U_fallback` for `P_mat f lam z` built directly from its eigenbasis. -/
lemma exists_orthonormal_U_of_P_mat {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) {r : ℕ}
    (hm : (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card ≤ r) :
    let m := (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card
    ∃ U : Matrix G (Fin r) ℂ,
      U * Uᴴ = P_mat f lam z ∧
      Uᴴ * U = Matrix.diagonal (fun k : Fin r => if k.val < m then (1 : ℂ) else 0) := by
  classical
  intro m
  let hA := A_mat_isHermitian f z
  let S : Finset G := Finset.univ.filter (fun i : G => lam < hA.eigenvalues i)
  let eS : Fin m ≃ {x : G // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let U : Matrix G (Fin r) ℂ := fun i k =>
    if hk : k.val < m then (hA.eigenvectorBasis (eS ⟨k.val, hk⟩).1).ofLp i else 0
  refine ⟨U, ?_, ?_⟩
  · apply matrix_eq_of_mulVec_eigenvectorBasis hA
    intro j
    have hP_j : P_mat f lam z *ᵥ (hA.eigenvectorBasis j).ofLp =
        ((if lam < hA.eigenvalues j then (1 : ℝ) else 0 : ℝ) : ℂ) • (hA.eigenvectorBasis j).ofLp := by
      unfold P_mat
      exact cfc_mulVec_of_mulVec_eq hA _ (by
        have := hA.mulVec_eigenvectorBasis j
        ext i; simpa [Complex.real_smul] using congr_fun this i)
    rw [hP_j, ← Matrix.mulVec_mulVec]
    have hUh_j : Uᴴ *ᵥ (hA.eigenvectorBasis j).ofLp = fun k : Fin r =>
        if hk : k.val < m then
          if (eS ⟨k.val, hk⟩).1 = j then (1 : ℂ) else 0
        else 0 := by
      ext k
      rw [Matrix.mulVec, dotProduct]
      by_cases hk : k.val < m
      · rw [dite_eq_left hk]
        have hsum : ∑ i : G, Uᴴ k i * (hA.eigenvectorBasis j).ofLp i =
            inner ℂ (hA.eigenvectorBasis (eS ⟨k.val, hk⟩).1) (hA.eigenvectorBasis j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply]; dsimp only [U]
          rw [dite_eq_left hk, mul_comm]; rfl
        rw [hsum, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      · rw [dite_eq_right hk]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.conjTranspose_apply]; dsimp only [U]
        rw [dite_eq_right hk, star_zero, zero_mul]
    rw [hUh_j]
    by_cases hj : lam < hA.eigenvalues j
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      let idx : Fin m := eS.symm ⟨j, hjS⟩
      let k0 : Fin r := ⟨idx.val, lt_of_lt_of_le idx.isLt hm⟩
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k0]
      · have hk0 : k0.val < m := idx.isLt
        have heq : (eS ⟨k0.val, hk0⟩).1 = j := by
          have : (⟨k0.val, hk0⟩ : Fin m) = idx := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
        simp [U, dite_eq_left hk0, heq, hj]
      · intro k _ hne
        by_cases hk : k.val < m
        · have hneq : (eS ⟨k.val, hk⟩).1 ≠ j := by
            intro h
            apply hne
            have h1 : eS ⟨k.val, hk⟩ = ⟨j, hjS⟩ := Subtype.ext h
            have h2 : (⟨k.val, hk⟩ : Fin m) = idx := by
              dsimp only [idx]; rw [← h1, Equiv.symm_apply_apply]
            exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h2)
          simp [dite_eq_left hk, hneq]
        · simp [dite_eq_right hk]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · ext i
      rw [ite_eq_right hj, Complex.ofReal_zero, zero_smul, Pi.zero_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < m
      · have hneq : (eS ⟨k.val, hk⟩).1 ≠ j := by
          intro h
          have hmem := (eS ⟨k.val, hk⟩).2
          rw [h] at hmem
          exact hj (Finset.mem_filter.mp hmem).2
        simp [dite_eq_left hk, hneq]
      · simp [dite_eq_right hk]
  · ext k l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hk : k.val < m
    · by_cases hl : l.val < m
      · have hsum : ∑ i : G, Uᴴ k i * U i l =
            inner ℂ (hA.eigenvectorBasis (eS ⟨k.val, hk⟩).1) (hA.eigenvectorBasis (eS ⟨l.val, hl⟩).1) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply]; dsimp only [U]
          rw [dite_eq_left hk, dite_eq_left hl, mul_comm]; rfl
        rw [hsum, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
        by_cases hkl : k = l
        · subst hkl; simp [hk]
        · have hne : (eS ⟨k.val, hk⟩).1 ≠ (eS ⟨l.val, hl⟩).1 := fun h =>
            hkl (Fin.ext (congr_arg (Fin.val : Fin m → ℕ) (eS.injective (Subtype.ext h))))
          simp [hkl, hne]
      · have hkl : k ≠ l := fun h => hl (h ▸ hk)
        rw [ite_eq_right hkl]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [U, dite_eq_right hl]
    · have hzero : ∑ i : G, Uᴴ k i * U i l = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [Matrix.conjTranspose_apply]; dsimp only [U]
          rw [dite_eq_right hk, star_zero, zero_mul]
      rw [hzero]
      split_ifs <;> simp_all

/-- Off-diagonal entry bound `|G| * ‖P_mat f lam z i j‖ ≤ lam⁻¹`. -/
lemma P_mat_entry_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i j : G) :
    (Fintype.card G : ℝ) * ‖P_mat f lam z i j‖ ≤ lam⁻¹ := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hid : P_mat f lam z i j = star (fun x => P_mat f lam z x i) ⬝ᵥ (fun x => P_mat f lam z x j) := by
    have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) i) j
    rw [← h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsym : P_mat f lam z i x = star (P_mat f lam z x i) := by
      have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq i) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hsym]; rfl
  have hcs : ‖P_mat f lam z i j‖ ^ 2 ≤
      (∑ x : G, ‖P_mat f lam z x i‖ ^ 2) * (∑ x : G, ‖P_mat f lam z x j‖ ^ 2) := by
    rw [hid, dotProduct]
    have h1 : ‖∑ x : G, star (P_mat f lam z x i) * P_mat f lam z x j‖ ≤
        ∑ x : G, ‖P_mat f lam z x i‖ * ‖P_mat f lam z x j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_star])
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : G => ‖P_mat f lam z x i‖)
      (fun x : G => ‖P_mat f lam z x j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hcol_sq : ∀ k : G, ∑ x : G, ‖P_mat f lam z x k‖ ^ 2 = (P_mat f lam z k k).re := by
    intro k
    have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) k) k
    rw [← h1, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsym : P_mat f lam z k x = star (P_mat f lam z x k) := by
      have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq k) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hsym, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [hcol_sq i, hcol_sq j] at hcs
  have hi := P_mat_diag_le hf hlam z i
  have hj := P_mat_diag_le hf hlam z j
  have hi0 : 0 ≤ (P_mat f lam z i i).re := by rw [← hcol_sq i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj0 : 0 ≤ (P_mat f lam z j j).re := by rw [← hcol_sq j]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ((Fintype.card G : ℝ) * ‖P_mat f lam z i j‖) ^ 2 ≤ (lam⁻¹) ^ 2 := by
    calc ((Fintype.card G : ℝ) * ‖P_mat f lam z i j‖) ^ 2
        = (Fintype.card G : ℝ) ^ 2 * ‖P_mat f lam z i j‖ ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) ^ 2 * ((P_mat f lam z i i).re * (P_mat f lam z j j).re) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((Fintype.card G : ℝ) * (P_mat f lam z i i).re) *
          ((Fintype.card G : ℝ) * (P_mat f lam z j j).re) := by ring
      _ ≤ lam⁻¹ * lam⁻¹ := mul_le_mul hi hj (mul_nonneg hNpos.le hj0) (inv_nonneg.mpr hlam.le)
      _ = (lam⁻¹) ^ 2 := by ring
  nlinarith [mul_nonneg hNpos.le (norm_nonneg (P_mat f lam z i j)), inv_nonneg.mpr hlam.le]

/-- Approximating any shifted kernel function `z ↦ wKer f t (z + (s, s))` by an `IsStep L0`
function with `L0` depending ONLY on `e`. -/
lemma wKer_isStep_approx {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t s : G) {e : ℝ} (he : 0 < e) :
    let q := Nat.ceil (4 / e ^ 2)
    let M := Nat.ceil (32 / e)
    let L0 := ((2 * M + 1) * (2 * M + 1)) ^ q
    ∃ w' : G × G → ℂ, (∀ z, ‖w' z‖ ≤ 1) ∧ IsStep L0 w' ∧
      ravg (fun z : G × G => ‖wKer f t (z + (s, s)) - w' z‖ ^ 2) ≤ e ^ 2 := by
  intro q M L0
  let u : (G × G) → G → ℂ := fun p a =>
    star (multiplicativeDerivative (t, t) f (a + s, p.2)) * multiplicativeDerivative (t, t) f (p.1, p.2)
  let v : (G × G) → G → ℂ := fun p b =>
    star (multiplicativeDerivative (t, t) f (p.1, b + s))
  have hmd : ∀ w, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
    simp only [multiplicativeDerivative, norm_mul, norm_star]
    exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
  have hu : ∀ p a, ‖u p a‖ ≤ 1 := fun p a => by
    simp only [u, norm_mul, norm_star]
    exact mul_le_one_of_le_one (hmd _) (norm_nonneg _) (hmd _)
  have hv : ∀ p b, ‖v p b‖ ≤ 1 := fun p b => by
    simp only [v, norm_star]; exact hmd _
  obtain ⟨w', hw'_b, hw'_step, hw'_err⟩ := approx_prod_avg u v hu hv he
  refine ⟨w', hw'_b, hw'_step, ?_⟩
  have heq : ∀ z : G × G, wKer f t (z + (s, s)) = avg (fun p : G × G => u p z.1 * v p z.2) := by
    intro z; unfold wKer
    refine avg_congr fun p => ?_
    simp only [u, v, Prod.fst_add, Prod.snd_add]; ring
  simp_rw [heq]
  exact hw'_err

/-- Helper: Markov inequality on `ravg` for nonnegative real functions. -/
lemma ravg_indicator_le_of_ravg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {c : ℝ} (hc : 0 < c) :
    ravg (fun ω => if c < X ω then (1 : ℝ) else 0) ≤ ravg X / c := by
  classical
  have hpt : ∀ ω, (if c < X ω then (1 : ℝ) else 0) ≤ X ω / c := by
    intro ω
    split_ifs with h
    · exact (one_le_div hc).mpr h.le
    · exact div_nonneg (hX ω) hc.le
  calc ravg (fun ω => if c < X ω then (1 : ℝ) else 0)
      ≤ ravg (fun ω => X ω / c) := ravg_mono hpt
    _ = ravg (fun ω => c⁻¹ * X ω) := ravg_congr fun ω => by ring
    _ = c⁻¹ * ravg X := ravg_const_mul _ _
    _ = ravg X / c := by ring

/-- Helper 1 for `spectral_coordinates`: sample `J` columns of `√|G| P_mat` so their average
rank-1 sum approximates `P_mat` in Frobenius norm with high probability. -/
lemma spectral_sample_frame {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam B err : ℝ}
    (hlam : 0 < lam) (hlamB : lam⁻¹ ≤ B) (hB : 0 < B) (herr : 0 < err)
    {J : ℕ} (hJ : 0 < J) (hJ_ge : 4 * B ^ 2 / err ≤ (J : ℝ)) :
    ∃ ks : Fin J → G,
      ravg (fun z : G × G =>
        if frobNorm (((J : ℝ)⁻¹ : ℂ) • (∑ a : Fin J,
            Matrix.vecMulVec (fun i => (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a))
              (star (fun i => (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a)))) -
            P_mat f lam z) ≤ 1 / 2
        then (0 : ℝ) else 1) ≤ err := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let colVec : G × G → G → G → ℂ := fun z k i =>
    (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k
  let rank1Col : G → (G × G) → Matrix G G ℂ := fun k z =>
    Matrix.vecMulVec (colVec z k) (star (colVec z k))
  have hrank1_frob : ∀ k z, frobSq (rank1Col k z) ≤ B ^ 2 := by
    intro k z
    have hnorm : ∑ i : G, ‖colVec z k i‖ ^ 2 ≤ B := by
      have h1 : ∑ i : G, ‖colVec z k i‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f lam z k k).re := by
        have hkk := congr_fun (congr_fun (P_mat_mul_self f lam z) k) k
        rw [← hkk, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : P_mat f lam z k i = star (P_mat f lam z i k) := by
          have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq k) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        simp only [colVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hNpos.le, hsym]
        rw [mul_comm (star (P_mat f lam z i k)), mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1]; exact (P_mat_diag_le hf hlam z k).trans hlamB
    have hfr : frobSq (rank1Col k z) = (∑ i : G, ‖colVec z k i‖ ^ 2) ^ 2 := by
      unfold frobSq rank1Col
      have h1 : ∀ i j : G, ‖Matrix.vecMulVec (colVec z k) (star (colVec z k)) i j‖ ^ 2 =
          ‖colVec z k i‖ ^ 2 * ‖colVec z k j‖ ^ 2 := fun i j => by
        rw [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow]
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfr]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnorm 2
  have hrank1_avg : ravg (fun k : G => ravg (fun z : G × G => frobSq (rank1Col k z))) ≤ B ^ 2 :=
    (ravg_mono fun k => (ravg_mono fun z => hrank1_frob k z).trans (ravg_const _).le).trans
      (ravg_const _).le
  obtain ⟨ks, hks⟩ := hilbert_sample_matrix rank1Col hB hrank1_avg hJ
  have havg_rank1 : ∀ z, Matrix.of (fun i j => avg (fun k => rank1Col k z i j)) = P_mat f lam z := by
    intro z; ext i j
    simp only [Matrix.of_apply, avg, rank1Col, Matrix.vecMulVec_apply, Pi.star_apply, colVec,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
        (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
    have hfac : ∀ k : G, (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k *
        ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (starRingEnd ℂ) (P_mat f lam z j k)) =
        (Fintype.card G : ℂ) * (P_mat f lam z i k * P_mat f lam z k j) := by
      intro k
      have hsym : (starRingEnd ℂ) (P_mat f lam z j k) = P_mat f lam z k j := by
        have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq k) j
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      rw [hsym]
      calc _ = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
            (P_mat f lam z i k * P_mat f lam z k j) := by ring
        _ = _ := by rw [hsqC]
    simp_rw [hfac, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    have := congr_fun (congr_fun (P_mat_mul_self f lam z) i) j
    simpa [Matrix.mul_apply] using this
  let S_frame : G × G → Matrix G G ℂ := fun z =>
    ((J : ℝ)⁻¹ : ℂ) • ∑ a : Fin J, rank1Col (ks a) z
  have hS_frame_err : ravg (fun z : G × G => frobSq (S_frame z - P_mat f lam z)) ≤ B ^ 2 / (J : ℝ) := by
    have heq : ∀ z, S_frame z - P_mat f lam z =
        (J : ℂ)⁻¹ • (∑ a : Fin J, rank1Col (ks a) z) -
          Matrix.of (fun i j => avg (fun k => rank1Col k z i j)) := by
      intro z; rw [havg_rank1 z]; dsimp only [S_frame]; push_cast; rfl
    simp_rw [heq]; exact hks
  refine ⟨ks, ?_⟩
  have hle : ∀ z : G × G, (if frobNorm (S_frame z - P_mat f lam z) ≤ 1 / 2 then (0 : ℝ) else 1) ≤
      if (1 / 4 : ℝ) < frobSq (S_frame z - P_mat f lam z) then (1 : ℝ) else 0 := by
    intro z; by_cases hg : frobNorm (S_frame z - P_mat f lam z) ≤ 1 / 2
    · rw [ite_eq_left hg]; split_ifs <;> norm_num
    · rw [ite_eq_right hg]; unfold frobNorm at hg; push Not at hg
      have hgt : (1 / 4 : ℝ) < frobSq (S_frame z - P_mat f lam z) := by
        have h1 : (1 / 2 : ℝ) ^ 2 < (Real.sqrt (frobSq (S_frame z - P_mat f lam z))) ^ 2 := by nlinarith
        rw [Real.sq_sqrt (frobSq_nonneg _)] at h1; linarith
      rw [ite_eq_left hgt]
  calc ravg (fun z : G × G => if frobNorm (S_frame z - P_mat f lam z) ≤ 1 / 2 then (0 : ℝ) else 1)
      ≤ ravg (fun z : G × G => if (1 / 4 : ℝ) < frobSq (S_frame z - P_mat f lam z) then (1 : ℝ) else 0) :=
        ravg_mono hle
    _ ≤ ravg (fun z : G × G => frobSq (S_frame z - P_mat f lam z)) / (1 / 4) :=
        ravg_indicator_le_of_ravg_le _ (fun _ => frobSq_nonneg _) (by norm_num)
    _ ≤ (B ^ 2 / (J : ℝ)) / (1 / 4) := div_le_div_of_nonneg_right hS_frame_err (by norm_num)
    _ = 4 * B ^ 2 / (J : ℝ) := by ring
    _ ≤ err := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hJ)]
        have h1 := (div_le_iff₀ herr).mp hJ_ge
        linarith

/-- Helper 2 for `spectral_coordinates`: sequentially choose `r` pivoted-GS thresholds in `[1/8, 1/4]`
avoiding all `gsResid` values within `(32 * Q_gs)⁻¹`. -/
lemma spectral_choose_thresholds {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {J Q_gs : ℕ} (hQgs : 0 < Q_gs) (G_mat : Ω → Matrix (Fin J) (Fin J) ℂ) (r : ℕ) :
    ∃ τ : ℕ → ℝ,
      (∀ s < r, 1 / 8 ≤ τ s ∧ τ s ≤ 1 / 4) ∧
      ravg (fun z : Ω =>
        if ∀ s < r, ∀ j : Fin J, (32 * (Q_gs : ℝ))⁻¹ ≤ |gsResid (G_mat z) τ s j - τ s|
        then (0 : ℝ) else 1) ≤ (r : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) := by
  classical
  let η_gs : ℝ := (32 * (Q_gs : ℝ))⁻¹
  have hexists_τ : ∀ k : ℕ, ∃ τ : ℕ → ℝ,
      (∀ s < k, 1 / 8 ≤ τ s ∧ τ s ≤ 1 / 4) ∧
      ravg (fun z : Ω =>
        if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs then (1 : ℝ) else 0) ≤
        (k : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1 / 8, fun _ h => by omega, ?_⟩
      simp [ravg_const]
    | succ k ih =>
      obtain ⟨τ_prev, hτ_prev, hbad_prev⟩ := ih
      have hab : (1 / 8 : ℝ) < 1 / 4 := by norm_num
      obtain ⟨idx, ht_lo, ht_hi, ht_bad⟩ :=
        exists_grid_avoiding hab Q_gs hQgs J (fun z j => gsResid (G_mat z) τ_prev k j)
      let t_new : ℝ := 1 / 8 + (2 * (idx.val : ℝ) + 1) * ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ)))
      let τ_new : ℕ → ℝ := fun s => if s = k then t_new else τ_prev s
      have hrun_eq : ∀ (GM : Matrix (Fin J) (Fin J) ℂ) (s : ℕ), s ≤ k →
          gsRun GM τ_new s = gsRun GM τ_prev s := by
        intro GM s hs
        induction s with
        | zero => rfl
        | succ s ihs =>
          simp only [gsRun]
          rw [ihs (by omega)]
          have hτs : τ_new s = τ_prev s := ite_eq_right (by omega)
          have hpiv : gsPickPivot GM (gsRun GM τ_prev s) τ_new s =
              gsPickPivot GM (gsRun GM τ_prev s) τ_prev s := by
            unfold gsPickPivot; simp [hτs]
          rw [hpiv]
      have hres_eq : ∀ (GM : Matrix (Fin J) (Fin J) ℂ) (s : ℕ), s ≤ k → ∀ j : Fin J,
          gsResid GM τ_new s j = gsResid GM τ_prev s j := by
        intro GM s hs j; unfold gsResid; rw [hrun_eq GM s hs]
      refine ⟨τ_new, ?_, ?_⟩
      · intro s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
        · simp only [τ_new, ite_eq_right (Nat.ne_of_lt hlt)]; exact hτ_prev s hlt
        · subst heq; simp only [τ_new, ↓reduceIte]; exact ⟨ht_lo, ht_hi⟩
      · have hη_eq : η_gs = ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2 := by
          dsimp only [η_gs]; field_simp [(Nat.cast_pos.mpr hQgs).ne']; ring
        have hsub : ∀ z : Ω,
            (if ∃ s < k + 1, ∃ j : Fin J, |gsResid (G_mat z) τ_new s j - τ_new s| < η_gs then (1 : ℝ) else 0) ≤
            (if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs then (1 : ℝ) else 0) +
            (if ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤ ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2
              then (1 : ℝ) else 0) := by
          intro z
          by_cases h1 : ∃ s < k + 1, ∃ j : Fin J, |gsResid (G_mat z) τ_new s j - τ_new s| < η_gs
          · rw [ite_eq_left h1]
            obtain ⟨s, hs, j, hj⟩ := h1
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
            · have hp : ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs := by
                refine ⟨s, hlt, j, ?_⟩
                rw [hres_eq _ s (by omega) j, show τ_new s = τ_prev s from ite_eq_right (by omega)] at hj
                exact hj
              rw [ite_eq_left hp]; split_ifs <;> norm_num
            · subst s
              have hnow : ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤
                  ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2 := by
                refine ⟨j, ?_⟩
                rw [hres_eq _ k le_rfl j, show τ_new k = t_new from ite_eq_left rfl, hη_eq] at hj
                exact hj.le
              rw [ite_eq_left hnow]; split_ifs <;> norm_num
          · rw [ite_eq_right h1]; split_ifs <;> norm_num
        calc ravg (fun z : Ω =>
              if ∃ s < k + 1, ∃ j : Fin J, |gsResid (G_mat z) τ_new s j - τ_new s| < η_gs then (1 : ℝ) else 0)
            ≤ ravg (fun z : Ω =>
                (if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs then (1 : ℝ) else 0) +
                (if ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤ ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2
                  then (1 : ℝ) else 0)) := ravg_mono hsub
          _ = ravg (fun z : Ω =>
                if ∃ s < k, ∃ j : Fin J, |gsResid (G_mat z) τ_prev s j - τ_prev s| < η_gs then (1 : ℝ) else 0) +
              ravg (fun z : Ω =>
                if ∃ j : Fin J, |gsResid (G_mat z) τ_prev k j - t_new| ≤ ((1 / 4 - 1 / 8) / (2 * (Q_gs : ℝ))) / 2
                  then (1 : ℝ) else 0) := ravg_add _ _
          _ ≤ (k : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) + (J : ℝ) / (Q_gs : ℝ) := add_le_add hbad_prev ht_bad
          _ = ((k + 1 : ℕ) : ℝ) * ((J : ℝ) / (Q_gs : ℝ)) := by push_cast; ring
  obtain ⟨τ, hτ_b, hτ_bad⟩ := hexists_τ r
  refine ⟨τ, hτ_b, ?_⟩
  have heq : ∀ z : Ω,
      (if ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s| then (0 : ℝ) else 1) =
      if ∃ s < r, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs then (1 : ℝ) else 0 := by
    intro z
    by_cases hg : ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s|
    · have hno : ¬ ∃ s < r, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs := by
        push Not; exact hg
      rw [ite_eq_left hg, ite_eq_right hno]
    · have hex : ∃ s < r, ∃ j : Fin J, |gsResid (G_mat z) τ s j - τ s| < η_gs := by
        push Not at hg; exact hg
      rw [ite_eq_right hg, ite_eq_left hex]
  change ravg (fun z : Ω =>
    if ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s| then (0 : ℝ) else 1) ≤ _
  simp_rw [heq]; exact hτ_bad

lemma ravg_sum {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset ι) (g : ι → Ω → ℝ) :
    ravg (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, ravg (fun z => g i z) := by
  unfold ravg; rw [Finset.sum_comm, Finset.mul_sum]

open Classical in
/-- Helper 3 for `spectral_coordinates`: approximate a `(2 * J + 1) × (2 * J + 1)` table of
rescaled spectral-projection entries `|G| * P_mat f lam z (idx p) (idx q)` by an `IsStep L` table
within `ε_P` outside a bad set of measure `≤ p_spec + p_kern + p_w`. -/
lemma spectral_approx_P_table {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam r0 ε_P ε_w ε_step p_spec p_kern p_w : ℝ}
    (hr0 : 0 < r0) (hlam_r0 : 0 < lam - r0)
    (hεP : 0 < ε_P) (hεw : 0 < ε_w) (hεw1 : ε_w ≤ 1) (hεstep : 0 < ε_step)
    {J M : ℕ} (hM : 0 < M)
    (ns : Fin M → G)
    (hns_frob : ravg (fun z : G × G =>
      frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)) ≤ (M : ℝ)⁻¹)
    (hns_entry : ∀ z : G × G, (∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0) →
      ∀ i j : G,
        ‖(Fintype.card G : ℂ) * P_mat f lam z i j - approxPEntry hM f ns lam r0 z i j‖ ≤
          ((2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹) *
            frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ))
    {Lψ_max Lϕ_max Mϕ_max : ℝ}
    (hLψ_pos : 0 < Lψ_max)
    (hLψ_le : (2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹ ≤ Lψ_max)
    (hLϕ_le : (2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹ ≤ Lϕ_max)
    (hMϕ_le : ((lam - r0) ^ 2)⁻¹ ≤ Mϕ_max)
    (hεw_le : (Lϕ_max + 3 * Mϕ_max + 1) * ε_w ≤ ε_P / 2)
    (hspec_bad : ravg (fun z : G × G =>
      if ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0 then (0 : ℝ) else 1) ≤ p_spec)
    (hM_ge : (2 * Lψ_max / ε_P) ^ 2 / (M : ℝ) ≤ p_kern)
    (hNw_ge : ((M * M + (2 * J + 1) * M : ℕ) : ℝ) * (ε_step ^ 2 / ε_w ^ 2) ≤ p_w)
    (idx : Fin (2 * J + 1) → G) :
    let q_st := Nat.ceil (4 / ε_step ^ 2)
    let M_st := Nat.ceil (32 / ε_step)
    let L0 := ((2 * M_st + 1) * (2 * M_st + 1)) ^ q_st
    let L := L0 ^ (M * M + (2 * J + 1) * M)
    ∃ (P' : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ) (E_good : G × G → Prop),
      IsStep L P' ∧
      ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1) ≤ p_spec + p_kern + p_w ∧
      ∀ z : G × G, E_good z → ∀ p q : Fin (2 * J + 1),
        ‖P' z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q)‖ ≤ ε_P := by
  classical
  intro q_st M_st L0 L
  let N_w : ℕ := M * M + (2 * J + 1) * M
  let eNw : (Fin M × Fin M ⊕ Fin (2 * J + 1) × Fin M) ≃ Fin N_w :=
    (Fintype.equivFin _).trans (finCongr (by simp [N_w, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]))
  let tsOf : Fin N_w → G × G := fun w =>
    match eNw.symm w with
    | Sum.inl (a, b) => (ns b - ns a, ns a)
    | Sum.inr (p, a) => (idx p - ns a, ns a)
  have hstep_each : ∀ w : Fin N_w,
      ∃ fw : G × G → ℂ, (∀ z, ‖fw z‖ ≤ 1) ∧ IsStep L0 fw ∧
        ravg (fun z : G × G => ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw z‖ ^ 2) ≤ ε_step ^ 2 :=
    fun w => wKer_isStep_approx hf (tsOf w).1 (tsOf w).2 hεstep
  choose fw hfw_b hfw_step hfw_err using hstep_each
  let D' : G × G → Matrix (Fin M) (Fin M) ℂ := fun z a b =>
    ((M : ℝ)⁻¹ : ℂ) * fw (eNw (Sum.inl (a, b))) z
  let a' : G × G → Fin (2 * J + 1) → Fin M → ℂ := fun z p a =>
    (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * fw (eNw (Sum.inr (p, a))) z
  let P' : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ := fun z p q =>
    approxPEntryRaw (D' z) (a' z p) (a' z q) lam r0
  have hP'_step : IsStep L P' := by
    have htuple : IsStep (L0 ^ Fintype.card (Fin N_w)) (fun z w => fw w z) := isStep_pi hfw_step
    have htuple' : IsStep L (fun z w => fw w z) := by simpa [L, N_w, Fintype.card_fin] using htuple
    refine isStep_map htuple' (fun vals p q =>
      approxPEntryRaw
        (fun a b => ((M : ℝ)⁻¹ : ℂ) * vals (eNw (Sum.inl (a, b))))
        (fun a => (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * vals (eNw (Sum.inr (p, a))))
        (fun a => (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * vals (eNw (Sum.inr (q, a))))
        lam r0)
  let E_spec : G × G → Prop := fun z => ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0
  let E_kern : G × G → Prop := fun z =>
    frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) ≤ (ε_P / (2 * Lψ_max)) ^ 2
  let E_w : G × G → Prop := fun z =>
    ∀ w : Fin N_w, ‖fw w z - wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2))‖ ≤ ε_w
  let E_good : G × G → Prop := fun z => E_spec z ∧ E_kern z ∧ E_w z
  have hprob_kern : ravg (fun z : G × G => if E_kern z then (0 : ℝ) else 1) ≤ p_kern := by
    have heq : ∀ z : G × G, (if E_kern z then (0 : ℝ) else 1) =
        if (ε_P / (2 * Lψ_max)) ^ 2 < frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)
          then (1 : ℝ) else 0 := by
      intro z; by_cases h : E_kern z
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h)]
      · rw [ite_eq_right h, ite_eq_left (not_le.mp h)]
    simp_rw [heq]
    calc ravg _ ≤ ravg (fun z : G × G => frobSq (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ)) /
          (ε_P / (2 * Lψ_max)) ^ 2 :=
          ravg_indicator_le_of_ravg_le _ (fun _ => frobSq_nonneg _) (by positivity)
      _ ≤ (M : ℝ)⁻¹ / (ε_P / (2 * Lψ_max)) ^ 2 := div_le_div_of_nonneg_right hns_frob (by positivity)
      _ = (2 * Lψ_max / ε_P) ^ 2 / (M : ℝ) := by field_simp [hεP.ne', hLψ_pos.ne', (Nat.cast_pos.mpr hM).ne']
      _ ≤ p_kern := hM_ge
  have hprob_w : ravg (fun z : G × G => if E_w z then (0 : ℝ) else 1) ≤ p_w := by
    have hpt : ∀ z : G × G, (if E_w z then (0 : ℝ) else 1) ≤
        ∑ w : Fin N_w, if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
          then (1 : ℝ) else 0 := by
      intro z; by_cases h : E_w z
      · rw [ite_eq_left h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · rw [ite_eq_right h]; dsimp only [E_w] at h; push Not at h
        obtain ⟨w0, hw0⟩ := h
        have hgt : ε_w ^ 2 < ‖wKer f (tsOf w0).1 (z + ((tsOf w0).2, (tsOf w0).2)) - fw w0 z‖ ^ 2 := by
          rw [norm_sub_rev]; nlinarith [norm_nonneg (fw w0 z - wKer f (tsOf w0).1 (z + ((tsOf w0).2, (tsOf w0).2)))]
        calc (1 : ℝ) = if ε_w ^ 2 < ‖wKer f (tsOf w0).1 (z + ((tsOf w0).2, (tsOf w0).2)) - fw w0 z‖ ^ 2
              then 1 else 0 := (ite_eq_left hgt).symm
          _ ≤ ∑ w : Fin N_w, if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
              then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun w : Fin N_w => if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
                  then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ w0)
    calc ravg (fun z : G × G => if E_w z then (0 : ℝ) else 1)
        ≤ ravg (fun z : G × G => ∑ w : Fin N_w,
            if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
              then (1 : ℝ) else 0) := ravg_mono hpt
      _ = ∑ w : Fin N_w, ravg (fun z : G × G =>
            if ε_w ^ 2 < ‖wKer f (tsOf w).1 (z + ((tsOf w).2, (tsOf w).2)) - fw w z‖ ^ 2
              then (1 : ℝ) else 0) := ravg_sum _ _
      _ ≤ ∑ _w : Fin N_w, (ε_step ^ 2 / ε_w ^ 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact (ravg_indicator_le_of_ravg_le _ (fun _ => sq_nonneg _) (sq_pos_of_pos hεw)).trans
            (div_le_div_of_nonneg_right (hfw_err w) (sq_nonneg _))
      _ = (N_w : ℝ) * (ε_step ^ 2 / ε_w ^ 2) := by simp
      _ ≤ p_w := hNw_ge
  refine ⟨P', E_good, hP'_step, ?_, ?_⟩
  · have hunion : ∀ z : G × G, (if E_good z then (0 : ℝ) else 1) ≤
        (if E_spec z then (0 : ℝ) else 1) + (if E_kern z then (0 : ℝ) else 1) +
        (if E_w z then (0 : ℝ) else 1) := by
      intro z; by_cases h1 : E_spec z <;> by_cases h2 : E_kern z <;> by_cases h3 : E_w z <;>
        simp [E_good, h1, h2, h3]
    have hdec : ravg (fun z : G × G => @ite ℝ (E_good z) (Classical.propDecidable _) 0 1) =
        ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1) :=
      ravg_congr fun z => by split_ifs <;> rfl
    rw [hdec]
    calc ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1)
        ≤ ravg (fun z : G × G => (if E_spec z then (0 : ℝ) else 1) +
            (if E_kern z then (0 : ℝ) else 1) + (if E_w z then (0 : ℝ) else 1)) := ravg_mono hunion
      _ = ravg (fun z : G × G => if E_spec z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_kern z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_w z then (0 : ℝ) else 1) := by rw [ravg_add, ravg_add]
      _ ≤ p_spec + p_kern + p_w := add_le_add (add_le_add hspec_bad hprob_kern) hprob_w
  · intro z ⟨hz_spec, hz_kern, hz_w⟩ p q
    have h1 : ‖(Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) -
        approxPEntry hM f ns lam r0 z (idx p) (idx q)‖ ≤ ε_P / 2 := by
      have hke := hns_entry z hz_spec (idx p) (idx q)
      have hfn : frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) ≤
          ε_P / (2 * Lψ_max) := by
        rw [frobNorm, ← Real.sqrt_sq (by positivity : 0 ≤ ε_P / (2 * Lψ_max))]
        exact Real.sqrt_le_sqrt hz_kern
      calc ‖(Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) -
            approxPEntry hM f ns lam r0 z (idx p) (idx q)‖
          ≤ ((2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹) *
              frobNorm (B_mat f z * (B_mat f z)ᴴ - T_samp f ns z * (T_samp f ns z)ᴴ) := hke
        _ ≤ Lψ_max * (ε_P / (2 * Lψ_max)) := mul_le_mul hLψ_le hfn (frobNorm_nonneg _) hLψ_pos.le
        _ = ε_P / 2 := by field_simp [hLψ_pos.ne']
    have h2 : ‖P' z p q - approxPEntry hM f ns lam r0 z (idx p) (idx q)‖ ≤ ε_P / 2 := by
      rw [← approxPEntryRaw_eq_approxPEntry hM f ns lam r0 z (idx p) (idx q)]
      have hai : ∀ k : Fin M, ‖a_samp f ns z (idx p) k‖ ≤ (Real.sqrt (M : ℝ))⁻¹ := fun k => by
        simp only [a_samp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_wKer_le_one hf _ _)
      have haj : ∀ k : Fin M, ‖a_samp f ns z (idx q) k‖ ≤ (Real.sqrt (M : ℝ))⁻¹ := fun k => by
        simp only [a_samp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_wKer_le_one hf _ _)
      have hDD' : ∀ a b : Fin M, ‖D' z a b - D_samp f ns z a b‖ ≤ (M : ℝ)⁻¹ * ε_w := fun a b => by
        have hsub : D' z a b - D_samp f ns z a b =
            ((M : ℝ)⁻¹ : ℂ) * (fw (eNw (Sum.inl (a, b))) z -
              wKer f (ns b - ns a) (z + (ns a, ns a))) := by
          dsimp only [D', D_samp]; ring
        rw [hsub, norm_mul, show ((M : ℝ)⁻¹ : ℂ) = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hw := hz_w (eNw (Sum.inl (a, b)))
        simp only [tsOf, Equiv.symm_apply_apply] at hw
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      have hai' : ∀ a : Fin M, ‖a' z p a - a_samp f ns z (idx p) a‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε_w := fun a => by
        have hsub : a' z p a - a_samp f ns z (idx p) a =
            (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (fw (eNw (Sum.inr (p, a))) z -
              wKer f (idx p - ns a) (z + (ns a, ns a))) := by
          dsimp only [a', a_samp]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hw := hz_w (eNw (Sum.inr (p, a)))
        simp only [tsOf, Equiv.symm_apply_apply] at hw
        exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have haj' : ∀ a : Fin M, ‖a' z q a - a_samp f ns z (idx q) a‖ ≤ (Real.sqrt (M : ℝ))⁻¹ * ε_w := fun a => by
        have hsub : a' z q a - a_samp f ns z (idx q) a =
            (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (fw (eNw (Sum.inr (q, a))) z -
              wKer f (idx q - ns a) (z + (ns a, ns a))) := by
          dsimp only [a', a_samp]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hw := hz_w (eNw (Sum.inr (q, a)))
        simp only [tsOf, Equiv.symm_apply_apply] at hw
        exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hraw := norm_approxPEntryRaw_sub_le hM hr0 hlam_r0
        (D_samp f ns z) (D' z) (D_samp_isHermitian hM f ns z)
        (a_samp f ns z (idx p)) (a' z p) (a_samp f ns z (idx q)) (a' z q)
        hεw.le hai haj hDD' hai' haj'
      have hMϕ_nn : 0 ≤ ((lam - r0) ^ 2)⁻¹ := by positivity
      calc ‖P' z p q - approxPEntryRaw (D_samp f ns z) (a_samp f ns z (idx p)) (a_samp f ns z (idx q)) lam r0‖
          ≤ (((2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹) +
              ((lam - r0) ^ 2)⁻¹ * (2 + ε_w)) * ε_w := hraw
        _ ≤ (Lϕ_max + 3 * Mϕ_max + 1) * ε_w :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hLϕ_le, hMϕ_le, hεw1, hMϕ_nn]) hεw.le
        _ ≤ ε_P / 2 := hεw_le
    have htri : P' z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) =
        (P' z p q - approxPEntry hM f ns lam r0 z (idx p) (idx q)) -
        ((Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q) -
          approxPEntry hM f ns lam r0 z (idx p) (idx q)) := by ring
    rw [htri]; exact (norm_sub_le _ _).trans (by linarith only [h1, h2])

open Classical in
/-- Helper 4 for `spectral_coordinates`: given a `(2 * J + 1) × (2 * J + 1)` step-approximated
kernel table `P'_h` for `{ks a} ∪ {ks a + h}`, construct the unitary step approximant `σ_h`
of `σ h` with `L²` Frobenius error `≤ ζ²`. -/
lemma spectral_build_σ_tilde {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam B ζ ζ' M_bad A_gs C_gs D_gs η_gs ε_P K_sig : ℝ}
    {r J L : ℕ}
    (hlam : 0 < lam) (hlamB : lam⁻¹ ≤ B) (hB : 0 < B)
    (hζ'_pos : 0 < ζ') (hζ'_le : ζ' ≤ ζ)
    (hMbad_pos : 0 < M_bad) (hMbad_r : 4 * (r : ℝ) ≤ M_bad)
    (hA_gs : 0 < A_gs) (hC_gs : 0 < C_gs) (hη_gs : 0 < η_gs)
    (hεP_pos : 0 < ε_P) (hεP_le1 : ε_P ≤ 1) (hεP_gs : D_gs * ε_P < η_gs)
    (hKsig_def : C_gs * A_gs * B + (A_gs + C_gs) * C_gs * B + (A_gs + C_gs) ^ 2 ≤ K_sig)
    (hε_sig : (r : ℝ) * K_sig * ε_P ≤ ζ' / 6)
    (ks : Fin J → G) (τ : ℕ → ℝ) (hτ_lo : ∀ s < r, 1 / 8 ≤ τ s)
    (m_rank : G → ℕ)
    (U : G × G → Matrix G (Fin r) ℂ)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_def : ∀ h z, (σ h z : Matrix (Fin r) (Fin r) ℂ) =
      (U (z + (h, h)))ᴴ * shiftMat h * U z +
        (1 - Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0)))
    (goodFrame : G × G → Prop)
    (hbadFrame : ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hU_good : ∀ z, goodFrame z →
      (∀ i s, U z i s = ∑ a : Fin J,
        gsCoeff (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s.val a *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a))) ∧
      (∀ s < r, (gsPivot (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s).isSome ↔
        s < m_rank (z.1 - z.2)))
    (goodGS : G × G → Prop)
    (hgoodGS_def : ∀ z, goodGS z → ∀ s < r, ∀ j : Fin J,
      η_gs ≤ |gsResid (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s j - τ s|)
    (hbadGS : ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hgs_lip : ∀ (G0 G' : Matrix (Fin J) (Fin J) ℂ) (τ' : ℕ → ℝ) (η ε : ℝ),
      (∀ s < r, 1 / 8 ≤ τ' s) → (∀ i j, ‖G0 i j‖ ≤ B) → 0 ≤ ε → ε ≤ 1 →
      (∀ i j, ‖G' i j - G0 i j‖ ≤ ε) → 0 < η → D_gs * ε < η →
      (∀ s < r, ∀ j : Fin J, η ≤ |gsResid G0 τ' s j - τ' s|) →
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G0 τ' s j‖ ≤ A_gs) ∧
      (∀ s < r, gsPivot G' τ' s = gsPivot G0 τ' s) ∧
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G' τ' s j - gsCoeff G0 τ' s j‖ ≤ C_gs * ε))
    (h : G)
    (P'_h : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ)
    (E_h : G × G → Prop)
    (hP'_h_step : IsStep L P'_h)
    (hE_h_prob : ravg (fun z : G × G => if E_h z then (0 : ℝ) else 1) ≤ 2 * ζ' ^ 2 / (5 * M_bad))
    (hP'_h_acc : ∀ z, E_h z → ∀ p q : Fin (2 * J + 1),
      let idx_h : Fin (2 * J + 1) → G := fun u =>
        if hu : u.val < J then ks ⟨u.val, hu⟩
        else if hu2 : u.val < 2 * J then ks ⟨u.val - J, by omega⟩ + h
        else 0
      ‖P'_h z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx_h p) (idx_h q)‖ ≤ ε_P) :
    ∃ σ_h : G × G → Matrix.unitaryGroup (Fin r) ℂ,
      IsStep L σ_h ∧
      ravg (fun z : G × G =>
        frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let G_mat : G × G → Matrix (Fin J) (Fin J) ℂ := fun z a b =>
    (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)
  let colVec : G × G → G → G → ℂ := fun z k i =>
    (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k
  have hG_mat_bound : ∀ z a b, ‖G_mat z a b‖ ≤ B := fun z a b => by
    dsimp only [G_mat]; rw [norm_mul, Complex.norm_natCast]
    exact (P_mat_entry_le hf hlam z (ks a) (ks b)).trans hlamB
  let buildRaw : (Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ) → Matrix (Fin r) (Fin r) ℂ := fun tbl =>
    let G0 : Matrix (Fin J) (Fin J) ℂ := fun a b => tbl ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    let G1 : Matrix (Fin J) (Fin J) ℂ := fun a b => tbl ⟨J + a.val, by omega⟩ ⟨J + b.val, by omega⟩
    fun s t =>
      if (gsPivot G0 τ s.val).isSome ∧ (gsPivot G0 τ t.val).isSome then
        ∑ a : Fin J, ∑ b : Fin J,
          star (gsCoeff G1 τ s.val a) * gsCoeff G0 τ t.val b *
            tbl ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩
      else if s = t then 1 else 0
  let σ_h : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => nearestUnitary (buildRaw (P'_h z))
  refine ⟨σ_h, isStep_map hP'_h_step (fun tbl => nearestUnitary (buildRaw tbl)), ?_⟩
  have hP_shift_entry : ∀ z (i j : G),
      P_mat f lam (z + (h, h)) i j = P_mat f lam z (i + h) (j + h) := by
    intro z i j
    rw [P_mat_translate, Matrix.mul_apply, Finset.sum_eq_single (j + h)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (i + h)]
      · simp [shiftMat, Matrix.conjTranspose_apply]
      · intro k _ hk; simp [shiftMat, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; simp [shiftMat, Matrix.conjTranspose_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hσ_exact : ∀ z : G × G, goodFrame z → goodFrame (z + (h, h)) →
      ∀ s t : Fin r,
        (σ h z : Matrix (Fin r) (Fin r) ℂ) s t =
        if (gsPivot (G_mat z) τ s.val).isSome ∧ (gsPivot (G_mat z) τ t.val).isSome then
          ∑ a : Fin J, ∑ b : Fin J,
            star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
              ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b))
        else if s = t then 1 else 0 := by
    intro z hgf hgf_h s t
    have hact_s : (gsPivot (G_mat z) τ s.val).isSome ↔ s.val < m_rank (z.1 - z.2) :=
      (hU_good z hgf).2 s.val s.isLt
    have hact_t : (gsPivot (G_mat z) τ t.val).isSome ↔ t.val < m_rank (z.1 - z.2) :=
      (hU_good z hgf).2 t.val t.isLt
    have hcoeff_none : ∀ (w : G × G) (k : Fin r), goodFrame w → ¬ (k.val < m_rank (w.1 - w.2)) →
        gsCoeff (G_mat w) τ k.val = 0 := by
      intro w k hgw hnk
      have hnot : ¬ (gsPivot (G_mat w) τ k.val).isSome := by
        rw [(hU_good w hgw).2 k.val k.isLt]; exact hnk
      exact gsCoeff_eq_none _ _ (Option.not_isSome_iff_eq_none.mp hnot)
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
    have hV_entry : ((U (z + (h, h)))ᴴ * shiftMat h * U z) s t =
        ∑ a : Fin J, ∑ b : Fin J,
          star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
            ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) := by
      have hcol_ip : ∀ a b : Fin J,
          star (colVec (z + (h, h)) (ks a)) ⬝ᵥ (shiftMat h *ᵥ colVec z (ks b)) =
          (Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b) := by
        intro a b
        rw [dotProduct]
        have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) (ks a + h)) (ks b)
        rw [← h1, Matrix.mul_apply, Finset.mul_sum]
        let e : G ≃ G := Equiv.addRight h
        conv_rhs => rw [← Fintype.sum_equiv e _ _ (fun i => rfl)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [shiftMat_mulVec]
        simp only [e, Equiv.coe_addRight, colVec, Pi.star_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal, hP_shift_entry]
        have hsym : (starRingEnd ℂ) (P_mat f lam z (i + h) (ks a + h)) =
            P_mat f lam z (ks a + h) (i + h) := by
          have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq (ks a + h)) (i + h)
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
        have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
            (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
        rw [hsym]
        calc (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z (ks a + h) (i + h) *
              ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z (i + h) (ks b))
            = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
              (P_mat f lam z (ks a + h) (i + h) * P_mat f lam z (i + h) (ks b)) := by ring
          _ = _ := by rw [hsqC]
      have hU1 := (hU_good (z + (h, h)) hgf_h).1
      have hU0 := (hU_good z hgf).1
      calc ((U (z + (h, h)))ᴴ * shiftMat h * U z) s t
          = ∑ i : G, (U (z + (h, h)))ᴴ s i * (shiftMat h *ᵥ (fun x => U z x t)) i := by
            rw [Matrix.mul_assoc, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
        _ = ∑ a : Fin J, ∑ b : Fin J,
              star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
                (star (colVec (z + (h, h)) (ks a)) ⬝ᵥ (shiftMat h *ᵥ colVec z (ks b))) := by
            have hshift_U : ∀ i : G, (shiftMat h *ᵥ (fun x => U z x t)) i =
                ∑ b : Fin J, gsCoeff (G_mat z) τ t.val b * (shiftMat h *ᵥ colVec z (ks b)) i := by
              intro i; simp only [shiftMat_mulVec, hU0, G_mat, colVec]
            have hstar_U : ∀ i : G, (U (z + (h, h)))ᴴ s i =
                ∑ a : Fin J, star (gsCoeff (G_mat (z + (h, h))) τ s.val a) *
                  star (colVec (z + (h, h)) (ks a) i) := by
              intro i
              rw [Matrix.conjTranspose_apply, hU1, star_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [star_mul', mul_comm]
            simp_rw [hshift_U, hstar_U, Finset.sum_mul, Finset.mul_sum, dotProduct, Pi.star_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = _ := by simp_rw [hcol_ip]
    rw [hσ_def h z, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, hV_entry]
    by_cases hs : s.val < m_rank (z.1 - z.2)
    · by_cases ht : t.val < m_rank (z.1 - z.2)
      · conv_rhs => rw [ite_eq_left ⟨hact_s.mpr hs, hact_t.mpr ht⟩]
        by_cases hst : s = t
        · subst hst; simp [hs]
        · simp [hst]
      · conv_rhs => rw [ite_eq_right (fun h' => ht (hact_t.mp h'.2))]
        have hst : s ≠ t := fun h' => ht (h' ▸ hs)
        rw [ite_eq_right hst, ite_eq_right hst, sub_self, add_zero, hcoeff_none z t hgf ht]
        simp
    · conv_rhs => rw [ite_eq_right (fun h' => hs (hact_s.mp h'.1))]
      have hzero : gsCoeff (G_mat (z + (h, h))) τ s.val = 0 :=
        hcoeff_none (z + (h, h)) s hgf_h (by rw [hd]; exact hs)
      rw [hzero]; simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases hst : s = t
      · subst hst; simp [hs]
      · simp [hst]
  have hpt : ∀ z : G × G,
      frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
      ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
        (if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
        (if goodGS z then (0 : ℝ) else 1) +
        (if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
        (if E_h z then (0 : ℝ) else 1)) := by
    intro z
    by_cases hall : goodFrame z ∧ goodFrame (z + (h, h)) ∧ goodGS z ∧ goodGS (z + (h, h)) ∧ E_h z
    · obtain ⟨hgf, hgf_h, hggs, hggs_h, heh⟩ := hall
      let G0' : Matrix (Fin J) (Fin J) ℂ := fun a b => P'_h z ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      let G1' : Matrix (Fin J) (Fin J) ℂ := fun a b => P'_h z ⟨J + a.val, by omega⟩ ⟨J + b.val, by omega⟩
      have hG0_acc : ∀ a b : Fin J, ‖G0' a b - G_mat z a b‖ ≤ ε_P := fun a b => by
        have := hP'_h_acc z heh ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        dsimp only at this
        simpa [G0', G_mat, a.isLt, b.isLt] using this
      have hG1_acc : ∀ a b : Fin J, ‖G1' a b - G_mat (z + (h, h)) a b‖ ≤ ε_P := fun a b => by
        have ha1 : ¬ (J + a.val < J) := by omega
        have ha2 : J + a.val < 2 * J := by omega
        have hb1 : ¬ (J + b.val < J) := by omega
        have hb2 : J + b.val < 2 * J := by omega
        have := hP'_h_acc z heh ⟨J + a.val, by omega⟩ ⟨J + b.val, by omega⟩
        dsimp only at this
        simpa [G1', G_mat, ha1, ha2, hb1, hb2, hP_shift_entry] using this
      obtain ⟨hA0, hpiv0, hC0⟩ := hgs_lip (G_mat z) G0' τ η_gs ε_P
        hτ_lo (hG_mat_bound z) hεP_pos.le hεP_le1 hG0_acc hη_gs hεP_gs (hgoodGS_def z hggs)
      obtain ⟨hA1, _, hC1⟩ := hgs_lip (G_mat (z + (h, h))) G1' τ η_gs ε_P
        hτ_lo (hG_mat_bound (z + (h, h))) hεP_pos.le hεP_le1 hG1_acc hη_gs hεP_gs (hgoodGS_def _ hggs_h)
      have hA1' : ∀ s < r, ∑ a : Fin J, ‖gsCoeff G1' τ s a‖ ≤ A_gs + C_gs := fun s hs => by
        calc ∑ a : Fin J, ‖gsCoeff G1' τ s a‖
            ≤ ∑ a : Fin J, (‖gsCoeff (G_mat (z + (h, h))) τ s a‖ +
                ‖gsCoeff G1' τ s a - gsCoeff (G_mat (z + (h, h))) τ s a‖) :=
              Finset.sum_le_sum fun a _ => by
                have : gsCoeff G1' τ s a = gsCoeff (G_mat (z + (h, h))) τ s a +
                    (gsCoeff G1' τ s a - gsCoeff (G_mat (z + (h, h))) τ s a) := by ring
                conv_lhs => rw [this]
                exact norm_add_le _ _
          _ = (∑ a : Fin J, ‖gsCoeff (G_mat (z + (h, h))) τ s a‖) +
              (∑ a : Fin J, ‖gsCoeff G1' τ s a - gsCoeff (G_mat (z + (h, h))) τ s a‖) :=
              Finset.sum_add_distrib
          _ ≤ A_gs + C_gs * ε_P := add_le_add (hA1 s hs) (hC1 s hs)
          _ ≤ A_gs + C_gs := by nlinarith only [hC_gs, hεP_le1]
      have hA0' : ∀ s < r, ∑ b : Fin J, ‖gsCoeff G0' τ s b‖ ≤ A_gs + C_gs := fun s hs => by
        calc ∑ b : Fin J, ‖gsCoeff G0' τ s b‖
            ≤ ∑ b : Fin J, (‖gsCoeff (G_mat z) τ s b‖ +
                ‖gsCoeff G0' τ s b - gsCoeff (G_mat z) τ s b‖) :=
              Finset.sum_le_sum fun b _ => by
                have : gsCoeff G0' τ s b = gsCoeff (G_mat z) τ s b +
                    (gsCoeff G0' τ s b - gsCoeff (G_mat z) τ s b) := by ring
                conv_lhs => rw [this]
                exact norm_add_le _ _
          _ = (∑ b : Fin J, ‖gsCoeff (G_mat z) τ s b‖) +
              (∑ b : Fin J, ‖gsCoeff G0' τ s b - gsCoeff (G_mat z) τ s b‖) :=
              Finset.sum_add_distrib
          _ ≤ A_gs + C_gs * ε_P := add_le_add (hA0 s hs) (hC0 s hs)
          _ ≤ A_gs + C_gs := by nlinarith only [hC_gs, hεP_le1]
      have hent_err : ∀ s t : Fin r,
          ‖buildRaw (P'_h z) s t - (σ h z : Matrix (Fin r) (Fin r) ℂ) s t‖ ≤ K_sig * ε_P := by
        intro s t
        rw [hσ_exact z hgf hgf_h s t]
        dsimp only [buildRaw]
        rw [hpiv0 s.val s.isLt, hpiv0 t.val t.isLt]
        split_ifs with hact
        · rw [← Finset.sum_sub_distrib]
          have hcross_acc : ∀ a b : Fin J,
              ‖P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                (Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)‖ ≤ ε_P := by
            intro a b
            have ha1 : ¬ (J + a.val < J) := by omega
            have ha2 : J + a.val < 2 * J := by omega
            have := hP'_h_acc z heh ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩
            dsimp only at this
            simpa [ha1, ha2, b.isLt] using this
          have hcross_bd : ∀ a b : Fin J,
              ‖(Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)‖ ≤ B := fun a b => by
            rw [norm_mul, Complex.norm_natCast]
            exact (P_mat_entry_le hf hlam z (ks a + h) (ks b)).trans hlamB
          calc ‖∑ a : Fin J, (∑ b : Fin J, star (gsCoeff G1' τ s.val a) * gsCoeff G0' τ t.val b *
                  P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                ∑ b : Fin J, star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
                  ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)))‖
              ≤ ∑ a : Fin J, ∑ b : Fin J,
                  (‖gsCoeff G1' τ s.val a - gsCoeff (G_mat (z + (h, h))) τ s.val a‖ *
                    ‖gsCoeff (G_mat z) τ t.val b‖ * B +
                  ‖gsCoeff G1' τ s.val a‖ *
                    ‖gsCoeff G0' τ t.val b - gsCoeff (G_mat z) τ t.val b‖ * B +
                  ‖gsCoeff G1' τ s.val a‖ * ‖gsCoeff G0' τ t.val b‖ * ε_P) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
                have htel : star (gsCoeff G1' τ s.val a) * gsCoeff G0' τ t.val b *
                      P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                    star (gsCoeff (G_mat (z + (h, h))) τ s.val a) * gsCoeff (G_mat z) τ t.val b *
                      ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) =
                    star (gsCoeff G1' τ s.val a - gsCoeff (G_mat (z + (h, h))) τ s.val a) *
                      gsCoeff (G_mat z) τ t.val b *
                      ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) +
                    star (gsCoeff G1' τ s.val a) *
                      (gsCoeff G0' τ t.val b - gsCoeff (G_mat z) τ t.val b) *
                      ((Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) +
                    star (gsCoeff G1' τ s.val a) * gsCoeff G0' τ t.val b *
                      (P'_h z ⟨J + a.val, by omega⟩ ⟨b.val, by omega⟩ -
                        (Fintype.card G : ℂ) * P_mat f lam z (ks a + h) (ks b)) := by
                  rw [star_sub]; ring
                rw [htel]
                refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
                · rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hcross_bd a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                · rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hcross_bd a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                · rw [norm_mul, norm_mul, norm_star]
                  exact mul_le_mul_of_nonneg_left (hcross_acc a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (∑ a : Fin J, ‖gsCoeff G1' τ s.val a - gsCoeff (G_mat (z + (h, h))) τ s.val a‖) *
                  (∑ b : Fin J, ‖gsCoeff (G_mat z) τ t.val b‖) * B +
                (∑ a : Fin J, ‖gsCoeff G1' τ s.val a‖) *
                  (∑ b : Fin J, ‖gsCoeff G0' τ t.val b - gsCoeff (G_mat z) τ t.val b‖) * B +
                (∑ a : Fin J, ‖gsCoeff G1' τ s.val a‖) *
                  (∑ b : Fin J, ‖gsCoeff G0' τ t.val b‖) * ε_P := by
                simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ (C_gs * ε_P) * A_gs * B + (A_gs + C_gs) * (C_gs * ε_P) * B +
                (A_gs + C_gs) * (A_gs + C_gs) * ε_P := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hC1 s.val s.isLt) (hA0 t.val t.isLt)
                      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hB.le
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hA1' s.val s.isLt) (hC0 t.val t.isLt)
                      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hB.le
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hA1' s.val s.isLt) (hA0' t.val t.isLt)
                      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hεP_pos.le
            _ ≤ K_sig * ε_P := by nlinarith only [hKsig_def, hεP_pos]
        all_goals
          simp only [sub_self, norm_zero]
          have hK0 : 0 ≤ K_sig := le_trans (by positivity) hKsig_def
          exact mul_nonneg hK0 hεP_pos.le
      have hnear := frobNorm_nearestUnitary_sub_le (buildRaw (P'_h z)) (σ h z)
      have hraw_sq : frobSq (buildRaw (P'_h z) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
          ((r : ℝ) * K_sig * ε_P) ^ 2 := by
        unfold frobSq
        calc ∑ s : Fin r, ∑ t : Fin r, ‖buildRaw (P'_h z) s t - (σ h z : Matrix (Fin r) (Fin r) ℂ) s t‖ ^ 2
            ≤ ∑ _s : Fin r, ∑ _t : Fin r, (K_sig * ε_P) ^ 2 :=
              Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hent_err s t) 2
          _ = ((r : ℝ) * K_sig * ε_P) ^ 2 := by simp; ring
      have hsq_le : frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
          ζ' ^ 2 / 5 := by
        have h1 : frobNorm ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ^ 2 ≤
            4 * frobNorm (buildRaw (P'_h z) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ^ 2 := by
          have hnn1 := frobNorm_nonneg ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))
          have hnn2 := frobNorm_nonneg (buildRaw (P'_h z) - (σ h z : Matrix (Fin r) (Fin r) ℂ))
          nlinarith only [hnear, hnn1, hnn2]
        rw [frobNorm, frobNorm, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt (frobSq_nonneg _)] at h1
        have hK0 : 0 ≤ K_sig := le_trans (by positivity) hKsig_def
        have h2 : ((r : ℝ) * K_sig * ε_P) ^ 2 ≤ (ζ' / 6) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hε_sig 2
        nlinarith only [h1, hraw_sq, h2, sq_nonneg ζ']
      exact hsq_le.trans (by simp [hgf, hgf_h, hggs, hggs_h, heh])
    · have hworst : frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤ M_bad := by
        have hu_sq : ∀ W : Matrix.unitaryGroup (Fin r) ℂ, frobSq (W : Matrix (Fin r) (Fin r) ℂ) = (r : ℝ) := by
          intro W
          rw [frobSq_eq_trace_re,
            show (W : Matrix (Fin r) (Fin r) ℂ)ᴴ * (W : Matrix (Fin r) (Fin r) ℂ) = 1 from
              Unitary.coe_star_mul_self W]
          simp [Matrix.trace]
        have htri : frobNorm ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤
            frobNorm (σ_h z : Matrix (Fin r) (Fin r) ℂ) + frobNorm (σ h z : Matrix (Fin r) (Fin r) ℂ) := by
          have : (σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ) =
              (σ_h z : Matrix (Fin r) (Fin r) ℂ) + (-(σ h z : Matrix (Fin r) (Fin r) ℂ)) := by abel
          rw [this]
          refine (frobNorm_add_le _ _).trans (add_le_add le_rfl ?_)
          unfold frobNorm frobSq; simp only [Matrix.neg_apply, norm_neg, le_rfl]
        have hsq : frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ≤ 4 * (r : ℝ) := by
          have hf1 : frobNorm (σ_h z : Matrix (Fin r) (Fin r) ℂ) = Real.sqrt (r : ℝ) := by
            rw [frobNorm, hu_sq]
          have hf2 : frobNorm (σ h z : Matrix (Fin r) (Fin r) ℂ) = Real.sqrt (r : ℝ) := by
            rw [frobNorm, hu_sq]
          rw [hf1, hf2] at htri
          have h1 : frobNorm ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)) ^ 2 ≤
              (Real.sqrt (r : ℝ) + Real.sqrt (r : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
          rw [frobNorm, Real.sq_sqrt (frobSq_nonneg _)] at h1
          have h2 : (Real.sqrt (r : ℝ) + Real.sqrt (r : ℝ)) ^ 2 = 4 * (r : ℝ) := by
            have := Real.sq_sqrt (Nat.cast_nonneg r)
            nlinarith only [this]
          linarith only [h1, h2]
        exact hsq.trans hMbad_r
      have hind_ge1 : (1 : ℝ) ≤ (if goodFrame z then (0 : ℝ) else 1) +
          (if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) +
          (if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
          (if E_h z then (0 : ℝ) else 1) := by
        by_cases h1 : goodFrame z <;> by_cases h2 : goodFrame (z + (h, h)) <;>
          by_cases h3 : goodGS z <;> by_cases h4 : goodGS (z + (h, h)) <;> by_cases h5 : E_h z
        · exact absurd ⟨h1, h2, h3, h4, h5⟩ hall
        all_goals (simp [h1, h2, h3, h4, h5]; try norm_num)
      nlinarith only [hworst, hind_ge1, hMbad_pos, sq_nonneg ζ']
  have hshift_frame : ravg (fun z : G × G => if goodFrame (z + (h, h)) then (0 : ℝ) else 1) =
      ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) :=
    ravg_add_right (h, h) (fun z : G × G => if goodFrame z then (0 : ℝ) else 1)
  have hshift_gs : ravg (fun z : G × G => if goodGS (z + (h, h)) then (0 : ℝ) else 1) =
      ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) :=
    ravg_add_right (h, h) (fun z : G × G => if goodGS z then (0 : ℝ) else 1)
  calc ravg (fun z : G × G => frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ)))
      ≤ ravg (fun z : G × G => ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
          (if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) +
          (if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
          (if E_h z then (0 : ℝ) else 1))) := ravg_mono hpt
    _ = ζ' ^ 2 / 5 + M_bad * (ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodFrame (z + (h, h)) then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodGS (z + (h, h)) then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_h z then (0 : ℝ) else 1)) := by
        rw [ravg_add, ravg_const, ravg_const_mul, ravg_add, ravg_add, ravg_add, ravg_add]
    _ ≤ ζ' ^ 2 / 5 + M_bad * (ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) +
          ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) + 2 * ζ' ^ 2 / (5 * M_bad)) := by
        rw [hshift_frame, hshift_gs]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add (add_le_add hbadFrame hbadFrame) hbadGS) hbadGS)
            hE_h_prob) hMbad_pos.le)
    _ = ζ' ^ 2 := by field_simp [hMbad_pos.ne']; ring
    _ ≤ ζ ^ 2 := pow_le_pow_left₀ hζ'_pos.le hζ'_le 2

open Classical in
/-- Helper 5 for `spectral_coordinates`: given a `(2 * J + 1) × (2 * J + 1)` step-approximated
kernel table `P'_ell` for `{ks a} ∪ {0}`, construct the bounded step approximant `ℓ_tilde`
of `ℓ` with `L²` error `≤ ζ²`. -/
lemma spectral_build_ℓ_tilde {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam B ζ ζ' M_bad A_gs C_gs D_gs η_gs ε_P K_ell : ℝ}
    {r J L : ℕ}
    (hr_pos : 0 < r) (hlam : 0 < lam) (hlam_le1 : lam ≤ 1) (hlamB : lam⁻¹ ≤ B) (hB : 0 < B)
    (hζ'_pos : 0 < ζ') (hζ'_le : ζ' ≤ ζ)
    (hMbad_pos : 0 < M_bad) (hMbad_B : 4 * B ^ 2 ≤ M_bad)
    (hC_gs : 0 < C_gs) (hη_gs : 0 < η_gs)
    (hεP_pos : 0 < ε_P) (hεP_le1 : ε_P ≤ 1) (hεP_gs : D_gs * ε_P < η_gs)
    (hKell_pos : 0 < K_ell) (hKell_def : C_gs * B + A_gs + C_gs ≤ K_ell)
    (hε_ell : K_ell * ε_P ≤ ζ' / (3 * Real.sqrt (r : ℝ)))
    (ks : Fin J → G) (τ : ℕ → ℝ) (hτ_lo : ∀ s < r, 1 / 8 ≤ τ s)
    (U : G × G → Matrix G (Fin r) ℂ)
    (hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z)
    (ℓ : G × G → Fin r → ℂ)
    (hℓ_def : ∀ z k, ℓ z k = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k)
    (goodFrame : G × G → Prop)
    (hbadFrame : ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hU_good : ∀ z, goodFrame z →
      ∀ i s, U z i s = ∑ a : Fin J,
        gsCoeff (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s.val a *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a)))
    (goodGS : G × G → Prop)
    (hgoodGS_def : ∀ z, goodGS z → ∀ s < r, ∀ j : Fin J,
      η_gs ≤ |gsResid (fun a b => (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)) τ s j - τ s|)
    (hbadGS : ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad))
    (hgs_lip : ∀ (G0 G' : Matrix (Fin J) (Fin J) ℂ) (τ' : ℕ → ℝ) (η ε : ℝ),
      (∀ s < r, 1 / 8 ≤ τ' s) → (∀ i j, ‖G0 i j‖ ≤ B) → 0 ≤ ε → ε ≤ 1 →
      (∀ i j, ‖G' i j - G0 i j‖ ≤ ε) → 0 < η → D_gs * ε < η →
      (∀ s < r, ∀ j : Fin J, η ≤ |gsResid G0 τ' s j - τ' s|) →
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G0 τ' s j‖ ≤ A_gs) ∧
      (∀ s < r, gsPivot G' τ' s = gsPivot G0 τ' s) ∧
      (∀ s < r, ∑ j : Fin J, ‖gsCoeff G' τ' s j - gsCoeff G0 τ' s j‖ ≤ C_gs * ε))
    (P'_ell : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ)
    (E_ell : G × G → Prop)
    (hP'_ell_step : IsStep L P'_ell)
    (hE_ell_prob : ravg (fun z : G × G => if E_ell z then (0 : ℝ) else 1) ≤ 2 * ζ' ^ 2 / (5 * M_bad))
    (hP'_ell_acc : ∀ z, E_ell z → ∀ p q : Fin (2 * J + 1),
      let idx_ell : Fin (2 * J + 1) → G := fun u =>
        if hu : u.val < J then ks ⟨u.val, hu⟩ else 0
      ‖P'_ell z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx_ell p) (idx_ell q)‖ ≤ ε_P) :
    ∃ ℓ_tilde : G × G → Fin r → ℂ,
      IsStep L ℓ_tilde ∧
      (∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2) ∧
      ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2) ≤ ζ ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let G_mat : G × G → Matrix (Fin J) (Fin J) ℂ := fun z a b =>
    (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)
  have hG_mat_bound : ∀ z a b, ‖G_mat z a b‖ ≤ B := fun z a b => by
    dsimp only [G_mat]; rw [norm_mul, Complex.norm_natCast]
    exact (P_mat_entry_le hf hlam z (ks a) (ks b)).trans hlamB
  let ℓ_raw : G × G → Fin r → ℂ := fun z s =>
    let G' : Matrix (Fin J) (Fin J) ℂ := fun a b =>
      P'_ell z ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    ∑ a : Fin J, gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩
  let ℓ_tilde : G × G → Fin r → ℂ := fun z => projBall lam⁻¹ (ℓ_raw z)
  have hℓ_tilde_step : IsStep L ℓ_tilde :=
    isStep_map hP'_ell_step (fun tbl =>
      projBall lam⁻¹ (fun s : Fin r =>
        let G' : Matrix (Fin J) (Fin J) ℂ := fun a b => tbl ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        ∑ a : Fin J, gsCoeff G' τ s.val a * tbl ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩))
  have hℓ_tilde_norm : ∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2 := fun z =>
    projBall_norm_sq_le (inv_nonneg.mpr hlam.le) _
  have hℓ_norm_le : ∀ z, ∑ k : Fin r, ‖ℓ z k‖ ^ 2 ≤ (lam⁻¹) ^ 2 := by
    intro z
    have h1 : ∑ k : Fin r, ‖ℓ z k‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f lam z 0 0).re := by
      have hP00 : P_mat f lam z 0 0 = ∑ k : Fin r, U z 0 k * star (U z 0 k) := by
        rw [← hU_proj z, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply]
      rw [hP00, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hℓ_def z k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hNpos.le, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    have hlam1 : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hlam_le1
    have hsq : lam⁻¹ ≤ (lam⁻¹) ^ 2 := by
      calc lam⁻¹ = 1 * lam⁻¹ := (one_mul _).symm
        _ ≤ lam⁻¹ * lam⁻¹ := mul_le_mul_of_nonneg_right hlam1 (inv_nonneg.mpr hlam.le)
        _ = (lam⁻¹) ^ 2 := (sq _).symm
    exact (P_mat_diag_le hf hlam z 0).trans hsq
  refine ⟨ℓ_tilde, hℓ_tilde_step, hℓ_tilde_norm, ?_⟩
  have hpt : ∀ z : G × G, ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤
      ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
        (if goodGS z then (0 : ℝ) else 1) + (if E_ell z then (0 : ℝ) else 1)) := by
    intro z
    by_cases hall : goodFrame z ∧ goodGS z ∧ E_ell z
    · obtain ⟨hgf, hggs, hell⟩ := hall
      have hproj := projBall_sub_sq_le (inv_nonneg.mpr hlam.le) (ℓ_raw z) (ℓ z) (hℓ_norm_le z)
      let G' : Matrix (Fin J) (Fin J) ℂ := fun a b => P'_ell z ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      have hGG' : ∀ a b : Fin J, ‖G' a b - G_mat z a b‖ ≤ ε_P := fun a b => by
        have := hP'_ell_acc z hell ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        dsimp only at this
        simpa [G', G_mat, a.isLt, b.isLt] using this
      obtain ⟨hA_z, _, hC_z⟩ := hgs_lip (G_mat z) G' τ η_gs ε_P
        hτ_lo (hG_mat_bound z) hεP_pos.le hεP_le1 hGG' hη_gs hεP_gs (hgoodGS_def z hggs)
      have hℓ_eq : ∀ s : Fin r, ℓ z s =
          ∑ a : Fin J, gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) := by
        intro s
        rw [hℓ_def z s, hU_good z hgf 0 s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
            (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
        calc (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
              (gsCoeff (G_mat z) τ s.val a * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z 0 (ks a)))
            = gsCoeff (G_mat z) τ s.val a *
              (((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
                P_mat f lam z 0 (ks a)) := by ring
          _ = _ := by rw [hsqC]
      have hs_err : ∀ s : Fin r, ‖ℓ_raw z s - ℓ z s‖ ≤ K_ell * ε_P := by
        intro s
        rw [hℓ_eq s]
        dsimp only [ℓ_raw]
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ a : Fin J, (gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)))‖
            ≤ ∑ a : Fin J, ‖gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ a : Fin J, (‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖ * B +
                ‖gsCoeff G' τ s.val a‖ * ε_P) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have h0a_acc : ‖P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                  (Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)‖ ≤ ε_P := by
                have hlt_not : ¬ (2 * J < J) := by omega
                have := hP'_ell_acc z hell ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩
                dsimp only at this
                simpa [hlt_not, a.isLt] using this
              have h0a_bd : ‖(Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)‖ ≤ B := by
                rw [norm_mul, Complex.norm_natCast]
                exact (P_mat_entry_le hf hlam z 0 (ks a)).trans hlamB
              have htel : gsCoeff G' τ s.val a * P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                  gsCoeff (G_mat z) τ s.val a * ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) =
                  (gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a) *
                    ((Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) +
                  gsCoeff G' τ s.val a *
                    (P'_ell z ⟨2 * J, by omega⟩ ⟨a.val, by omega⟩ -
                      (Fintype.card G : ℂ) * P_mat f lam z 0 (ks a)) := by ring
              rw [htel]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h0a_bd (norm_nonneg _)
              · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h0a_acc (norm_nonneg _)
          _ = (∑ a : Fin J, ‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖) * B +
              (∑ a : Fin J, ‖gsCoeff G' τ s.val a‖) * ε_P := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ (C_gs * ε_P) * B + (A_gs + C_gs) * ε_P := by
              have hA' : ∑ a : Fin J, ‖gsCoeff G' τ s.val a‖ ≤ A_gs + C_gs := by
                calc ∑ a : Fin J, ‖gsCoeff G' τ s.val a‖
                    ≤ ∑ a : Fin J, (‖gsCoeff (G_mat z) τ s.val a‖ +
                        ‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖) :=
                      Finset.sum_le_sum fun a _ => by
                        have : gsCoeff G' τ s.val a = gsCoeff (G_mat z) τ s.val a +
                            (gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a) := by ring
                        conv_lhs => rw [this]
                        exact norm_add_le _ _
                  _ = (∑ a : Fin J, ‖gsCoeff (G_mat z) τ s.val a‖) +
                      (∑ a : Fin J, ‖gsCoeff G' τ s.val a - gsCoeff (G_mat z) τ s.val a‖) :=
                      Finset.sum_add_distrib
                  _ ≤ A_gs + C_gs * ε_P := add_le_add (hA_z s.val s.isLt) (hC_z s.val s.isLt)
                  _ ≤ A_gs + C_gs := by nlinarith only [hC_gs, hεP_le1]
              exact add_le_add (mul_le_mul_of_nonneg_right (hC_z s.val s.isLt) hB.le)
                (mul_le_mul_of_nonneg_right hA' hεP_pos.le)
          _ ≤ K_ell * ε_P := by nlinarith only [hKell_def, hεP_pos]
      have hraw_sq : ∑ s : Fin r, ‖ℓ_raw z s - ℓ z s‖ ^ 2 ≤ ζ' ^ 2 / 5 := by
        calc ∑ s : Fin r, ‖ℓ_raw z s - ℓ z s‖ ^ 2
            ≤ ∑ _s : Fin r, (K_ell * ε_P) ^ 2 := Finset.sum_le_sum fun s _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hs_err s) 2
          _ = (r : ℝ) * (K_ell * ε_P) ^ 2 := by simp
          _ ≤ (r : ℝ) * (ζ' / (3 * Real.sqrt (r : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg hKell_pos.le hεP_pos.le) hε_ell 2)
                (Nat.cast_nonneg r)
          _ = ζ' ^ 2 / 9 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
              field_simp [(Nat.cast_pos.mpr hr_pos).ne']; ring
          _ ≤ ζ' ^ 2 / 5 := by nlinarith only [sq_nonneg ζ']
      calc ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2
          ≤ ∑ k : Fin r, ‖ℓ_raw z k - ℓ z k‖ ^ 2 := hproj
        _ ≤ ζ' ^ 2 / 5 := hraw_sq
        _ ≤ _ := by simp [hgf, hggs, hell]
    · have hworst : ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤ M_bad := by
        have h1 : ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤
            2 * (∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2) + 2 * (∑ k : Fin r, ‖ℓ z k‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          have htri := norm_sub_le (ℓ_tilde z k) (ℓ z k)
          have hsq1 : ‖ℓ_tilde z k - ℓ z k‖ ^ 2 ≤ (‖ℓ_tilde z k‖ + ‖ℓ z k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith only [hsq1, sq_nonneg (‖ℓ_tilde z k‖ - ‖ℓ z k‖)]
        have h2 : (lam⁻¹) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hlam.le) hlamB 2
        have h3 := hℓ_tilde_norm z
        have h4 := hℓ_norm_le z
        linarith only [h1, h2, h3, h4, hMbad_B]
      have hind_ge1 : (1 : ℝ) ≤ (if goodFrame z then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) + (if E_ell z then (0 : ℝ) else 1) := by
        by_cases h1 : goodFrame z <;> by_cases h2 : goodGS z <;> by_cases h3 : E_ell z
        · exact absurd ⟨h1, h2, h3⟩ hall
        all_goals simp [h1, h2, h3]
      nlinarith only [hworst, hind_ge1, hMbad_pos, sq_nonneg ζ']
  calc ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2)
      ≤ ravg (fun z : G × G => ζ' ^ 2 / 5 + M_bad * ((if goodFrame z then (0 : ℝ) else 1) +
          (if goodGS z then (0 : ℝ) else 1) + (if E_ell z then (0 : ℝ) else 1))) := ravg_mono hpt
    _ = ζ' ^ 2 / 5 + M_bad * (ravg (fun z : G × G => if goodFrame z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) +
          ravg (fun z : G × G => if E_ell z then (0 : ℝ) else 1)) := by
        rw [ravg_add, ravg_const, ravg_const_mul, ravg_add, ravg_add]
    _ ≤ ζ' ^ 2 / 5 + M_bad * (ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) + 2 * ζ' ^ 2 / (5 * M_bad)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hbadFrame hbadGS) hE_ell_prob) hMbad_pos.le)
    _ = 4 * ζ' ^ 2 / 5 := by field_simp [hMbad_pos.ne']; ring
    _ ≤ ζ' ^ 2 := by nlinarith only [sq_nonneg ζ']
    _ ≤ ζ ^ 2 := pow_le_pow_left₀ hζ'_pos.le hζ'_le 2

/-- Lemma 3.1 + Appendix B (Spectral coordinates with step-function approximation):
for any `δ ∈ (0, 1]` and `ζ > 0`, there exists a step-class bound `L > 0` depending ONLY on `(δ, ζ)`
such that every 1-bounded `f : G × G → ℂ` with `cubeAvg f ≥ δ` admits a `DiagonalData` package
of dimension `r = ⌈8/δ⌉`, step complexity `L`, and `L²` accuracy `ζ`. -/
lemma spectral_coordinates {δ ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ) :
    ∃ L : ℕ, 0 < L ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
        (f : G × G → ℂ), (∀ z, ‖f z‖ ≤ 1) → cubeAvg f ≥ δ →
        Nonempty (DiagonalData f δ (Nat.ceil (8 / δ)) L ζ) := by
  classical
  -- Step 1: Fix all quantitative parameters depending ONLY on `(δ, ζ)`.
  let r : ℕ := Nat.ceil (8 / δ)
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr_ge : 8 / δ ≤ (r : ℝ) := Nat.le_ceil _
  let B : ℝ := 8 / δ
  have hB1 : 1 ≤ B := by
    dsimp only [B]; rw [one_le_div hδ]; linarith only [hδ1]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let ζ' : ℝ := min ζ 1
  have hζ'_pos : 0 < ζ' := lt_min hζ zero_lt_one
  have hζ'_le : ζ' ≤ ζ := min_le_left _ _
  let M_bad : ℝ := max (4 * B ^ 2) (4 * (r : ℝ))
  have hMbad_pos : 0 < M_bad := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let J : ℕ := Nat.ceil (40 * B ^ 2 * M_bad / ζ' ^ 2) + 1
  have hJ_pos : 0 < J := Nat.succ_pos _
  have hJ_ge : 40 * B ^ 2 * M_bad / ζ' ^ 2 ≤ (J : ℝ) := by
    calc 40 * B ^ 2 * M_bad / ζ' ^ 2 ≤ (Nat.ceil (40 * B ^ 2 * M_bad / ζ' ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (J : ℝ) := by dsimp only [J]; push_cast; linarith only []
  obtain ⟨A_gs, C_gs, D_gs, hA_gs, hC_gs, hD_gs, hgs_lip⟩ := pivotedGS_lipschitz hB1 J r
  let Q_gs : ℕ := Nat.ceil (10 * (r : ℝ) * (J : ℝ) * M_bad / ζ' ^ 2) + 1
  have hQgs_pos : 0 < Q_gs := Nat.succ_pos _
  have hQgs_ge : 10 * (r : ℝ) * (J : ℝ) * M_bad / ζ' ^ 2 ≤ (Q_gs : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [Q_gs]; push_cast; linarith only [])
  let η_gs : ℝ := (32 * (Q_gs : ℝ))⁻¹
  have hη_gs : 0 < η_gs := by dsimp only [η_gs]; positivity
  let Q_spec : ℕ := Nat.ceil (80 * M_bad / (δ * ζ' ^ 2)) + 1
  have hQspec_pos : 0 < Q_spec := Nat.succ_pos _
  have hQspec_ge : 80 * M_bad / (δ * ζ' ^ 2) ≤ (Q_spec : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [Q_spec]; push_cast; linarith only [])
  let r0 : ℝ := δ / (32 * (Q_spec : ℝ))
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  have hr0_le : r0 ≤ δ / 32 := by
    dsimp only [r0]
    have hQ1 : (1 : ℝ) ≤ (Q_spec : ℝ) := by exact_mod_cast hQspec_pos
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith only [hQ1])
  let c_lo : ℝ := 3 * δ / 32
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
  let Lψ_max : ℝ := (2 * r0 * c_lo)⁻¹ + (c_lo ^ 2)⁻¹
  let Lϕ_max : ℝ := (2 * r0 * c_lo ^ 2)⁻¹ + 2 * (c_lo ^ 3)⁻¹
  let Mϕ_max : ℝ := (c_lo ^ 2)⁻¹
  have hLψ_max : 0 < Lψ_max := by dsimp only [Lψ_max]; positivity
  have hLϕ_max : 0 < Lϕ_max := by dsimp only [Lϕ_max]; positivity
  have hMϕ_max : 0 < Mϕ_max := by dsimp only [Mϕ_max]; positivity
  let K_ell : ℝ := C_gs * B + A_gs + C_gs + 1
  let K_sig : ℝ := C_gs * A_gs * B + (A_gs + C_gs) * C_gs * B + (A_gs + C_gs) ^ 2 + 1
  have hKell_pos : 0 < K_ell := by dsimp only [K_ell]; positivity
  have hKsig_pos : 0 < K_sig := by dsimp only [K_sig]; positivity
  let ε_P : ℝ := min 1 (min (η_gs / (2 * D_gs))
    (min (ζ' / (3 * Real.sqrt (r : ℝ) * K_ell)) (ζ' / (6 * (r : ℝ) * K_sig))))
  have hεP_pos : 0 < ε_P := by
    dsimp only [ε_P]
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεP_le1 : ε_P ≤ 1 := min_le_left _ _
  have hεP_gs : D_gs * ε_P < η_gs := by
    have h1 : ε_P ≤ η_gs / (2 * D_gs) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : D_gs * ε_P ≤ D_gs * (η_gs / (2 * D_gs)) := mul_le_mul_of_nonneg_left h1 hD_gs.le
    have h3 : D_gs * (η_gs / (2 * D_gs)) = η_gs / 2 := by field_simp [hD_gs.ne']
    linarith only [h2, h3, hη_gs]
  have hε_ell : K_ell * ε_P ≤ ζ' / (3 * Real.sqrt (r : ℝ)) := by
    have h1 : ε_P ≤ ζ' / (3 * Real.sqrt (r : ℝ) * K_ell) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K_ell * ε_P ≤ K_ell * (ζ' / (3 * Real.sqrt (r : ℝ) * K_ell)) :=
          mul_le_mul_of_nonneg_left h1 hKell_pos.le
      _ = ζ' / (3 * Real.sqrt (r : ℝ)) := by
          field_simp [hKell_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_pos)).ne']
  have hε_sig : (r : ℝ) * K_sig * ε_P ≤ ζ' / 6 := by
    have h1 : ε_P ≤ ζ' / (6 * (r : ℝ) * K_sig) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc (r : ℝ) * K_sig * ε_P ≤ (r : ℝ) * K_sig * (ζ' / (6 * (r : ℝ) * K_sig)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ζ' / 6 := by field_simp [(Nat.cast_pos.mpr hr_pos).ne', hKsig_pos.ne']
  let M : ℕ := Nat.ceil (10 * M_bad * (2 * Lψ_max / ε_P) ^ 2 / ζ' ^ 2) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 10 * M_bad * (2 * Lψ_max / ε_P) ^ 2 / ζ' ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith only [])
  let ε_w : ℝ := min 1 (ε_P / (2 * (Lϕ_max + 3 * Mϕ_max + 1)))
  have hεw_pos : 0 < ε_w := lt_min zero_lt_one (by positivity)
  have hεw_le1 : ε_w ≤ 1 := min_le_left _ _
  have hεw_le : (Lϕ_max + 3 * Mϕ_max + 1) * ε_w ≤ ε_P / 2 := by
    have hpos : 0 < Lϕ_max + 3 * Mϕ_max + 1 := by positivity
    calc (Lϕ_max + 3 * Mϕ_max + 1) * ε_w
        ≤ (Lϕ_max + 3 * Mϕ_max + 1) * (ε_P / (2 * (Lϕ_max + 3 * Mϕ_max + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = ε_P / 2 := by field_simp [hpos.ne']
  let N_w : ℕ := M * M + (2 * J + 1) * M
  have hNw_pos : 0 < N_w := by dsimp only [N_w]; positivity
  let ε_step : ℝ := ε_w * Real.sqrt (ζ' ^ 2 / (10 * M_bad * (N_w : ℝ)))
  have hεstep_pos : 0 < ε_step := by dsimp only [ε_step]; positivity
  let q_st : ℕ := Nat.ceil (4 / ε_step ^ 2)
  let M_st : ℕ := Nat.ceil (32 / ε_step)
  let L0 : ℕ := ((2 * M_st + 1) * (2 * M_st + 1)) ^ q_st
  have hL0_pos : 0 < L0 := by dsimp only [L0]; positivity
  let L : ℕ := L0 ^ N_w
  have hL_pos : 0 < L := pow_pos hL0_pos N_w
  refine ⟨L, hL_pos, ?_⟩
  -- Step 2: Given any finite abelian group `G` and `f : G × G → ℂ`, construct `DiagonalData`.
  intro G _ _ _ _ f hf _hcube
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- 2a. Choose spectral cutoff `lam ∈ [δ/8, δ/4]` via `exists_spectral_cutoff`.
  obtain ⟨lam, hlam_lo, hlam_hi, hspec_bad⟩ := exists_spectral_cutoff hf hδ Q_spec hQspec_pos
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hlam_le1 : lam ≤ 1 := by linarith only [hlam_hi, hδ1]
  have hlam_inv_le_B : lam⁻¹ ≤ B := by
    dsimp only [B]; rw [inv_eq_one_div, div_le_div_iff₀ hlam_pos hδ]; linarith only [hlam_lo]
  have hlam_inv_le_r : lam⁻¹ ≤ (r : ℝ) := hlam_inv_le_B.trans hr_ge
  have hlam_r0_ge : c_lo ≤ lam - r0 := by dsimp only [c_lo]; linarith only [hlam_lo, hr0_le]
  have hlam_r0_pos : 0 < lam - r0 := lt_of_lt_of_le hclo_pos hlam_r0_ge
  let m_rank : G → ℕ := fun d =>
    (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f (d, 0)).eigenvalues i)).card
  have hm_rank_eq : ∀ z : G × G,
      (Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card =
      m_rank (z.1 - z.2) := by
    intro z
    have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    conv_lhs => rw [← hz]
    exact P_mat_card_translate f lam (z.1 - z.2, 0) z.2
  have hm_rank_le : ∀ d : G, m_rank d ≤ r := by
    intro d; exact_mod_cast (P_mat_rank_le hf hlam_pos (d, 0)).trans hlam_inv_le_r
  -- 2b. Sample `J` columns `ks : Fin J → G` via `spectral_sample_frame`.
  have hJ_frame : 4 * B ^ 2 / (ζ' ^ 2 / (10 * M_bad)) ≤ (J : ℝ) := by
    have heq : 4 * B ^ 2 / (ζ' ^ 2 / (10 * M_bad)) = 40 * B ^ 2 * M_bad / ζ' ^ 2 := by
      field_simp [hMbad_pos.ne', hζ'_pos.ne']; ring
    rw [heq]; exact hJ_ge
  obtain ⟨ks, hbadFrame_prob⟩ := spectral_sample_frame hf hlam_pos hlam_inv_le_B hB_pos
    (by positivity : 0 < ζ' ^ 2 / (10 * M_bad)) hJ_pos hJ_frame
  let colVec : G × G → G → G → ℂ := fun z k i =>
    (Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i k
  let goodFrame : G × G → Prop := fun z =>
    frobNorm (((J : ℝ)⁻¹ : ℂ) • (∑ a : Fin J,
      Matrix.vecMulVec (colVec z (ks a)) (star (colVec z (ks a)))) - P_mat f lam z) ≤ 1 / 2
  let G_mat : G × G → Matrix (Fin J) (Fin J) ℂ := fun z a b =>
    (Fintype.card G : ℂ) * P_mat f lam z (ks a) (ks b)
  have hG_mat_gram : ∀ z a b, G_mat z a b = star (colVec z (ks a)) ⬝ᵥ colVec z (ks b) := by
    intro z a b; dsimp only [G_mat, colVec]; rw [dotProduct]
    have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) (ks a)) (ks b)
    rw [← h1, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : P_mat f lam z (ks a) i = star (P_mat f lam z i (ks a)) := by
      have := congr_fun (congr_fun (P_mat_isHermitian f lam z).eq (ks a)) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
        (Fintype.card G : ℂ) := by exact_mod_cast Real.mul_self_sqrt hNpos.le
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal, hsym]
    calc (Fintype.card G : ℂ) * ((starRingEnd ℂ) (P_mat f lam z i (ks a)) * P_mat f lam z i (ks b))
        = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (P_mat f lam z i (ks a)) * P_mat f lam z i (ks b)) := by rw [hsqC]
      _ = _ := by ring
  -- 2c. Choose thresholds `τ : ℕ → ℝ` via `spectral_choose_thresholds`.
  obtain ⟨τ, hτ_bounds, hτ_bad⟩ := spectral_choose_thresholds hQgs_pos G_mat r
  let goodGS : G × G → Prop := fun z => ∀ s < r, ∀ j : Fin J, η_gs ≤ |gsResid (G_mat z) τ s j - τ s|
  have hbadGS_prob : ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) ≤ ζ' ^ 2 / (10 * M_bad) := by
    refine hτ_bad.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hQgs_pos) (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hζ'_pos)).mp hQgs_ge
    linarith only [h1]
  -- 2d. Build exact orthonormal frames `U`, transport `σ`, and vector `ℓ`.
  let U_gs : G × G → Matrix G (Fin r) ℂ := fun z i s =>
    ∑ a : Fin J, gsCoeff (G_mat z) τ s.val a * colVec z (ks a) i
  have hU_gs_props : ∀ z : G × G, goodFrame z →
      (∀ s < r, (gsPivot (G_mat z) τ s).isSome ↔ s < m_rank (z.1 - z.2)) ∧
      U_gs z * (U_gs z)ᴴ = P_mat f lam z ∧
      (U_gs z)ᴴ * U_gs z =
        Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) := by
    intro z hgf
    have hc_ran : ∀ a : Fin J, P_mat f lam z *ᵥ colVec z (ks a) = colVec z (ks a) := by
      intro a; ext i; simp only [Matrix.mulVec, dotProduct, colVec]
      simp_rw [← mul_assoc, mul_comm (P_mat f lam z i _) (Real.sqrt (Fintype.card G : ℝ) : ℂ),
        mul_assoc, ← Finset.mul_sum]
      have h1 := congr_fun (congr_fun (P_mat_mul_self f lam z) i) (ks a)
      simp only [Matrix.mul_apply] at h1
      exact congr_arg ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * ·) h1
    have htr_P : (P_mat f lam z).trace = (m_rank (z.1 - z.2) : ℂ) := by
      rw [P_mat_trace_eq_card, hm_rank_eq z]
    have hPGS := pivotedGS_orthonormal hJ_pos (hm_rank_le (z.1 - z.2))
      (P_mat f lam z) (P_mat_isHermitian f lam z) (P_mat_mul_self f lam z) htr_P
      (fun a => colVec z (ks a)) hc_ran hgf τ
      (fun s hs => (hτ_bounds s hs).1) (fun s hs => (hτ_bounds s hs).2)
    have hG_eq : (fun a b : Fin J => star (colVec z (ks a)) ⬝ᵥ colVec z (ks b)) = G_mat z := by
      ext a b; exact (hG_mat_gram z a b).symm
    rw [hG_eq] at hPGS
    obtain ⟨hpiv, hnorm, hzero, horth, _, hsumP⟩ := hPGS
    dsimp only at hnorm hzero horth hsumP
    refine ⟨hpiv, ?_, ?_⟩
    · ext i j; rw [Matrix.mul_apply, ← hsumP, Matrix.sum_apply]
      have hfin : ∑ s : Fin r, U_gs z i s * (U_gs z)ᴴ s j =
          ∑ s ∈ Finset.range r, Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
            (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j := by
        calc ∑ s : Fin r, U_gs z i s * (U_gs z)ᴴ s j
            = ∑ s : Fin r, Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s.val a • colVec z (ks a))
                (star (∑ a : Fin J, gsCoeff (G_mat z) τ s.val a • colVec z (ks a))) i j :=
              Finset.sum_congr rfl fun s _ => by
                rw [Matrix.conjTranspose_apply]
                simp only [Matrix.vecMulVec_apply, Pi.star_apply, U_gs,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ = ∑ s ∈ Finset.range r, Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
                (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j :=
              Fin.sum_univ_eq_sum_range (fun s =>
                Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
                  (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j) r
      rw [hfin]
      have hsplit : Finset.range r = Finset.range (m_rank (z.1 - z.2)) ∪
          (Finset.range r \ Finset.range (m_rank (z.1 - z.2))) :=
        (Finset.union_sdiff_of_subset (Finset.range_mono (hm_rank_le (z.1 - z.2)))).symm
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have htail : ∑ s ∈ Finset.range r \ Finset.range (m_rank (z.1 - z.2)),
          Matrix.vecMulVec (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))
            (star (∑ a : Fin J, gsCoeff (G_mat z) τ s a • colVec z (ks a))) i j = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hs
        rw [hzero s hs.1 (by omega)]; simp
      rw [htail, add_zero]
    · ext s t; rw [Matrix.mul_apply, Matrix.diagonal_apply]
      have hdot : ∑ i : G, (U_gs z)ᴴ s i * U_gs z i t =
          star (∑ a : Fin J, gsCoeff (G_mat z) τ s.val a • colVec z (ks a)) ⬝ᵥ
            (∑ a : Fin J, gsCoeff (G_mat z) τ t.val a • colVec z (ks a)) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply]
        simp only [U_gs, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hdot]
      by_cases hst : s = t
      · subst hst; rw [ite_eq_left rfl]
        by_cases hsm : s.val < m_rank (z.1 - z.2)
        · rw [ite_eq_left hsm]; exact hnorm s.val hsm
        · rw [ite_eq_right hsm, hzero s.val s.isLt (by omega)]; simp
      · rw [ite_eq_right hst]; exact horth s.val s.isLt t.val t.isLt (fun h => hst (Fin.ext h))
  let U : G × G → Matrix G (Fin r) ℂ := fun z =>
    if goodFrame z then U_gs z
    else Classical.choose (exists_orthonormal_U_of_P_mat f lam z (r := r) (by rw [hm_rank_eq z]; exact hm_rank_le _))
  have hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z := by
    intro z; dsimp only [U]; split_ifs with hgf
    · exact (hU_gs_props z hgf).2.1
    · exact (Classical.choose_spec (exists_orthonormal_U_of_P_mat f lam z (r := r)
        (by rw [hm_rank_eq z]; exact hm_rank_le _))).1
  have hU_act : ∀ z, (U z)ᴴ * U z =
      Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) := by
    intro z; dsimp only [U]; split_ifs with hgf
    · exact (hU_gs_props z hgf).2.2
    · have hspec := (Classical.choose_spec (exists_orthonormal_U_of_P_mat f lam z (r := r)
        (by rw [hm_rank_eq z]; exact hm_rank_le _))).2
      simpa [hm_rank_eq z] using hspec
  let P_act : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
    Matrix.diagonal (fun k : Fin r => if k.val < m_rank d then (1 : ℂ) else 0)
  have hP_act_herm : ∀ d, (P_act d).IsHermitian := fun d => by
    ext i j; simp only [P_act, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij, Ne.symm hij]
  have hP_act_idem : ∀ d, P_act d * P_act d = P_act d := fun d => by
    unfold P_act; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; split_ifs <;> simp
  have hU_mul_P : ∀ z, U z * P_act (z.1 - z.2) = U z := fun z => by
    have h0 : frobSq (U z - U z * P_act (z.1 - z.2)) = 0 := by
      rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        (hP_act_herm _).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : (U z)ᴴ * U z = P_act (z.1 - z.2) := hU_act z
      have h2 : (U z)ᴴ * (U z * P_act (z.1 - z.2)) = P_act (z.1 - z.2) := by
        rw [← Matrix.mul_assoc, h1, hP_act_idem]
      have h3 : P_act (z.1 - z.2) * (U z)ᴴ * U z = P_act (z.1 - z.2) := by
        rw [Matrix.mul_assoc, h1, hP_act_idem]
      have h4 : P_act (z.1 - z.2) * (U z)ᴴ * (U z * P_act (z.1 - z.2)) = P_act (z.1 - z.2) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U z)ᴴ, h1, hP_act_idem, hP_act_idem]
      rw [h1, h2, h3, h4]; simp
    exact (sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)).symm
  have hP_mat_U : ∀ z, P_mat f lam z * U z = U z := fun z => by
    rw [← hU_proj z, Matrix.mul_assoc, hU_act z]; exact hU_mul_P z
  let σ_mat : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z =>
    (U (z + (h, h)))ᴴ * shiftMat h * U z + (1 - P_act (z.1 - z.2))
  have hσ_unitary : ∀ h z, σ_mat h z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    intro h z; rw [Matrix.mem_unitaryGroup_iff']
    change (σ_mat h z)ᴴ * σ_mat h z = 1
    have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
    have hPU_h : P_act (z.1 - z.2) * (U (z + (h, h)))ᴴ = (U (z + (h, h)))ᴴ := by
      have h1 := congr_arg Matrix.conjTranspose (hU_mul_P (z + (h, h)))
      rw [Matrix.conjTranspose_mul, (hP_act_herm _).eq, hd] at h1; exact h1
    have h1mP_herm : (1 - P_act (z.1 - z.2))ᴴ = 1 - P_act (z.1 - z.2) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hP_act_herm _).eq]
    have hV_star : ((U (z + (h, h)))ᴴ * shiftMat h * U z)ᴴ = (U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    dsimp only [σ_mat]
    rw [Matrix.conjTranspose_add, hV_star, h1mP_herm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h11 : ((U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h))) * ((U (z + (h, h)))ᴴ * shiftMat h * U z) =
        P_act (z.1 - z.2) := by
      calc ((U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h))) * ((U (z + (h, h)))ᴴ * shiftMat h * U z)
          = (U z)ᴴ * (shiftMat h)ᴴ * (U (z + (h, h)) * (U (z + (h, h)))ᴴ) * shiftMat h * U z := by
            simp only [Matrix.mul_assoc]
        _ = (U z)ᴴ * (shiftMat h)ᴴ * (shiftMat h * P_mat f lam z * (shiftMat h)ᴴ) * shiftMat h * U z := by
            rw [hU_proj, P_mat_translate]
        _ = (U z)ᴴ * ((shiftMat h)ᴴ * shiftMat h) * P_mat f lam z * ((shiftMat h)ᴴ * shiftMat h) * U z := by
            simp only [Matrix.mul_assoc]
        _ = (U z)ᴴ * (P_mat f lam z * U z) := by
            rw [show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
              Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
        _ = P_act (z.1 - z.2) := by rw [hP_mat_U z, hU_act z]
    have h12 : ((U z)ᴴ * (shiftMat h)ᴴ * U (z + (h, h))) * (1 - P_act (z.1 - z.2)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc ((U z)ᴴ * (shiftMat h)ᴴ) (U (z + (h, h))) (P_act (z.1 - z.2)),
        ← hd, hU_mul_P, sub_self]
    have h21 : (1 - P_act (z.1 - z.2)) * ((U (z + (h, h)))ᴴ * shiftMat h * U z) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (P_act (z.1 - z.2)) ((U (z + (h, h)))ᴴ * shiftMat h) (U z),
        ← Matrix.mul_assoc (P_act (z.1 - z.2)) (U (z + (h, h)))ᴴ (shiftMat h),
        hPU_h, sub_self]
    have h22 : (1 - P_act (z.1 - z.2)) * (1 - P_act (z.1 - z.2)) = 1 - P_act (z.1 - z.2) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_act_idem]
      simp only [Matrix.one_mul, Matrix.mul_one]; abel
    rw [h11, h12, h21, h22]; abel
  let σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ := fun h z => ⟨σ_mat h z, hσ_unitary h z⟩
  let ℓ : G × G → Fin r → ℂ := fun z k => (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k
  -- 2e. Sample `M` kernel indices `ns` and wire `spectral_approx_P_table`.
  obtain ⟨ns, hns_frob, hns_entry⟩ := exists_kernel_sample_approx hf hr0_pos hlam_r0_pos hM_pos
  have hsq_le : c_lo ^ 2 ≤ (lam - r0) ^ 2 := pow_le_pow_left₀ hclo_pos.le hlam_r0_ge 2
  have hLψ_le : (2 * r0 * (lam - r0))⁻¹ + ((lam - r0) ^ 2)⁻¹ ≤ Lψ_max :=
    add_le_add (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlam_r0_ge (by positivity)))
      (inv_anti₀ (sq_pos_of_pos hclo_pos) hsq_le)
  have hLϕ_le : (2 * r0 * (lam - r0) ^ 2)⁻¹ + 2 * ((lam - r0) ^ 3)⁻¹ ≤ Lϕ_max :=
    add_le_add (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity)))
      (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hclo_pos 3)
        (pow_le_pow_left₀ hclo_pos.le hlam_r0_ge 3)) (by norm_num))
  have hMϕ_le : ((lam - r0) ^ 2)⁻¹ ≤ Mϕ_max := inv_anti₀ (sq_pos_of_pos hclo_pos) hsq_le
  have hspec_bad' : ravg (fun z : G × G =>
      if ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0 then (0 : ℝ) else 1) ≤
      ζ' ^ 2 / (5 * M_bad) := by
    have heq : ∀ z : G × G,
        (if ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0 then (0 : ℝ) else 1) =
        if ∃ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| ≤ (δ / (16 * (Q_spec : ℝ))) / 2
          then (1 : ℝ) else 0 := by
      intro z
      have hr0_eq : r0 = (δ / (16 * (Q_spec : ℝ))) / 2 := by dsimp only [r0]; ring
      by_cases h : ∀ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| > r0
      · have hno : ¬ ∃ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| ≤ (δ / (16 * (Q_spec : ℝ))) / 2 := by
          push Not; intro k; rw [← hr0_eq]; exact h k
        rw [ite_eq_left h, ite_eq_right hno]
      · have hex : ∃ k : G, |(A_mat_isHermitian f z).eigenvalues k - lam| ≤ (δ / (16 * (Q_spec : ℝ))) / 2 := by
          push Not at h; rw [← hr0_eq]; exact h
        rw [ite_eq_right h, ite_eq_left hex]
    simp_rw [heq]
    refine hspec_bad.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < δ * ζ' ^ 2)).mp hQspec_ge
    nlinarith only [h1]
  have hM_ge' : (2 * Lψ_max / ε_P) ^ 2 / (M : ℝ) ≤ ζ' ^ 2 / (10 * M_bad) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hζ'_pos)).mp hM_ge
    linarith only [h1]
  have hNw_ge' : ((M * M + (2 * J + 1) * M : ℕ) : ℝ) * (ε_step ^ 2 / ε_w ^ 2) ≤ ζ' ^ 2 / (10 * M_bad) := by
    have heq : ((M * M + (2 * J + 1) * M : ℕ) : ℝ) * (ε_step ^ 2 / ε_w ^ 2) = ζ' ^ 2 / (10 * M_bad) := by
      change (N_w : ℝ) * (ε_step ^ 2 / ε_w ^ 2) = ζ' ^ 2 / (10 * M_bad)
      dsimp only [ε_step]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hεw_pos.ne', (Nat.cast_pos.mpr hNw_pos).ne', hMbad_pos.ne']
    exact heq.le
  have happrox_P_table : ∀ (idx : Fin (2 * J + 1) → G),
      ∃ (P' : G × G → Fin (2 * J + 1) → Fin (2 * J + 1) → ℂ) (E_good : G × G → Prop),
        IsStep L P' ∧
        ravg (fun z : G × G => if E_good z then (0 : ℝ) else 1) ≤ 2 * ζ' ^ 2 / (5 * M_bad) ∧
        ∀ z : G × G, E_good z → ∀ p q : Fin (2 * J + 1),
          ‖P' z p q - (Fintype.card G : ℂ) * P_mat f lam z (idx p) (idx q)‖ ≤ ε_P := by
    intro idx
    obtain ⟨P', E_good, hstep, hprob, hacc⟩ :=
      spectral_approx_P_table hf hr0_pos hlam_r0_pos hεP_pos hεw_pos hεw_le1 hεstep_pos
        hM_pos ns hns_frob hns_entry hLψ_max hLψ_le hLϕ_le hMϕ_le hεw_le
        hspec_bad' hM_ge' hNw_ge' idx
    have hsum : ζ' ^ 2 / (5 * M_bad) + ζ' ^ 2 / (10 * M_bad) + ζ' ^ 2 / (10 * M_bad) =
        2 * ζ' ^ 2 / (5 * M_bad) := by ring
    exact ⟨P', E_good, hstep, hprob.trans hsum.le, hacc⟩
  have hU_good_both : ∀ z, goodFrame z →
      (∀ i s, U z i s = ∑ a : Fin J,
        gsCoeff (G_mat z) τ s.val a * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * P_mat f lam z i (ks a))) ∧
      (∀ s < r, (gsPivot (G_mat z) τ s).isSome ↔ s < m_rank (z.1 - z.2)) := fun z hgf =>
    ⟨fun i s => by dsimp only [U]; rw [ite_eq_left hgf], (hU_gs_props z hgf).1⟩
  have hbadGS_prob' : ravg (fun z : G × G => @ite ℝ (goodGS z) (Classical.propDecidable _) 0 1) ≤
      ζ' ^ 2 / (10 * M_bad) := by
    have hdec : ravg (fun z : G × G => @ite ℝ (goodGS z) (Classical.propDecidable _) 0 1) =
        ravg (fun z : G × G => if goodGS z then (0 : ℝ) else 1) :=
      ravg_congr fun z => by split_ifs <;> rfl
    rw [hdec]; exact hbadGS_prob
  -- 2f. Construct `ℓ_tilde` via `spectral_build_ℓ_tilde`.
  let idx_ell : Fin (2 * J + 1) → G := fun p => if hp : p.val < J then ks ⟨p.val, hp⟩ else 0
  obtain ⟨P'_ell, E_ell, hP'_ell_step, hE_ell_prob, hP'_ell_acc⟩ := happrox_P_table idx_ell
  obtain ⟨ℓ_tilde, hℓ_tilde_step, hℓ_tilde_norm, hℓ_tilde_err⟩ :=
    spectral_build_ℓ_tilde hf hr_pos hlam_pos hlam_le1 hlam_inv_le_B hB_pos hζ'_pos hζ'_le
      hMbad_pos (le_max_left _ _) hC_gs hη_gs hεP_pos hεP_le1 hεP_gs
      hKell_pos (by dsimp only [K_ell]; linarith only []) hε_ell
      ks τ (fun s hs => (hτ_bounds s hs).1) U hU_proj ℓ (fun _ _ => rfl)
      goodFrame hbadFrame_prob (fun z hgf => (hU_good_both z hgf).1)
      goodGS (fun _ h => h) hbadGS_prob' hgs_lip P'_ell E_ell hP'_ell_step hE_ell_prob hP'_ell_acc
  -- 2g. Construct `σ_tilde h` for each `h : G` via `spectral_build_σ_tilde`.
  have hbuild_σ_tilde : ∀ h : G, ∃ σ_h : G × G → Matrix.unitaryGroup (Fin r) ℂ,
      IsStep L σ_h ∧
      ravg (fun z : G × G =>
        frobSq ((σ_h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2 := by
    intro h
    let idx_h : Fin (2 * J + 1) → G := fun p =>
      if hp : p.val < J then ks ⟨p.val, hp⟩
      else if hp2 : p.val < 2 * J then ks ⟨p.val - J, by omega⟩ + h
      else 0
    obtain ⟨P'_h, E_h, hP'_h_step, hE_h_prob, hP'_h_acc⟩ := happrox_P_table idx_h
    exact spectral_build_σ_tilde hf hlam_pos hlam_inv_le_B hB_pos hζ'_pos hζ'_le
      hMbad_pos (le_max_right _ _) hA_gs hC_gs hη_gs hεP_pos hεP_le1 hεP_gs
      (by dsimp only [K_sig]; linarith only []) hε_sig
      ks τ (fun s hs => (hτ_bounds s hs).1) m_rank U σ (fun _ _ => rfl)
      goodFrame hbadFrame_prob hU_good_both goodGS (fun _ h => h) hbadGS_prob' hgs_lip
      h P'_h E_h hP'_h_step hE_h_prob hP'_h_acc
  choose σ_tilde hσ_tilde_step hσ_tilde_err using hbuild_σ_tilde
  exact ⟨{
    lam := lam
    hlam_lo := hlam_lo
    hlam_hi := hlam_hi
    m_rank := m_rank
    hm_rank_le := hm_rank_le
    U := U
    hU_proj := hU_proj
    hU_act := hU_act
    u := fun z => (U z)ᴴ *ᵥ vVec f z
    hu_def := fun _ => rfl
    ℓ := ℓ
    hℓ_def := fun _ _ => rfl
    σ := σ
    hσ_def := fun _ _ => rfl
    Φ := fun z => σ z.2 (z.1 - z.2, 0)
    hΦ_def := fun _ => rfl
    u0 := fun d => (U (d, 0))ᴴ *ᵥ vVec f (d, 0)
    hu0_def := fun _ => rfl
    ℓ_tilde := ℓ_tilde
    hℓ_tilde_step := hℓ_tilde_step
    hℓ_tilde_norm := hℓ_tilde_norm
    hℓ_tilde_err := hℓ_tilde_err
    σ_tilde := σ_tilde
    hσ_tilde_step := hσ_tilde_step
    hσ_tilde_err := hσ_tilde_err
  }⟩

end SpectralSpaces

end Green55
