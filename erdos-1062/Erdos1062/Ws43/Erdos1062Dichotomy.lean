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
import Erdos1062.Ws43.Erdos1062AuxPoly

/-!
# Height Dichotomy and Grid Nonvanishing for Erdős 1062 (Steps 5 and 8 of Theorem 7.1)

This file formalizes two self-contained ingredients for Steps (5) and (8) of Theorem 7.1
in Kruer–Kohlmeyer:

1. **Step (5) — Height Dichotomy (`three_place_height_dichotomy`)**:
   For `n ≥ 2`, `A ∈ GL_n(ℚ)`, and three-place exponents `cInf, c2, c3 : Fin n → ℝ` with
   `c2 i ≤ 0`, `c3 i ≤ 0`, and `∑ (cInf + c2 + c3) = -ρ < 0`, any hyperplane
   `H = span_ℚ(y₁, …, y_{n-1})` spanned by `n - 1` linearly independent integer solutions at
   parameter `q ≥ 0` (up to factor `C ≥ 1`) either belongs to a finite exceptional family
   `exceptionalHyperplanes n A` indexed by support patterns `(S_u, S_w)`, or its primitive
   normal vector `w ∈ ℤ^n` satisfies `log max_i |w_i| ≥ ρ * q / 4 - K`.
   The proof uses only the elementary inequality `|z| * |z|_2 * |z|_3 ≥ 1` for
   nonzero `z ∈ ℤ`.

2. **Step (8) — Grid Nonvanishing (`mvPolynomial_exists_eval_ne_zero_grid`,
   `mvPolynomial_subspace_grid_nonvanishing`, `int_mvPolynomial_hyperplane_grid_nonvanishing`)**:
   Alon/Schwartz–Zippel multivariable zero-avoidance over any integral domain, specialized to
   multihomogeneous / block-degree-bounded polynomials on products of subspaces and rational
   hyperplanes `H₁ × ⋯ × Hₘ`.
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators Matrix

/-! ### Part 1: Cofactor Vectors, Dual Transformation, and Orthogonality -/

section CofactorAndDual

/-- Augmented `n × n` matrix placing `x` in column `0` and `y b` in column `b + 1`. -/
def augMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if h : j.val = 0 then x i else y ⟨j.val - 1, by omega⟩ i

/-- Signed cofactor vector of `n - 1` vectors in `R^n`: entry `i` is the determinant of
`augMatrix hn y (Pi.single i 1)`. -/
def cofactorVec {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) : Fin n → R :=
  fun i => (augMatrix hn y (Pi.single i 1)).det

private lemma augMatrix_col_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) (i : Fin n) :
    augMatrix hn y x i ⟨0, by omega⟩ = x i := by
  simp [augMatrix]

private lemma augMatrix_col_succ {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) (i : Fin n) (b : Fin (n - 1)) :
    augMatrix hn y x i ⟨b.val + 1, by omega⟩ = y b i := by
  simp [augMatrix]

private lemma augMatrix_col_ne_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x x' : Fin n → R) (i j : Fin n)
    (hj : j ≠ ⟨0, by omega⟩) :
    augMatrix hn y x i j = augMatrix hn y x' i j := by
  have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
  simp [augMatrix, hjv]

/-- Column-0 expansion of `det (augMatrix hn y x)` against `cofactorVec hn y`. -/
theorem det_augMatrix_eq_dotProduct {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) :
    (augMatrix hn y x).det = ∑ i : Fin n, x i * cofactorVec hn y i := by
  let j0 : Fin n := ⟨0, by omega⟩
  unfold cofactorVec
  simp_rw [Matrix.det_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∀ z : Fin n → R,
      (∏ j : Fin n, augMatrix hn y z (σ j) j) =
        z (σ j0) * ∏ j ∈ Finset.univ.erase j0, augMatrix hn y 0 (σ j) j := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), augMatrix_col_zero]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    exact augMatrix_col_ne_zero hn y z 0 (σ j) j (Finset.ne_of_mem_erase hj)
  rw [hprod x]
  have hsum_single :
      (∑ i : Fin n,
          x i * (Equiv.Perm.sign σ • ∏ j : Fin n, augMatrix hn y (Pi.single i 1) (σ j) j)) =
        Equiv.Perm.sign σ • (x (σ j0) *
          ∏ j ∈ Finset.univ.erase j0, augMatrix hn y 0 (σ j) j) := by
    have hterm : ∀ i : Fin n,
        x i * (Equiv.Perm.sign σ • ∏ j : Fin n, augMatrix hn y (Pi.single i 1) (σ j) j) =
          if i = σ j0 then
            Equiv.Perm.sign σ • (x (σ j0) *
              ∏ j ∈ Finset.univ.erase j0, augMatrix hn y 0 (σ j) j)
          else 0 := by
      intro i
      rw [hprod (Pi.single i 1)]
      by_cases hi : i = σ j0
      · subst hi
        simp [Pi.single_eq_same, Units.smul_def, zsmul_eq_mul, mul_left_comm]
      · simp [hi]
    simp_rw [hterm]
    simp
  exact hsum_single.symm

/-- `cofactorVec hn y` is orthogonal to every `y b`. -/
theorem cofactorVec_orth {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (b : Fin (n - 1)) :
    ∑ i : Fin n, y b i * cofactorVec hn y i = 0 := by
  rw [← det_augMatrix_eq_dotProduct hn y (y b)]
  let j0 : Fin n := ⟨0, by omega⟩
  let jb : Fin n := ⟨b.val + 1, by omega⟩
  have hne : j0 ≠ jb := by
    intro h
    have := congrArg Fin.val h
    simp [j0, jb] at this
  refine Matrix.det_zero_of_column_eq hne fun i => ?_
  rw [augMatrix_col_zero, augMatrix_col_succ]

/-- `A * augMatrix hn y x = augMatrix hn (A *ᵥ y ·) (A *ᵥ x)`. -/
lemma mul_augMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) :
    A * augMatrix hn y x = augMatrix hn (fun b => A.mulVec (y b)) (A.mulVec x) := by
  ext i j
  simp only [Matrix.mul_apply, augMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  split_ifs with hj
  · rfl
  · rfl

/-- Dual transformation identity: `det(A) • cofactorVec(y) = Aᵀ *ᵥ cofactorVec(A *ᵥ y)`. -/
theorem cofactorVec_mulVec {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (y : Fin (n - 1) → (Fin n → R)) :
    A.det • cofactorVec hn y =
      A.transpose.mulVec (cofactorVec hn (fun b => A.mulVec (y b))) := by
  ext i
  have hdet := congrArg Matrix.det (mul_augMatrix hn A y (Pi.single i 1))
  rw [Matrix.det_mul, det_augMatrix_eq_dotProduct, det_augMatrix_eq_dotProduct] at hdet
  have hlhs :
      (∑ k : Fin n, (Pi.single i (1 : R) : Fin n → R) k * cofactorVec hn y k) =
        cofactorVec hn y i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrhs :
      (∑ k : Fin n, A.mulVec (Pi.single i 1) k * cofactorVec hn (fun b => A.mulVec (y b)) k) =
        A.transpose.mulVec (cofactorVec hn (fun b => A.mulVec (y b))) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hlhs, hrhs] at hdet
  simpa [Pi.smul_apply, smul_eq_mul] using hdet

/-- Ring homomorphism compatibility for `cofactorVec`. -/
lemma cofactorVec_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (i : Fin n) :
    f (cofactorVec hn y i) = cofactorVec hn (fun b j => f (y b j)) i := by
  unfold cofactorVec
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, augMatrix, Matrix.of_apply]
  split_ifs with hc
  · by_cases hri : r = i
    · subst hri; simp
    · simp [Pi.single_eq_of_ne hri]
  · rfl

/-- Linear map sending `z ∈ ℚ^n` to its inner products `(∑ i, z_i y_{b,i})_b`. -/
def orthMap {n : ℕ} (y : Fin (n - 1) → (Fin n → ℚ)) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin (n - 1) → ℚ) where
  toFun := fun z b => ∑ i : Fin n, z i * y b i
  map_add' := fun z₁ z₂ => by
    ext b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := fun c z => by
    ext b; simp [mul_assoc, Finset.mul_sum]

/-- The orthogonal complement of `y : Fin (n - 1) → (Fin n → ℚ)` as a
`ℚ`-submodule of `ℚ^n`. -/
def orthSubspace {n : ℕ} (y : Fin (n - 1) → (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (orthMap y)

lemma mem_orthSubspace_iff {n : ℕ} {y : Fin (n - 1) → (Fin n → ℚ)} {z : Fin n → ℚ} :
    z ∈ orthSubspace y ↔ ∀ b : Fin (n - 1), ∑ i : Fin n, z i * y b i = 0 := by
  constructor
  · intro hz b
    exact congr_fun (LinearMap.mem_ker.mp hz) b
  · intro h
    rw [orthSubspace, LinearMap.mem_ker]
    ext b
    exact h b

/-- If `y : Fin (n - 1) → (Fin n → ℚ)` is linearly independent, its orthogonal complement has
dimension `1`. -/
theorem finrank_orthSubspace_eq_one {n : ℕ} (hn : 2 ≤ n) {y : Fin (n - 1) → (Fin n → ℚ)}
    (hy : LinearIndependent ℚ y) :
    Module.finrank ℚ (orthSubspace y) = 1 := by
  let Φ : (Fin n → ℚ) →ₗ[ℚ] (Fin (n - 1) → ℚ) := orthMap y
  let Ψ : (Fin (n - 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun c => ∑ b : Fin (n - 1), c b • y b
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Finset.smul_sum, smul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext b
    exact Fintype.linearIndependent_iff.mp hy c hc b
  obtain ⟨L, hL⟩ := Ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΨ_inj)
  have hΦ_surj : Function.Surjective Φ := by
    intro e
    refine ⟨fun i => ∑ b : Fin (n - 1), e b * L (Pi.single i 1) b, ?_⟩
    ext b0
    have hLyb : L (y b0) = Pi.single b0 1 := by
      have hPsi : Ψ (Pi.single b0 1) = y b0 := by
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single b0]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ b0) h
      have hcomp := LinearMap.congr_fun hL (Pi.single b0 1)
      simpa [LinearMap.comp_apply, hPsi] using hcomp
    have hy_decomp : y b0 = ∑ i : Fin n, y b0 i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hL_decomp : L (y b0) = ∑ i : Fin n, y b0 i • L (Pi.single i 1) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul L (y b0 i) (Pi.single i 1)
    change ∑ i : Fin n, (∑ b : Fin (n - 1), e b * L (Pi.single i 1) b) * y b0 i = e b0
    calc
      ∑ i : Fin n, (∑ b : Fin (n - 1), e b * L (Pi.single i 1) b) * y b0 i
        = ∑ i : Fin n, ∑ b : Fin (n - 1), e b * (y b0 i * L (Pi.single i 1) b) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin (n - 1), e b * (∑ i : Fin n, y b0 i * L (Pi.single i 1) b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      _ = ∑ b : Fin (n - 1), e b * (L (y b0) b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            congr 1
            have := congr_fun hL_decomp b
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
      _ = ∑ b : Fin (n - 1), e b * (Pi.single b0 (1 : ℚ) : Fin (n - 1) → ℚ) b := by
        rw [hLyb]
      _ = e b0 := by
            rw [Finset.sum_eq_single b0]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro h; exact absurd (Finset.mem_univ b0) h
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  change Module.finrank ℚ (LinearMap.ker Φ) = 1
  omega

/-- If `y : Fin (n - 1) → (Fin n → ℚ)` is linearly independent, then
`cofactorVec hn y ≠ 0`. -/
theorem cofactorVec_ne_zero {n : ℕ} (hn : 2 ≤ n) {y : Fin (n - 1) → (Fin n → ℚ)}
    (hy : LinearIndependent ℚ y) :
    cofactorVec hn y ≠ 0 := by
  let H : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range y)
  have hH_fr : Module.finrank ℚ H = n - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hH_fr
    omega
  have hex : ∃ x0 : Fin n → ℚ, x0 ∉ H := by
    by_contra hall
    push Not at hall
    exact hH_ne_top (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨x0, hx0⟩ := hex
  have hcols_li :
      LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => augMatrix hn y x0 i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit :
        c ⟨0, by omega⟩ • x0 +
          ∑ b : Fin (n - 1), c ⟨b.val + 1, by omega⟩ • y b = 0 := by
      ext i
      have hi := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hi
      rw [augMatrix_col_zero] at hi
      have heq :
          (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), c j * augMatrix hn y x0 i j) =
            ∑ b : Fin (n - 1), c ⟨b.val + 1, by omega⟩ * y b i := by
        refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
            have hne : j.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 : j₁.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj₁) (Fin.ext h0)
          have h2 : j₂.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj₂) (Fin.ext h0)
          have hv : j₁.val - 1 = j₂.val - 1 := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro b _
          refine ⟨⟨b.val + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro h0; have := congrArg Fin.val h0; simp at this
          · exact Fin.ext (by simp)
        · intro j hj
          have hjv : j.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0)
          have hj_eq : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hent : augMatrix hn y x0 i j = y ⟨j.val - 1, by omega⟩ i := by
            simp [augMatrix, hjv]
          rw [hent]
          congr 1
          exact congrArg c hj_eq
      rw [heq] at hi
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      by_contra hnz
      have hx0_eq :
          x0 = ∑ b : Fin (n - 1),
            (-(c ⟨0, by omega⟩)⁻¹ * c ⟨b.val + 1, by omega⟩) • y b := by
        have h1 := congrArg (fun v => (-(c ⟨0, by omega⟩)⁻¹) • v) hsplit
        simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at h1
        have h2 : -(c ⟨0, by omega⟩)⁻¹ * c ⟨0, by omega⟩ = -1 := by
          rw [neg_mul, inv_mul_cancel₀ hnz]
        rw [h2, neg_one_smul] at h1
        exact eq_of_neg_add_eq_zero h1
      have hx0_mem : x0 ∈ H := by
        rw [hx0_eq]
        exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      exact hx0 hx0_mem
    simp only [hc0, zero_smul, zero_add] at hsplit
    have hcb := Fintype.linearIndependent_iff.mp hy (fun b => c ⟨b.val + 1, by omega⟩) hsplit
    intro j
    by_cases hj : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rwa [this]
    · have : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]
      exact hcb ⟨j.val - 1, by omega⟩
  have hunit : IsUnit (augMatrix hn y x0).transpose := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hcols_li
  have hdet_ne : (augMatrix hn y x0).det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det (augMatrix hn y x0).transpose).mp hunit
    rw [Matrix.det_transpose] at h
    exact h.ne_zero
  intro hcof0
  rw [det_augMatrix_eq_dotProduct, hcof0] at hdet_ne
  simp at hdet_ne

/-- Any primitive integer normal vector `w` to linearly independent integer vectors `y` divides
`cofactorVec hn y` by a nonzero integer scalar `g`. -/
theorem exists_int_scale_cofactorVec {n : ℕ} (hn : 2 ≤ n)
    {y : Fin (n - 1) → (Fin n → ℤ)}
    (hy : LinearIndependent ℚ (fun b i => (y b i : ℚ)))
    {w : Fin n → ℤ} (hw_prim : Finset.univ.gcd (fun i => (w i).natAbs) = 1)
    (hw_orth : ∀ b : Fin (n - 1), ∑ i : Fin n, w i * y b i = 0) :
    ∃ g : ℤ, g ≠ 0 ∧ ∀ i : Fin n, cofactorVec hn y i = g * w i := by
  let yQ : Fin (n - 1) → (Fin n → ℚ) := fun b i => (y b i : ℚ)
  let wQ : Fin n → ℚ := fun i => (w i : ℚ)
  let vZ : Fin n → ℤ := cofactorVec hn y
  let vQ : Fin n → ℚ := fun i => (vZ i : ℚ)
  have hwQ_ne : wQ ≠ 0 := by
    intro h0
    have hwi : ∀ i, (w i).natAbs = 0 := fun i => by
      have : (w i : ℚ) = 0 := congr_fun h0 i
      exact Int.natAbs_eq_zero.mpr (Int.cast_eq_zero.mp this)
    have hgcd : Finset.univ.gcd (fun i : Fin n => (w i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => hwi i
    omega
  have hwQ_mem : wQ ∈ orthSubspace yQ := by
    rw [mem_orthSubspace_iff]
    intro b
    have := congrArg (Int.cast : ℤ → ℚ) (hw_orth b)
    simpa [wQ, yQ] using this
  have hvQ_eq : vQ = cofactorVec hn yQ := by
    ext i
    simpa [vQ, vZ, yQ] using cofactorVec_map (Int.castRingHom ℚ) hn y i
  have hvQ_mem : vQ ∈ orthSubspace yQ := by
    rw [mem_orthSubspace_iff, hvQ_eq]
    intro b
    simpa [mul_comm] using cofactorVec_orth hn yQ b
  have hfr1 : Module.finrank ℚ (orthSubspace yQ) = 1 := finrank_orthSubspace_eq_one hn hy
  have hspan_eq : Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) = orthSubspace yQ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hwQ_mem
    · rw [finrank_span_singleton hwQ_ne, hfr1]
  have hv_in_span : vQ ∈ Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) := by
    rw [hspan_eq]
    exact hvQ_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_in_span
  have hden_eq_one : c.den = 1 := by
    have hdvd_all : ∀ i : Fin n, c.den ∣ (w i).natAbs := by
      intro i
      have hci : c * (w i : ℚ) = (vZ i : ℚ) := congr_fun hc i
      have hnum : (c.num : ℚ) * (w i : ℚ) = (c.den : ℚ) * (vZ i : ℚ) := by
        calc
          (c.num : ℚ) * (w i : ℚ) = (c * c.den) * (w i : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = (c.den : ℚ) * (c * (w i : ℚ)) := by ring
          _ = (c.den : ℚ) * (vZ i : ℚ) := by rw [hci]
      have hint : c.num * w i = (c.den : ℤ) * vZ i := by exact_mod_cast hnum
      have hnat : c.num.natAbs * (w i).natAbs = c.den * (vZ i).natAbs := by
        have := congrArg Int.natAbs hint
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      exact c.reduced.symm.dvd_of_dvd_mul_left
        ⟨(vZ i).natAbs, by linarith [hnat]⟩
    have hdvd_gcd : c.den ∣ Finset.univ.gcd (fun i : Fin n => (w i).natAbs) :=
      Finset.dvd_gcd fun i _ => hdvd_all i
    rw [hw_prim] at hdvd_gcd
    exact Nat.eq_one_of_dvd_one hdvd_gcd
  have hc_int : c = (c.num : ℚ) := by
    calc
      c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
      _ = (c.num : ℚ) := by rw [hden_eq_one]; simp
  refine ⟨c.num, ?_, fun i => ?_⟩
  · intro hc0
    have hv0 : vQ = 0 := by
      rw [← hc, hc_int, hc0, Int.cast_zero, zero_smul]
    rw [hvQ_eq] at hv0
    exact cofactorVec_ne_zero hn hy hv0
  · have hci : c * (w i : ℚ) = (vZ i : ℚ) := congr_fun hc i
    rw [hc_int] at hci
    exact_mod_cast hci.symm

/-- Existence of a primitive integer normal vector for any `n - 1` linearly independent
integer vectors in `ℤ^n`. -/
theorem exists_primitive_normal_of_linearIndependent {n : ℕ} (hn : 2 ≤ n)
    {y : Fin (n - 1) → (Fin n → ℤ)}
    (hy : LinearIndependent ℚ (fun b i => (y b i : ℚ))) :
    ∃ w : Fin n → ℤ,
      Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
      ∀ b : Fin (n - 1), ∑ i : Fin n, w i * y b i = 0 := by
  let v := cofactorVec hn y
  have hv_ne : v ≠ 0 := by
    intro h0
    apply cofactorVec_ne_zero hn hy
    ext i
    have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i
    simp only [Int.coe_castRingHom] at hmap
    rw [← hmap]
    have : v i = 0 := congr_fun h0 i
    simp [v, this]
  let g : ℕ := Finset.univ.gcd (fun i : Fin n => (v i).natAbs)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hv_ne
    ext i
    have hi0 : (v i).natAbs = 0 :=
      (Finset.gcd_eq_zero_iff.mp hg0) i (Finset.mem_univ i)
    exact Int.natAbs_eq_zero.mp hi0
  let w : Fin n → ℤ := fun i => v i / (g : ℤ)
  have hgw : ∀ i : Fin n, (g : ℤ) * w i = v i := by
    intro i
    have hdvd_nat : g ∣ (v i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    have hdvd_int : (g : ℤ) ∣ v i := Int.ofNat_dvd_left.mpr hdvd_nat
    exact Int.mul_ediv_cancel' hdvd_int
  refine ⟨w, ?_, ?_⟩
  · have hmul : g * Finset.univ.gcd (fun i : Fin n => (w i).natAbs) = g := by
      have hgcd_mul :
          (Finset.univ.gcd fun i : Fin n => g * (w i).natAbs) =
            g * Finset.univ.gcd fun i : Fin n => (w i).natAbs := by
        simpa using (Finset.gcd_mul_left (s := Finset.univ)
          (f := fun i : Fin n => (w i).natAbs) (a := g))
      rw [← hgcd_mul]
      have hfn : (fun i : Fin n => g * (w i).natAbs) = fun i => (v i).natAbs := by
        ext i
        have := congrArg Int.natAbs (hgw i)
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      rw [hfn]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  · intro b
    have hsum_g : (g : ℤ) * ∑ i : Fin n, w i * y b i = 0 := by
      rw [Finset.mul_sum]
      have hterm : (∑ i : Fin n, (g : ℤ) * (w i * y b i)) = ∑ i : Fin n, y b i * v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hgw i, mul_comm]
      rw [hterm]
      exact cofactorVec_orth hn y b
    exact (mul_eq_zero.mp hsum_g).resolve_left (Int.natCast_ne_zero.mpr hg_pos.ne')

end CofactorAndDual

/-! ### Part 2: Elementary Three-Place Product Inequality and Cofactor Local Bounds -/

section CofactorLocalBounds

private lemma int_prod_two_three_ge_one (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  set a : ℕ := padicValNat 2 z.natAbs
  set b : ℕ := padicValNat 3 z.natAbs
  have ha : 2 ^ a ∣ z.natAbs := pow_padicValNat_dvd
  have hb : 3 ^ b ∣ z.natAbs := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  have hab : 2 ^ a * 3 ^ b ∣ z.natAbs := hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hle : (2 ^ a * 3 ^ b : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) hab
  have h2 : (padicNorm 2 (z : ℚ) : ℝ) = ((2 : ℝ) ^ a)⁻¹ := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hval : padicValRat 2 (z : ℚ) = (a : ℤ) := by
      rw [padicValRat.of_int]; rfl
    rw [padicNorm.eq_zpow_of_nonzero hq, hval]
    push_cast
    rw [zpow_neg, zpow_natCast]
  have h3 : (padicNorm 3 (z : ℚ) : ℝ) = ((3 : ℝ) ^ b)⁻¹ := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hval : padicValRat 3 (z : ℚ) = (b : ℤ) := by
      rw [padicValRat.of_int]; rfl
    rw [padicNorm.eq_zpow_of_nonzero hq, hval]
    push_cast
    rw [zpow_neg, zpow_natCast]
  have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2, h3, hz_abs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, one_le_div (mul_pos h2pos h3pos)]
  exact hle

private lemma int_mul_padicNorm_ge_one (p : ℕ) [Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * (padicNorm p (z : ℚ) : ℝ) := by
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  set a : ℕ := padicValNat p z.natAbs
  have ha : p ^ a ∣ z.natAbs := pow_padicValNat_dvd
  have hle : ((p : ℝ) ^ a) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) ha
  have hp : (padicNorm p (z : ℚ) : ℝ) = ((p : ℝ) ^ a)⁻¹ := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hval : padicValRat p (z : ℚ) = (a : ℤ) := by
      rw [padicValRat.of_int]; rfl
    rw [padicNorm.eq_zpow_of_nonzero hq, hval]
    push_cast
    rw [zpow_neg, zpow_natCast]
  have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hp, hz_abs]
  have hppos : (0 : ℝ) < (p : ℝ) ^ a := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity
  rw [← div_eq_mul_inv, one_le_div hppos]
  exact hle

private lemma padicNorm_finset_sum_le {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ s, (padicNorm p (f x) : ℝ) ≤ M) :
    (padicNorm p (∑ x ∈ s, f x) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hna : (padicNorm p (f a + ∑ x ∈ s, f x) : ℝ) ≤
        max (padicNorm p (f a) : ℝ) (padicNorm p (∑ x ∈ s, f x) : ℝ) := by
      exact_mod_cast (padicNorm.nonarchimedean (p := p) (q := f a) (r := ∑ x ∈ s, f x))
    exact hna.trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma padicNorm_finset_prod {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) :
    (padicNorm p (∏ x ∈ s, f x) : ℝ) = ∏ x ∈ s, (padicNorm p (f x) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, padicNorm.mul]
    push_cast
    rw [ih]

/-- Non-Archimedean (`p`-adic) bound on `cofactorVec`:
`|cofactorVec(y)_i|_p ≤ C^(n-1) * exp((∑ c - c_i) * q)`. -/
theorem padicNorm_cofactorVec_le (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → ℚ)) (c : Fin n → ℝ) (q C : ℝ) (hC : 0 ≤ C)
    (hy : ∀ b i, (padicNorm p (y b i) : ℝ) ≤ C * Real.exp (c i * q)) (i : Fin n) :
    (padicNorm p (cofactorVec hn y i) : ℝ) ≤
      C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c i) * q) := by
  let j0 : Fin n := ⟨0, by omega⟩
  unfold cofactorVec
  rw [Matrix.det_apply]
  refine padicNorm_finset_sum_le p Finset.univ _ _ (by positivity) fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, padicNorm.mul]
  have hsign : padicNorm p (Equiv.Perm.sign σ : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul, padicNorm_finset_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
  rw [augMatrix_col_zero]
  by_cases hσ : σ j0 = i
  · rw [hσ, Pi.single_eq_same, padicNorm.one, Rat.cast_one, one_mul]
    have hprod_le :
        (∏ j ∈ Finset.univ.erase j0,
            (padicNorm p (augMatrix hn y (Pi.single i 1) (σ j) j) : ℝ)) ≤
          ∏ j ∈ Finset.univ.erase j0, (C * Real.exp (c (σ j) * q)) := by
      refine Finset.prod_le_prod₀ (fun j _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _))
        fun j hj => ?_
      have hjv : j.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      have hent : augMatrix hn y (Pi.single i 1) (σ j) j = y ⟨j.val - 1, by omega⟩ (σ j) := by
        simp [augMatrix, hjv]
      rw [hent]
      exact hy ⟨j.val - 1, by omega⟩ (σ j)
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_mul]
    have hsum : c (σ j0) + ∑ j ∈ Finset.univ.erase j0, c (σ j) = ∑ j : Fin n, c (σ j) :=
      Finset.add_sum_erase Finset.univ (fun j => c (σ j)) (Finset.mem_univ j0)
    have hperm : ∑ j : Fin n, c (σ j) = ∑ l : Fin n, c l :=
      Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [hσ] at hsum
    have hsub : ∑ j ∈ Finset.univ.erase j0, c (σ j) = (∑ l : Fin n, c l) - c i := by linarith
    rw [hsub]
  · rw [Pi.single_eq_of_ne hσ, padicNorm.zero, Rat.cast_zero, zero_mul]
    positivity

/-- Archimedean bound on `cofactorVec`:
`|cofactorVec(y)_j| ≤ n! * C^(n-1) * exp((∑ c - c_j) * q)`. -/
theorem abs_cofactorVec_le {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → ℝ)) (c : Fin n → ℝ) (q C : ℝ) (hC : 0 ≤ C)
    (hy : ∀ b i, |y b i| ≤ C * Real.exp (c i * q)) (j : Fin n) :
    |cofactorVec hn y j| ≤
      (Nat.factorial n : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) := by
  let j0 : Fin n := ⟨0, by omega⟩
  unfold cofactorVec
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ k : Fin n, augMatrix hn y (Pi.single j 1) (σ k) k| ≤
        C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    rw [augMatrix_col_zero]
    by_cases hσ : σ j0 = j
    · rw [hσ, Pi.single_eq_same, abs_one, one_mul]
      have hprod_le :
          (∏ k ∈ Finset.univ.erase j0, |augMatrix hn y (Pi.single j 1) (σ k) k|) ≤
            ∏ k ∈ Finset.univ.erase j0, (C * Real.exp (c (σ k) * q)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => ?_
        have hkv : k.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
        have hent : augMatrix hn y (Pi.single j 1) (σ k) k =
            y ⟨k.val - 1, by omega⟩ (σ k) := by
          simp [augMatrix, hkv]
        rw [hent]
        exact hy ⟨k.val - 1, by omega⟩ (σ k)
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      congr 1
      rw [← Finset.sum_mul]
      have hsum : c (σ j0) + ∑ k ∈ Finset.univ.erase j0, c (σ k) = ∑ k : Fin n, c (σ k) :=
        Finset.add_sum_erase Finset.univ (fun k => c (σ k)) (Finset.mem_univ j0)
      have hperm : ∑ k : Fin n, c (σ k) = ∑ l : Fin n, c l :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      rw [hσ] at hsum
      have hsub : ∑ k ∈ Finset.univ.erase j0, c (σ k) = (∑ l : Fin n, c l) - c j := by
        linarith
      rw [hsub]
    · rw [Pi.single_eq_of_ne hσ, abs_zero, zero_mul]
      positivity
  calc
    ∑ σ : Equiv.Perm (Fin n),
        |Equiv.Perm.sign σ • ∏ k : Fin n, augMatrix hn y (Pi.single j 1) (σ k) k|
      ≤ ∑ _σ : Equiv.Perm (Fin n),
          C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial n : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

end CofactorLocalBounds

/-! ### Part 3: Step (5) — Height Dichotomy for Hyperplanes Spanned by Three-Place Solutions -/

section SupportPatternDichotomy

/-- Support-pattern subspace `V(S_u, S_w) ⊆ ℚ^n` consisting of vectors `z` supported in `S_w`
whose dual `(Aᵀ)⁻¹ z` is supported in `S_u`. -/
def supportPatternSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (Su Sw : Finset (Fin n)) : Submodule ℚ (Fin n → ℚ) where
  carrier := { z | (∀ i ∉ Sw, z i = 0) ∧ (∀ j ∉ Su, A.transpose⁻¹.mulVec z j = 0) }
  add_mem' := fun {z₁ z₂} hz₁ hz₂ =>
    ⟨fun i hi => by simp [hz₁.1 i hi, hz₂.1 i hi],
     fun j hj => by simp [Matrix.mulVec_add, hz₁.2 j hj, hz₂.2 j hj]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := fun c {z} hz =>
    ⟨fun i hi => by simp [hz.1 i hi],
     fun j hj => by simp [Matrix.mulVec_smul, hz.2 j hj]⟩

/-- Orthogonal complement `V^⊥ = { x ∈ ℚ^n | ∀ z ∈ V, ∑ i, z_i x_i = 0 }`. -/
def perpSubspace {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) where
  carrier := { x | ∀ z ∈ V, ∑ i : Fin n, z i * x i = 0 }
  add_mem' := fun {x₁ x₂} hx₁ hx₂ z hz => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx₁ z hz, hx₂ z hz, add_zero]
  zero_mem' := fun _ _ => by simp
  smul_mem' := fun c {x} hx z hz => by
    have h : (∑ i : Fin n, z i * (c * x i)) = c * ∑ i : Fin n, z i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, h, hx z hz, mul_zero]

/-- The finite exceptional family of hyperplanes indexed by support patterns `(S_u, S_w)`
with `dim V(S_u, S_w) = 1`. Depends only on `n` and `A`. -/
noncomputable def exceptionalHyperplanes (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    Finset (Submodule ℚ (Fin n → ℚ)) :=
  open Classical in
  ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      (fun p => Module.finrank ℚ (supportPatternSubspace A p.1 p.2) = 1)).image
    (fun p => perpSubspace (supportPatternSubspace A p.1 p.2))

/-- Every subspace in `exceptionalHyperplanes n A` is proper (`H ≠ ⊤`). -/
theorem exceptionalHyperplanes_ne_top (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    {H : Submodule ℚ (Fin n → ℚ)} (hH : H ∈ exceptionalHyperplanes n A) :
    H ≠ ⊤ := by
  classical
  unfold exceptionalHyperplanes at hH
  rw [Finset.mem_image] at hH
  rcases hH with ⟨p, hp, rfl⟩
  rw [Finset.mem_filter] at hp
  have hfr1 : Module.finrank ℚ (supportPatternSubspace A p.1 p.2) = 1 := hp.2
  let b := Module.finBasis ℚ (supportPatternSubspace A p.1 p.2)
  let v := b ⟨0, by omega⟩
  have hv_ne : v ≠ 0 := b.ne_zero ⟨0, by omega⟩
  have hv_ne0 : (v : Fin n → ℚ) ≠ 0 := fun h => hv_ne (Subtype.ext h)
  have hex_i : ∃ i0 : Fin n, (v : Fin n → ℚ) i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne0 (funext h)
  obtain ⟨i0, hi0⟩ := hex_i
  intro htop
  have hmem : (Pi.single i0 (1 : ℚ) : Fin n → ℚ) ∈
      perpSubspace (supportPatternSubspace A p.1 p.2) := by
    rw [htop]
    trivial
  have hzero := hmem v.1 v.2
  have hval :
      (∑ i : Fin n, (v : Fin n → ℚ) i * (Pi.single i0 (1 : ℚ) : Fin n → ℚ) i) =
        (v : Fin n → ℚ) i0 := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hval] at hzero
  exact hi0 hzero

private def matCommonDen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  ∏ j : Fin n, ∏ i : Fin n, (M j i).den

private lemma matCommonDen_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    0 < matCommonDen M := by
  unfold matCommonDen
  exact Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (M j i).pos

private lemma matCommonDen_mul_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (j i : Fin n) :
    ∃ k : ℤ, (k : ℚ) = (matCommonDen M : ℚ) * M j i := by
  have hd1 : (M j i).den ∣ ∏ i' : Fin n, (M j i').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd2 : (∏ i' : Fin n, (M j i').den) ∣ matCommonDen M :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨m, hm⟩ := hd1.trans hd2
  refine ⟨(M j i).num * (m : ℤ), ?_⟩
  have hden : ((M j i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M j i).pos.ne'
  calc
    (((M j i).num * (m : ℤ) : ℤ) : ℚ)
      = ((M j i).num : ℚ) * (m : ℚ) := by push_cast; rfl
    _ = (M j i * ((M j i).den : ℚ)) * (m : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (((M j i).den * m : ℕ) : ℚ) * M j i := by push_cast; ring
    _ = (matCommonDen M : ℚ) * M j i := by rw [← hm]

private lemma abs_mulVec_int_ge_inv_commonDen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (w : Fin n → ℤ) (j : Fin n) (huj : M.mulVec (fun i => (w i : ℚ)) j ≠ 0) :
    ((matCommonDen M : ℝ))⁻¹ ≤ |((M.mulVec (fun i => (w i : ℚ)) j : ℚ) : ℝ)| := by
  have hex : ∀ i : Fin n, ∃ k : ℤ, (k : ℚ) = (matCommonDen M : ℚ) * M j i :=
    fun i => matCommonDen_mul_int M j i
  choose k hk using hex
  let z : ℤ := ∑ i : Fin n, k i * w i
  have hz_eq : (z : ℚ) = (matCommonDen M : ℚ) * M.mulVec (fun i => (w i : ℚ)) j := by
    simp only [z, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk i, mul_assoc]
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz_eq
    have hD : (matCommonDen M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (matCommonDen_pos M).ne'
    exact huj ((mul_eq_zero.mp hz_eq.symm).resolve_left hD)
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : 1 ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz_ne)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h1
  have hz_real : (z : ℝ) =
      (matCommonDen M : ℝ) * ((M.mulVec (fun i => (w i : ℚ)) j : ℚ) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hz_eq
    simpa using this
  have hDpos : (0 : ℝ) < (matCommonDen M : ℝ) := Nat.cast_pos.mpr (matCommonDen_pos M)
  rw [hz_real, abs_mul, abs_of_pos hDpos] at hz_ge1
  rwa [inv_le_iff_one_le_mul₀' hDpos]

private def clearDenVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℤ :=
  fun i => (v i).num * ((∏ j ∈ Finset.univ.erase i, (v j).den : ℕ) : ℤ)

private lemma clearDenVec_eq_smul {n : ℕ} (v : Fin n → ℚ) :
    (fun i => (clearDenVec v i : ℚ)) = ((∏ j : Fin n, (v j).den : ℕ) : ℚ) • v := by
  ext i
  simp only [clearDenVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)]
  push_cast
  calc
    ((v i).num : ℚ) * ∏ x ∈ Finset.univ.erase i, ((v x).den : ℚ)
      = (v i * ((v i).den : ℚ)) * ∏ x ∈ Finset.univ.erase i, ((v x).den : ℚ) := by
          rw [Rat.mul_den_eq_num]
    _ = ((v i).den : ℚ) * (∏ x ∈ Finset.univ.erase i, ((v x).den : ℚ)) * v i := by ring

private lemma exists_two_linIndep_int_of_two_le_finrank {n : ℕ}
    {V : Submodule ℚ (Fin n → ℚ)} (hV : 2 ≤ Module.finrank ℚ V) :
    ∃ z1 z2 : Fin n → ℤ,
      (fun i => (z1 i : ℚ)) ∈ V ∧
      (fun i => (z2 i : ℚ)) ∈ V ∧
      LinearIndependent ℚ
        (fun r : Fin 2 =>
          if r.val = 0 then (fun i => (z1 i : ℚ)) else (fun i => (z2 i : ℚ))) := by
  let b := Module.finBasis ℚ V
  let v1 : Fin n → ℚ := (b ⟨0, by omega⟩ : Fin n → ℚ)
  let v2 : Fin n → ℚ := (b ⟨1, by omega⟩ : Fin n → ℚ)
  let D1 : ℕ := ∏ j : Fin n, (v1 j).den
  let D2 : ℕ := ∏ j : Fin n, (v2 j).den
  have hD1 : (D1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (v1 j).pos).ne'
  have hD2 : (D2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (v2 j).pos).ne'
  refine ⟨clearDenVec v1, clearDenVec v2, ?_, ?_, ?_⟩
  · rw [clearDenVec_eq_smul]
    exact V.smul_mem _ (b ⟨0, by omega⟩).2
  · rw [clearDenVec_eq_smul]
    exact V.smul_mem _ (b ⟨1, by omega⟩).2
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hc
    rw [clearDenVec_eq_smul v1, clearDenVec_eq_smul v2, smul_smul, smul_smul] at hc
    let coeff : Fin (Module.finrank ℚ V) → ℚ := fun k =>
      if k = ⟨0, by omega⟩ then c 0 * (D1 : ℚ)
      else if k = ⟨1, by omega⟩ then c 1 * (D2 : ℚ)
      else 0
    have hsumV : ∑ k : Fin (Module.finrank ℚ V), coeff k • b k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      have h01 : (⟨0, by omega⟩ : Fin (Module.finrank ℚ V)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin _))]
      have h1mem : (⟨1, by omega⟩ : Fin (Module.finrank ℚ V)) ∈
          Finset.univ.erase (⟨0, by omega⟩ : Fin _) :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest :
          ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin _)).erase ⟨1, by omega⟩,
            coeff k • (b k : Fin n → ℚ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ ⟨1, by omega⟩ := Finset.ne_of_mem_erase hk
        have hk0 : k ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [coeff, hk0, hk1]
      rw [hrest, add_zero]
      simp only [coeff, ↓reduceIte, h01.symm]
      exact hc
    have hcoeff0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeff hsumV
    have hc0 : c 0 = 0 := by
      have h := hcoeff0 ⟨0, by omega⟩
      simp only [coeff, ↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_right hD1
    have hc1 : c 1 = 0 := by
      have h01 : (⟨1, by omega⟩ : Fin (Module.finrank ℚ V)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h := hcoeff0 ⟨1, by omega⟩
      simp only [coeff, h01, ↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_right hD2
    intro r
    fin_cases r
    · exact hc0
    · exact hc1

/-- **Step (5) — Height Dichotomy for Hyperplanes Spanned by Three-Place Solutions**:
Given `n ≥ 2`, `A ∈ GL_n(ℚ)`, exponents `cInf, c2, c3 : Fin n → ℝ` with
`c2 i ≤ 0`, `c3 i ≤ 0`,
and `∑ (cInf + c2 + c3) = -ρ < 0`, and `C ≥ 1`, there exists `K > 0` (depending only on
`n, A, C, cInf, c2, c3`) such that for every `q ≥ 0`, every linearly independent `(n - 1)`-tuple
of integer solutions `y` to the three-place bounds at parameter `q` with factor `C`, and every
primitive integer normal vector `w` to `H = span_ℚ(y)`:
either `H ∈ exceptionalHyperplanes n A` (a finite family of proper subspaces depending only on
`n, A`), or `log max_i |w_i| ≥ ρ * q / 4 - K`. -/
theorem three_place_height_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C) :
    let ρ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
    ∃ K : ℝ, 0 < K ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          ∀ (w : Fin n → ℤ),
            Finset.univ.gcd (fun i => (w i).natAbs) = 1 →
            (∀ b, ∑ i, w i * y b i = 0) →
            Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈
              exceptionalHyperplanes n A ∨
            ρ * q / 4 - K ≤
              Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set ρ : ℝ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
  have hρ : 0 < ρ := by linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hC_nonneg : 0 ≤ C := hC_pos.le
  let B : Matrix (Fin n) (Fin n) ℚ := A.transpose⁻¹
  have hAt_unit : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have hAB : A.transpose * B = 1 := Matrix.mul_nonsing_inv A.transpose hAt_unit
  have hBA : B * A.transpose = 1 := Matrix.nonsing_inv_mul A.transpose hAt_unit
  have hdetA_ne : (A.det : ℝ) ≠ 0 := by
    exact_mod_cast hA.ne_zero
  have hdetA_abs_pos : (0 : ℝ) < |(A.det : ℝ)| := abs_pos.mpr hdetA_ne
  let DA : ℕ := matCommonDen B
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := Nat.cast_pos.mpr (matCommonDen_pos B)
  let K0 : ℝ := (DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (3 * (n - 1))
  have hK0_pos : 0 < K0 := by
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  -- Per support-pattern threshold `Q(S_u, S_w)` for pairs with `dim V(S_u, S_w) ≥ 2`.
  let pairBound : Finset (Fin n) × Finset (Fin n) → ℝ := fun p =>
    if h : 2 ≤ Module.finrank ℚ (supportPatternSubspace A p.1 p.2) then
      let hex := exists_two_linIndep_int_of_two_le_finrank h
      let z1 := Classical.choose hex
      let z2 := Classical.choose (Classical.choose_spec hex)
      let L1 : ℝ := ∑ j ∈ p.1, |((B.mulVec (fun i => (z1 i : ℚ)) j : ℚ) : ℝ)|
      let L2 : ℝ := ∑ j ∈ p.1, |((B.mulVec (fun i => (z2 i : ℚ)) j : ℚ) : ℝ)|
      (2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2)
    else 0
  have hpairBound_nonneg : ∀ p, 0 ≤ pairBound p := by
    intro p
    dsimp only [pairBound]
    split_ifs with h
    · apply mul_nonneg (by positivity)
      apply Real.log_nonneg
      have hL1 : 0 ≤ ∑ j ∈ p.1, |((B.mulVec (fun i =>
          ((Classical.choose (exists_two_linIndep_int_of_two_le_finrank h))
            i : ℚ)) j : ℚ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg hC_nonneg 3) (le_max_of_le_left hL1))
    · exact le_rfl
  let Qmax : ℝ := ∑ p : Finset (Fin n) × Finset (Fin n), pairBound p
  have hQmax_nonneg : 0 ≤ Qmax := Finset.sum_nonneg fun p _ => hpairBound_nonneg p
  let K : ℝ := max (Real.log K0 / 2) (ρ * Qmax / 4) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ρ * Qmax / 4 := by positivity
    have : 0 ≤ max (Real.log K0 / 2) (ρ * Qmax / 4) := le_max_of_le_right this
    linarith
  refine ⟨K, hK_pos, ?_⟩
  intro q hq y hy_li hy_inf hy_2 hy_3 w hw_prim hw_orth
  let yQ : Fin (n - 1) → (Fin n → ℚ) := fun b i => (y b i : ℚ)
  let wQ : Fin n → ℚ := fun i => (w i : ℚ)
  let u : Fin n → ℚ := B.mulVec wQ
  let Hnat : ℕ := Finset.univ.sup (fun i : Fin n => (w i).natAbs)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hgcd : Finset.univ.gcd (fun i : Fin n => (w i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by simp [h0]
    omega
  have hH_ge_one : 1 ≤ Hnat := by
    have hex : ∃ i : Fin n, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have h1 : 1 ≤ (w i0).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi0)
    exact h1.trans (Finset.le_sup (f := fun i : Fin n => (w i).natAbs) (Finset.mem_univ i0))
  have hH_pos : (0 : ℝ) < (Hnat : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hH_ge_one)
  have hlogH_nonneg : 0 ≤ Real.log (Hnat : ℝ) := Real.log_nonneg (by exact_mod_cast hH_ge_one)
  let Sw : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => w i ≠ 0)
  let Su : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => u j ≠ 0)
  have hSw_ne : Sw.Nonempty := by
    have hex : ∃ i : Fin n, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hSu_ne : Su.Nonempty := by
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hw0 : wQ = 0 := by
        calc
          wQ = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec wQ := by simp
          _ = (A.transpose * B).mulVec wQ := by rw [hAB]
          _ = A.transpose.mulVec u := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hu0, Matrix.mulVec_zero]
      apply hw_ne
      ext i
      exact Int.cast_eq_zero.mp (congr_fun hw0 i)
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra h; push Not at h; exact hu_ne (funext h)
    obtain ⟨j0, hj0⟩ := hex
    exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  -- Case split on whether the support pattern `(Su, Sw)` is good or bad.
  by_cases hgood : ∃ j ∈ Su, ∃ i2 ∈ Sw, ∃ i3 ∈ Sw, -(ρ / 2) ≤ cInf j + c2 i2 + c3 i3
  · -- Case 1: Good support pattern -> direct height lower bound via `|g| * |g|_2 * |g|_3 ≥ 1`.
    right
    rcases hgood with ⟨j, hjSu, i2, hi2Sw, i3, hi3Sw, hcexp⟩
    have huj_ne : u j ≠ 0 := (Finset.mem_filter.mp hjSu).2
    have hwi2_ne : w i2 ≠ 0 := (Finset.mem_filter.mp hi2Sw).2
    have hwi3_ne : w i3 ≠ 0 := (Finset.mem_filter.mp hi3Sw).2
    obtain ⟨g, hg_ne, hgw⟩ := exists_int_scale_cofactorVec hn hy_li hw_prim hw_orth
    -- Bound `|g|` from `j ∈ Su`.
    have hdual_eq : (g : ℚ) • u =
        (A.det)⁻¹ • cofactorVec hn (fun b => A.mulVec (yQ b)) := by
      have hv_eq : cofactorVec hn yQ = (g : ℚ) • wQ := by
        ext i
        have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i
        simp only [Int.coe_castRingHom] at hmap
        change cofactorVec hn (fun b j => (y b j : ℚ)) i = (g : ℚ) * (w i : ℚ)
        rw [← hmap, hgw i, Int.cast_mul]
      have hcm := cofactorVec_mulVec hn A yQ
      rw [hv_eq] at hcm
      have hmulB := congrArg (fun z => B.mulVec z) hcm
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at hmulB
      have hdet_ne_q : A.det ≠ 0 := hA.ne_zero
      calc
        (g : ℚ) • u = (A.det)⁻¹ • (A.det • ((g : ℚ) • u)) := by
          rw [smul_smul, inv_mul_cancel₀ hdet_ne_q, one_smul]
        _ = (A.det)⁻¹ • cofactorVec hn (fun b => A.mulVec (yQ b)) := by
          rw [hmulB]
    have hAy_real : ∀ b i,
        |((A.mulVec (yQ b) i : ℚ) : ℝ)| ≤ C * Real.exp (cInf i * q) := by
      intro b i
      have hcast : ((A.mulVec (yQ b) i : ℚ) : ℝ) =
          ∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ) := by
        simp [Matrix.mulVec, dotProduct, yQ]
      rw [hcast]
      exact hy_inf b i
    have hgu_bound : |(g : ℝ)| * |((u j : ℚ) : ℝ)| ≤
        |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
          Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) := by
      let vAy : Fin n → ℚ := cofactorVec hn (fun b => A.mulVec (yQ b))
      have hcomp := congr_fun hdual_eq j
      have hcompR : (g : ℝ) * (u j : ℝ) = (A.det : ℝ)⁻¹ * (vAy j : ℝ) := by
        have := congrArg (Rat.cast : ℚ → ℝ) hcomp
        simpa [vAy, Pi.smul_apply, smul_eq_mul] using this
      have hcofR : (vAy j : ℝ) =
          cofactorVec hn (fun b k => ((A.mulVec (yQ b) k : ℚ) : ℝ)) j := by
        simpa [vAy] using cofactorVec_map (Rat.castHom ℝ) hn (fun b => A.mulVec (yQ b)) j
      rw [← abs_mul, hcompR, abs_mul, abs_inv, hcofR]
      have habs := abs_cofactorVec_le hn (fun b k => ((A.mulVec (yQ b) k : ℚ) : ℝ))
        cInf q C hC_nonneg hAy_real j
      calc
        |(A.det : ℝ)|⁻¹ * |cofactorVec hn (fun b k => ((A.mulVec (yQ b) k : ℚ) : ℝ)) j|
          ≤ |(A.det : ℝ)|⁻¹ *
              ((Nat.factorial n : ℝ) * C ^ (n - 1) *
                Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (abs_nonneg _))
        _ = |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
              Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) := by ring
    have hu_ge : (DA : ℝ)⁻¹ ≤ |((u j : ℚ) : ℝ)| :=
      abs_mulVec_int_ge_inv_commonDen B w j huj_ne
    have hg_inf : |(g : ℝ)| ≤
        (DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
          Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) := by
      have h1 : |(g : ℝ)| * (DA : ℝ)⁻¹ ≤ |(g : ℝ)| * |((u j : ℚ) : ℝ)| :=
        mul_le_mul_of_nonneg_left hu_ge (abs_nonneg _)
      have h2 := h1.trans hgu_bound
      have h3 := mul_le_mul_of_nonneg_left h2 hDA_pos.le
      have hlhs : (DA : ℝ) * (|(g : ℝ)| * (DA : ℝ)⁻¹) = |(g : ℝ)| := by
        field_simp
      rw [hlhs] at h3
      exact h3.trans_eq (by ring)
    -- Bound `|g|_2` from `i2 ∈ Sw`.
    have hg_2 : (padicNorm 2 (g : ℚ) : ℝ) ≤
        (Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) := by
      have hprod2 : (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) ≤
          C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) := by
        have hmul : (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) =
            (padicNorm 2 (cofactorVec hn yQ i2) : ℝ) := by
          have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i2
          simp only [Int.coe_castRingHom] at hmap
          change (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) =
            (padicNorm 2 (cofactorVec hn (fun b k => (y b k : ℚ)) i2) : ℝ)
          rw [← hmap, hgw i2, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
        rw [hmul]
        exact padicNorm_cofactorVec_le 2 hn yQ c2 q C hC_nonneg hy_2 i2
      have hwi2_le_H : |(w i2 : ℝ)| ≤ (Hnat : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun i : Fin n => (w i).natAbs) (Finset.mem_univ i2)
      have hw2_ge : (Hnat : ℝ)⁻¹ ≤ (padicNorm 2 (w i2 : ℚ) : ℝ) := by
        have h1 := int_mul_padicNorm_ge_one 2 (w i2) hwi2_ne
        have h2 : 1 ≤ (Hnat : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_right hwi2_le_H (Rat.cast_nonneg.mpr (padicNorm.nonneg _)))
        rwa [inv_le_iff_one_le_mul₀' hH_pos]
      have h1 : (padicNorm 2 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹ ≤
          (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hw2_ge (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hprod2) hH_pos.le
      have hlhs : (Hnat : ℝ) * ((padicNorm 2 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹) =
          (padicNorm 2 (g : ℚ) : ℝ) := by
        field_simp
      rw [hlhs] at h2
      exact h2.trans_eq (by ring)
    -- Bound `|g|_3` from `i3 ∈ Sw`.
    have hg_3 : (padicNorm 3 (g : ℚ) : ℝ) ≤
        (Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q) := by
      have hprod3 : (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) ≤
          C ^ (n - 1) * Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q) := by
        have hmul : (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) =
            (padicNorm 3 (cofactorVec hn yQ i3) : ℝ) := by
          have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i3
          simp only [Int.coe_castRingHom] at hmap
          change (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) =
            (padicNorm 3 (cofactorVec hn (fun b k => (y b k : ℚ)) i3) : ℝ)
          rw [← hmap, hgw i3, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
        rw [hmul]
        exact padicNorm_cofactorVec_le 3 hn yQ c3 q C hC_nonneg hy_3 i3
      have hwi3_le_H : |(w i3 : ℝ)| ≤ (Hnat : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun i : Fin n => (w i).natAbs) (Finset.mem_univ i3)
      have hw3_ge : (Hnat : ℝ)⁻¹ ≤ (padicNorm 3 (w i3 : ℚ) : ℝ) := by
        have h1 := int_mul_padicNorm_ge_one 3 (w i3) hwi3_ne
        have h2 : 1 ≤ (Hnat : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_right hwi3_le_H (Rat.cast_nonneg.mpr (padicNorm.nonneg _)))
        rwa [inv_le_iff_one_le_mul₀' hH_pos]
      have h1 : (padicNorm 3 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹ ≤
          (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hw3_ge (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hprod3) hH_pos.le
      have hlhs : (Hnat : ℝ) * ((padicNorm 3 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹) =
          (padicNorm 3 (g : ℚ) : ℝ) := by
        field_simp
      rw [hlhs] at h2
      exact h2.trans_eq (by ring)
    -- Multiply all three bounds and apply `1 ≤ |g| * |g|_2 * |g|_3`.
    have hprod_ge :
        1 ≤ |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 3 (g : ℚ) : ℝ) :=
      int_prod_two_three_ge_one g hg_ne
    have hprod_le1 :
        |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) ≤
          ((DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
            Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) *
          ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q)) :=
      mul_le_mul hg_inf hg_2 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
    have hprod_le2 :
        |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 3 (g : ℚ) : ℝ) ≤
          (((DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
            Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) *
          ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q))) *
          ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q)) :=
      mul_le_mul hprod_le1 hg_3 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
    have hC_pow : C ^ (n - 1) * C ^ (n - 1) * C ^ (n - 1) = C ^ (3 * (n - 1)) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hexp_le :
        Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) *
        Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) *
        Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q) ≤ Real.exp (-(ρ / 2) * q) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlin :
          ((∑ l : Fin n, cInf l) - cInf j) * q +
          ((∑ l : Fin n, c2 l) - c2 i2) * q +
          ((∑ l : Fin n, c3 l) - c3 i3) * q =
          (-ρ - (cInf j + c2 i2 + c3 i3)) * q := by
        dsimp only [ρ]; ring
      rw [hlin]
      exact mul_le_mul_of_nonneg_right (by linarith) hq
    have hmain : 1 ≤ K0 * (Hnat : ℝ) ^ 2 * Real.exp (-(ρ / 2) * q) := by
      calc
        1 ≤ |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) *
          (padicNorm 3 (g : ℚ) : ℝ) := hprod_ge
        _ ≤ (((DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
              Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) *
            ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q))) *
            ((Hnat : ℝ) * C ^ (n - 1) *
              Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q)) := hprod_le2
        _ = K0 * (Hnat : ℝ) ^ 2 *
            (Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) *
             Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) *
             Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q)) := by
            dsimp only [K0]
            rw [← hC_pow]
            ring
        _ ≤ K0 * (Hnat : ℝ) ^ 2 * Real.exp (-(ρ / 2) * q) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hlog := Real.log_le_log zero_lt_one hmain
    rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hK0_pos.ne' (pow_pos hH_pos 2).ne', Real.log_pow, Real.log_exp] at hlog
    have hK_ge : Real.log K0 / 2 ≤ K := by
      dsimp only [K]
      linarith [le_max_left (Real.log K0 / 2) (ρ * Qmax / 4)]
    push_cast at hlog
    linarith
  · -- Case 2: Bad support pattern `∀ j ∈ Su, i2, i3 ∈ Sw, cInf j + c2 i2 + c3 i3 < -ρ / 2`.
    push Not at hgood
    let V : Submodule ℚ (Fin n → ℚ) := supportPatternSubspace A Su Sw
    have hwQ_memV : wQ ∈ V := by
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have hwi0 : w i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [wQ, hwi0]
      · by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hwQ_ne : wQ ≠ 0 := by
      intro h0
      apply hw_ne
      ext i
      exact Int.cast_eq_zero.mp (congr_fun h0 i)
    have hV_ge1 : 1 ≤ Module.finrank ℚ V := by
      have hspan_le : Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) ≤ V := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact hwQ_memV
      have hfr := Submodule.finrank_mono hspan_le
      rwa [finrank_span_singleton hwQ_ne] at hfr
    by_cases hV1 : Module.finrank ℚ V = 1
    · -- `dim V = 1` -> `H = V^⊥ ∈ exceptionalHyperplanes n A`.
      left
      have hV_eq_span : Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) = V := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          exact hwQ_memV
        · rw [finrank_span_singleton hwQ_ne, hV1]
      have hH_le : Submodule.span ℚ (Set.range yQ) ≤ perpSubspace V := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩ z hz
        rw [← hV_eq_span, Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        have horth := congrArg (Int.cast : ℤ → ℚ) (hw_orth b)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at horth
        calc
          ∑ i : Fin n, (c • wQ) i * yQ b i
            = c * ∑ i : Fin n, (w i : ℚ) * (y b i : ℚ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by simp [wQ, yQ, mul_assoc]
          _ = 0 := by rw [horth, mul_zero]
      have hperp_fr : Module.finrank ℚ (perpSubspace V) = n - 1 := by
        let ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
          { toFun := fun x => ∑ i : Fin n, wQ i * x i
            map_add' := fun x₁ x₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring }
        have hker_eq : LinearMap.ker ψ = perpSubspace V := by
          ext x
          simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · intro hx z hz
            rw [← hV_eq_span, Submodule.mem_span_singleton] at hz
            rcases hz with ⟨c, rfl⟩
            calc
              ∑ i : Fin n, (c • wQ) i * x i = c * ∑ i : Fin n, wQ i * x i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
              _ = 0 := by rw [hx, mul_zero]
          · intro hx
            exact hx wQ hwQ_memV
        have hψ_surj : Function.Surjective ψ := by
          have hex : ∃ i0 : Fin n, wQ i0 ≠ 0 := by
            by_contra h; push Not at h; exact hwQ_ne (funext h)
          obtain ⟨i0, hi0⟩ := hex
          intro t
          refine ⟨(t * (wQ i0)⁻¹) • Pi.single i0 1, ?_⟩
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i0]
          · simp only [Pi.single_eq_same, mul_one]
            field_simp [hi0]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ i0) h
        have hrk := LinearMap.finrank_range_add_finrank_ker ψ
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self,
          Module.finrank_fin_fun, hker_eq] at hrk
        omega
      have hH_fr : Module.finrank ℚ (Submodule.span ℚ (Set.range yQ)) = n - 1 := by
        rw [finrank_span_eq_card hy_li, Fintype.card_fin]
      have hH_eq : Submodule.span ℚ (Set.range yQ) = perpSubspace V :=
        Submodule.eq_of_le_of_finrank_eq hH_le (hH_fr.trans hperp_fr.symm)
      rw [hH_eq]
      unfold exceptionalHyperplanes
      exact Finset.mem_image.mpr
        ⟨(Su, Sw), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV1⟩, rfl⟩
    · -- `dim V ≥ 2`: either `q ≤ pairBound (Su, Sw)` (height bound holds trivially) or
      -- `q > pairBound (Su, Sw)` (contradicts `dim (orthSubspace yQ) = 1`).
      have hV2 : 2 ≤ Module.finrank ℚ V := by omega
      by_cases hq_le : q ≤ pairBound (Su, Sw)
      · right
        have hpb_le : pairBound (Su, Sw) ≤ Qmax :=
          Finset.single_le_sum (fun p _ => hpairBound_nonneg p) (Finset.mem_univ (Su, Sw))
        have hK_ge : ρ * Qmax / 4 + 1 ≤ K := by
          dsimp only [K]
          linarith [le_max_right (Real.log K0 / 2) (ρ * Qmax / 4)]
        have hqQ : ρ * q / 4 ≤ ρ * Qmax / 4 := by
          have : ρ * q ≤ ρ * Qmax := mul_le_mul_of_nonneg_left (hq_le.trans hpb_le) hρ.le
          linarith
        linarith
      · -- `q > pairBound (Su, Sw)`: derive contradiction!
        exfalso
        push Not at hq_le
        let hex := exists_two_linIndep_int_of_two_le_finrank hV2
        let z1 := Classical.choose hex
        let z2 := Classical.choose (Classical.choose_spec hex)
        have hz_spec := Classical.choose_spec (Classical.choose_spec hex)
        have hz1_mem : (fun i => (z1 i : ℚ)) ∈ V := hz_spec.1
        have hz2_mem : (fun i => (z2 i : ℚ)) ∈ V := hz_spec.2.1
        have hz_li := hz_spec.2.2
        let L1 : ℝ := ∑ j ∈ Su, |((B.mulVec (fun i => (z1 i : ℚ)) j : ℚ) : ℝ)|
        let L2 : ℝ := ∑ j ∈ Su, |((B.mulVec (fun i => (z2 i : ℚ)) j : ℚ) : ℝ)|
        have hpb_eq : pairBound (Su, Sw) = (2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2) := by
          dsimp only [pairBound]
          rw [dite_eq_left hV2]
        have hq_gt : (2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2) < q := hpb_eq ▸ hq_le
        have hq_pos : 0 < q := lt_of_le_of_lt (hpairBound_nonneg (Su, Sw)) hq_le
        -- Maxima over nonempty `Su`, `Sw`.
        obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ := Finset.exists_max_image Su cInf hSu_ne
        obtain ⟨i2max, hi2max_mem, hi2max_ge⟩ := Finset.exists_max_image Sw c2 hSw_ne
        obtain ⟨i3max, hi3max_mem, hi3max_ge⟩ := Finset.exists_max_image Sw c3 hSw_ne
        have hM_lt : cInf jmax + c2 i2max + c3 i3max < -(ρ / 2) :=
          hgood jmax hjmax_mem i2max hi2max_mem i3max hi3max_mem
        -- Show any `z ∈ V ∩ ℤ^n` with `L(z) ≤ max L1 L2` is orthogonal to every `y b`.
        have horth_of_V : ∀ z : Fin n → ℤ,
            (fun i => (z i : ℚ)) ∈ V →
            (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) ≤ max L1 L2 →
            (fun i => (z i : ℚ)) ∈ orthSubspace yQ := by
          intro z hzV hLz
          rw [mem_orthSubspace_iff]
          intro b
          let Z : ℤ := ∑ i : Fin n, z i * y b i
          suffices hZ0 : Z = 0 by
            have := congrArg (Int.cast : ℤ → ℚ) hZ0
            simpa [Z, yQ] using this
          by_contra hZ_ne
          have hZ_ge1 :
              1 ≤ |(Z : ℝ)| * (padicNorm 2 (Z : ℚ) : ℝ) * (padicNorm 3 (Z : ℚ) : ℝ) :=
            int_prod_two_three_ge_one Z hZ_ne
          -- Archimedean bound on `Z = ∑ j ∈ Su, (B *ᵥ z)_j * (A *ᵥ y_b)_j`.
          have hZ_dual : (Z : ℚ) =
              ∑ j ∈ Su, B.mulVec (fun i => (z i : ℚ)) j * A.mulVec (yQ b) j := by
            have hfull : (Z : ℚ) =
                ∑ j : Fin n, B.mulVec (fun i => (z i : ℚ)) j * A.mulVec (yQ b) j := by
              have hz_eq : (fun i => (z i : ℚ)) =
                  A.transpose.mulVec (B.mulVec (fun i => (z i : ℚ))) := by
                rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
              calc
                (Z : ℚ) = ∑ i : Fin n, (z i : ℚ) * yQ b i := by simp [Z, yQ]
                _ = ∑ i : Fin n,
                      A.transpose.mulVec (B.mulVec (fun k => (z k : ℚ))) i * yQ b i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [congr_fun hz_eq i]
                _ = ∑ i : Fin n, ∑ j : Fin n,
                      (A j i * B.mulVec (fun k => (z k : ℚ)) j) * yQ b i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
                _ = ∑ j : Fin n, B.mulVec (fun k => (z k : ℚ)) j *
                      ∑ i : Fin n, A j i * yQ b i := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => by ring
                _ = ∑ j : Fin n, B.mulVec (fun i => (z i : ℚ)) j * A.mulVec (yQ b) j := by
                    simp [Matrix.mulVec, dotProduct]
            rw [hfull]
            symm
            refine Finset.sum_subset (Finset.subset_univ Su) fun j _ hj => ?_
            have h0 : B.mulVec (fun i => (z i : ℚ)) j = 0 := hzV.2 j hj
            simp [h0]
          have hZ_inf : |(Z : ℝ)| ≤
              (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                (C * Real.exp (cInf jmax * q)) := by
            have hZR : (Z : ℝ) = ∑ j ∈ Su,
                ((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ) *
                  (∑ k : Fin n, (A j k : ℝ) * (y b k : ℝ)) := by
              have := congrArg (Rat.cast : ℚ → ℝ) hZ_dual
              simpa [Matrix.mulVec, dotProduct, yQ] using this
            rw [hZR, Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (hy_inf b j).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right (hjmax_ge j hj) hq)) hC_nonneg)
          -- `2`-adic bound on `Z = ∑ i ∈ Sw, z_i * y_{b,i}`.
          have hZ_Sw : (Z : ℚ) = ∑ i ∈ Sw, (z i : ℚ) * (y b i : ℚ) := by
            simp only [Z, Int.cast_sum, Int.cast_mul]
            symm
            refine Finset.sum_subset (Finset.subset_univ Sw) fun i _ hi => ?_
            have h0 : (z i : ℚ) = 0 := hzV.1 i hi
            simp [h0]
          have hZ_2 : (padicNorm 2 (Z : ℚ) : ℝ) ≤ C * Real.exp (c2 i2max * q) := by
            rw [hZ_Sw]
            refine padicNorm_finset_sum_le 2 Sw _ _ (by positivity) fun i hi => ?_
            rw [padicNorm.mul, Rat.cast_mul]
            have hzi : (padicNorm 2 (z i : ℚ) : ℝ) ≤ 1 := by
              exact_mod_cast padicNorm.of_int (p := 2) (z i)
            have hyi : (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i2max * q) :=
              (hy_2 b i).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hi2max_ge i hi) hq)) hC_nonneg)
            calc
              (padicNorm 2 (z i : ℚ) : ℝ) * (padicNorm 2 (y b i : ℚ) : ℝ)
                ≤ 1 * (C * Real.exp (c2 i2max * q)) :=
                  mul_le_mul hzi hyi (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) zero_le_one
              _ = C * Real.exp (c2 i2max * q) := one_mul _
          -- `3`-adic bound on `Z = ∑ i ∈ Sw, z_i * y_{b,i}`.
          have hZ_3 : (padicNorm 3 (Z : ℚ) : ℝ) ≤ C * Real.exp (c3 i3max * q) := by
            rw [hZ_Sw]
            refine padicNorm_finset_sum_le 3 Sw _ _ (by positivity) fun i hi => ?_
            rw [padicNorm.mul, Rat.cast_mul]
            have hzi : (padicNorm 3 (z i : ℚ) : ℝ) ≤ 1 := by
              exact_mod_cast padicNorm.of_int (p := 3) (z i)
            have hyi : (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i3max * q) :=
              (hy_3 b i).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hi3max_ge i hi) hq)) hC_nonneg)
            calc
              (padicNorm 3 (z i : ℚ) : ℝ) * (padicNorm 3 (y b i : ℚ) : ℝ)
                ≤ 1 * (C * Real.exp (c3 i3max * q)) :=
                  mul_le_mul hzi hyi (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) zero_le_one
              _ = C * Real.exp (c3 i3max * q) := one_mul _
          -- Multiply all three and derive `< 1`.
          have hL_nonneg :
              0 ≤ ∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hprod1 :
              |(Z : ℝ)| * (padicNorm 2 (Z : ℚ) : ℝ) ≤
                ((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q)) :=
            mul_le_mul hZ_inf hZ_2 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
          have hprod2 :
              |(Z : ℝ)| * (padicNorm 2 (Z : ℚ) : ℝ) * (padicNorm 3 (Z : ℚ) : ℝ) ≤
                (((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q))) *
                  (C * Real.exp (c3 i3max * q)) :=
            mul_le_mul hprod1 hZ_3 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
          have hstrict :
              (((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q))) *
                (C * Real.exp (c3 i3max * q)) < 1 := by
            have hsimp :
                (((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q))) *
                  (C * Real.exp (c3 i3max * q)) =
                C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q) := by
              rw [add_mul, add_mul, Real.exp_add, Real.exp_add]
              ring
            rw [hsimp]
            have hcoef_lt :
                C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) <
                  1 + C ^ 3 * max L1 L2 := by
              have : C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) ≤
                  C ^ 3 * max L1 L2 := mul_le_mul_of_nonneg_left hLz (pow_nonneg hC_nonneg 3)
              linarith
            have h1pos : 0 < 1 + C ^ 3 * max L1 L2 := by
              have : 0 ≤ max L1 L2 :=
                le_max_of_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              linarith [mul_nonneg (pow_nonneg hC_nonneg 3) this]
            have hexp_bound : Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q) ≤
                Real.exp (-(ρ / 2) * q) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM_lt.le hq)
            have hlog_eq : 1 + C ^ 3 * max L1 L2 =
                Real.exp (Real.log (1 + C ^ 3 * max L1 L2)) :=
              (Real.exp_log h1pos).symm
            have hlog_lt : Real.log (1 + C ^ 3 * max L1 L2) < (ρ / 2) * q := by
              have hmul := mul_lt_mul_of_pos_left hq_gt (half_pos hρ)
              have hlhs : (ρ / 2) * ((2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2)) =
                  Real.log (1 + C ^ 3 * max L1 L2) := by
                field_simp
              rwa [hlhs] at hmul
            calc
              C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q)
                < (1 + C ^ 3 * max L1 L2) *
                    Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q) :=
                  mul_lt_mul_of_pos_right hcoef_lt (Real.exp_pos _)
              _ ≤ (1 + C ^ 3 * max L1 L2) * Real.exp (-(ρ / 2) * q) :=
                  mul_le_mul_of_nonneg_left hexp_bound h1pos.le
              _ = Real.exp (Real.log (1 + C ^ 3 * max L1 L2) - (ρ / 2) * q) := by
                  conv_lhs => rw [hlog_eq]
                  rw [← Real.exp_add]
                  congr 1; ring
              _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
              _ = 1 := Real.exp_zero
          linarith
        have hz1_orth : (fun i => (z1 i : ℚ)) ∈ orthSubspace yQ :=
          horth_of_V z1 hz1_mem (le_max_left L1 L2)
        have hz2_orth : (fun i => (z2 i : ℚ)) ∈ orthSubspace yQ :=
          horth_of_V z2 hz2_mem (le_max_right L1 L2)
        let f : Fin 2 → (Fin n → ℚ) := fun r =>
          if r.val = 0 then (fun i => (z1 i : ℚ)) else (fun i => (z2 i : ℚ))
        have hspan_le : Submodule.span ℚ (Set.range f) ≤ orthSubspace yQ := by
          rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          fin_cases r
          · simpa [f] using hz1_orth
          · simpa [f] using hz2_orth
        have hfr_le := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hz_li, Fintype.card_fin, finrank_orthSubspace_eq_one hn hy_li]
          at hfr_le
        omega

/-- Existential-normal corollary of `three_place_height_dichotomy`: either `H` lies in the
finite exceptional family `exceptionalHyperplanes n A`, or there exists a primitive integer
normal vector `w` to `H` with `log max_i |w_i| ≥ ρ * q / 4 - K`. -/
theorem three_place_height_dichotomy_exists_normal {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C) :
    let ρ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
    ∃ K : ℝ, 0 < K ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈
            exceptionalHyperplanes n A ∨
          ∃ w : Fin n → ℤ,
            Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
            (∀ b, ∑ i, w i * y b i = 0) ∧
            ρ * q / 4 - K ≤
              Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ) := by
  obtain ⟨K, hK, hdich⟩ := three_place_height_dichotomy hn A hA cInf c2 c3 hc2 hc3 hsum hC
  refine ⟨K, hK, fun q hq y hy_li hy_inf hy_2 hy_3 => ?_⟩
  obtain ⟨w, hw_prim, hw_orth⟩ := exists_primitive_normal_of_linearIndependent hn hy_li
  rcases hdich q hq y hy_li hy_inf hy_2 hy_3 w hw_prim hw_orth with hE | hH
  · exact Or.inl hE
  · exact Or.inr ⟨w, hw_prim, hw_orth, hH⟩

end SupportPatternDichotomy

/-! ### Part 4: Step (8) — Multivariable Grid Nonvanishing and Hyperplane Zero-Avoidance -/

section GridNonvanishing

/-- **Multivariable Grid Nonvanishing (Alon / Schwartz–Zippel base lemma)** for `Fin k`:
if `Q ∈ R[t₀, …, t_{k-1}]` over an integral domain `R` is nonzero, `deg_{t_j}(Q) ≤ D j`, and
`D j < (S j).card` for every `j`, then there exists `a ∈ ∏ j, S j` with `Q(a) ≠ 0`. -/
theorem mvPolynomial_exists_eval_ne_zero_fin {R : Type*} [CommRing R] [IsDomain R] :
    ∀ {k : ℕ} (Q : MvPolynomial (Fin k) R), Q ≠ 0 →
      ∀ (D : Fin k → ℕ), (∀ j, Q.degreeOf j ≤ D j) →
      ∀ (S : Fin k → Finset R), (∀ j, D j < (S j).card) →
      ∃ a : Fin k → R, (∀ j, a j ∈ S j) ∧ MvPolynomial.eval a Q ≠ 0
  | 0, Q, hQ, _, _, _, _ => by
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    intro heval
    apply hQ
    have hconst : Q = MvPolynomial.C (Q.coeff 0) := by
      ext e
      have he0 : e = 0 := by ext j; exact j.elim0
      subst he0
      simp
    have hev : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
      conv_lhs => rw [hconst]
      simp
    rw [hev] at heval
    rw [hconst, heval, map_zero]
  | k + 1, Q, hQ, D, hdeg, S, hS => by
    classical
    let P : Polynomial (MvPolynomial (Fin k) R) := MvPolynomial.finSuccEquiv R k Q
    have hP_ne : P ≠ 0 := by
      intro h0
      exact hQ ((MvPolynomial.finSuccEquiv R k).injective (by simpa [P] using h0))
    let L : MvPolynomial (Fin k) R := P.leadingCoeff
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hP_deg : P.natDegree ≤ D 0 := by
      have hex_m : ∃ m : Fin k →₀ ℕ, L.coeff m ≠ 0 := by
        by_contra h
        push Not at h
        exact hL_ne (MvPolynomial.ext L 0 fun m => by simpa using h m)
      obtain ⟨m, hm⟩ := hex_m
      have hcoeff : Q.coeff (Finsupp.cons P.natDegree m) = L.coeff m := by
        dsimp only [L, P]
        rw [Polynomial.leadingCoeff, MvPolynomial.finSuccEquiv_coeff_coeff]
      have hmemQ : Finsupp.cons P.natDegree m ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact hm
      have hle : (Finsupp.cons P.natDegree m) 0 ≤ Q.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun e : Fin (k + 1) →₀ ℕ => e 0) hmemQ
      simpa using hle.trans (hdeg 0)
    have hL_deg : ∀ j : Fin k, L.degreeOf j ≤ D j.succ := by
      intro j
      rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      have hcoeff : Q.coeff (Finsupp.cons P.natDegree m) = L.coeff m := by
        dsimp only [L, P]
        rw [Polynomial.leadingCoeff, MvPolynomial.finSuccEquiv_coeff_coeff]
      have hmemQ : Finsupp.cons P.natDegree m ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact MvPolynomial.mem_support_iff.mp hm
      have hle : (Finsupp.cons P.natDegree m) j.succ ≤ Q.degreeOf j.succ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun e : Fin (k + 1) →₀ ℕ => e j.succ) hmemQ
      simpa using hle.trans (hdeg j.succ)
    obtain ⟨a', ha'S, ha'L⟩ :=
      mvPolynomial_exists_eval_ne_zero_fin L hL_ne (fun j => D j.succ) hL_deg
        (fun j => S j.succ) (fun j => hS j.succ)
    let p : Polynomial R := P.map (MvPolynomial.eval a')
    have hp_coeff : p.coeff P.natDegree ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact ha'L
    have hp_ne : p ≠ 0 := fun h0 => hp_coeff (by simp [h0])
    have hp_deg : p.natDegree ≤ D 0 := Polynomial.natDegree_map_le.trans hP_deg
    have hroots_lt : p.roots.toFinset.card < (S 0).card := by
      calc
        p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ D 0 := hp_deg
        _ < (S 0).card := hS 0
    have hex0 : ∃ a0 ∈ S 0, a0 ∉ p.roots.toFinset := by
      by_contra hsub
      push Not at hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨a0, ha0S, ha0_notroot⟩ := hex0
    have hp_eval_ne : p.eval a0 ≠ 0 := by
      intro hev
      apply ha0_notroot
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact hev
    refine ⟨Fin.cons a0 a', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa using ha0S
      · intro j'; simpa using ha'S j'
    · have heval_eq : MvPolynomial.eval (Fin.cons a0 a') Q = p.eval a0 := by
        have h := MvPolynomial.eval_eq_eval_mv_eval' a' a0 Q
        simpa [p, P, Polynomial.eval_map] using h
      rw [heval_eq]
      exact hp_eval_ne

/-- **Multivariable Grid Nonvanishing** on any finite variable set `σ`. -/
theorem mvPolynomial_exists_eval_ne_zero_grid {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ R) (hQ : Q ≠ 0)
    (D : σ → ℕ) (hdeg : ∀ v, Q.degreeOf v ≤ D v)
    (S : σ → Finset R) (hS : ∀ v, D v < (S v).card) :
    ∃ a : σ → R, (∀ v, a v ∈ S v) ∧ MvPolynomial.eval a Q ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let Q' : MvPolynomial (Fin (Fintype.card σ)) R := MvPolynomial.rename e Q
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    apply hQ
    have hcomp := congrArg (MvPolynomial.rename e.symm) h0
    rw [map_zero, MvPolynomial.rename_rename] at hcomp
    simpa [Q'] using hcomp
  have hQ'_deg : ∀ j : Fin (Fintype.card σ), Q'.degreeOf j ≤ D (e.symm j) := by
    intro j
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hmem : m ∈ (MvPolynomial.rename e Q).support := hm
    have hsupp := MvPolynomial.support_rename_of_injective (p := Q) e.injective
    rw [hsupp, Finset.mem_image] at hmem
    rcases hmem with ⟨m0, hm0, rfl⟩
    have hval : (Finsupp.mapDomain e m0) j = m0 (e.symm j) := by
      simp
    rw [hval]
    have hle : m0 (e.symm j) ≤ Q.degreeOf (e.symm j) := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : σ →₀ ℕ => d (e.symm j)) hm0
    exact hle.trans (hdeg (e.symm j))
  obtain ⟨a', ha'S, ha'ne⟩ := mvPolynomial_exists_eval_ne_zero_fin Q' hQ'_ne
    (fun j => D (e.symm j)) hQ'_deg (fun j => S (e.symm j)) (fun j => hS (e.symm j))
  refine ⟨fun v => a' (e v), fun v => ?_, ?_⟩
  · simpa using ha'S (e v)
  · have hev : MvPolynomial.eval (fun v => a' (e v)) Q = MvPolynomial.eval a' Q' := by
      simp [Q', MvPolynomial.eval_rename, Function.comp_def]
    rw [hev]
    exact ha'ne

/-- A polynomial `P : MvPolynomial (Fin m × Fin d) R` has block-degree at most `r : Fin m → ℕ`
if every monomial in its support has total degree `≤ r h` in block `h`. This includes
multihomogeneous polynomials of multidegree `r` as well as all their partial derivatives. -/
def HasBlockDegreeLe {R : Type*} [CommSemiring R] {m d : ℕ}
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin d) R) : Prop :=
  ∀ e ∈ P.support, ∀ h : Fin m, (∑ i : Fin d, e (h, i)) ≤ r h

/-- Partial derivatives preserve `HasBlockDegreeLe`. -/
lemma hasBlockDegreeLe_pderiv {R : Type*} [CommSemiring R] {m d : ℕ}
    {r : Fin m → ℕ} {P : MvPolynomial (Fin m × Fin d) R} (hP : HasBlockDegreeLe r P)
    (v : Fin m × Fin d) :
    HasBlockDegreeLe r (MvPolynomial.pderiv v P) := by
  intro e he h
  have hnz : (MvPolynomial.pderiv v P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hPnz : P.coeff (e + Finsupp.single v 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnz
    exact hnz rfl
  have hmem : e + Finsupp.single v 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hPnz
  have hle := hP (e + Finsupp.single v 1) hmem h
  refine le_trans ?_ hle
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Finsupp.add_apply]
  exact Nat.le_add_right _ _

private lemma degreeOf_bind1_linear_le {R : Type*} [CommRing R] {m d k : ℕ}
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin d) R) (hP : HasBlockDegreeLe r P)
    (y : Fin m → Fin k → (Fin d → R)) (h : Fin m) (b : Fin k) :
    let f : Fin m × Fin d → MvPolynomial (Fin m × Fin k) R :=
      fun p => ∑ b' : Fin k, MvPolynomial.C (y p.1 b' p.2) * MvPolynomial.X (p.1, b')
    (MvPolynomial.bind₁ f P).degreeOf (h, b) ≤ r h := by
  intro f
  have hf_deg_same : ∀ i : Fin d, (f (h, i)).degreeOf (h, b) ≤ 1 := by
    intro i
    dsimp only [f]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro b' _
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_le_iff]
    intro e he
    have hcoeff : (MvPolynomial.X (h, b') : MvPolynomial (Fin m × Fin k) R).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_X] at hcoeff
    have he_eq : Finsupp.single (h, b') 1 = e := by
      by_contra hne
      exact hcoeff (ite_eq_right hne)
    rw [← he_eq, Finsupp.single_apply]
    split_ifs <;> omega
  have hf_deg_other :
      ∀ (h' : Fin m) (i : Fin d), h' ≠ h → (f (h', i)).degreeOf (h, b) = 0 := by
    intro h' i hh'
    dsimp only [f]
    apply Nat.eq_zero_of_le_zero
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro b' _
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_le_iff]
    intro e he
    have hcoeff : (MvPolynomial.X (h', b') : MvPolynomial (Fin m × Fin k) R).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_X] at hcoeff
    have he_eq : Finsupp.single (h', b') 1 = e := by
      by_contra hne
      exact hcoeff (ite_eq_right hne)
    have hne : (h', b') ≠ (h, b) := fun heq => hh' (Prod.mk.inj heq).1
    rw [← he_eq, Finsupp.single_eq_of_ne hne.symm]
  have hP_eq : P = ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) :=
    P.as_sum
  conv_lhs => rw [hP_eq, map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hmono : MvPolynomial.bind₁ f (MvPolynomial.monomial e (P.coeff e)) =
      MvPolynomial.C (P.coeff e) * ∏ p : Fin m × Fin d, (f p) ^ (e p) := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod_fintype]
    · simp only [map_prod, map_pow, MvPolynomial.bind₁_X_right]
    · intro _; exact pow_zero _
  rw [hmono]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  have hprod_deg :
      (∏ p : Fin m × Fin d, (f p) ^ (e p)).degreeOf (h, b) ≤
        ∑ p : Fin m × Fin d, ((f p) ^ (e p)).degreeOf (h, b) := by
    clear hP hP_eq he hmono
    induction (Finset.univ : Finset (Fin m × Fin d)) using Finset.induction_on with
    | empty => simp [MvPolynomial.degreeOf_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left ih _)
  refine hprod_deg.trans ?_
  have hpow_deg : ∀ p : Fin m × Fin d,
      ((f p) ^ (e p)).degreeOf (h, b) ≤ e p * (f p).degreeOf (h, b) := by
    intro p
    induction (e p) with
    | zero => simp [MvPolynomial.degreeOf_one]
    | succ t ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add_right ih _)
  refine (Finset.sum_le_sum fun p _ => hpow_deg p).trans ?_
  rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ h' : Fin m, ∑ i : Fin d, e (h', i) * (f (h', i)).degreeOf (h, b)) =
        ∑ i : Fin d, e (h, i) * (f (h, i)).degreeOf (h, b) := by
    rw [Finset.sum_eq_single h]
    · intro h' _ hh'
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hf_deg_other h' i hh', mul_zero]
    · intro hm; exact absurd (Finset.mem_univ h) hm
  rw [hsplit]
  have hle_sum :
      (∑ i : Fin d, e (h, i) * (f (h, i)).degreeOf (h, b)) ≤ ∑ i : Fin d, e (h, i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa using Nat.mul_le_mul_left (e (h, i)) (hf_deg_same i)
  exact hle_sum.trans (hP e he h)

/-- **Subspace Grid Nonvanishing (Step 8)** over any characteristic-zero integral domain `R`:
if `P : MvPolynomial (Fin m × Fin d) R` has block-degree `≤ r` and does not vanish identically
on `H₁ × ⋯ × Hₘ` where `H_h = span_R(y_{h,0}, …, y_{h,k-1})`, then there exist integer
grid coefficients `a_{h,b} ∈ {0, …, r_h}` such that
`P(∑_b a_{1,b} y_{1,b}, …, ∑_b a_{m,b} y_{m,b}) ≠ 0`. -/
theorem mvPolynomial_subspace_grid_nonvanishing {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {m d k : ℕ} (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin d) R)
    (hdeg : HasBlockDegreeLe r P) (y : Fin m → Fin k → (Fin d → R))
    (hnonvan : ∃ x : Fin m → (Fin d → R),
      (∀ h : Fin m, x h ∈ Submodule.span R (Set.range (y h))) ∧
      MvPolynomial.eval (fun p : Fin m × Fin d => x p.1 p.2) P ≠ 0) :
    ∃ a : Fin m → Fin k → ℕ,
      (∀ h b, a h b ≤ r h) ∧
      MvPolynomial.eval
        (fun p : Fin m × Fin d => ∑ b : Fin k, (a p.1 b : R) * y p.1 b p.2) P ≠ 0 := by
  classical
  let f : Fin m × Fin d → MvPolynomial (Fin m × Fin k) R :=
    fun p => ∑ b : Fin k, MvPolynomial.C (y p.1 b p.2) * MvPolynomial.X (p.1, b)
  let Q : MvPolynomial (Fin m × Fin k) R := MvPolynomial.bind₁ f P
  have heval_Q : ∀ c : Fin m × Fin k → R,
      MvPolynomial.eval c Q =
        MvPolynomial.eval
          (fun p : Fin m × Fin d => ∑ b : Fin k, c (p.1, b) * y p.1 b p.2) P := by
    intro c
    dsimp only [Q]
    have hhom := MvPolynomial.hom_eval₂ P MvPolynomial.C (MvPolynomial.eval c) f
    have hcomp : (MvPolynomial.eval c).comp MvPolynomial.C = RingHom.id R := by
      ext r; simp
    change MvPolynomial.eval c (MvPolynomial.eval₂ MvPolynomial.C f P) = _
    rw [hhom, hcomp]
    change MvPolynomial.eval (fun p => MvPolynomial.eval c (f p)) P = _
    have hf_eq :
        (fun p : Fin m × Fin d => MvPolynomial.eval c (f p)) =
          fun p : Fin m × Fin d => ∑ b : Fin k, c (p.1, b) * y p.1 b p.2 := by
      funext p
      simp [f, mul_comm]
    rw [hf_eq]
  obtain ⟨x, hx_span, hx_ne⟩ := hnonvan
  have hex_c : ∀ h : Fin m, ∃ c : Fin k → R, x h = ∑ b : Fin k, c b • y h b := by
    intro h
    have hmem := hx_span h
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose c hc using hex_c
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hev := heval_Q (fun p => c p.1 p.2)
    rw [hQ0, map_zero] at hev
    have hx_eq :
        (fun p : Fin m × Fin d => ∑ b : Fin k, c p.1 b * y p.1 b p.2) =
          (fun p : Fin m × Fin d => x p.1 p.2) := by
      ext p
      have := congr_fun (hc p.1) p.2
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    rw [hx_eq] at hev
    exact hx_ne hev.symm
  let D : Fin m × Fin k → ℕ := fun p => r p.1
  let S : Fin m × Fin k → Finset R :=
    fun p => (Finset.range (r p.1 + 1)).image (Nat.cast : ℕ → R)
  have hQ_deg : ∀ p : Fin m × Fin k, Q.degreeOf p ≤ D p := fun ⟨h, b⟩ =>
    degreeOf_bind1_linear_le r P hdeg y h b
  have hS_card : ∀ p : Fin m × Fin k, D p < (S p).card := by
    intro p
    dsimp only [D, S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self (r p.1)
  obtain ⟨aR, haRS, haR_ne⟩ := mvPolynomial_exists_eval_ne_zero_grid Q hQ_ne D hQ_deg S hS_card
  have hex_a : ∀ (h : Fin m) (b : Fin k), ∃ n : ℕ, n ≤ r h ∧ (n : R) = aR (h, b) := by
    intro h b
    have hmem := haRS (h, b)
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨n, hn, hneq⟩
    exact ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), hneq⟩
  choose a ha_le ha_eq using hex_a
  refine ⟨a, ha_le, ?_⟩
  rw [heval_Q aR] at haR_ne
  have heq_arg :
      (fun p : Fin m × Fin d => ∑ b : Fin k, (a p.1 b : R) * y p.1 b p.2) =
        (fun p : Fin m × Fin d => ∑ b : Fin k, aR (p.1, b) * y p.1 b p.2) := by
    ext p
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ha_eq p.1 b]
  rw [heq_arg]
  exact haR_ne

/-- **Integer Hyperplane Grid Nonvanishing (Step 8)**:
if an integer polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` has block-degree `≤ r` and does
not vanish identically over `ℚ` on the product of hyperplanes `H₁ × ⋯ × Hₘ` spanned by
vectors `y h : Fin (d - 1) → (Fin d → ℤ)`, then there exist integer grid coefficients
integer `a h b ∈ {0, …, r h}` such that `P` evaluated at `x_h = ∑_b a_{h,b} y_{h,b}`
is a nonzero integer. -/
theorem int_mvPolynomial_hyperplane_grid_nonvanishing {m d : ℕ}
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin d) ℤ)
    (hdeg : HasBlockDegreeLe r P)
    (y : Fin m → Fin (d - 1) → (Fin d → ℤ))
    (hnonvan : ∃ x : Fin m → (Fin d → ℚ),
      (∀ h : Fin m, x h ∈ Submodule.span ℚ (Set.range (fun b i => (y h b i : ℚ)))) ∧
      MvPolynomial.aeval (fun p : Fin m × Fin d => x p.1 p.2) P ≠ 0) :
    ∃ a : Fin m → Fin (d - 1) → ℕ,
      (∀ h b, a h b ≤ r h) ∧
      MvPolynomial.eval
        (fun p : Fin m × Fin d => ∑ b : Fin (d - 1), (a p.1 b : ℤ) * y p.1 b p.2) P ≠ 0 := by
  let PQ : MvPolynomial (Fin m × Fin d) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P
  have hPQ_deg : HasBlockDegreeLe r PQ := by
    intro e he h
    have hmem : e ∈ P.support := MvPolynomial.support_map_subset _ P he
    exact hdeg e hmem h
  have hnonvanQ : ∃ x : Fin m → (Fin d → ℚ),
      (∀ h : Fin m, x h ∈ Submodule.span ℚ (Set.range (fun b i => (y h b i : ℚ)))) ∧
      MvPolynomial.eval (fun p : Fin m × Fin d => x p.1 p.2) PQ ≠ 0 := by
    rcases hnonvan with ⟨x, hx_span, hx_ne⟩
    refine ⟨x, hx_span, ?_⟩
    have hev : MvPolynomial.eval (fun p => x p.1 p.2) PQ =
        MvPolynomial.aeval (fun p => x p.1 p.2) P := by
      simp [PQ, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rwa [hev]
  obtain ⟨a, ha_le, ha_ne⟩ :=
    mvPolynomial_subspace_grid_nonvanishing r PQ hPQ_deg
      (fun h b i => (y h b i : ℚ)) hnonvanQ
  refine ⟨a, ha_le, ?_⟩
  intro h0
  apply ha_ne
  have hcast :
      MvPolynomial.eval
          (fun p : Fin m × Fin d =>
            ∑ b : Fin (d - 1), (a p.1 b : ℚ) * (y p.1 b p.2 : ℚ)) PQ =
        ((MvPolynomial.eval
          (fun p : Fin m × Fin d =>
            ∑ b : Fin (d - 1), (a p.1 b : ℤ) * y p.1 b p.2) P : ℤ) : ℚ) := by
    dsimp only [PQ]
    rw [MvPolynomial.eval_map]
    have hhom := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℚ)
      (fun p : Fin m × Fin d => ∑ b : Fin (d - 1), (a p.1 b : ℤ) * y p.1 b p.2)
    simp only [RingHom.comp_id] at hhom
    change MvPolynomial.eval₂ (Int.castRingHom ℚ) _ P =
      Int.castRingHom ℚ (MvPolynomial.eval₂ (RingHom.id ℤ) _ P)
    rw [hhom]
    congr 1
    funext p
    simp
  rw [hcast, h0, Int.cast_zero]

end GridNonvanishing

end Erdos1062
