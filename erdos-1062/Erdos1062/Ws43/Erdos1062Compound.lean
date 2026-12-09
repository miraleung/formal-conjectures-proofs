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
import Erdos1062.Ws43.Erdos1062Davenport

/-!
# Compound Matrix Reduction and Height-Free Hyperplane Recovery (Step 4 of Theorem 7.1)

This file formalizes Step (4) of Theorem 7.1 in Kruer–Kohlmeyer:
- `MultiIndex d k`: strictly increasing `k`-tuples in `Fin d`, of cardinality `Nat.choose d k`.
- `wedgeVec`: the `k`-fold exterior / Plücker vector of `k` vectors in `R^d` (`k × k` minors).
- `compoundMatrix`: the `k`-th compound matrix `A^(k)` of a `d × d` matrix `A`.
- Cauchy-Binet (`det_mul_submatrix`), multiplicativity (`compoundMatrix_mul`), identity
  (`compoundMatrix_one`), action on `wedgeVec` (`compoundMatrix_mulVec_wedgeVec`), and
  invertibility (`compoundMatrix_isUnit_det`).
- Local bounds (Archimedean `|·|_∞` and `p`-adic `|·|_p`) for `wedgeVec` and `compoundMatrix`,
  plus the compound exponent profile (`compoundProfile`) preserving nonpositivity and
  strictly negative sum.
- Exterior duality (`wedgePairing`), generalized Laplace expansion (`wedgePairing_wedgeVec`),
  and the height-free recovery map (`recoveredSubspaceFromNormal` / `recoveredSubspaceOfHyperplane`)
  returning from compound hyperplanes in `Λ^(d-k) ℚ^d` to proper prefix subspaces of `ℚ^d`.
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators Matrix

section MultiIndex

/-- Strictly increasing `k`-tuples in `Fin d`, indexing the `k`-th exterior power `Λ^k R^d`. -/
abbrev MultiIndex (d k : ℕ) := { f : Fin k → Fin d // StrictMono f }

instance (d k : ℕ) : DecidablePred (StrictMono : (Fin k → Fin d) → Prop) :=
  fun f => decidable_of_iff (∀ i j : Fin k, i < j → f i < f j)
    ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

/-- Equivalence between `MultiIndex d k` and `k`-element subsets of `Fin d`. -/
def multiIndexEquivPowersetCard (d k : ℕ) :
    MultiIndex d k ≃ { s : Finset (Fin d) // s ∈ (Finset.univ : Finset (Fin d)).powersetCard k }
    where
  toFun I := ⟨Finset.univ.image I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]⟩⟩
  invFun s := ⟨fun a => (s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2 a).1,
    fun _ _ hab => (s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2).strictMono hab⟩
  left_inv I := by
    refine Subtype.ext (funext fun a => ?_)
    have himg : (Finset.univ.image I.1).card = k := by
      rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
    have hmono : StrictMono (fun b : Fin k =>
        ((Finset.univ.image I.1).orderIsoOfFin himg b).1) :=
      fun _ _ hab => ((Finset.univ.image I.1).orderIsoOfFin himg).strictMono hab
    have hset : Set.range (fun b : Fin k =>
        ((Finset.univ.image I.1).orderIsoOfFin himg b).1) = Set.range I.1 := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨b, rfl⟩
        have hx := ((Finset.univ.image I.1).orderIsoOfFin himg b).2
        rw [Finset.mem_image] at hx
        rcases hx with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
      · rintro ⟨b, rfl⟩
        have hx : I.1 b ∈ Finset.univ.image I.1 := Finset.mem_image_of_mem _ (Finset.mem_univ b)
        refine ⟨(Finset.univ.image I.1).orderIsoOfFin himg |>.symm ⟨I.1 b, hx⟩, ?_⟩
        simp
    have heq := StrictMono.range_inj_of_wellFoundedLT hmono I.2 |>.mp hset
    exact congrFun heq a
  right_inv s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact (s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2 a).2
    · intro hx
      refine ⟨(s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2).symm ⟨x, hx⟩, ?_⟩
      simp

theorem card_multiIndex (d k : ℕ) : Fintype.card (MultiIndex d k) = Nat.choose d k := by
  rw [Fintype.card_congr (multiIndexEquivPowersetCard d k)]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

end MultiIndex

section CompoundMatrix

/-- The `k`-fold Plücker / exterior wedge product of `k` vectors in `R^d`,
indexed by `MultiIndex d k` as `k × k` minors of the `d × k` matrix. -/
def wedgeVec {R : Type*} [CommRing R] {d k : ℕ} (v : Fin k → (Fin d → R)) :
    MultiIndex d k → R :=
  fun I => Matrix.det (Matrix.of fun a b => v b (I.1 a))

/-- The `k`-th compound matrix `A^(k)` of a `d × d` matrix `A`, whose `(I, J)`-entry
is the `k × k` minor `det (A.submatrix I J)`. -/
def compoundMatrix {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) R) :
    Matrix (MultiIndex d k) (MultiIndex d k) R :=
  Matrix.of fun I J => (A.submatrix I.1 J.1).det

private noncomputable def multiIndexPermEquivInj (n k : ℕ) :
    (MultiIndex n k × Equiv.Perm (Fin k)) ≃ { f : Fin k → Fin n // Function.Injective f } where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun f :=
    let s := Finset.univ.image f.1
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    let J : MultiIndex n k :=
      ⟨fun a => (s.orderIsoOfFin hs a).1, fun _ _ hab => (s.orderIsoOfFin hs).strictMono hab⟩
    let g : Fin k → Fin k := fun a =>
      (s.orderIsoOfFin hs).symm ⟨f.1 a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h1 : (s.orderIsoOfFin hs (g a)).1 = (s.orderIsoOfFin hs (g b)).1 := by
        rw [hab]
      have ha : (s.orderIsoOfFin hs (g a)).1 = f.1 a := by simp [g]
      have hb : (s.orderIsoOfFin hs (g b)).1 = f.1 b := by simp [g]
      exact f.2 (ha.symm.trans (h1.trans hb))
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    (J, τ)
  left_inv p := by
    rcases p with ⟨J, τ⟩
    have himg : (Finset.univ.image (J.1 ∘ τ)).card = k := by
      rw [Finset.card_image_of_injective _ (J.2.injective.comp τ.injective), Finset.card_fin]
    have hset : Finset.univ.image (J.1 ∘ τ) = Finset.univ.image J.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨τ a, ha⟩, fun ⟨a, ha⟩ => ⟨τ.symm a, by simpa using ha⟩⟩
    have hJ : (⟨fun a => ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg a).1,
        fun _ _ hab => ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).strictMono hab⟩ :
        MultiIndex n k) = J := by
      refine Subtype.ext (funext fun a => ?_)
      have hmono : StrictMono (fun b : Fin k =>
          ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).1) :=
        fun _ _ hab => ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).strictMono hab
      have hrange : Set.range (fun b : Fin k =>
          ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).1) = Set.range J.1 := by
        ext x
        simp only [Set.mem_range]
        constructor
        · rintro ⟨b, rfl⟩
          have hx := ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).2
          have hx' : ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).1 ∈
              Finset.univ.image J.1 := hset ▸ hx
          rw [Finset.mem_image] at hx'
          rcases hx' with ⟨y, _, hy⟩
          exact ⟨y, hy⟩
        · rintro ⟨b, rfl⟩
          have hx : J.1 b ∈ Finset.univ.image (J.1 ∘ τ) := by
            rw [hset]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
          refine ⟨(Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg |>.symm ⟨J.1 b, hx⟩, ?_⟩
          simp
      exact congrFun (StrictMono.range_inj_of_wellFoundedLT hmono J.2 |>.mp hrange) a
    refine Prod.ext hJ (Equiv.ext fun a => ?_)
    apply J.2.injective
    have h1 : J.1 (((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).symm
        ⟨J.1 (τ a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩) =
        ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg (
          ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).symm
            ⟨J.1 (τ a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)).1 := by
      have := congrArg (fun (K : MultiIndex n k) => K.1) hJ
      exact (congrFun this _).symm
    rw [Equiv.ofBijective_apply]
    simpa using h1
  right_inv f := by
    refine Subtype.ext (funext fun a => ?_)
    dsimp only
    change ((Finset.univ.image f.1).orderIsoOfFin _ ((Equiv.ofBijective _ _) a)).1 = f.1 a
    rw [Equiv.ofBijective_apply]
    exact congrArg Subtype.val ((Finset.orderIsoOfFin _ _).apply_symm_apply _)

private lemma det_submatrix_perm_cols {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    (M.submatrix id τ).det = (Equiv.Perm.sign τ : R) * M.det := by
  rw [← Matrix.det_transpose (M.submatrix id τ)]
  have htr : (M.submatrix id τ).transpose = M.transpose.submatrix τ id := by
    ext i j; rfl
  rw [htr, Matrix.det_permute, Matrix.det_transpose]

/-- **Cauchy-Binet formula** for `k × k` minors of a matrix product `A * B`. -/
theorem det_mul_submatrix {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) (I : Fin k → Fin m) :
    ((A * B).submatrix I id).det =
      ∑ J : MultiIndex n k, (A.submatrix I J.1).det * (B.submatrix J.1 id).det := by
  rw [Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : R) * ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a =
        ∑ f : Fin k → Fin n, (Equiv.Perm.sign σ : R) *
          ((∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a)) := by
    intro σ
    have hprod : ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a =
        ∑ f : Fin k → Fin n, (∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a) := by
      calc ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a
          = ∏ a : Fin k, ∑ j : Fin n, A (I (σ a)) j * B j a := by
            refine Finset.prod_congr rfl fun a _ => ?_
            simp [Matrix.submatrix_apply, Matrix.mul_apply]
        _ = ∑ f : Fin k → Fin n, ∏ a : Fin k, A (I (σ a)) (f a) * B (f a) a := Fintype.prod_sum _
        _ = ∑ f : Fin k → Fin n,
              (∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a) := by
            refine Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    rw [hprod, Finset.mul_sum]
  calc ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a
      = ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : R) * ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin n, (Equiv.Perm.sign σ : R) *
          ((∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a)) :=
        Finset.sum_congr rfl fun σ _ => hexpand σ
    _ = ∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : R) *
          ((∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a)) := Finset.sum_comm
    _ = ∑ f : Fin k → Fin n, (∏ a : Fin k, B (f a) a) * (A.submatrix I f).det := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
        ring
    _ = _ := by
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun f : Fin k → Fin n => Function.Injective f)]
        have hnoninj : ∑ f : { f : Fin k → Fin n // ¬ Function.Injective f },
            (∏ a : Fin k, B (f.1 a) a) * (A.submatrix I f.1).det = 0 := by
          refine Finset.sum_eq_zero fun f _ => ?_
          have hnot := f.2
          simp only [Function.Injective, not_forall, exists_prop] at hnot
          rcases hnot with ⟨a₁, a₂, heq, hne⟩
          have hdet : (A.submatrix I f.1).det = 0 :=
            Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
          rw [hdet, mul_zero]
        rw [hnoninj, add_zero]
        rw [← Equiv.sum_comp (multiIndexPermEquivInj n k)]
        rw [Fintype.sum_prod_type]
        dsimp only [multiIndexPermEquivInj]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hsub : ∀ τ : Equiv.Perm (Fin k),
            (A.submatrix I (J.1 ∘ τ)).det =
              (Equiv.Perm.sign τ : R) * (A.submatrix I J.1).det := by
          intro τ
          have h1 : A.submatrix I (J.1 ∘ τ) = (A.submatrix I J.1).submatrix id τ := by
            ext i j; rfl
          rw [h1, det_submatrix_perm_cols]
        have hmul : ∀ τ : Equiv.Perm (Fin k),
            (∏ a : Fin k, B (J.1 (τ a)) a) *
              ((Equiv.Perm.sign τ : R) * (A.submatrix I J.1).det) =
            (A.submatrix I J.1).det *
              ((Equiv.Perm.sign τ : R) * ∏ a : Fin k, B (J.1 (τ a)) a) := by
          intro τ; ring
        calc ∑ τ : Equiv.Perm (Fin k),
              (∏ a : Fin k, B (J.1 (τ a)) a) * (A.submatrix I (J.1 ∘ τ)).det
            = ∑ τ : Equiv.Perm (Fin k),
                (∏ a : Fin k, B (J.1 (τ a)) a) *
                  ((Equiv.Perm.sign τ : R) * (A.submatrix I J.1).det) :=
              Finset.sum_congr rfl fun τ _ => by rw [hsub τ]
          _ = ∑ τ : Equiv.Perm (Fin k), (A.submatrix I J.1).det *
                ((Equiv.Perm.sign τ : R) * ∏ a : Fin k, B (J.1 (τ a)) a) :=
              Finset.sum_congr rfl fun τ _ => hmul τ
          _ = (A.submatrix I J.1).det *
                ∑ τ : Equiv.Perm (Fin k),
                  (Equiv.Perm.sign τ : R) * ∏ a : Fin k, B (J.1 (τ a)) a :=
              (Finset.mul_sum _ _ _).symm
          _ = (A.submatrix I J.1).det * (B.submatrix J.1 id).det := by
              congr 1
              rw [Matrix.det_apply]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Units.smul_def, zsmul_eq_mul]
              rfl

/-- Action of `compoundMatrix k A` on `wedgeVec v`:
`A^(k) (v_1 ∧ ... ∧ v_k) = (Av_1) ∧ ... ∧ (Av_k)`. -/
theorem compoundMatrix_mulVec_wedgeVec {R : Type*} [CommRing R] {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (v : Fin k → (Fin d → R)) :
    wedgeVec (fun b => Matrix.mulVec A (v b)) = Matrix.mulVec (compoundMatrix k A) (wedgeVec v) :=
  by
  ext I
  let V : Matrix (Fin d) (Fin k) R := Matrix.of fun i b => v b i
  have hL : wedgeVec (fun b => Matrix.mulVec A (v b)) I = ((A * V).submatrix I.1 id).det := by
    unfold wedgeVec
    exact congrArg Matrix.det (Matrix.ext fun a b => by
      simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct])
  have hR : Matrix.mulVec (compoundMatrix k A) (wedgeVec v) I =
      ∑ J : MultiIndex d k, (A.submatrix I.1 J.1).det * (V.submatrix J.1 id).det := by
    simp only [Matrix.mulVec, dotProduct, compoundMatrix, Matrix.of_apply]
    rfl
  rw [hL, hR, det_mul_submatrix]

/-- Multiplicativity of the `k`-th compound matrix: `(A * B)^(k) = A^(k) * B^(k)`. -/
theorem compoundMatrix_mul {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A B : Matrix (Fin d) (Fin d) R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  ext I K
  simp only [compoundMatrix, Matrix.of_apply, Matrix.mul_apply]
  have hsub : (A * B).submatrix I.1 K.1 = (A * (B.submatrix id K.1)).submatrix I.1 id := by
    ext a b
    simp [Matrix.mul_apply]
  rw [hsub, det_mul_submatrix]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1

/-- The `k`-th compound matrix of the identity is the identity. -/
theorem compoundMatrix_one {R : Type*} [CommRing R] {d : ℕ} (k : ℕ) :
    compoundMatrix k (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have h1 : (1 : Matrix (Fin d) (Fin d) R).submatrix I.1 I.1 = 1 := by
      ext a b
      simp [Matrix.one_apply, I.2.injective.eq_iff]
    rw [h1, Matrix.det_one, ite_eq_left rfl]
  · have hne : ∃ a : Fin k, I.1 a ∉ Set.range J.1 := by
      by_contra hall
      push Not at hall
      have hcard_eq : (Finset.univ.image I.1).card = (Finset.univ.image J.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
          Finset.card_image_of_injective _ J.2.injective]
      have hfin_sub : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases hall a with ⟨b, hb⟩
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
      have hrange : Set.range I.1 = Set.range J.1 := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
      have heq := StrictMono.range_inj_of_wellFoundedLT I.2 J.2 |>.mp hrange
      exact hIJ (Subtype.ext heq)
    rcases hne with ⟨a, ha⟩
    have hrow : ∀ b : Fin k, ((1 : Matrix (Fin d) (Fin d) R).submatrix I.1 J.1) a b = 0 := by
      intro b
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      rw [ite_eq_right]
      intro heq
      exact ha ⟨b, heq.symm⟩
    rw [Matrix.det_eq_zero_of_row_eq_zero a hrow, ite_eq_right hIJ]

/-- If `A ∈ GL_d(ℚ)`, then `A^(k) ∈ GL_{C(d,k)}(ℚ)`. -/
theorem compoundMatrix_isUnit_det {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : IsUnit A.det) :
    IsUnit (compoundMatrix k A).det := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hinv : compoundMatrix k A * compoundMatrix k A⁻¹ = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_inv_of_invertible, compoundMatrix_one]
  have hdet : (compoundMatrix k A).det * (compoundMatrix k A⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hdet

end CompoundMatrix

section LocalBounds

/-- The induced exponent profile on `MultiIndex d k`: `c^(k)_I = ∑ a : Fin k, c (I a)`. -/
def compoundProfile {d : ℕ} (k : ℕ) (c : Fin d → ℝ) : MultiIndex d k → ℝ :=
  fun I => ∑ a : Fin k, c (I.1 a)

theorem compoundProfile_nonpos {d : ℕ} (k : ℕ) {c : Fin d → ℝ} (hc : ∀ i, c i ≤ 0)
    (I : MultiIndex d k) : compoundProfile k c I ≤ 0 :=
  Finset.sum_nonpos fun a _ => hc (I.1 a)

private lemma card_multiIndex_mem (d k : ℕ) (hk1 : 1 ≤ k) (_hkd : k ≤ d) (i : Fin d) :
    Fintype.card { I : MultiIndex d k // i ∈ Finset.univ.image I.1 } =
      Nat.choose (d - 1) (k - 1) := by
  let S := (Finset.univ.erase i).powersetCard (k - 1)
  have hS : S.card = Nat.choose (d - 1) (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [← hS, ← Fintype.card_coe S]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun I => ⟨(Finset.univ.image I.1.1).erase i, ?_⟩
      invFun := fun t => ⟨(multiIndexEquivPowersetCard d k).symm ⟨insert i t.1, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem I.2, Finset.card_image_of_injective _ I.1.2.injective,
        Finset.card_fin]
  · rw [Finset.mem_powersetCard]
    have ht := Finset.mem_powersetCard.mp t.2
    have hnot : i ∉ t.1 := fun hi => (Finset.mem_erase.mp (ht.1 hi)).1 rfl
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hnot, ht.2]
    omega
  · have hmem := (multiIndexEquivPowersetCard d k).right_inv ⟨insert i t.1, by
      rw [Finset.mem_powersetCard]
      have ht := Finset.mem_powersetCard.mp t.2
      have hnot : i ∉ t.1 := fun hi => (Finset.mem_erase.mp (ht.1 hi)).1 rfl
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hnot, ht.2]
      omega⟩
    have hset : Finset.univ.image ((multiIndexEquivPowersetCard d k).symm ⟨insert i t.1, _⟩).1 =
        insert i t.1 := congrArg Subtype.val hmem
    rw [hset]
    exact Finset.mem_insert_self i t.1
  · intro I
    refine Subtype.ext ?_
    have hmem : insert i ((Finset.univ.image I.1.1).erase i) = Finset.univ.image I.1.1 :=
      Finset.insert_erase I.2
    have hcard : (insert i ((Finset.univ.image I.1.1).erase i)).card = k := by
      rw [hmem, Finset.card_image_of_injective _ I.1.2.injective, Finset.card_fin]
    have hmem_pow : insert i ((Finset.univ.image I.1.1).erase i) ∈
        (Finset.univ : Finset (Fin d)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    have heq : (multiIndexEquivPowersetCard d k).symm
        ⟨insert i ((Finset.univ.image I.1.1).erase i), hmem_pow⟩ = I.1 := by
      apply (multiIndexEquivPowersetCard d k).injective
      rw [(multiIndexEquivPowersetCard d k).apply_symm_apply]
      exact Subtype.ext hmem
    exact heq
  · intro t
    ext x
    have ht := Finset.mem_powersetCard.mp t.2
    have hnot : i ∉ t.1 := fun hi => (Finset.mem_erase.mp (ht.1 hi)).1 rfl
    have hmem := (multiIndexEquivPowersetCard d k).right_inv ⟨insert i t.1, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hnot, ht.2]
      omega⟩
    have hset : Finset.univ.image ((multiIndexEquivPowersetCard d k).symm ⟨insert i t.1, _⟩).1 =
        insert i t.1 := congrArg Subtype.val hmem
    dsimp only
    rw [hset, Finset.erase_insert hnot]

theorem sum_compoundProfile {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (c : Fin d → ℝ) :
    ∑ I : MultiIndex d k, compoundProfile k c I =
      (Nat.choose (d - 1) (k - 1) : ℝ) * ∑ i : Fin d, c i := by
  have hrow : ∀ I : MultiIndex d k,
      compoundProfile k c I = ∑ i : Fin d, if i ∈ Finset.univ.image I.1 then c i else 0 := by
    intro I
    unfold compoundProfile
    rw [← Finset.sum_image (f := c) (g := I.1) (fun a _ b _ hab => I.2.injective hab)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun I : MultiIndex d k => i ∈ Finset.univ.image I.1)).card =
      Fintype.card { I : MultiIndex d k // i ∈ Finset.univ.image I.1 } := by
    rw [Fintype.card_subtype]
  rw [hcard, card_multiIndex_mem d k hk1 hkd i]

theorem compoundProfile_sum_neg {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (cInf c2 c3 : Fin d → ℝ)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0) :
    (∑ I, compoundProfile k cInf I) + (∑ I, compoundProfile k c2 I) +
      (∑ I, compoundProfile k c3 I) < 0 := by
  rw [sum_compoundProfile hk1 hkd, sum_compoundProfile hk1 hkd, sum_compoundProfile hk1 hkd]
  have hpos : (0 : ℝ) < (Nat.choose (d - 1) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  nlinarith

/-- Archimedean local bound for `wedgeVec v`. -/
theorem abs_wedgeVec_le {d k : ℕ} (v : Fin k → (Fin d → ℝ)) (B : Fin d → ℝ)
    (C : Fin k → ℝ) (_hB : ∀ i, 0 ≤ B i) (_hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, |v b i| ≤ C b * B i) (I : MultiIndex d k) :
    |wedgeVec v I| ≤ (Nat.factorial k : ℝ) * (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
  unfold wedgeVec
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      |Equiv.Perm.sign σ • ∏ a : Fin k, (Matrix.of fun x y => v y (I.1 x)) (σ a) a| ≤
        (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    calc ∏ a : Fin k, |v a (I.1 (σ a))|
        ≤ ∏ a : Fin k, (C a * B (I.1 (σ a))) := by
          refine Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) (fun a _ => hv a (I.1 (σ a)))
      _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 (σ a))) := Finset.prod_mul_distrib
      _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
          congr 1
          exact Fintype.prod_equiv σ _ (fun a => B (I.1 a)) (fun _ => rfl)
  calc ∑ σ : Equiv.Perm (Fin k),
        |Equiv.Perm.sign σ • ∏ a : Fin k, (Matrix.of fun x y => v y (I.1 x)) (σ a) a|
      ≤ ∑ _σ : Equiv.Perm (Fin k), (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial k : ℝ) * (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc]

/-- Archimedean local bound for `A^(k) *ᵥ wedgeVec v` with exponential profile `cInf`. -/
theorem abs_compoundMatrix_mulVec_wedgeVec_exp {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → (Fin d → ℚ)) (cInf : Fin d → ℝ) (q : ℝ) (C : Fin k → ℝ)
    (hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, |∑ j : Fin d, (A i j : ℝ) * (v b j : ℝ)| ≤ C b * Real.exp (cInf i * q))
    (I : MultiIndex d k) :
    |((Matrix.mulVec (compoundMatrix k A) (wedgeVec v) I : ℚ) : ℝ)| ≤
      (Nat.factorial k : ℝ) * (∏ b : Fin k, C b) * Real.exp (compoundProfile k cInf I * q) := by
  rw [← compoundMatrix_mulVec_wedgeVec]
  let vR : Fin k → (Fin d → ℝ) := fun b i => ∑ j : Fin d, (A i j : ℝ) * (v b j : ℝ)
  have hcast : ((wedgeVec (fun b => Matrix.mulVec A (v b)) I : ℚ) : ℝ) = wedgeVec vR I := by
    unfold wedgeVec
    rw [Rat.cast_det]
    congr 1
    ext a b
    simp [vR, Matrix.mulVec, dotProduct]
  rw [hcast]
  have hbound := abs_wedgeVec_le vR (fun i => Real.exp (cInf i * q)) C
    (fun i => (Real.exp_pos _).le) hC hv I
  have hexp : (∏ a : Fin k, Real.exp (cInf (I.1 a) * q)) =
      Real.exp (compoundProfile k cInf I * q) := by
    rw [← Real.exp_sum]
    congr 1
    unfold compoundProfile
    rw [Finset.sum_mul]
  rwa [hexp] at hbound

private lemma padicNorm_sum_le {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ s, (padicNorm p (f x) : ℝ) ≤ M) :
    (padicNorm p (∑ x ∈ s, f x) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hna : padicNorm p (f a + ∑ x ∈ s, f x) ≤
        max (padicNorm p (f a)) (padicNorm p (∑ x ∈ s, f x)) :=
      padicNorm.nonarchimedean
    have hnaR : (padicNorm p (f a + ∑ x ∈ s, f x) : ℝ) ≤
        max (padicNorm p (f a) : ℝ) (padicNorm p (∑ x ∈ s, f x) : ℝ) := by
      exact_mod_cast hna
    refine hnaR.trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))))

/-- Non-Archimedean (`p`-adic) local bound for `wedgeVec v` (no `k!` factor). -/
theorem padicNorm_wedgeVec_le (p : ℕ) [Fact p.Prime] {d k : ℕ}
    (v : Fin k → (Fin d → ℚ)) (B : Fin d → ℝ) (C : Fin k → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, (padicNorm p (v b i) : ℝ) ≤ C b * B i) (I : MultiIndex d k) :
    (padicNorm p (wedgeVec v I) : ℝ) ≤ (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
  unfold wedgeVec
  rw [Matrix.det_apply]
  refine padicNorm_sum_le p Finset.univ _ _
    (mul_nonneg (Finset.prod_nonneg fun b _ => hC b) (Finset.prod_nonneg fun a _ => hB (I.1 a)))
    fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, padicNorm.mul]
  have hsign : padicNorm p (Equiv.Perm.sign σ : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  have hprod_eq : (padicNorm p (∏ a : Fin k, v a (I.1 (σ a))) : ℝ) =
      ∏ a : Fin k, (padicNorm p (v a (I.1 (σ a))) : ℝ) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, padicNorm.mul]
      push_cast
      rw [ih]
  simp only [Matrix.of_apply]
  rw [hprod_eq]
  calc ∏ a : Fin k, (padicNorm p (v a (I.1 (σ a))) : ℝ)
      ≤ ∏ a : Fin k, (C a * B (I.1 (σ a))) :=
        Finset.prod_le_prod₀ (fun a _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _))
          (fun a _ => hv a (I.1 (σ a)))
    _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 (σ a))) := Finset.prod_mul_distrib
    _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
        congr 1
        exact Fintype.prod_equiv σ _ (fun a => B (I.1 a)) (fun _ => rfl)

/-- `p`-adic local bound for `wedgeVec v` with exponential profile `cp`. -/
theorem padicNorm_wedgeVec_exp (p : ℕ) [Fact p.Prime] {d k : ℕ}
    (v : Fin k → (Fin d → ℚ)) (cp : Fin d → ℝ) (q : ℝ) (C : Fin k → ℝ)
    (hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, (padicNorm p (v b i) : ℝ) ≤ C b * Real.exp (cp i * q))
    (I : MultiIndex d k) :
    (padicNorm p (wedgeVec v I) : ℝ) ≤
      (∏ b : Fin k, C b) * Real.exp (compoundProfile k cp I * q) := by
  have h := padicNorm_wedgeVec_le p v (fun i => Real.exp (cp i * q)) C
    (fun i => (Real.exp_pos _).le) hC hv I
  have hexp : (∏ a : Fin k, Real.exp (cp (I.1 a) * q)) =
      Real.exp (compoundProfile k cp I * q) := by
    rw [← Real.exp_sum]
    congr 1
    unfold compoundProfile
    rw [Finset.sum_mul]
  rwa [hexp] at h

/-- The wedge product of integer vectors has integer coordinates. -/
theorem wedgeVec_int_cast {d k : ℕ} (v : Fin k → (Fin d → ℤ)) (I : MultiIndex d k) :
    wedgeVec (fun b i => (v b i : ℚ)) I = ((wedgeVec v I : ℤ) : ℚ) := by
  unfold wedgeVec
  rw [Int.cast_det]
  congr 1

end LocalBounds

section HyperplaneRecovery

private lemma fin_add_cases {m n : ℕ} (x : Fin (m + n)) :
    (∃ a : Fin m, x = Fin.castAdd n a) ∨ (∃ b : Fin n, x = Fin.natAdd m b) :=
  if h : x.val < m then
    Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  else
    Or.inr ⟨⟨x.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The complementary `(d - k)`-tuple of `I : MultiIndex d k`, enumerating `Finset.univ \ image I`
in strictly increasing order. -/
noncomputable def complIndex (d k : ℕ) (I : MultiIndex d k) : MultiIndex d (d - k) :=
  let s := Finset.univ \ Finset.univ.image I.1
  have hs : s.card = d - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
      Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  ⟨fun b => (s.orderIsoOfFin hs b).1, fun _ _ hab => (s.orderIsoOfFin hs).strictMono hab⟩

lemma complIndex_range (d k : ℕ) (I : MultiIndex d k) :
    Finset.univ.image (complIndex d k I).1 = Finset.univ \ Finset.univ.image I.1 := by
  let s := Finset.univ \ Finset.univ.image I.1
  have hs : s.card = d - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
      Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  ext x
  simp only [complIndex, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact (s.orderIsoOfFin hs b).2
  · intro hx
    refine ⟨(s.orderIsoOfFin hs).symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩)

theorem complIndex_injective (d k : ℕ) : Function.Injective (complIndex d k) := by
  intro I J hIJ
  have himg : Finset.univ.image (complIndex d k I).1 = Finset.univ.image (complIndex d k J).1 := by
    rw [hIJ]
  rw [complIndex_range, complIndex_range] at himg
  have himg' : Finset.univ.image I.1 = Finset.univ.image J.1 := by
    ext x
    have hx := Finset.ext_iff.mp himg x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    tauto
  have hrange : Set.range I.1 = Set.range J.1 := by
    ext x
    simpa [Finset.mem_image] using Finset.ext_iff.mp himg' x
  exact Subtype.ext (StrictMono.range_inj_of_wellFoundedLT I.2 J.2 |>.mp hrange)

/-- Bijection `MultiIndex d k ≃ MultiIndex d (d - k)` for `k ≤ d`. -/
noncomputable def complEquiv (d k : ℕ) (hk : k ≤ d) :
    MultiIndex d k ≃ MultiIndex d (d - k) :=
  Equiv.ofBijective (complIndex d k) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨complIndex_injective d k, ?_⟩
    rw [card_multiIndex, card_multiIndex, Nat.choose_symm hk]

/-- The permutation of `Fin d` obtained by concatenating `I` and `complIndex d k I`. -/
noncomputable def concatPerm (d k : ℕ) (hk : k ≤ d) (I : MultiIndex d k) :
    Equiv.Perm (Fin d) :=
  let hkr : k + (d - k) = d := Nat.add_sub_of_le hk
  let f : Fin d → Fin d := fun j =>
    Fin.append I.1 (complIndex d k I).1 (Fin.cast hkr.symm j)
  have hf : Function.Injective f := by
    intro j₁ j₂ hj
    have hdisj : Disjoint (Finset.univ.image I.1) (Finset.univ.image (complIndex d k I).1) := by
      rw [complIndex_range]
      exact disjoint_sdiff_self_right
    apply Fin.cast_injective hkr.symm
    rcases fin_add_cases (Fin.cast hkr.symm j₁) with ⟨a₁, ha₁⟩ | ⟨b₁, hb₁⟩ <;>
    rcases fin_add_cases (Fin.cast hkr.symm j₂) with ⟨a₂, ha₂⟩ | ⟨b₂, hb₂⟩
    · simp only [f, ha₁, ha₂, Fin.append_left] at hj
      rw [ha₁, ha₂, I.2.injective hj]
    · simp only [f, ha₁, hb₂, Fin.append_left, Fin.append_right] at hj
      exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem _ (Finset.mem_univ a₁))
        (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b₂))
    · simp only [f, hb₁, ha₂, Fin.append_left, Fin.append_right] at hj
      exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem _ (Finset.mem_univ a₂))
        (hj.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b₁))
    · simp only [f, hb₁, hb₂, Fin.append_right] at hj
      rw [hb₁, hb₂, (complIndex d k I).2.injective hj]
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

/-- The sign `ε(I) ∈ {±1}` of the concatenation permutation `concatPerm d k hk I`. -/
noncomputable def complSign (d k : ℕ) (hk : k ≤ d) (I : MultiIndex d k) : ℤ :=
  (Equiv.Perm.sign (concatPerm d k hk I) : ℤ)

lemma complSign_sq (d k : ℕ) (hk : k ≤ d) (I : MultiIndex d k) :
    complSign d k hk I * complSign d k hk I = 1 := by
  unfold complSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (concatPerm d k hk I)) with h | h <;> simp [h]

/-- Nondegenerate bilinear pairing `Λ^k R^d × Λ^(d-k) R^d → R`. -/
noncomputable def wedgePairing {R : Type*} [CommRing R] {d k : ℕ} (hk : k ≤ d)
    (p : MultiIndex d k → R) (q : MultiIndex d (d - k) → R) : R :=
  ∑ I : MultiIndex d k, (complSign d k hk I : R) * p I * q (complIndex d k I)

private def permAppend {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) : Equiv.Perm (Fin d) :=
  let hkr : k + (d - k) = d := Nat.add_sub_of_le hk
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (Fin.castOrderIso hkr).toEquiv
  e.permCongr (Equiv.Perm.sumCongr α β)

private lemma permAppend_apply_left {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) (a : Fin k) :
    permAppend hk α β (Fin.cast (Nat.add_sub_of_le hk) (Fin.castAdd (d - k) a)) =
      Fin.cast (Nat.add_sub_of_le hk) (Fin.castAdd (d - k) (α a)) := by
  simp [permAppend, Equiv.permCongr_apply]

private lemma permAppend_apply_right {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) (b : Fin (d - k)) :
    permAppend hk α β (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k b)) =
      Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k (β b)) := by
  simp [permAppend, Equiv.permCongr_apply]

private lemma sign_permAppend {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) :
    Equiv.Perm.sign (permAppend hk α β) = Equiv.Perm.sign α * Equiv.Perm.sign β := by
  unfold permAppend
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private noncomputable def permSplitEquiv (d k : ℕ) (hk : k ≤ d) :
    (MultiIndex d k × Equiv.Perm (Fin k) × Equiv.Perm (Fin (d - k))) ≃ Equiv.Perm (Fin d) where
  toFun t := concatPerm d k hk t.1 * permAppend hk t.2.1 t.2.2
  invFun π :=
    let hkr : k + (d - k) = d := Nat.add_sub_of_le hk
    let f₁ : Fin k → Fin d := fun a => π (Fin.cast hkr (Fin.castAdd (d - k) a))
    let f₂ : Fin (d - k) → Fin d := fun b => π (Fin.cast hkr (Fin.natAdd k b))
    have hf₁ : Function.Injective f₁ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.castAdd_injective k (d - k)))
    have hf₂ : Function.Injective f₂ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.natAdd_injective (d - k) k))
    let p₁ := (multiIndexPermEquivInj d k).symm ⟨f₁, hf₁⟩
    let p₂ := (multiIndexPermEquivInj d (d - k)).symm ⟨f₂, hf₂⟩
    (p₁.1, p₁.2, p₂.2)
  left_inv t := by
    rcases t with ⟨I, α, β⟩
    have h₁ : ∀ a : Fin k,
        (concatPerm d k hk I * permAppend hk α β)
          (Fin.cast (Nat.add_sub_of_le hk) (Fin.castAdd (d - k) a)) = I.1 (α a) := by
      intro a
      rw [Equiv.Perm.mul_apply, permAppend_apply_left]
      simp [concatPerm, Equiv.ofBijective_apply]
    have h₂ : ∀ b : Fin (d - k),
        (concatPerm d k hk I * permAppend hk α β)
          (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k b)) =
        (complIndex d k I).1 (β b) := by
      intro b
      rw [Equiv.Perm.mul_apply, permAppend_apply_right]
      simp [concatPerm, Equiv.ofBijective_apply]
    let hkr := Nat.add_sub_of_le hk
    let g₁ : Fin k → Fin d := fun a =>
      (concatPerm d k hk I * permAppend hk α β) (Fin.cast hkr (Fin.castAdd (d - k) a))
    let g₂ : Fin (d - k) → Fin d := fun b =>
      (concatPerm d k hk I * permAppend hk α β) (Fin.cast hkr (Fin.natAdd k b))
    have hg₁ : Function.Injective g₁ := (concatPerm d k hk I * permAppend hk α β).injective.comp
      ((Fin.cast_injective hkr).comp (Fin.castAdd_injective k (d - k)))
    have hg₂ : Function.Injective g₂ := (concatPerm d k hk I * permAppend hk α β).injective.comp
      ((Fin.cast_injective hkr).comp (Fin.natAdd_injective (d - k) k))
    have hp₁ : (multiIndexPermEquivInj d k).symm ⟨g₁, hg₁⟩ = (I, α) := by
      apply (multiIndexPermEquivInj d k).injective
      rw [(multiIndexPermEquivInj d k).apply_symm_apply]
      exact Subtype.ext (funext h₁)
    have hp₂ : (multiIndexPermEquivInj d (d - k)).symm ⟨g₂, hg₂⟩ = (complIndex d k I, β) := by
      apply (multiIndexPermEquivInj d (d - k)).injective
      rw [(multiIndexPermEquivInj d (d - k)).apply_symm_apply]
      exact Subtype.ext (funext h₂)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · convert congrArg Prod.fst hp₁
    · convert congrArg Prod.snd hp₁
    · convert congrArg Prod.snd hp₂
  right_inv π := by
    ext j
    have hkr : k + (d - k) = d := Nat.add_sub_of_le hk
    let f₁ : Fin k → Fin d := fun a => π (Fin.cast hkr (Fin.castAdd (d - k) a))
    let f₂ : Fin (d - k) → Fin d := fun b => π (Fin.cast hkr (Fin.natAdd k b))
    have hf₁ : Function.Injective f₁ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.castAdd_injective k (d - k)))
    have hf₂ : Function.Injective f₂ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.natAdd_injective (d - k) k))
    let p₁ := (multiIndexPermEquivInj d k).symm ⟨f₁, hf₁⟩
    let p₂ := (multiIndexPermEquivInj d (d - k)).symm ⟨f₂, hf₂⟩
    have hp₁ : p₁.1.1 ∘ p₁.2 = f₁ :=
      congrArg Subtype.val ((multiIndexPermEquivInj d k).apply_symm_apply ⟨f₁, hf₁⟩)
    have hp₂ : p₂.1.1 ∘ p₂.2 = f₂ :=
      congrArg Subtype.val ((multiIndexPermEquivInj d (d - k)).apply_symm_apply ⟨f₂, hf₂⟩)
    have hp₂_idx : p₂.1 = complIndex d k p₁.1 := by
      have himg : Finset.univ.image p₂.1.1 = Finset.univ \ Finset.univ.image p₁.1.1 := by
        have h1 : Finset.univ.image p₁.1.1 = Finset.univ.image f₁ := by
          rw [← hp₁]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨a, ha⟩ => ⟨p₁.2.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨p₁.2 a, ha⟩⟩
        have h2 : Finset.univ.image p₂.1.1 = Finset.univ.image f₂ := by
          rw [← hp₂]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨b, hb⟩ => ⟨p₂.2.symm b, by simpa using hb⟩, fun ⟨b, hb⟩ => ⟨p₂.2 b, hb⟩⟩
        rw [h1, h2]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, rfl⟩
          rintro ⟨a, ha⟩
          have heq := π.injective ha
          have heq' := (Fin.cast_injective hkr) heq
          have hval : (Fin.castAdd (d - k) a).val = (Fin.natAdd k b).val :=
            congrArg Fin.val heq'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · intro hnot
          have hx : ∃ i : Fin d, π i = x := ⟨π.symm x, π.apply_symm_apply x⟩
          rcases hx with ⟨i, rfl⟩
          rcases fin_add_cases (Fin.cast hkr.symm i) with ⟨a, ha⟩ | ⟨b, hb⟩
          · exfalso
            apply hnot
            have hi : Fin.cast hkr (Fin.castAdd (d - k) a) = i := by
              apply (Fin.cast_injective hkr.symm)
              simpa using ha.symm
            exact ⟨a, congrArg π hi⟩
          · have hi : Fin.cast hkr (Fin.natAdd k b) = i := by
              apply (Fin.cast_injective hkr.symm)
              simpa using hb.symm
            exact ⟨b, congrArg π hi⟩
      rw [← complIndex_range] at himg
      have hrange : Set.range p₂.1.1 = Set.range (complIndex d k p₁.1).1 := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp himg x
      exact Subtype.ext (StrictMono.range_inj_of_wellFoundedLT p₂.1.2 (complIndex d k p₁.1).2 |>.mp hrange)
    rcases fin_add_cases (Fin.cast hkr.symm j) with ⟨a, ha⟩ | ⟨b, hb⟩
    · have hj : j = Fin.cast hkr (Fin.castAdd (d - k) a) := by
        apply (Fin.cast_injective hkr.symm)
        simpa using ha
      rw [hj, Equiv.Perm.mul_apply, permAppend_apply_left]
      simp only [concatPerm, Equiv.ofBijective_apply]
      have hcast : ∀ x : Fin (k + (d - k)),
          Fin.cast hkr.symm (Fin.cast hkr x) = x := fun _ => Fin.ext rfl
      rw [hcast, Fin.append_left]
      exact congrArg Fin.val (congrFun hp₁ a)
    · have hj : j = Fin.cast hkr (Fin.natAdd k b) := by
        apply (Fin.cast_injective hkr.symm)
        simpa using hb
      rw [hj, Equiv.Perm.mul_apply, permAppend_apply_right]
      simp only [concatPerm, Equiv.ofBijective_apply]
      have hcast : ∀ x : Fin (k + (d - k)),
          Fin.cast hkr.symm (Fin.cast hkr x) = x := fun _ => Fin.ext rfl
      rw [hcast, Fin.append_right, ← hp₂_idx]
      exact congrArg Fin.val (congrFun hp₂ b)

/-- **Generalized Laplace expansion**: `⟨u_1 ∧ ... ∧ u_k, w_1 ∧ ... ∧ w_{d-k}⟩ = det [u | w]`. -/
theorem wedgePairing_wedgeVec {R : Type*} [CommRing R] {d k : ℕ} (hk : k ≤ d)
    (u : Fin k → (Fin d → R)) (w : Fin (d - k) → (Fin d → R)) :
    wedgePairing hk (wedgeVec u) (wedgeVec w) =
      (Matrix.of fun i j => Fin.append u w (Fin.cast (Nat.add_sub_of_le hk).symm j) i).det := by
  have hkr : k + (d - k) = d := Nat.add_sub_of_le hk
  rw [Matrix.det_apply]
  rw [← Equiv.sum_comp (permSplitEquiv d k hk) (fun π : Equiv.Perm (Fin d) =>
    Equiv.Perm.sign π • ∏ j : Fin d,
      (Matrix.of fun i c => Fin.append u w (Fin.cast hkr.symm c) i) (π j) j)]
  simp_rw [Fintype.sum_prod_type]
  unfold wedgePairing
  refine Finset.sum_congr rfl fun I _ => ?_
  have hprod_split : ∀ α : Equiv.Perm (Fin k), ∀ β : Equiv.Perm (Fin (d - k)),
      ∏ j : Fin d, (Matrix.of fun i c => Fin.append u w (Fin.cast hkr.symm c) i)
        ((permSplitEquiv d k hk (I, α, β)) j) j =
      (∏ a : Fin k, u a (I.1 (α a))) * (∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
    intro α β
    rw [← Equiv.prod_comp (finSumFinEquiv.trans (Fin.castOrderIso hkr).toEquiv)]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [Equiv.trans_apply, finSumFinEquiv_apply_left, RelIso.coe_fn_toEquiv,
        permSplitEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
      rw [Fin.castOrderIso_apply, Equiv.Perm.mul_apply, permAppend_apply_left]
      have hcast : Fin.cast hkr.symm (Fin.cast hkr (Fin.castAdd (d - k) (α a))) =
          Fin.castAdd (d - k) (α a) := Fin.ext rfl
      have hcast0 : Fin.cast hkr.symm (Fin.cast hkr (Fin.castAdd (d - k) a)) =
          Fin.castAdd (d - k) a := Fin.ext rfl
      have hconcat : concatPerm d k hk I (Fin.cast hkr (Fin.castAdd (d - k) (α a))) =
          I.1 (α a) := by
        simp only [concatPerm, Equiv.ofBijective_apply, hcast, Fin.append_left]
      rw [hconcat, hcast0, Fin.append_left]
    · refine Finset.prod_congr rfl fun b _ => ?_
      dsimp only [Equiv.trans_apply, finSumFinEquiv_apply_right, RelIso.coe_fn_toEquiv,
        permSplitEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
      rw [Fin.castOrderIso_apply, Equiv.Perm.mul_apply, permAppend_apply_right]
      have hcast : Fin.cast hkr.symm (Fin.cast hkr (Fin.natAdd k (β b))) =
          Fin.natAdd k (β b) := Fin.ext rfl
      have hcast0 : Fin.cast hkr.symm (Fin.cast hkr (Fin.natAdd k b)) =
          Fin.natAdd k b := Fin.ext rfl
      have hconcat : concatPerm d k hk I (Fin.cast hkr (Fin.natAdd k (β b))) =
          (complIndex d k I).1 (β b) := by
        simp only [concatPerm, Equiv.ofBijective_apply, hcast, Fin.append_right]
      rw [hconcat, hcast0, Fin.append_right]
  have hsign_split : ∀ α : Equiv.Perm (Fin k), ∀ β : Equiv.Perm (Fin (d - k)),
      (Equiv.Perm.sign (permSplitEquiv d k hk (I, α, β)) •
        ∏ j : Fin d, (Matrix.of fun i c => Fin.append u w (Fin.cast hkr.symm c) i)
          ((permSplitEquiv d k hk (I, α, β)) j) j) =
      ((complSign d k hk I : R) * ((Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a)))) *
        ((Equiv.Perm.sign β : R) * ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
    intro α β
    rw [Units.smul_def, zsmul_eq_mul, hprod_split]
    have hsign : (Equiv.Perm.sign (permSplitEquiv d k hk (I, α, β)) : R) =
        (complSign d k hk I : R) * (Equiv.Perm.sign α : R) * (Equiv.Perm.sign β : R) := by
      simp only [permSplitEquiv, Equiv.coe_fn_mk, map_mul, sign_permAppend, complSign]
      push_cast
      ring
    rw [hsign]
    ring
  calc (complSign d k hk I : R) * wedgeVec u I * wedgeVec w (complIndex d k I)
      = (complSign d k hk I : R) *
          (∑ α : Equiv.Perm (Fin k), (Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a))) *
          (∑ β : Equiv.Perm (Fin (d - k)),
            (Equiv.Perm.sign β : R) * ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
        unfold wedgeVec
        rw [Matrix.det_apply, Matrix.det_apply]
        have hsumα : (∑ α : Equiv.Perm (Fin k), Equiv.Perm.sign α •
              ∏ a : Fin k, (Matrix.of fun a b => u b (I.1 a)) (α a) a) =
            ∑ α : Equiv.Perm (Fin k),
              (Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a)) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
          rfl
        have hsumβ : (∑ β : Equiv.Perm (Fin (d - k)), Equiv.Perm.sign β •
              ∏ b : Fin (d - k), (Matrix.of fun a b => w b ((complIndex d k I).1 a)) (β b) b) =
            ∑ β : Equiv.Perm (Fin (d - k)),
              (Equiv.Perm.sign β : R) * ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b)) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
          rfl
        rw [hsumα, hsumβ]
    _ = ∑ α : Equiv.Perm (Fin k), ∑ β : Equiv.Perm (Fin (d - k)),
          ((complSign d k hk I : R) * ((Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a)))) *
          ((Equiv.Perm.sign β : R) *
            ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        exact (hsign_split α β).symm

/-- The distinguished complementary index `{k, ..., d-1}` in `MultiIndex d (d - k)`. -/
def compPrefixIndex (d k : ℕ) (hk : k ≤ d) : MultiIndex d (d - k) :=
  ⟨fun b => Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k b),
    fun _ _ hab => Nat.add_lt_add_left hab k⟩

/-- Left exterior multiplication `x ↦ x ∧ p` as a `ℚ`-linear map `ℚ^d →ₗ[ℚ] Λ^(k+1) ℚ^d`. -/
def wedgeLeftMap {d k : ℕ} (p : MultiIndex d k → ℚ) :
    (Fin d → ℚ) →ₗ[ℚ] (MultiIndex d (k + 1) → ℚ) where
  toFun x K := ∑ a : Fin (k + 1), (-1 : ℚ) ^ (a : ℕ) * x (K.1 a) *
    p ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩
  map_add' x y := by
    ext K
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  map_smul' c x := by
    ext K
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

/-- The subspace `{ x ∈ ℚ^d : x ∧ p = 0 }`. -/
def recoveredSubspaceFromPlucker {d k : ℕ} (p : MultiIndex d k → ℚ) :
    Submodule ℚ (Fin d → ℚ) :=
  LinearMap.ker (wedgeLeftMap p)

theorem recoveredSubspaceFromPlucker_ne_top {d k : ℕ} (hk : k < d)
    (p : MultiIndex d k → ℚ) (hp : p ≠ 0) :
    recoveredSubspaceFromPlucker p ≠ ⊤ := by
  have hex : ∃ I : MultiIndex d k, p I ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (funext hall)
  rcases hex with ⟨I, hI⟩
  have hcard : (Finset.univ.image I.1).card < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin, Finset.card_fin]
    exact hk
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let s : Finset (Fin d) := insert i₀ (Finset.univ.image I.1)
  have hs : s.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hi₀, Finset.card_image_of_injective _ I.2.injective,
      Finset.card_fin]
  let K : MultiIndex d (k + 1) :=
    ⟨fun a => (s.orderIsoOfFin hs a).1, fun _ _ hab => (s.orderIsoOfFin hs).strictMono hab⟩
  have hi₀_mem : i₀ ∈ s := Finset.mem_insert_self i₀ _
  let a₀ : Fin (k + 1) := (s.orderIsoOfFin hs).symm ⟨i₀, hi₀_mem⟩
  have ha₀ : K.1 a₀ = i₀ :=
    congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨i₀, hi₀_mem⟩)
  have hsucc : (⟨K.1 ∘ a₀.succAbove, K.2.comp a₀.strictMono_succAbove⟩ : MultiIndex d k) = I := by
    refine Subtype.ext (StrictMono.range_inj_of_wellFoundedLT (K.2.comp a₀.strictMono_succAbove) I.2 |>.mp ?_)
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨b, rfl⟩
      have hmem : K.1 (a₀.succAbove b) ∈ s := (s.orderIsoOfFin hs (a₀.succAbove b)).2
      have hne : K.1 (a₀.succAbove b) ≠ i₀ := by
        rw [← ha₀]
        exact K.2.injective.ne (a₀.succAbove_ne b)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact absurd h1 hne
      · simpa [Finset.mem_image] using h2
    · rintro ⟨b, rfl⟩
      have hmem : I.1 b ∈ s :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      let c := (s.orderIsoOfFin hs).symm ⟨I.1 b, hmem⟩
      have hc : K.1 c = I.1 b :=
        congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨I.1 b, hmem⟩)
      have hne : c ≠ a₀ := by
        intro hca
        apply hi₀
        have : I.1 b = i₀ := by rw [← hc, hca, ha₀]
        exact this ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, by rw [hj, hc]⟩
  intro htop
  have hmem : (Pi.single i₀ (1 : ℚ) : Fin d → ℚ) ∈ recoveredSubspaceFromPlucker p := by
    rw [htop]
    trivial
  rw [recoveredSubspaceFromPlucker, LinearMap.mem_ker] at hmem
  have hval := congrFun hmem K
  simp only [wedgeLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
  have hzero : ∀ a : Fin (k + 1), a ≠ a₀ →
      (-1 : ℚ) ^ (a : ℕ) * (Pi.single i₀ (1 : ℚ) : Fin d → ℚ) (K.1 a) *
        p ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩ = 0 := by
    intro a ha
    have hne : K.1 a ≠ i₀ := by
      rw [← ha₀]
      exact K.2.injective.ne ha
    rw [Pi.single_eq_of_ne hne, mul_zero, zero_mul]
  rw [Finset.sum_eq_single a₀ (fun a _ ha => hzero a ha)
    (fun h => absurd (Finset.mem_univ _) h)] at hval
  simp only [ha₀, Pi.single_eq_same, mul_one, hsucc] at hval
  have hpow : (-1 : ℚ) ^ (a₀ : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hpow hI hval

theorem prefix_le_recoveredSubspaceFromPlucker {d k : ℕ} (u : Fin k → (Fin d → ℚ)) (b : Fin k) :
    u b ∈ recoveredSubspaceFromPlucker (wedgeVec u) := by
  rw [recoveredSubspaceFromPlucker, LinearMap.mem_ker]
  ext K
  simp only [wedgeLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun i j => Fin.cases (u b) u j (K.1 i)
  have hdet_exp : M.det = ∑ a : Fin (k + 1), (-1 : ℚ) ^ (a : ℕ) * u b (K.1 a) *
      wedgeVec u ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩ := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 : M a 0 = u b (K.1 a) := by simp [M]
    have hsub : (M.submatrix a.succAbove Fin.succ).det =
        wedgeVec u ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩ := by
      unfold wedgeVec
      congr 1
    rw [h0, hsub]
  have hdet_zero : M.det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero b).symm fun i => by simp [M]
  rw [← hdet_exp, hdet_zero]

/-- The Plücker vector `p(w) ∈ Λ^k ℚ^d` dual to a normal vector `w ∈ Λ^(d-k) ℚ^d`. -/
noncomputable def pluckerOfNormal {d k : ℕ} (hk : k ≤ d) (w : MultiIndex d (d - k) → ℚ) :
    MultiIndex d k → ℚ :=
  fun I => (complSign d k hk I : ℚ) * w (complIndex d k I)

lemma wedgePairing_pluckerOfNormal {d k : ℕ} (hk : k ≤ d)
    (w q : MultiIndex d (d - k) → ℚ) :
    wedgePairing hk (pluckerOfNormal hk w) q = ∑ J : MultiIndex d (d - k), w J * q J := by
  unfold wedgePairing pluckerOfNormal
  rw [← Equiv.sum_comp (complEquiv d k hk).symm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ : (complEquiv d k hk).symm J ∈ Finset.univ := Finset.mem_univ _
  have hcomp : complIndex d k ((complEquiv d k hk).symm J) = J :=
    (complEquiv d k hk).apply_symm_apply J
  simp only [complEquiv] at hcomp ⊢
  rw [hcomp]
  have hsq : (complSign d k hk ((complEquiv d k hk).symm J) : ℚ) *
      (complSign d k hk ((complEquiv d k hk).symm J) : ℚ) = 1 := by
    exact_mod_cast complSign_sq d k hk _
  calc (complSign d k hk ((complEquiv d k hk).symm J) : ℚ) *
        ((complSign d k hk ((complEquiv d k hk).symm J) : ℚ) * w J) * q J
      = ((complSign d k hk ((complEquiv d k hk).symm J) : ℚ) *
          (complSign d k hk ((complEquiv d k hk).symm J) : ℚ)) * (w J * q J) := by ring
    _ = w J * q J := by rw [hsq, one_mul]

/-- The height-free recovery map from a nonzero normal vector `w ∈ (Λ^(d-k) ℚ^d)^*`
to a proper subspace of `ℚ^d`. -/
noncomputable def recoveredSubspaceFromNormal {d k : ℕ} (hk : k ≤ d)
    (w : MultiIndex d (d - k) → ℚ) : Submodule ℚ (Fin d → ℚ) :=
  recoveredSubspaceFromPlucker (pluckerOfNormal hk w)

theorem recoveredSubspaceFromNormal_ne_top {d k : ℕ} (hk : k < d)
    (w : MultiIndex d (d - k) → ℚ) (hw : w ≠ 0) :
    recoveredSubspaceFromNormal hk.le w ≠ ⊤ := by
  refine recoveredSubspaceFromPlucker_ne_top hk _ ?_
  intro h0
  apply hw
  ext J
  have hI := congrFun h0 ((complEquiv d k hk.le).symm J)
  simp only [pluckerOfNormal, Pi.zero_apply] at hI
  have hcomp : complIndex d k ((complEquiv d k hk.le).symm J) = J :=
    (complEquiv d k hk.le).apply_symm_apply J
  rw [hcomp] at hI
  have hsign : (complSign d k hk.le ((complEquiv d k hk.le).symm J) : ℚ) ≠ 0 := by
    intro hs
    have hsq := complSign_sq d k hk.le ((complEquiv d k hk.le).symm J)
    have hsqQ : (complSign d k hk.le ((complEquiv d k hk.le).symm J) : ℚ) *
        (complSign d k hk.le ((complEquiv d k hk.le).symm J) : ℚ) = 1 := by exact_mod_cast hsq
    rw [hs, zero_mul] at hsqQ
    norm_num at hsqQ
  exact (mul_eq_zero.mp hI).resolve_left hsign

/-- **Height-free recovery theorem (normal-vector form)**:
if `h_0, ..., h_{d-1}` is a basis of `ℚ^d` and the `C(d,k) - 1` complementary `(d-k)`-wedges
`h_{j_1} ∧ ... ∧ h_{j_{d-k}}` (`J ≠ {k, ..., d-1}`) lie in `ker w` (`w ≠ 0`), then
`span(h_0, ..., h_{k-1}) ≤ recoveredSubspaceFromNormal hk.le w`. -/
theorem prefix_le_recoveredSubspaceFromNormal {d k : ℕ} (hk : k < d)
    (w : MultiIndex d (d - k) → ℚ) (hw : w ≠ 0)
    (h : Fin d → (Fin d → ℚ)) (hdet : (Matrix.of fun i j => h j i).det ≠ 0)
    (hker : ∀ J : MultiIndex d (d - k), J ≠ compPrefixIndex d k hk.le →
      ∑ I : MultiIndex d (d - k), w I * wedgeVec (fun b => h (J.1 b)) I = 0) :
    Submodule.span ℚ (Set.range fun a : Fin k =>
      h (Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a))) ≤
    recoveredSubspaceFromNormal hk.le w := by
  let h_pref : Fin k → (Fin d → ℚ) :=
    fun a => h (Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a))
  let H : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => h j i
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet
  have hcomp_unit : IsUnit (compoundMatrix (d - k) H).det :=
    compoundMatrix_isUnit_det (d - k) H hH_unit
  let hinv : Invertible (compoundMatrix (d - k) H) :=
    Matrix.invertibleOfIsUnitDet (compoundMatrix (d - k) H) hcomp_unit
  let Hcomp_inv : Matrix (MultiIndex d (d - k)) (MultiIndex d (d - k)) ℚ := hinv.invOf
  have hHcomp_inv : compoundMatrix (d - k) H * Hcomp_inv = 1 :=
    @mul_invOf_self _ _ _ (compoundMatrix (d - k) H) hinv
  let e : MultiIndex d (d - k) → (MultiIndex d (d - k) → ℚ) :=
    fun J => wedgeVec (fun b => h (J.1 b))
  have he_mulVec : ∀ J : MultiIndex d (d - k),
      e J = Matrix.mulVec (compoundMatrix (d - k) H) (Pi.single J 1) := by
    intro J
    have hstd : wedgeVec (fun b (i : Fin d) => if i = J.1 b then (1 : ℚ) else 0) =
        Pi.single J (1 : ℚ) := by
      ext K
      by_cases hKJ : K = J
      · subst hKJ
        simp only [wedgeVec, Pi.single_eq_same]
        have h1 : (Matrix.of fun a b => if K.1 a = K.1 b then (1 : ℚ) else 0) = 1 := by
          ext a b
          simp [Matrix.one_apply, K.2.injective.eq_iff]
        rw [h1, Matrix.det_one]
      · simp only [wedgeVec, Pi.single_eq_of_ne hKJ]
        have hne : ∃ a : Fin (d - k), K.1 a ∉ Set.range J.1 := by
          by_contra hall
          push Not at hall
          have hcard_eq : (Finset.univ.image K.1).card = (Finset.univ.image J.1).card := by
            rw [Finset.card_image_of_injective _ K.2.injective,
              Finset.card_image_of_injective _ J.2.injective]
          have hfin_sub : Finset.univ.image K.1 ⊆ Finset.univ.image J.1 := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases hall a with ⟨b, hb⟩
            exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
          have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
          have hrange : Set.range K.1 = Set.range J.1 := by
            ext x
            simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
          exact hKJ (Subtype.ext (StrictMono.range_inj_of_wellFoundedLT K.2 J.2 |>.mp hrange))
        rcases hne with ⟨a, ha⟩
        refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
        simp only [Matrix.of_apply]
        rw [ite_eq_right]
        intro heq
        exact ha ⟨b, heq.symm⟩
    have hcol : ∀ b : Fin (d - k),
        h (J.1 b) = Matrix.mulVec H (fun i => if i = J.1 b then (1 : ℚ) else 0) := by
      intro b
      ext i
      simp [H, Matrix.mulVec, dotProduct]
    calc e J = wedgeVec (fun b => Matrix.mulVec H (fun i => if i = J.1 b then 1 else 0)) := by
          unfold e; congr 1; funext b; exact hcol b
      _ = Matrix.mulVec (compoundMatrix (d - k) H)
            (wedgeVec (fun b i => if i = J.1 b then 1 else 0)) :=
          compoundMatrix_mulVec_wedgeVec H (fun b i => if i = J.1 b then (1 : ℚ) else 0)
      _ = Matrix.mulVec (compoundMatrix (d - k) H) (Pi.single J 1) := by rw [hstd]
  let J₀ := compPrefixIndex d k hk.le
  have hpair_ne : ∀ J : MultiIndex d (d - k), J ≠ J₀ →
      wedgePairing hk.le (wedgeVec h_pref) (e J) = 0 := by
    intro J hJ
    rw [wedgePairing_wedgeVec]
    have hhit : ∃ b : Fin (d - k), ∃ a : Fin k,
        J.1 b = Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a) := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image J.1 ⊆ Finset.univ.image J₀.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
        rcases fin_add_cases (Fin.cast (Nat.add_sub_of_le hk.le).symm (J.1 b)) with
          ⟨a, ha⟩ | ⟨c, hc⟩
        · exfalso
          apply hall b a
          have : J.1 b = Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a) := by
            rw [← ha]; simp
          exact this
        · refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
          have : J.1 b = Fin.cast (Nat.add_sub_of_le hk.le) (Fin.natAdd k c) := by
            rw [← hc]; simp
          exact this.symm
      have hcard_eq : (Finset.univ.image J.1).card = (Finset.univ.image J₀.1).card := by
        rw [Finset.card_image_of_injective _ J.2.injective,
          Finset.card_image_of_injective _ J₀.2.injective]
      have hfin_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hrange : Set.range J.1 = Set.range J₀.1 := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
      exact hJ (Subtype.ext (StrictMono.range_inj_of_wellFoundedLT J.2 J₀.2 |>.mp hrange))
    rcases hhit with ⟨b, a, hab⟩
    let j₁ : Fin d := Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a)
    let j₂ : Fin d := Fin.cast (Nat.add_sub_of_le hk.le) (Fin.natAdd k b)
    have hj_ne : j₁ ≠ j₂ := by
      intro heq
      have hval : (Fin.castAdd (d - k) a).val = (Fin.natAdd k b).val :=
        congrArg Fin.val ((Fin.cast_injective (Nat.add_sub_of_le hk.le)) heq)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    refine Matrix.det_zero_of_column_eq hj_ne fun i => ?_
    simp [j₁, j₂, h_pref, hab]
  have hpair_eq : wedgePairing hk.le (wedgeVec h_pref) (e J₀) = H.det := by
    rw [wedgePairing_wedgeVec]
    congr 1
    ext i j
    simp only [Matrix.of_apply, H, h_pref, J₀, compPrefixIndex]
    rcases fin_add_cases (Fin.cast (Nat.add_sub_of_le hk.le).symm j) with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [ha, Fin.append_left]
      have hj : Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a) = j := by
        rw [← ha]; simp
      rw [hj]
    · rw [hb, Fin.append_right]
      have hj : Fin.cast (Nat.add_sub_of_le hk.le) (Fin.natAdd k b) = j := by
        rw [← hb]; simp
      rw [hj]
  have hspan_top : ∀ q : MultiIndex d (d - k) → ℚ,
      ∃ c : MultiIndex d (d - k) → ℚ, q = ∑ J : MultiIndex d (d - k), c J • e J := by
    intro q
    let y := Matrix.mulVec Hcomp_inv q
    refine ⟨y, ?_⟩
    have hy : q = Matrix.mulVec (compoundMatrix (d - k) H) y := by
      simp [y, Matrix.mulVec_mulVec, hHcomp_inv]
    rw [hy]
    have hy_sum : y = ∑ J : MultiIndex d (d - k), y J • Pi.single J (1 : ℚ) := by
      ext K
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy_sum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Matrix.mulVec_smul, ← he_mulVec J]
  have hprop_all : ∀ q : MultiIndex d (d - k) → ℚ,
      H.det * wedgePairing hk.le (pluckerOfNormal hk.le w) q =
        (∑ I, w I * e J₀ I) * wedgePairing hk.le (wedgeVec h_pref) q := by
    intro q
    obtain ⟨c, rfl⟩ := hspan_top q
    have hL : wedgePairing hk.le (pluckerOfNormal hk.le w) (∑ J, c J • e J) =
        c J₀ * ∑ I, w I * e J₀ I := by
      rw [wedgePairing_pluckerOfNormal]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero : ∀ J : MultiIndex d (d - k), J ≠ J₀ →
          ∑ I : MultiIndex d (d - k), w I * (c J * e J I) = 0 := by
        intro J hJ
        calc ∑ I, w I * (c J * e J I)
            = c J * ∑ I, w I * e J I := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by ring
          _ = c J * 0 := by rw [hker J hJ]
          _ = 0 := mul_zero _
      rw [Finset.sum_eq_single J₀ (fun J _ hJ => hzero J hJ)
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hR : wedgePairing hk.le (wedgeVec h_pref) (∑ J, c J • e J) = c J₀ * H.det := by
      have hbil : ∀ J, wedgePairing hk.le (wedgeVec h_pref) (c J • e J) =
          c J * wedgePairing hk.le (wedgeVec h_pref) (e J) := by
        intro J
        unfold wedgePairing
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      have hlin : wedgePairing hk.le (wedgeVec h_pref) (∑ J, c J • e J) =
          ∑ J, c J * wedgePairing hk.le (wedgeVec h_pref) (e J) := by
        unfold wedgePairing
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring
      rw [hlin, Finset.sum_eq_single J₀
        (fun J _ hJ => by rw [hpair_ne J hJ, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hpair_eq]
    rw [hL, hR]
    ring
  have hcw_ne : ∑ I, w I * e J₀ I ≠ 0 := by
    intro h0
    have hzero : ∀ q, H.det * wedgePairing hk.le (pluckerOfNormal hk.le w) q = 0 := by
      intro q
      rw [hprop_all q, h0, zero_mul]
    apply hw
    ext J
    have hq := hzero (Pi.single J 1)
    rw [wedgePairing_pluckerOfNormal] at hq
    have hsum : ∑ I, w I * (Pi.single J (1 : ℚ) : MultiIndex d (d - k) → ℚ) I = w J := by
      rw [Finset.sum_eq_single J (fun I _ hI => by rw [Pi.single_eq_of_ne hI, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [hsum] at hq
    exact (mul_eq_zero.mp hq).resolve_left hdet
  let α : ℚ := (∑ I, w I * e J₀ I) / H.det
  have hα_ne : α ≠ 0 := div_ne_zero hcw_ne hdet
  have hp_eq : pluckerOfNormal hk.le w = α • wedgeVec h_pref := by
    ext I
    let q : MultiIndex d (d - k) → ℚ := Pi.single (complIndex d k I) (1 : ℚ)
    have hq := hprop_all q
    have hL : wedgePairing hk.le (pluckerOfNormal hk.le w) q =
        (complSign d k hk.le I : ℚ) * pluckerOfNormal hk.le w I := by
      unfold wedgePairing
      rw [Finset.sum_eq_single I]
      · simp [q]
      · intro I' _ hI'
        have hne : complIndex d k I' ≠ complIndex d k I :=
          fun h => hI' (complIndex_injective d k h)
        simp [q, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : wedgePairing hk.le (wedgeVec h_pref) q =
        (complSign d k hk.le I : ℚ) * wedgeVec h_pref I := by
      unfold wedgePairing
      rw [Finset.sum_eq_single I]
      · simp [q]
      · intro I' _ hI'
        have hne : complIndex d k I' ≠ complIndex d k I :=
          fun h => hI' (complIndex_injective d k h)
        simp [q, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at hq
    have hsign : (complSign d k hk.le I : ℚ) ≠ 0 := by
      intro hs
      have hsq : (complSign d k hk.le I : ℚ) * (complSign d k hk.le I : ℚ) = 1 := by
        exact_mod_cast complSign_sq d k hk.le I
      rw [hs, zero_mul] at hsq
      norm_num at hsq
    have hq2 : H.det * pluckerOfNormal hk.le w I = (∑ I', w I' * e J₀ I') * wedgeVec h_pref I := by
      apply mul_left_cancel₀ hsign
      linarith
    simp only [Pi.smul_apply, smul_eq_mul, α]
    rw [div_mul_eq_mul_div, eq_div_iff hdet]
    linarith
  have hsub_eq : recoveredSubspaceFromNormal hk.le w =
      recoveredSubspaceFromPlucker (wedgeVec h_pref) := by
    unfold recoveredSubspaceFromNormal recoveredSubspaceFromPlucker
    rw [hp_eq]
    ext x
    simp only [LinearMap.mem_ker]
    have hsmul : wedgeLeftMap (α • wedgeVec h_pref) x = α • wedgeLeftMap (wedgeVec h_pref) x := by
      ext K
      simp only [wedgeLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsmul, smul_eq_zero_iff_right hα_ne]
  rw [hsub_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact prefix_le_recoveredSubspaceFromPlucker h_pref a

/-- **Height-free recovery map from a hyperplane**:
for any proper subspace `H ⊂neq Λ^(d-k) ℚ^d`, there exists a proper subspace `W ⊂neq ℚ^d`
depending solely on `H` such that for any basis `h_0, ..., h_{d-1}` of `ℚ^d` whose
`C(d,k) - 1` complementary `(d-k)`-wedges lie in `H`, `span(h_0, ..., h_{k-1}) ≤ W`. -/
theorem hyperplane_recovery {d k : ℕ} (hk : k < d)
    (H : Submodule ℚ (MultiIndex d (d - k) → ℚ)) (hH : H ≠ ⊤) :
    ∃ W : Submodule ℚ (Fin d → ℚ), W ≠ ⊤ ∧
      ∀ (h : Fin d → (Fin d → ℚ)), (Matrix.of fun i j => h j i).det ≠ 0 →
        (∀ J : MultiIndex d (d - k), J ≠ compPrefixIndex d k hk.le →
          wedgeVec (fun b => h (J.1 b)) ∈ H) →
        Submodule.span ℚ (Set.range fun a : Fin k =>
          h (Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a))) ≤ W := by
  have hne_mem : ∃ v : MultiIndex d (d - k) → ℚ, v ∉ H := by
    by_contra hall
    push Not at hall
    exact hH (Submodule.eq_top_iff'.mpr hall)
  rcases hne_mem with ⟨v₀, hv₀⟩
  have : Nontrivial ((MultiIndex d (d - k) → ℚ) ⧸ H) :=
    Submodule.Quotient.nontrivial_iff.mpr hH
  let B := Module.Basis.ofVectorSpace ℚ ((MultiIndex d (d - k) → ℚ) ⧸ H)
  have hB_ne : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ((MultiIndex d (d - k) → ℚ) ⧸ H)) :=
    by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have hsub : Subsingleton ((MultiIndex d (d - k) → ℚ) ⧸ H) := by
      refine ⟨fun x y => ?_⟩
      apply B.repr.injective
      ext i
      exact (IsEmpty.false i).elim
    exact false_of_nontrivial_of_subsingleton ((MultiIndex d (d - k) → ℚ) ⧸ H)
  obtain ⟨i₀⟩ := hB_ne
  let ψ : ((MultiIndex d (d - k) → ℚ) ⧸ H) →ₗ[ℚ] ℚ := B.coord i₀
  let φ : (MultiIndex d (d - k) → ℚ) →ₗ[ℚ] ℚ := ψ.comp H.mkQ
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : ψ (B i₀) = 0 := by
      obtain ⟨x, hx⟩ := H.mkQ_surjective (B i₀)
      have := congrFun (congrArg DFunLike.coe h0) x
      simpa [φ, hx] using this
    have h2 : ψ (B i₀) = 1 := by
      simp [ψ, B.coord_apply, B.repr_self]
    rw [h1] at h2
    norm_num at h2
  have hφ_ker : H ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    change ψ (H.mkQ x) = 0
    have h0 : H.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hx
    rw [h0, map_zero]
  let w : MultiIndex d (d - k) → ℚ := fun I => φ (Pi.single I 1)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hφ_ne
    apply LinearMap.ext
    intro x
    have hx : x = ∑ I : MultiIndex d (d - k), x I • Pi.single I (1 : ℚ) := by
      ext J; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [map_smul]
    have hI := congrFun h0 I
    simp only [w, Pi.zero_apply] at hI
    rw [hI, smul_zero]
  refine ⟨recoveredSubspaceFromNormal hk.le w, recoveredSubspaceFromNormal_ne_top hk w hw_ne, ?_⟩
  intro h hdet hmem
  refine prefix_le_recoveredSubspaceFromNormal hk w hw_ne h hdet fun J hJ => ?_
  have hkerJ : φ (wedgeVec (fun b => h (J.1 b))) = 0 := hφ_ker (hmem J hJ)
  have hvec : wedgeVec (fun b => h (J.1 b)) =
      ∑ I : MultiIndex d (d - k), wedgeVec (fun b => h (J.1 b)) I • Pi.single I (1 : ℚ) := by
    ext K; simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum] at hkerJ
  simpa [w, mul_comm] using hkerJ

end HyperplaneRecovery

end Erdos1062
