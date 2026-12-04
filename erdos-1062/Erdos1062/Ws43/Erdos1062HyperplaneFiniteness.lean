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
public import Erdos1062.Ws43.Erdos1062Subspace
public import Erdos1062.Ws43.Erdos1062AuxPoly
public import Erdos1062.Ws43.Erdos1062Dichotomy
public import Erdos1062.Ws43.Erdos1062Roth
public import Erdos1062.Ws43.Erdos1062Hyperplane

/-!
# Hyperplane Finiteness for the Three-Place Subspace Theorem

This module proves `hyperplane_finiteness`: for `n ≥ 2`, `A ∈ GL_n(ℚ)`, and three-place
exponents `cInf, c2, c3 : Fin n → ℝ` with `c2, c3 ≤ 0` and `∑ (cInf + c2 + c3) < 0`,
all hyperplanes `span_ℚ(y₀, …, y_{n-2})` spanned by `(n - 1)` linearly independent integer
solutions to `|(A (y b))_i| ≤ C * exp(cInf i * q)`, `|y b i|_2 ≤ C * exp(c2 i * q)`,
`|y b i|_3 ≤ C * exp(c3 i * q)` belong to a finite family of proper `ℚ`-subspaces.
-/

@[expose] public section


namespace Erdos1062Hyperplane

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Erdos1062

section FiniteNormalCover

/-- Linear functional `x ↦ ∑ i, (w i : ℚ) * x i` on `Fin n → ℚ`. -/
private def dotLinear {n : ℕ} (w : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i : Fin n, (w i : ℚ) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma dotLinear_ker_ne_top {n : ℕ} (w : Fin n → ℤ) (hw : w ≠ 0) :
    LinearMap.ker (dotLinear w) ≠ ⊤ := by
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  intro htop
  have hmem : (Pi.single i₀ (1 : ℚ) : Fin n → ℚ) ∈ LinearMap.ker (dotLinear w) := by
    rw [htop]
    trivial
  rw [LinearMap.mem_ker] at hmem
  simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmem
  exact hi₀ (Int.cast_eq_zero.mp hmem)

private lemma span_eq_ker_dotLinear {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → ℤ))
    (hli : LinearIndependent ℚ (fun b i => (y b i : ℚ)))
    (w : Fin n → ℤ) (hw : w ≠ 0)
    (horth : ∀ b, ∑ i : Fin n, w i * y b i = 0) :
    Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) =
      LinearMap.ker (dotLinear w) := by
  let H := Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ)))
  let K := LinearMap.ker (dotLinear w)
  have hHK : H ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : ((∑ i : Fin n, w i * y b i : ℤ) : ℚ) = 0 := by
      rw [horth b, Int.cast_zero]
    simpa only [Int.cast_sum, Int.cast_mul] using h0
  have hK_ne : K ≠ ⊤ := dotLinear_ker_ne_top w hw
  have hK_fin : Module.finrank ℚ K < n := by
    have hlt : Module.finrank ℚ K < Module.finrank ℚ (Fin n → ℚ) :=
      Submodule.finrank_lt hK_ne
    simpa [Module.finrank_fin_fun] using hlt
  have hH_fin : Module.finrank ℚ H = n - 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle : Module.finrank ℚ H ≤ Module.finrank ℚ K := Submodule.finrank_mono hHK
  have hfin_eq : Module.finrank ℚ H = Module.finrank ℚ K := by omega
  exact Submodule.eq_of_le_of_finrank_eq hHK hfin_eq

/-- Finite family of hyperplanes with primitive normal vector bounded by `B`. -/
private lemma exists_finset_bounded_normal {n : ℕ} (hn : 2 ≤ n) (B : ℕ) :
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
        ∀ (w : Fin n → ℤ), w ≠ 0 →
          (∀ i, (w i).natAbs ≤ B) →
          (∀ b, ∑ i, w i * y b i = 0) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S := by
  let box : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun w => w ≠ 0)
  refine ⟨box.image (fun w => LinearMap.ker (dotLinear w)), ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨w, hw_mem, rfl⟩
    have hw_ne : w ≠ 0 := (Finset.mem_filter.mp hw_mem).2
    exact dotLinear_ker_ne_top w hw_ne
  · intro y hli w hw_ne hw_le horth
    rw [span_eq_ker_dotLinear hn y hli w hw_ne horth]
    refine Finset.mem_image_of_mem _ ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Icc.mpr ?_, hw_ne⟩
    have hi : (w i).natAbs ≤ B := hw_le i
    have hiZ : |(w i : ℤ)| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hi
    exact abs_le.mp hiZ

/-- Finite family of hyperplanes spanned by solutions with `0 ≤ q ≤ Q₁`. -/
private lemma exists_finset_bounded_q {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf : Fin n → ℝ) (C : ℝ) (hC : 1 ≤ C) (Q₁ : ℝ) (_hQ₁ : 0 ≤ Q₁) :
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → q ≤ Q₁ →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S := by
  classical
  let Ainv : Matrix (Fin n) (Fin n) ℚ := A⁻¹
  have hAAinv : Ainv * A = 1 := Matrix.nonsing_inv_mul A hA
  let cMax : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => |cInf i|)
  have hcMax_nn : 0 ≤ cMax := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i => |cInf i|) (Finset.mem_univ ⟨0, by omega⟩))
  let M_Ainv : ℝ := ∑ i : Fin n, ∑ j : Fin n, |(Ainv i j : ℝ)|
  let Breal : ℝ := M_Ainv * C * Real.exp (cMax * Q₁)
  let B : ℕ := Nat.ceil (max 0 Breal)
  let box : Finset (Fin (n - 1) → (Fin n → ℤ)) :=
    (Fintype.piFinset fun _ : Fin (n - 1) =>
      Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun y => LinearIndependent ℚ (fun b i => (y b i : ℚ)))
  refine ⟨box.image (fun y => Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ)))),
    ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨y, hy_mem, rfl⟩
    have hli := (Finset.mem_filter.mp hy_mem).2
    intro htop
    have hfin := finrank_span_eq_card hli
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hfin
    omega
  · intro q hq0 hq1 y hli hy_inf
    refine Finset.mem_image_of_mem _ ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun b => Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, hli⟩
    have hy_le : |(y b j : ℝ)| ≤ Breal := by
      have hvec :
          (y b j : ℚ) = ∑ i : Fin n, Ainv j i * (∑ k : Fin n, A i k * (y b k : ℚ)) := by
        have h1 := congr_fun (congrArg (fun M => M.mulVec (fun k => (y b k : ℚ))) hAAinv) j
        rw [Matrix.one_mulVec] at h1
        simp only [Matrix.mulVec, dotProduct] at h1
        calc (y b j : ℚ) = ∑ k : Fin n, (Ainv * A) j k * (y b k : ℚ) := h1.symm
          _ = ∑ i : Fin n, Ainv j i * ∑ k : Fin n, A i k * (y b k : ℚ) := by
              simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      have hvecR : (y b j : ℝ) =
          ∑ i : Fin n, (Ainv j i : ℝ) * (∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ)) := by
        have := congrArg (Rat.cast : ℚ → ℝ) hvec
        simpa using this
      rw [hvecR]
      have htri : |∑ i : Fin n, (Ainv j i : ℝ) * (∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ))| ≤
          ∑ i : Fin n, |(Ainv j i : ℝ)| * |∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
      refine htri.trans ?_
      have hterm : ∀ i : Fin n,
          |(Ainv j i : ℝ)| * |∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ)| ≤
            |(Ainv j i : ℝ)| * (C * Real.exp (cMax * Q₁)) := by
        intro i
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hy_inf b i).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        have hc : cInf i ≤ cMax := le_trans (le_abs_self _)
          (Finset.le_sup' (fun l => |cInf l|) (Finset.mem_univ i))
        calc cInf i * q ≤ cMax * q := mul_le_mul_of_nonneg_right hc hq0
          _ ≤ cMax * Q₁ := mul_le_mul_of_nonneg_left hq1 hcMax_nn
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      rw [← Finset.sum_mul]
      have hsum_le : (∑ i : Fin n, |(Ainv j i : ℝ)|) ≤ M_Ainv :=
        Finset.single_le_sum (f := fun j' : Fin n => ∑ i : Fin n, |(Ainv j' i : ℝ)|)
          (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      exact (mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (zero_le_one.trans hC)
        (Real.exp_pos (cMax * Q₁)).le)).trans_eq (by dsimp only [Breal]; ring)
    have hB : |(y b j : ℝ)| ≤ (B : ℝ) := hy_le.trans ((le_max_right 0 Breal).trans (Nat.le_ceil _))
    have hBZ : |(y b j : ℤ)| ≤ (B : ℤ) := by exact_mod_cast hB
    exact abs_le.mp hBZ

end FiniteNormalCover

section IntegralMatrixBridge

/-- Extract a positive common denominator `D_A` and integer matrix `A_int = D_A * A`. -/
private lemma exists_int_matrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det) :
    ∃ (D_A : ℕ) (A_int : Matrix (Fin n) (Fin n) ℤ),
      0 < D_A ∧ (∀ i j, (A_int i j : ℚ) = (D_A : ℚ) * A i j) ∧ A_int.det ≠ 0 := by
  let D_A : ℕ := ∏ i : Fin n, ∏ j : Fin n, (A i j).den
  have hD_pos : 0 < D_A := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (A _ _).pos
  let A_int : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (A i j * (D_A : ℚ)).num
  have hA_eq : ∀ i j, (A_int i j : ℚ) = (D_A : ℚ) * A i j := by
    intro i j
    have hdvd : (A i j).den ∣ D_A := by
      have h1 : (A i j).den ∣ ∏ j' : Fin n, (A i j').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact h1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rcases hdvd with ⟨k, hk⟩
    have hq : A i j * (D_A : ℚ) = ((A i j).num * (k : ℤ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (A i j), hk]
      push_cast
      have hden0 : ((A i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A i j).den_nz
      field_simp
    have hnum : (A i j * (D_A : ℚ)).num = (A i j).num * (k : ℤ) := by
      rw [hq]
      norm_cast
    simp only [A_int, Matrix.of_apply, hnum]
    push_cast
    have hq' : A i j * (D_A : ℚ) = ((A i j).num : ℚ) * (k : ℚ) := by simpa using hq
    rw [← hq', mul_comm]
  have hdet_ne : A_int.det ≠ 0 := by
    intro h0
    have hq0 : ((A_int.det : ℤ) : ℚ) = 0 := by simp [h0]
    have hmap : (A_int.map (Int.castRingHom ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix A_int).det = 0
      rw [← RingHom.map_det]
      simp [h0]
    have hmat : A_int.map (Int.castRingHom ℚ) = (D_A : ℚ) • A := by
      ext i j
      simp [hA_eq i j]
    rw [hmat, Matrix.det_smul, Fintype.card_fin] at hmap
    have hD_ne : (D_A : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_pos.ne')
    rcases mul_eq_zero.mp hmap with hD | hAdet
    · exact hD_ne hD
    · exact hA.ne_zero hAdet
  exact ⟨D_A, A_int, hD_pos, hA_eq, hdet_ne⟩

/-- Linear substitution `X (h, j) ↦ ∑ i, C (M j i) *
  X (h, i)` on `MvPolynomial (Fin m × Fin n) ℤ`. -/
private noncomputable def linSubst {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin m × Fin n) ℤ →+* MvPolynomial (Fin m × Fin n) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun p =>
    ∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)

private lemma linSubst_C {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    linSubst M (MvPolynomial.C c : MvPolynomial (Fin m × Fin n) ℤ) = MvPolynomial.C c := by
  simp [linSubst]

private lemma linSubst_X {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin m × Fin n) :
    linSubst M (MvPolynomial.X p : MvPolynomial (Fin m × Fin n) ℤ) =
      ∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i) := by
  simp [linSubst]

private lemma linSubst_comp_hom {m n : ℕ} (A_int B_int : Matrix (Fin n) (Fin n) ℤ)
    (hBA : B_int * A_int = A_int.det • (1 : Matrix (Fin n) (Fin n) ℤ))
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hHom : IsMultiHomogeneous r P) :
    linSubst A_int (linSubst B_int P) =
      MvPolynomial.C (A_int.det ^ (∑ h : Fin m, r h)) * P := by
  have hvar : ∀ p : Fin m × Fin n,
      linSubst A_int (linSubst B_int (MvPolynomial.X p)) =
        MvPolynomial.C A_int.det * MvPolynomial.X p := by
    intro ⟨h, j⟩
    rw [linSubst_X, map_sum]
    simp_rw [map_mul, linSubst_C, linSubst_X]
    calc ∑ i : Fin n, MvPolynomial.C (B_int j i) *
            ∑ k : Fin n, MvPolynomial.C (A_int i k) * MvPolynomial.X (h, k)
        = ∑ i : Fin n, ∑ k : Fin n,
            (MvPolynomial.C (B_int j i) * MvPolynomial.C (A_int i k)) *
              MvPolynomial.X (h, k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ k : Fin n, MvPolynomial.C (∑ i : Fin n, B_int j i * A_int i k) *
            MvPolynomial.X (h, k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [← MvPolynomial.C_mul, ← Finset.sum_mul, ← map_sum]
      _ = ∑ k : Fin n, MvPolynomial.C ((B_int * A_int) j k) * MvPolynomial.X (h, k) := rfl
      _ = ∑ k : Fin n, MvPolynomial.C (if j = k then A_int.det else 0) *
            MvPolynomial.X (h, k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hBA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      _ = MvPolynomial.C A_int.det * MvPolynomial.X (h, j) := by
          simp [ite_mul, zero_mul]
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, linSubst_C, linSubst_C]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
  simp_rw [map_pow, hvar, mul_pow, Finset.prod_mul_distrib]
  have hpow : (∏ p : Fin m × Fin n,
        (MvPolynomial.C A_int.det : MvPolynomial (Fin m × Fin n) ℤ) ^ α p) =
      MvPolynomial.C (A_int.det ^ (∑ h : Fin m, r h)) := by
    simp_rw [← map_pow]
    rw [← map_prod]
    rw [Finset.prod_pow_eq_pow_sum (M := ℤ) Finset.univ]
    congr 2
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ => hHom α hα h
  rw [hpow, ← map_pow]
  ring

private lemma linSubst_multiHomogeneous {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hHom : IsMultiHomogeneous r P) :
    IsMultiHomogeneous r (linSubst M P) := by
  have hbase : ∀ (α : Fin m × Fin n →₀ ℕ), (∀ h, ∑ i, α (h, i) = r h) →
      IsMultiHomogeneous r (linSubst M (MvPolynomial.monomial α 1)) := by
    intro α hα
    rw [MvPolynomial.monomial_eq, map_mul, linSubst_C, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp_rw [map_pow, linSubst_X]
    have hprod_hom : ∀ (s : Finset (Fin m × Fin n)) (f : Fin m × Fin n → ℕ),
        IsMultiHomogeneous (fun h => ∑ i : Fin n, if (h, i) ∈ s then f (h, i) else 0)
          (∏ p ∈ s, (∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ^ f p) := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        intro e he h
        simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at he
        subst he
        simp
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have hp_hom : IsMultiHomogeneous (fun h => if h = p.1 then f p else 0)
            ((∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ^ f p) := by
          have hlin : IsMultiHomogeneous (fun h => if h = p.1 then 1 else 0)
              (∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) := by
            intro e he h
            rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨i, _, hi⟩
            have hi' : e ∈ (MvPolynomial.monomial (Finsupp.single (p.1, i) 1) (M p.2 i)).support :=
              by simpa [MvPolynomial.monomial_eq] using hi
            have he_eq : e = Finsupp.single (p.1, i) 1 :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi')
            subst he_eq
            by_cases hh : h = p.1
            · subst hh; simp [Finsupp.single_apply]
            · simp [hh]
          clear hHom
          induction (f p) with
          | zero =>
            intro e he h
            simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at he
            subst he; simp
          | succ k ihk =>
            rw [pow_succ]
            intro e he h
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
            simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
            rw [ihk e₁ he₁ h, hlin e₂ he₂ h]
            dsimp only
            split_ifs <;> omega
        intro e he h
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        rw [hp_hom e₁ he₁ h, ih e₂ he₂ h]
        have hsum_ins : (∑ i : Fin n, if (h, i) ∈ insert p s then f (h, i) else 0) =
            (if h = p.1 then f p else 0) + ∑ i : Fin n, if (h, i) ∈ s then f (h, i) else 0 := by
          by_cases hh : h = p.1
          · subst hh
            rw [ite_eq_left rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.2)]
            have h1 : (if (p.1, p.2) ∈ insert p s then f (p.1, p.2) else 0) = f p := by simp
            have h2 : (if (p.1, p.2) ∈ s then f (p.1, p.2) else 0) = 0 := by simp [hps]
            rw [h1]
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2), h2, zero_add]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : (p.1, i) ≠ p := fun heq => (Finset.mem_erase.mp hi).1 (congrArg Prod.snd heq)
            simp [hne]
          · rw [ite_eq_right hh, zero_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : (h, i) ≠ p := fun heq => hh (congrArg Prod.fst heq)
            simp [hne]
        exact hsum_ins.symm
    have hfull := hprod_hom Finset.univ α
    intro e he h
    rw [hfull e he h]
    simpa using hα h
  intro e he h
  rw [P.as_sum, map_sum] at he
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨α, hα, heα⟩
  have hmon : linSubst M (MvPolynomial.monomial α (P.coeff α)) =
      MvPolynomial.C (P.coeff α) * linSubst M (MvPolynomial.monomial α 1) := by
    conv_lhs => rw [← mul_one (P.coeff α), ← MvPolynomial.C_mul_monomial]
    rw [map_mul, linSubst_C]
  rw [hmon] at heα
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ heα) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  have he₁0 : e₁ = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at he₁
    exact he₁ rfl
  subst he₁0
  simp only [zero_add]
  exact hbase α (hHom α hα) e₂ he₂ h

private lemma polyL1Norm_pos_iff {σ : Type*} (f : MvPolynomial σ ℤ) :
    0 < polyL1Norm f ↔ f ≠ 0 := by
  constructor
  · intro h hf; simp [hf, polyL1Norm] at h
  · intro hf
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hf
    have h1 : 0 < (f.coeff e).natAbs :=
      Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp he)
    unfold polyL1Norm
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun α => (f.coeff α).natAbs)
      (fun _ _ => Nat.zero_le _) he)

private lemma polyL1Norm_mul_le {σ : Type*} [DecidableEq σ] (f g : MvPolynomial σ ℤ) :
    polyL1Norm (f * g) ≤ polyL1Norm f * polyL1Norm g := by
  classical
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have h1 : ∀ e₁ ∈ f.support,
      polyL1Norm (MvPolynomial.monomial e₁ (f.coeff e₁) *
          ∑ e₂ ∈ g.support, MvPolynomial.monomial e₂ (g.coeff e₂)) ≤
        (f.coeff e₁).natAbs * polyL1Norm g := by
    intro e₁ _
    rw [Finset.mul_sum]
    refine (polyL1Norm_sum_le _ _).trans ?_
    have h2 : ∀ e₂ ∈ g.support,
        polyL1Norm (MvPolynomial.monomial e₁ (f.coeff e₁) *
            MvPolynomial.monomial e₂ (g.coeff e₂)) ≤
          (f.coeff e₁).natAbs * (g.coeff e₂).natAbs := by
      intro e₂ _
      rw [MvPolynomial.monomial_mul_monomial]
      exact (polyL1Norm_monomial _ _).le.trans (Int.natAbs_mul _ _).le
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    exact le_rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact le_rfl

private lemma polyL1Norm_pow_le {σ : Type*} [DecidableEq σ] (f : MvPolynomial σ ℤ) (k : ℕ) :
    polyL1Norm (f ^ k) ≤ (polyL1Norm f) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, polyL1Norm]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma polyL1Norm_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (polyL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma polyL1Norm_linSubst_monomial_le {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin m → ℕ) (α : Fin m × Fin n →₀ ℕ) (hα : ∀ h, ∑ i, α (h, i) = r h) :
    let C_M : ℕ := max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (M j i).natAbs)
    polyL1Norm (linSubst M (MvPolynomial.monomial α 1)) ≤ C_M ^ (∑ h : Fin m, r h) := by
  intro C_M
  rw [MvPolynomial.monomial_eq, map_mul, linSubst_C, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  simp_rw [map_pow, linSubst_X]
  have hprod_le : ∀ (s : Finset (Fin m × Fin n)),
      polyL1Norm (∏ p ∈ s,
        (∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ^ α p) ≤
        ∏ p ∈ s, C_M ^ α p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [polyL1Norm]
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      refine (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ih)
      refine (polyL1Norm_pow_le _ _).trans (Nat.pow_le_pow_left ?_ _)
      refine (polyL1Norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin n,
          polyL1Norm (MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ≤ (M p.2 i).natAbs := by
        intro i
        rw [MvPolynomial.C_mul_X_eq_monomial]
        by_cases h0 : M p.2 i = 0
        · simp [h0, polyL1Norm]
        · simp [polyL1Norm, MvPolynomial.support_monomial, h0]
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      exact le_trans (Finset.le_sup (f := fun j : Fin n => ∑ i : Fin n, (M j i).natAbs)
        (Finset.mem_univ p.2)) (le_max_right 1 _)
  refine (hprod_le Finset.univ).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_prod_type]
  have hsum : (∑ h : Fin m, ∑ i : Fin n, α (h, i)) = ∑ h : Fin m, r h :=
    Finset.sum_congr rfl fun h _ => hα h
  rw [hsum]

private lemma polyL1Norm_linSubst_le {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hHom : IsMultiHomogeneous r P) :
    let C_M : ℕ := max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (M j i).natAbs)
    polyL1Norm (linSubst M P) ≤ polyL1Norm P * C_M ^ (∑ h : Fin m, r h) := by
  intro C_M
  conv_lhs => rw [P.as_sum, map_sum]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have hterm : ∀ α ∈ P.support,
      polyL1Norm (linSubst M (MvPolynomial.monomial α (P.coeff α))) ≤
        (P.coeff α).natAbs * C_M ^ (∑ h : Fin m, r h) := by
    intro α hα
    rw [← mul_one (P.coeff α), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
    have hsmul : linSubst M (P.coeff α • MvPolynomial.monomial α 1) =
        P.coeff α • linSubst M (MvPolynomial.monomial α 1) := by
      simp [Algebra.smul_def]
    rw [hsmul, polyL1Norm_smul]
    simpa only [smul_eq_mul, mul_one] using
      Nat.mul_le_mul_left _ (polyL1Norm_linSubst_monomial_le M r α (hHom α hα))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end IntegralMatrixBridge

section ThreePlaceBounds

private lemma padicNorm_sum_le' {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ s, (padicNorm p (f x) : ℝ) ≤ M) :
    (padicNorm p (∑ x ∈ s, f x) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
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

/-- Formal linear substitution `X (h, i) ↦ ∑ b, y h b i * T (h, b)` into
`MvPolynomial (Fin m × Fin (n - 1)) ℤ`. -/
private noncomputable def hyperplaneSubst {m n : ℕ}
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) :
    MvPolynomial (Fin m × Fin n) ℤ →+* MvPolynomial (Fin m × Fin (n - 1)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
    ∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)

private def MvPadicBound (p : ℕ) [Fact p.Prime] {σ : Type*}
    (M : ℝ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ β : σ →₀ ℕ, (padicNorm p ((f.coeff β : ℤ) : ℚ) : ℝ) ≤ M

private lemma mvPadicBound_zero (p : ℕ) [Fact p.Prime] {σ : Type*} {M : ℝ} (hM : 0 ≤ M) :
    MvPadicBound p M (0 : MvPolynomial σ ℤ) := by
  intro β
  simpa using hM

private lemma mvPadicBound_add (p : ℕ) [Fact p.Prime] {σ : Type*} {M₁ M₂ : ℝ}
    {f₁ f₂ : MvPolynomial σ ℤ} (h₁ : MvPadicBound p M₁ f₁) (h₂ : MvPadicBound p M₂ f₂) :
    MvPadicBound p (max M₁ M₂) (f₁ + f₂) := by
  intro β
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  have hna : (padicNorm p (((f₁.coeff β : ℤ) : ℚ) + ((f₂.coeff β : ℤ) : ℚ)) : ℝ) ≤
      max (padicNorm p ((f₁.coeff β : ℤ) : ℚ) : ℝ)
        (padicNorm p ((f₂.coeff β : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast (padicNorm.nonarchimedean (p := p) :
      padicNorm p (((f₁.coeff β : ℤ) : ℚ) + ((f₂.coeff β : ℤ) : ℚ)) ≤ _)
  exact hna.trans (max_le_max (h₁ β) (h₂ β))

private lemma mvPadicBound_mul (p : ℕ) [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {f₁ f₂ : MvPolynomial σ ℤ} (h₁ : MvPadicBound p M₁ f₁) (h₂ : MvPadicBound p M₂ f₂) :
    MvPadicBound p (M₁ * M₂) (f₁ * f₂) := by
  intro β
  rw [MvPolynomial.coeff_mul, Int.cast_sum]
  refine padicNorm_sum_le' p _ _ (M₁ * M₂) (mul_nonneg hM₁ hM₂)
    fun x _ => ?_
  rw [Int.cast_mul, padicNorm.mul, Rat.cast_mul]
  exact mul_le_mul (h₁ x.1) (h₂ x.2) (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) hM₁

private lemma mvPadicBound_one (p : ℕ) [Fact p.Prime] {σ : Type*} [DecidableEq σ] :
    MvPadicBound p 1 (1 : MvPolynomial σ ℤ) := by
  intro β
  by_cases hβ : β = 0
  · subst hβ; simp
  · simp [MvPolynomial.coeff_one, Ne.symm hβ]

private lemma mvPadicBound_pow (p : ℕ) [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    {M : ℝ} (hM : 0 ≤ M) {f : MvPolynomial σ ℤ} (h : MvPadicBound p M f) (e : ℕ) :
    MvPadicBound p (M ^ e) (f ^ e) := by
  induction e with
  | zero => simpa using mvPadicBound_one p
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mvPadicBound_mul p (pow_nonneg hM e) hM ih h

private lemma mvPadicBound_C_mul_monomial (p : ℕ) [Fact p.Prime] {σ : Type*}
    {M : ℝ} {c : ℤ} {f : MvPolynomial σ ℤ} (h : MvPadicBound p M f) :
    MvPadicBound p M (MvPolynomial.C c * f) := by
  intro β
  rw [MvPolynomial.coeff_C_mul, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
  have hc : (padicNorm p (c : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int c
  calc (padicNorm p (c : ℚ) : ℝ) * (padicNorm p ((f.coeff β : ℤ) : ℚ) : ℝ)
      ≤ 1 * M := mul_le_mul hc (h β) (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) zero_le_one
    _ = M := one_mul _

private lemma mvPadicBound_sum (p : ℕ) [Fact p.Prime] {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, MvPadicBound p M (f i)) :
    MvPadicBound p M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPadicBound_zero p hM
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h1 := mvPadicBound_add p (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    simpa [max_self] using h1

private lemma padicNorm_coeff_hyperplaneSubst_mvHasseDeriv_le (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (P : MvPolynomial (Fin m × Fin n) ℤ)
    (i₀ : Fin m → Fin n) (j : Fin m → ℕ)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (cp : Fin n → ℝ) (q : Fin m → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hy_p : ∀ h b i, (padicNorm p (y h b i : ℚ) : ℝ) ≤ C * Real.exp (cp i * q h))
    (M_sup : ℝ) (hM_nn : 0 ≤ M_sup)
    (hM_le : ∀ α ∈ P.support,
      (∏ h : Fin m, ∏ i : Fin n,
        (C * Real.exp (cp i * q h)) ^ (α (h, i) - (if i = i₀ h then j h else 0))) ≤ M_sup)
    (β : Fin m × Fin (n - 1) →₀ ℕ) :
    (padicNorm p (((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) P)).coeff β : ℤ) : ℚ) : ℝ) ≤
      M_sup := by
  classical
  set D := mvHasseDeriv (pureIndex i₀ j) P
  have hlin : ∀ u : Fin m × Fin n,
      MvPadicBound p (C * Real.exp (cp u.2 * q u.1))
        (∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)) := by
    intro u
    refine mvPadicBound_sum p Finset.univ _ _ (by positivity) fun b _ => ?_
    intro γ
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hγ
    · simpa using hy_p u.1 b u.2
    · simp only [Int.cast_zero, padicNorm.zero, Rat.cast_zero]
      positivity
  have hD_bound : MvPadicBound p M_sup (hyperplaneSubst y D) := by
    rw [D.as_sum, map_sum]
    refine mvPadicBound_sum p D.support _ M_sup hM_nn fun γ hγ => ?_
    have hC_mul : hyperplaneSubst y (MvPolynomial.C (D.coeff γ) * MvPolynomial.monomial γ 1) =
        MvPolynomial.C (D.coeff γ) * hyperplaneSubst y (MvPolynomial.monomial γ 1) := by
      rw [map_mul]
      exact congrArg (· * _) (MvPolynomial.eval₂Hom_C _ _ _)
    rw [← mul_one (D.coeff γ), ← MvPolynomial.C_mul_monomial, hC_mul]
    refine mvPadicBound_C_mul_monomial p ?_
    have hγ_P : γ + Finsupp.equivFunOnFinite.symm (pureIndex i₀ j) ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, coeff_mvHasseDeriv] at hγ
      exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hγ)
    set α := γ + Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)
    have hγ_eq : ∀ h i, γ (h, i) = α (h, i) - (if i = i₀ h then j h else 0) := by
      intro h i
      have h1 : α (h, i) = γ (h, i) + pureIndex i₀ j (h, i) := by simp [α]
      rw [h1]; simp [pureIndex]
    have hmono_eq : hyperplaneSubst y (MvPolynomial.monomial γ 1) =
        ∏ u : Fin m × Fin n,
          (∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)) ^ γ u := by
      rw [MvPolynomial.monomial_eq, map_mul, hyperplaneSubst, MvPolynomial.eval₂Hom_C, map_one,
        one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [map_pow, MvPolynomial.eval₂Hom_X']
    rw [hmono_eq]
    have hprod_bound : ∀ s : Finset (Fin m × Fin n),
        MvPadicBound p (∏ u ∈ s, (C * Real.exp (cp u.2 * q u.1)) ^ γ u)
          (∏ u ∈ s,
            (∑ b : Fin (n - 1),
              MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)) ^ γ u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using mvPadicBound_one p
      | @insert u s hus ih =>
        rw [Finset.prod_insert hus, Finset.prod_insert hus]
        exact mvPadicBound_mul p (pow_nonneg (by positivity) _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _)
          (mvPadicBound_pow p (by positivity) (hlin u) (γ u)) ih
    have hbound := hprod_bound Finset.univ
    have hM_le : (∏ u : Fin m × Fin n, (C * Real.exp (cp u.2 * q u.1)) ^ γ u) ≤ M_sup := by
      rw [Fintype.prod_prod_type]
      have heq : (∏ h : Fin m, ∏ i : Fin n, (C * Real.exp (cp i * q h)) ^ γ (h, i)) =
          ∏ h : Fin m, ∏ i : Fin n,
            (C * Real.exp (cp i * q h)) ^ (α (h, i) - (if i = i₀ h then j h else 0)) := by
        refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
        rw [hγ_eq h i]
      rw [heq]
      exact hM_le α hγ_P
    intro δ
    exact (hbound δ).trans hM_le
  exact hD_bound β

/-- Shift-and-substitute homomorphism `X (h, k) ↦ (∑ b, y h b k * T_inl (h, b)) +
  δ_{k, i₀ h} * T_inr h`. -/
private noncomputable def shiftHyperplaneSubst {m n : ℕ} (i₀ : Fin m → Fin n)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) :
    MvPolynomial (Fin m × Fin n) ℤ →+*
      MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
    (∑ b : Fin (n - 1),
      MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (Sum.inl (u.1, b))) +
      if u.2 = i₀ u.1 then MvPolynomial.X (Sum.inr u.1) else 0

private lemma coeff_shiftHyperplaneSubst_eq {m n : ℕ} (i₀ : Fin m → Fin n)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) (j : Fin m → ℕ)
    (f : MvPolynomial (Fin m × Fin n) ℤ) (β : Fin m × Fin (n - 1) →₀ ℕ) :
    (shiftHyperplaneSubst i₀ y f).coeff
        (β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr) =
      (hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) f)).coeff β := by
  let splitHom : MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℤ →+*
      MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ) :=
    MvPolynomial.eval₂Hom (RingHom.comp MvPolynomial.C MvPolynomial.C)
      (Sum.elim (fun p => MvPolynomial.C (MvPolynomial.X p)) MvPolynomial.X)
  have hsplit_coeff : ∀ (g : MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℤ),
      g.coeff (β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr) =
        ((splitHom g).coeff (Finsupp.equivFunOnFinite.symm j)).coeff β := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
    | monomial e c =>
      have he_split : splitHom (MvPolynomial.monomial e c) =
          MvPolynomial.C
              (MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
            MvPolynomial.monomial (e.comapDomain Sum.inr Sum.inr_injective.injOn) 1 := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fintype.prod_sum_type]
        simp only [map_pow, splitHom, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
        simp_rw [← map_pow MvPolynomial.C, ← map_prod MvPolynomial.C]
        have h1 : (∏ x : Fin m × Fin (n - 1), MvPolynomial.X x ^ e (Sum.inl x)) *
            MvPolynomial.C c =
            MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c := by
          rw [mul_comm, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [Finsupp.comapDomain_apply]
        have h2 : (∏ x : Fin m, (MvPolynomial.X x :
              MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ)) ^ e (Sum.inr x)) =
            MvPolynomial.monomial (e.comapDomain Sum.inr Sum.inr_injective.injOn) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [Finsupp.comapDomain_apply]
        rw [RingHom.comp_apply, ← mul_assoc, ← map_mul, mul_comm (MvPolynomial.C c), h1, h2]
      rw [he_split, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      have hinj : (e = β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr) ↔
          (e.comapDomain Sum.inr Sum.inr_injective.injOn = Finsupp.equivFunOnFinite.symm j ∧
            e.comapDomain Sum.inl Sum.inl_injective.injOn = β) := by
        constructor
        · intro he
          subst he
          constructor
          · ext h
            have h0 : (Finsupp.mapDomain Sum.inl β) (Sum.inr h) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective, Sum.inr_injective, h0]
          · ext p
            have h0 : (Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm j)) (Sum.inl p) =
                0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective, Sum.inl_injective, h0]
        · rintro ⟨hr, hl⟩
          ext x
          rcases x with p | h
          · have h1 := congrFun (congrArg DFunLike.coe hl) p
            simp only [Finsupp.comapDomain_apply] at h1
            have h0 : (Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm j)) (Sum.inl p) =
                0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.add_apply, h0, h1, Finsupp.mapDomain_apply_of_injective, Sum.inl_injective]
          · have h1 := congrFun (congrArg DFunLike.coe hr) h
            simp only [Finsupp.comapDomain_apply] at h1
            have h0 : (Finsupp.mapDomain Sum.inl β) (Sum.inr h) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.add_apply, h0, h1, Finsupp.mapDomain_apply_of_injective, Sum.inr_injective]
      by_cases he : e = β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr
      · obtain ⟨hr, hl⟩ := hinj.mp he
        rw [ite_eq_left he, ite_eq_left hr, mul_one, MvPolynomial.coeff_monomial, ite_eq_left hl]
      · have hnot : ¬ (e.comapDomain Sum.inr Sum.inr_injective.injOn =
            Finsupp.equivFunOnFinite.symm j ∧
            e.comapDomain Sum.inl Sum.inl_injective.injOn = β) := fun h => he (hinj.mpr h)
        by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn =
          Finsupp.equivFunOnFinite.symm j
        · have hl : e.comapDomain Sum.inl Sum.inl_injective.injOn ≠ β := fun h => hnot ⟨hr, h⟩
          rw [ite_eq_right he, ite_eq_left hr, mul_one, MvPolynomial.coeff_monomial, ite_eq_right hl]
        · rw [ite_eq_right he, ite_eq_right hr, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [hsplit_coeff]
  congr 1
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mvHasseDeriv_add, hf₁, hf₂]
  | monomial α c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul]
    simp only [shiftHyperplaneSubst, hyperplaneSubst, MvPolynomial.eval₂Hom_C,
      splitHom, RingHom.comp_apply, MvPolynomial.coeff_C_mul]
    have hLHS : splitHom (shiftHyperplaneSubst i₀ y
          (∏ u : Fin m × Fin n, MvPolynomial.X u ^ α u)) =
        ∏ h : Fin m, ∏ i : Fin n,
          (MvPolynomial.C (∑ b : Fin (n - 1),
              MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
            if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i) := by
      rw [map_prod, map_prod, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, shiftHyperplaneSubst, MvPolynomial.eval₂Hom_X', map_add]
      congr 1
      congr 1
      · simp only [splitHom, map_sum, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      · split_ifs <;> simp [splitHom]
    have hprod_expand : (∏ h : Fin m, ∏ i : Fin n,
          (MvPolynomial.C (∑ b : Fin (n - 1),
              MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
            if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i)) =
        ∑ g ∈ Fintype.piFinset (fun h => Finset.range (α (h, i₀ h) + 1)),
          (∏ h : Fin m,
            MvPolynomial.C ((((α (h, i₀ h)).choose (g h) : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - g h))) *
            (∏ h : Fin m, MvPolynomial.X h ^ g h) := by
      have hfactor : ∀ h : Fin m, (∏ i : Fin n,
            (MvPolynomial.C (∑ b : Fin (n - 1),
                MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
              if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i)) =
          ∑ k ∈ Finset.range (α (h, i₀ h) + 1),
            MvPolynomial.C ((((α (h, i₀ h)).choose k : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - k)) *
              MvPolynomial.X h ^ k := by
        intro h
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀ h))]
        have h1 : (∏ i ∈ Finset.univ.erase (i₀ h),
            (MvPolynomial.C (∑ b : Fin (n - 1),
                MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
              if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i)) =
            MvPolynomial.C (∏ i ∈ Finset.univ.erase (i₀ h),
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) :=
                by
          rw [map_prod]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ h := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [ite_eq_left rfl, h1, add_comm, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← map_natCast (MvPolynomial.C : MvPolynomial (Fin m × Fin (n - 1)) ℤ →+*
            MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ))]
        simp only [Int.cast_natCast, ← map_pow]
        simp_rw [map_mul]
        ring
      simp_rw [hfactor]
      rw [prod_sum_eq_sum_piFinset]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    dsimp only [shiftHyperplaneSubst] at hLHS
    rw [hLHS, hprod_expand, MvPolynomial.coeff_sum]
    have hcoeff_g : ∀ g : Fin m → ℕ,
        ((∏ h : Fin m,
            MvPolynomial.C ((((α (h, i₀ h)).choose (g h) : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - g h))) *
            (∏ h : Fin m, MvPolynomial.X h ^ g h)).coeff (Finsupp.equivFunOnFinite.symm j) =
          if g = j then
            ∏ h : Fin m, (((α (h, i₀ h)).choose (j h) : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - j h)
          else 0 := by
      intro g
      rw [← map_prod MvPolynomial.C, MvPolynomial.coeff_C_mul]
      have hX_prod : (∏ h : Fin m, (MvPolynomial.X h :
            MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ)) ^ g h) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp
      rw [hX_prod, MvPolynomial.coeff_monomial]
      by_cases h1 : g = j
      · subst h1; simp
      · have h2 : Finsupp.equivFunOnFinite.symm g ≠ Finsupp.equivFunOnFinite.symm j := by
          intro heq; apply h1; ext h; exact congrFun (congrArg DFunLike.coe heq) h
        simp [h1, h2]
    simp_rw [hcoeff_g]
    have hmono1 : (∏ i : Fin m × Fin n, (MvPolynomial.X i : MvPolynomial (Fin m × Fin n) ℤ) ^ α i) =
        MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hderiv_mono : mvHasseDeriv (pureIndex i₀ j) (MvPolynomial.monomial α 1) =
        MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j))
          (∏ u : Fin m × Fin n, ((α u).choose (pureIndex i₀ j u) : ℤ)) := by
      simpa [one_mul] using mvHasseDeriv_monomial (pureIndex i₀ j) α (1 : ℤ)
    rw [hmono1, mvHasseDeriv_C_mul, hderiv_mono, map_mul, MvPolynomial.eval₂Hom_C]
    congr 1
    have hprod_choose : (∏ u : Fin m × Fin n, ((α u).choose (pureIndex i₀ j u) : ℤ)) =
        ∏ h : Fin m, ((α (h, i₀ h)).choose (j h) : ℤ) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀ h))]
      have h1 : (∏ k ∈ Finset.univ.erase (i₀ h),
          ((α (h, k)).choose (pureIndex i₀ j (h, k)) : ℤ)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hne : k ≠ i₀ h := (Finset.mem_erase.mp hk).1
          simp [pureIndex, hne]
      rw [h1, mul_one]; simp [pureIndex]
    have hprod_S : (∏ h : Fin m, ∏ i : Fin n,
          hyperplaneSubst y (MvPolynomial.X (h, i)) ^
            (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) (h, i)) =
        ∏ h : Fin m,
          (∏ i ∈ Finset.univ.erase (i₀ h),
            (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
          (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
            (α (h, i₀ h) - j h) := by
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀ h)), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ h := (Finset.mem_erase.mp hi).1
        simp [pureIndex, hne, hyperplaneSubst]
      · simp [pureIndex, hyperplaneSubst]
    rw [hprod_choose, MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod_eval :
        (MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
          ∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b))
          (∏ i : Fin m × Fin n,
            MvPolynomial.X i ^ (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) i) =
        ∏ h : Fin m, ∏ i : Fin n,
          hyperplaneSubst y (MvPolynomial.X (h, i)) ^
            (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) (h, i) := by
      rw [map_prod, Fintype.prod_prod_type]
      simp [hyperplaneSubst]
    rw [hprod_eval, hprod_S]
    refine congrArg (MvPolynomial.C c * ·) ?_
    by_cases hj_le : ∀ h, j h ≤ α (h, i₀ h)
    · have hj_mem : j ∈ Fintype.piFinset fun h => Finset.range (α (h, i₀ h) + 1) := by
        rw [Fintype.mem_piFinset]; intro h; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hj_le h))
      rw [Finset.sum_eq_single j (fun g _ hne => ite_eq_right hne) (fun habs => absurd hj_mem habs),
        ite_eq_left rfl, map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro h _
      simp [eq_intCast, mul_assoc]
    · push Not at hj_le
      rcases hj_le with ⟨h₀, hh₀⟩
      have hsum0 : (∑ g ∈ Fintype.piFinset fun h => Finset.range (α (h, i₀ h) + 1),
          if g = j then ∏ h : Fin m, (((α (h, i₀ h)).choose (j h) : ℤ) :
              MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
            (∏ i ∈ Finset.univ.erase (i₀ h),
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
            (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
              (α (h, i₀ h) - j h) else 0) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ite_eq_right fun hgj => ?_
        rw [Fintype.mem_piFinset] at hg
        have := Finset.mem_range.mp (hg h₀)
        rw [hgj] at this
        omega
      have hch0 : (∏ h : Fin m, ((α (h, i₀ h)).choose (j h) : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀)
          (by rw [Nat.choose_eq_zero_of_lt hh₀, Nat.cast_zero])
      rw [hsum0, hch0, map_zero, zero_mul]

private def MvPolyDom {σ : Type*} (f : MvPolynomial σ ℤ) (g : MvPolynomial σ ℝ) : Prop :=
  ∀ β : σ →₀ ℕ, |((f.coeff β : ℤ) : ℝ)| ≤ g.coeff β

private lemma mvPolyDom_zero {σ : Type*} : MvPolyDom (0 : MvPolynomial σ ℤ) 0 := by
  intro β; simp

private lemma mvPolyDom_add {σ : Type*} {f₁ f₂ : MvPolynomial σ ℤ} {g₁ g₂ : MvPolynomial σ ℝ}
    (h₁ : MvPolyDom f₁ g₁) (h₂ : MvPolyDom f₂ g₂) : MvPolyDom (f₁ + f₂) (g₁ + g₂) := by
  intro β
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ β) (h₂ β))

private lemma mvPolyDom_mul {σ : Type*} [DecidableEq σ]
    {f₁ f₂ : MvPolynomial σ ℤ} {g₁ g₂ : MvPolynomial σ ℝ}
    (h₁ : MvPolyDom f₁ g₁) (h₂ : MvPolyDom f₂ g₂) : MvPolyDom (f₁ * f₂) (g₁ * g₂) := by
  intro β
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (h₁ x.1) (h₂ x.2) (abs_nonneg _) (le_trans (abs_nonneg _) (h₁ x.1))

private lemma mvPolyDom_one {σ : Type*} [DecidableEq σ] :
    MvPolyDom (1 : MvPolynomial σ ℤ) 1 := by
  intro β
  by_cases hβ : β = 0
  · subst hβ; simp
  · simp [MvPolynomial.coeff_one, Ne.symm hβ]

private lemma mvPolyDom_pow {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ ℤ} {g : MvPolynomial σ ℝ}
    (h : MvPolyDom f g) (e : ℕ) : MvPolyDom (f ^ e) (g ^ e) := by
  induction e with
  | zero => simpa using mvPolyDom_one
  | succ e ih => rw [pow_succ, pow_succ]; exact mvPolyDom_mul ih h

private lemma mvPolyDom_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (g : ι → MvPolynomial σ ℝ)
    (h : ∀ i ∈ s, MvPolyDom (f i) (g i)) :
    MvPolyDom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyDom_zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact mvPolyDom_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma abs_coeff_hyperplaneSubst_mvHasseDeriv_linSubst_le {m n : ℕ}
    (A_int : Matrix (Fin n) (Fin n) ℤ)
    (Q : MvPolynomial (Fin m × Fin n) ℤ)
    (r : Fin m → ℕ) (hHom : IsMultiHomogeneous r Q)
    (i₀ : Fin m → Fin n) (j : Fin m → ℕ)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (cInf : Fin n → ℝ) (q : Fin m → ℝ) (hq : ∀ h, 0 ≤ q h)
    {cAbs K_inf : ℝ} (hcAbs : ∀ i, |cInf i| ≤ cAbs) (hK_nn : 0 ≤ K_inf)
    (hy_inf : ∀ h b i, |((∑ k : Fin n, A_int i k * y h b k : ℤ) : ℝ)| ≤
      (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h))
    (hA_le : ∀ h i, |(A_int i (i₀ h) : ℝ)| ≤ K_inf / 2)
    (M_sup : ℝ) (_hM_nn : 0 ≤ M_sup)
    (hM_le : ∀ γ ∈ Q.support,
      (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h +
        (j h : ℝ) * cAbs * q h)) ≤ M_sup)
    (β : Fin m × Fin (n - 1) →₀ ℕ) :
    |(((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) (linSubst A_int Q))).coeff β : ℤ) : ℝ)| ≤
      (polyL1Norm Q : ℝ) * (∏ h : Fin m, K_inf ^ r h) * M_sup := by
  rw [← coeff_shiftHyperplaneSubst_eq]
  conv_lhs => rw [Q.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let β_full := β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr
  have hterm : ∀ γ ∈ Q.support,
      |(((shiftHyperplaneSubst i₀ y
            (linSubst A_int (MvPolynomial.monomial γ (Q.coeff γ)))).coeff β_full : ℤ) : ℝ)| ≤
        |((Q.coeff γ : ℤ) : ℝ)| * (∏ h : Fin m, K_inf ^ r h) * M_sup := by
    intro γ hγ
    conv_lhs => rw [← mul_one (Q.coeff γ), ← MvPolynomial.C_mul_monomial]
    dsimp only [shiftHyperplaneSubst, linSubst]
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have hmono_eq : shiftHyperplaneSubst i₀ y (linSubst A_int (MvPolynomial.monomial γ 1)) =
        ∏ h : Fin m, ∏ i : Fin n,
          ((∑ b : Fin (n - 1),
              MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
                MvPolynomial.X (Sum.inl (h, b))) +
            MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i) := by
      rw [MvPolynomial.monomial_eq, map_mul, map_mul]
      dsimp only [linSubst, shiftHyperplaneSubst]
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, MvPolynomial.eval₂Hom_X', map_sum]
      simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      have hsum_eq : (∑ k : Fin n, MvPolynomial.C (A_int i k) *
          ((∑ b : Fin (n - 1), MvPolynomial.C (y h b k) * MvPolynomial.X (Sum.inl (h, b))) +
            if k = i₀ h then MvPolynomial.X (Sum.inr h) else 0)) =
          (∑ b : Fin (n - 1),
            MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
              MvPolynomial.X (Sum.inl (h, b))) +
            MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_mul, ← map_sum]
        · simp [mul_ite]
      rw [hsum_eq]
    let g_poly : MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℝ :=
      ∏ h : Fin m, ∏ i : Fin n,
        ((∑ b : Fin (n - 1),
            MvPolynomial.C ((K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) *
              MvPolynomial.X (Sum.inl (h, b))) +
          MvPolynomial.C (K_inf / 2) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i)
    have hdom : MvPolyDom (shiftHyperplaneSubst i₀ y (linSubst A_int (MvPolynomial.monomial γ 1)))
        g_poly := by
      rw [hmono_eq]
      have hgen : ∀ s : Finset (Fin m),
          MvPolyDom
            (∏ h ∈ s, ∏ i : Fin n,
              ((∑ b : Fin (n - 1),
                  MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
                    MvPolynomial.X (Sum.inl (h, b))) +
                MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i))
            (∏ h ∈ s, ∏ i : Fin n,
              ((∑ b : Fin (n - 1),
                  MvPolynomial.C ((K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) *
                    MvPolynomial.X (Sum.inl (h, b))) +
                MvPolynomial.C (K_inf / 2) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using mvPolyDom_one
        | @insert h s hhs ih =>
          rw [Finset.prod_insert hhs, Finset.prod_insert hhs]
          refine mvPolyDom_mul ?_ ih
          have hinner : ∀ t : Finset (Fin n),
              MvPolyDom
                (∏ i ∈ t,
                  ((∑ b : Fin (n - 1),
                      MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
                        MvPolynomial.X (Sum.inl (h, b))) +
                    MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i))
                (∏ i ∈ t,
                  ((∑ b : Fin (n - 1),
                      MvPolynomial.C ((K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) *
                        MvPolynomial.X (Sum.inl (h, b))) +
                    MvPolynomial.C (K_inf / 2) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i)) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simpa using mvPolyDom_one
            | @insert i t hit iht =>
              rw [Finset.prod_insert hit, Finset.prod_insert hit]
              refine mvPolyDom_mul (mvPolyDom_pow ?_ _) iht
              refine mvPolyDom_add (mvPolyDom_sum Finset.univ _ _ fun b _ => ?_) ?_
              · intro δ
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                split_ifs
                · simpa using hy_inf h b i
                · simp
              · intro δ
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                split_ifs
                · simpa using hA_le h i
                · simp
          exact hinner Finset.univ
      exact hgen Finset.univ
    let ev : (Fin m × Fin (n - 1) ⊕ Fin m) → ℝ :=
      Sum.elim (fun _ => 1) (fun h => Real.exp (-cAbs * q h))
    have hev_pos : ∀ x, 0 ≤ ev x := by
      rintro (_ | h)
      · exact zero_le_one
      · exact (Real.exp_pos _).le
    have hcoeff_nn : ∀ δ : (Fin m × Fin (n - 1) ⊕ Fin m) →₀ ℕ, 0 ≤ g_poly.coeff δ :=
      fun δ => le_trans (abs_nonneg _) (hdom δ)
    have heval_ge : g_poly.coeff β_full * (∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h) ≤
        MvPolynomial.eval ev g_poly := by
      rw [g_poly.eval_eq]
      by_cases hmem : β_full ∈ g_poly.support
      · refine le_trans ?_ (Finset.single_le_sum (fun δ _ => mul_nonneg (hcoeff_nn δ)
          (Finset.prod_nonneg fun x _ => pow_nonneg (hev_pos x) _)) hmem)
        have hprod_ev : (∏ x ∈ β_full.support, ev x ^ β_full x) =
            ∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h := by
          change β_full.prod (fun x e => ev x ^ e) = _
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
          have h1 : (∏ x : Fin m × Fin (n - 1), ev (Sum.inl x) ^ β_full (Sum.inl x)) = 1 :=
            Finset.prod_eq_one fun x _ => by simp [ev]
          have h2 : (∏ h : Fin m, ev (Sum.inr h) ^ β_full (Sum.inr h)) =
              ∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h := by
            refine Finset.prod_congr rfl fun h _ => ?_
            have h0 : (Finsupp.mapDomain Sum.inl β) (Sum.inr h) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [β_full, ev, h0, Finsupp.mapDomain_apply_of_injective, Sum.inr_injective]
          rw [h1, one_mul, h2]
        rw [hprod_ev]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
        exact Finset.sum_nonneg fun δ _ =>
          mul_nonneg (hcoeff_nn δ) (Finset.prod_nonneg fun x _ => pow_nonneg (hev_pos x) _)
    have heval_le : MvPolynomial.eval ev g_poly ≤
        (∏ h : Fin m, K_inf ^ r h) *
          (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h)) := by
      have hev_g : MvPolynomial.eval ev g_poly =
          ∏ h : Fin m, ∏ i : Fin n,
            ((((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) +
              (K_inf / 2) * Real.exp (-cAbs * q h)) ^ γ (h, i) := by
        simp only [g_poly, MvPolynomial.eval_prod, MvPolynomial.eval_pow, MvPolynomial.eval_add,
          MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          ev, Sum.elim_inl, Sum.elim_inr, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
        ring
      rw [hev_g, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun h _ => Finset.prod_nonneg fun _ _ => by positivity)
        fun h _ => ?_
      have hfactor_le : ∀ i : Fin n,
          (((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) +
            (K_inf / 2) * Real.exp (-cAbs * q h) ≤ K_inf * Real.exp (cInf i * q h) := by
        intro i
        have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ max 1 (n : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.sub_le n 1
          exact this.trans (le_max_right _ _)
        have hdiv_le : ((n - 1 : ℕ) : ℝ) / (2 * max 1 (n : ℝ)) ≤ 1 / 2 := by
          have hpos : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
        have h1 : ((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) ≤ K_inf / 2 := by
          have hpos : (0 : ℝ) ≤ K_inf := hK_nn
          calc ((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ)))
              = K_inf * (((n - 1 : ℕ) : ℝ) / (2 * max 1 (n : ℝ))) := by ring
            _ ≤ K_inf * (1 / 2) := mul_le_mul_of_nonneg_left hdiv_le hpos
            _ = K_inf / 2 := by ring
        have hexp_le : Real.exp (-cAbs * q h) ≤ Real.exp (cInf i * q h) := by
          apply Real.exp_le_exp.mpr
          have h1' : -cAbs ≤ cInf i := (abs_le.mp (hcAbs i)).1
          exact mul_le_mul_of_nonneg_right h1' (hq h)
        calc (((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) +
              (K_inf / 2) * Real.exp (-cAbs * q h)
            ≤ (K_inf / 2) * Real.exp (cInf i * q h) + (K_inf / 2) * Real.exp (cInf i * q h) :=
              add_le_add (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          _ = K_inf * Real.exp (cInf i * q h) := by ring
      calc ∏ i : Fin n, _ ^ γ (h, i)
          ≤ ∏ i : Fin n, (K_inf * Real.exp (cInf i * q h)) ^ γ (h, i) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
              pow_le_pow_left₀ (by positivity) (hfactor_le i) _
        _ = K_inf ^ (∑ i : Fin n, γ (h, i)) *
              Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h) := by
            simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              ← Real.exp_nat_mul, ← Real.exp_sum]
            congr 2
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = K_inf ^ r h * Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h) := by
            rw [hHom γ hγ h]
    have hcoeff_bound : |(((shiftHyperplaneSubst i₀ y
          (linSubst A_int (MvPolynomial.monomial γ 1))).coeff β_full : ℤ) : ℝ)| ≤
        (∏ h : Fin m, K_inf ^ r h) * M_sup := by
      have hexp_pos : 0 < ∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h :=
        Finset.prod_pos fun _ _ => pow_pos (Real.exp_pos _) _
      have hexp_inv : (∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h)⁻¹ =
          ∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun h _ => ?_
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; ring
      have h2 : g_poly.coeff β_full ≤
          MvPolynomial.eval ev g_poly * (∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h)) := by
        rw [← hexp_inv, le_mul_inv_iff₀ hexp_pos]
        exact heval_ge
      refine (hdom β_full).trans (h2.trans ?_)
      calc MvPolynomial.eval ev g_poly * (∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h))
          ≤ (∏ h : Fin m, K_inf ^ r h) *
              (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h)) *
              (∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h)) :=
            mul_le_mul_of_nonneg_right heval_le (by positivity)
        _ = (∏ h : Fin m, K_inf ^ r h) *
              (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h +
                (j h : ℝ) * cAbs * q h)) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun h _ => (Real.exp_add _ _).symm
        _ ≤ (∏ h : Fin m, K_inf ^ r h) * M_sup :=
            mul_le_mul_of_nonneg_left (hM_le γ hγ) (by positivity)
    calc |((Q.coeff γ : ℤ) : ℝ)| *
          |(((shiftHyperplaneSubst i₀ y (linSubst A_int (MvPolynomial.monomial γ 1))).coeff
              β_full : ℤ) : ℝ)|
        ≤ |((Q.coeff γ : ℤ) : ℝ)| * ((∏ h : Fin m, K_inf ^ r h) * M_sup) :=
          mul_le_mul_of_nonneg_left hcoeff_bound (abs_nonneg _)
      _ = |((Q.coeff γ : ℤ) : ℝ)| * (∏ h : Fin m, K_inf ^ r h) * M_sup := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hL1 : (∑ γ ∈ Q.support, |((Q.coeff γ : ℤ) : ℝ)|) = (polyL1Norm Q : ℝ) := by
    unfold polyL1Norm
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hL1]

end ThreePlaceBounds

section MainTheorem

private lemma real_log_add_one_le_two_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := by
  have hx1 : 1 ≤ x + 1 := by linarith
  have hsq : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - 1 :=
    Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
    conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ x + 1), Real.log_pow]
    push_cast; ring
  linarith

private lemma hyperplane_finiteness_padic_bound {m n : ℕ} (hm_pos : 0 < m)
    (C : ℝ) (hC : 1 ≤ C) (cAbs : ℝ) (δ η : ℝ) (hδ : 0 < δ)
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) (i₀ : Fin m → Fin n)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h) (hr_le0 : ∀ h, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (hQ_tot_eq : Q_tot = ∑ h, (r h : ℝ) * q h)
    (B_23 : Finset (Fin m → Fin n → ℕ)) (hB23_sub : B_23 ⊆ multiMono m n r)
    (hB23_bal : ∀ α' ∈ B_23, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hP_supp : ∀ e ∈ P.support, ∃ α ∈ B_23, e = toMvMonomial α)
    (j : Fin m → ℕ)
    (hj_sum_q_le : (∑ h : Fin m, (j h : ℝ) * cAbs * q h) ≤ 2 * (m : ℝ) * η * cAbs * Q_tot)
    (β : Fin m × Fin (n - 1) →₀ ℕ)
    (p : ℕ) [Fact p.Prime] (cp : Fin n → ℝ)
    (hcp : ∀ i, cp i ≤ 0) (hcp_abs : ∀ i, |cp i| ≤ cAbs)
    (hy_p : ∀ h b i, (padicNorm p (y h b i : ℚ) : ℝ) ≤ C * Real.exp (cp i * q h)) :
    (padicNorm p (((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) P)).coeff β : ℤ) : ℚ) : ℝ) ≤
      C ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) := by
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  refine padicNorm_coeff_hyperplaneSubst_mvHasseDeriv_le p P i₀ j y cp q
    (by linarith) hy_p
    (C ^ (m * r ⟨0, hm_pos⟩) *
      Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
        (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot))
    (by positivity) (fun α hα => ?_) β
  obtain ⟨α', hα', rfl⟩ := hP_supp α hα
  have hC_ge1 : (1 : ℝ) ≤ C := hC
  have hC_prod : (∏ h : Fin m, ∏ i : Fin n,
      C ^ (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) ≤
      C ^ (m * r ⟨0, hm_pos⟩) := by
    have hsum_le : (∑ h : Fin m, ∑ i : Fin n,
        (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) ≤ m * r ⟨0, hm_pos⟩ := by
      calc (∑ h : Fin m, ∑ i : Fin n,
            (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0)))
          ≤ ∑ h : Fin m, ∑ i : Fin n, toMvMonomial α' (h, i) :=
            Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => Nat.sub_le _ _
        _ = ∑ h : Fin m, r h := by
            refine Finset.sum_congr rfl fun h _ => ?_
            simpa [toMvMonomial] using mem_multiMono.mp (hB23_sub hα') h
        _ ≤ ∑ _h : Fin m, r ⟨0, hm_pos⟩ := by
            refine Finset.sum_le_sum fun h _ => ?_
            exact_mod_cast hr_le0 h
        _ = m * r ⟨0, hm_pos⟩ := by simp [Finset.sum_const, smul_eq_mul]
    calc (∏ h : Fin m, ∏ i : Fin n,
          C ^ (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0)))
        = C ^ (∑ h : Fin m, ∑ i : Fin n,
            (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) := by
          simp_rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ C ^ (m * r ⟨0, hm_pos⟩) := pow_le_pow_right₀ hC_ge1 hsum_le
  have hexp_prod : (∏ h : Fin m, ∏ i : Fin n,
      (Real.exp (cp i * q h)) ^
        (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) ≤
      Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
        (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) := by
    simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hterm_le : ∀ h : Fin m, ∀ i : Fin n,
        ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
          (cp i * q h) ≤
          (α' h i : ℝ) * cp i * q h +
            (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0) := by
      intro h i
      have hcpq : cp i * q h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hcp i) (hq_pos h).le
      have hsub_ge : (toMvMonomial α' (h, i) : ℝ) -
            ((if i = i₀ h then j h else 0 : ℕ) : ℝ) ≤
          ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) := by
        rcases le_or_gt (if i = i₀ h then j h else 0) (toMvMonomial α' (h, i))
          with hle | hlt
        · rw [Nat.cast_sub hle]
        · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
          have : ((toMvMonomial α' (h, i) : ℝ)) <
              ((if i = i₀ h then j h else 0 : ℕ) : ℝ) := by
            exact_mod_cast hlt
          linarith
      have h1 : ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
            (cp i * q h) ≤
          ((toMvMonomial α' (h, i) : ℝ) - ((if i = i₀ h then j h else 0 : ℕ) : ℝ)) *
            (cp i * q h) :=
        mul_le_mul_of_nonpos_right hsub_ge hcpq
      have h2 : -((if i = i₀ h then (j h : ℝ) else 0) * (cp i * q h)) ≤
          (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0) := by
        split_ifs
        · have hc : -cp i ≤ cAbs := neg_le.mp (abs_le.mp (hcp_abs i)).1
          have : -((j h : ℝ) * (cp i * q h)) = (j h : ℝ) * (-cp i) * q h := by ring
          nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (j h)),
            (hq_pos h).le]
        · simp
      have hto : toMvMonomial α' (h, i) = α' h i := rfl
      simp only [hto] at h1 ⊢
      split_ifs at h1 h2 ⊢
      · linarith
      · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero] at h1 h2 ⊢
        linarith
    have hsum_bound : (∑ h : Fin m, ∑ i : Fin n,
          ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
            (cp i * q h)) ≤
        (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h) +
          ∑ h : Fin m, (j h : ℝ) * cAbs * q h := by
      calc (∑ h : Fin m, ∑ i : Fin n,
            ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
              (cp i * q h))
          ≤ ∑ h : Fin m, ∑ i : Fin n,
              ((α' h i : ℝ) * cp i * q h +
                (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0)) :=
            Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => hterm_le h i
        _ = (∑ h : Fin m, ∑ i : Fin n, (α' h i : ℝ) * cp i * q h) +
              ∑ h : Fin m, ∑ i : Fin n,
                (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h) +
              ∑ h : Fin m, (j h : ℝ) * cAbs * q h := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun h _ => by simp
    have hbal_i : ∀ i : Fin n,
        (∑ h : Fin m, (α' h i : ℝ) * cp i * q h) ≤
          ((1 / (n : ℝ)) * cp i + δ * cAbs) * Q_tot := by
      intro i
      have hbal := hB23_bal α' hα' i
      have hsum_wt : (∑ h : Fin m, wt h * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) =
          (∑ h : Fin m, (r h : ℝ) * q h * ((α' h i : ℝ) / (r h : ℝ))) / Q_tot -
            1 / (n : ℝ) := by
        have hwt_sum : ∑ h : Fin m, wt h = 1 := by
          dsimp only [wt]
          rw [← Finset.sum_div, ← hQ_tot_eq, div_self hQ_tot_pos.ne']
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt_sum, one_mul]
        dsimp only [wt]
        congr 1
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      change (∑ h : Fin m, wt h * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) |> (|·| ≤ δ)
        at hbal
      rw [hsum_wt] at hbal
      have hlow : (1 / (n : ℝ) - δ) * Q_tot ≤
          ∑ h : Fin m, (r h : ℝ) * q h * ((α' h i : ℝ) / (r h : ℝ)) := by
        have h1 := (abs_le.mp hbal).1
        rw [← le_div_iff₀ hQ_tot_pos]
        linarith
      have heq_sum : (∑ h : Fin m, (r h : ℝ) * q h * ((α' h i : ℝ) / (r h : ℝ))) =
          ∑ h : Fin m, (α' h i : ℝ) * q h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hr_ne : (r h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hr_pos h)).ne'
        field_simp
      rw [heq_sum] at hlow
      have hmul_cp : (∑ h : Fin m, (α' h i : ℝ) * cp i * q h) =
          cp i * ∑ h : Fin m, (α' h i : ℝ) * q h := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      rw [hmul_cp]
      have hcp_mul := mul_le_mul_of_nonpos_left hlow (hcp i)
      have hneg_cp : -cp i ≤ cAbs := neg_le.mp (abs_le.mp (hcp_abs i)).1
      calc cp i * ∑ h : Fin m, (α' h i : ℝ) * q h
          ≤ cp i * ((1 / (n : ℝ) - δ) * Q_tot) := hcp_mul
        _ = (1 / (n : ℝ)) * cp i * Q_tot + (-cp i) * δ * Q_tot := by ring
        _ ≤ (1 / (n : ℝ)) * cp i * Q_tot + cAbs * δ * Q_tot := by
            have : (-cp i) * δ * Q_tot ≤ cAbs * δ * Q_tot :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hneg_cp hδ.le)
                hQ_tot_pos.le
            linarith
        _ = ((1 / (n : ℝ)) * cp i + δ * cAbs) * Q_tot := by ring
    have hsum_i : (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h) ≤
        ((1 / (n : ℝ)) * (∑ i : Fin n, cp i) + (n : ℝ) * δ * cAbs) * Q_tot := by
      calc (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h)
          ≤ ∑ i : Fin n, ((1 / (n : ℝ)) * cp i + δ * cAbs) * Q_tot :=
            Finset.sum_le_sum fun i _ => hbal_i i
        _ = ((1 / (n : ℝ)) * (∑ i : Fin n, cp i) + (n : ℝ) * δ * cAbs) * Q_tot := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith [hsum_bound, hsum_i, hj_sum_q_le]
  calc (∏ h : Fin m, ∏ i : Fin n,
        (C * Real.exp (cp i * q h)) ^
          (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0)))
      = (∏ h : Fin m, ∏ i : Fin n,
          C ^ (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) *
        (∏ h : Fin m, ∏ i : Fin n,
          (Real.exp (cp i * q h)) ^
            (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ ≤ C ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
        mul_le_mul hC_prod hexp_prod (by positivity) (by positivity)

private lemma hyperplane_finiteness_inf_bound {m n : ℕ} (hm_pos : 0 < m) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (cInf : Fin n → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (D_A : ℕ) (A_int B_int : Matrix (Fin n) (Fin n) ℤ)
    (hA_int_eq : ∀ i j : Fin n, (A_int i j : ℚ) = (D_A : ℚ) * A i j)
    (hA_int_det : A_int.det ≠ 0) (hBA_int : B_int * A_int = A_int.det • 1)
    (cAbs : ℝ) (hcInf_abs : ∀ i, |cInf i| ≤ cAbs)
    (δ η : ℝ) (hδ : 0 < δ)
    (A_int_max : ℕ) (hA_max : ∀ p : Fin n × Fin n, (A_int p.1 p.2).natAbs ≤ A_int_max)
    (K_inf : ℝ) (hK_inf_ge1 : 1 ≤ K_inf) (hK_inf_nn : 0 ≤ K_inf)
    (hK_inf_ge : 2 * (n : ℝ) * (D_A : ℝ) * C + 2 * (A_int_max : ℝ) ≤ K_inf)
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (hy_inf : ∀ h b i, |∑ j, (A i j : ℝ) * (y h b j : ℝ)| ≤ C * Real.exp (cInf i * q h))
    (i₀ : Fin m → Fin n)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h) (hr_le0 : ∀ h, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (hQ_tot_eq : Q_tot = ∑ h, (r h : ℝ) * q h)
    (B_Inf : Finset (Fin m → Fin n → ℕ))
    (hBInf_bal : ∀ γ' ∈ B_Inf, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (P : MvPolynomial (Fin m × Fin n) ℤ) (hP_hom : IsMultiHomogeneous r P)
    (hQ_supp : ∀ γ ∈ (linSubst B_int P).support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m)
    (j : Fin m → ℕ)
    (hj_sum_q_le : (∑ h : Fin m, (j h : ℝ) * cAbs * q h) ≤ 2 * (m : ℝ) * η * cAbs * Q_tot)
    (β : Fin m × Fin (n - 1) →₀ ℕ) :
    let Q := linSubst B_int P
    let D := mvHasseDeriv (pureIndex i₀ j) P
    let val : ℤ := (hyperplaneSubst y D).coeff β
    |(val : ℝ)| ≤
      (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) := by
  intro Q D val
  have hQ_hom : IsMultiHomogeneous r Q := linSubst_multiHomogeneous B_int r P hP_hom
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  have hdet_ne : A_int.det ^ (∑ h : Fin m, r h) ≠ 0 := pow_ne_zero _ hA_int_det
  have hdet_ge1 : (1 : ℝ) ≤ |((A_int.det ^ (∑ h : Fin m, r h) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdet_ne
  have hcomp_deriv : MvPolynomial.C (A_int.det ^ (∑ h : Fin m, r h)) * D =
      mvHasseDeriv (pureIndex i₀ j) (linSubst A_int Q) := by
    have hcomp := linSubst_comp_hom A_int B_int hBA_int r P hP_hom
    dsimp only [Q, D]
    rw [hcomp, mvHasseDeriv_C_mul]
  have hval_le : |(val : ℝ)| ≤
      |(↑((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j)
        (linSubst A_int Q))).coeff β) : ℝ)| := by
    calc |(val : ℝ)|
        ≤ |((A_int.det ^ (∑ h : Fin m, r h) : ℤ) : ℝ)| * |(val : ℝ)| :=
          le_mul_of_one_le_left (abs_nonneg _) hdet_ge1
      _ = |((A_int.det ^ (∑ h : Fin m, r h) * val : ℤ) : ℝ)| := by
          push_cast; rw [abs_mul]
      _ = |(↑((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) (linSubst A_int Q))).coeff β) :
          ℝ)| := by
          congr 2
          dsimp only [val, hyperplaneSubst]
          rw [← hcomp_deriv, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.coeff_C_mul]
  have hy_inf_A : ∀ h b i, |((∑ k : Fin n, A_int i k * y h b k : ℤ) : ℝ)| ≤
      (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h) := by
    intro h b i
    have hcast : ((∑ k : Fin n, A_int i k * y h b k : ℤ) : ℝ) =
        (D_A : ℝ) * ∑ k : Fin n, (A i k : ℝ) * (y h b k : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hAeq := hA_int_eq i k
      have hAeqR : (A_int i k : ℝ) = (D_A : ℝ) * (A i k : ℝ) := by exact_mod_cast hAeq
      rw [hAeqR]; ring
    rw [hcast, abs_mul]
    have hDA_nn : |(D_A : ℝ)| = (D_A : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hDA_nn]
    have hK_div : (D_A : ℝ) * C ≤ K_inf / (2 * max 1 (n : ℝ)) := by
      have hmax_eq : max 1 (n : ℝ) = (n : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ n))
      rw [hmax_eq, le_div_iff₀ (by positivity)]
      have hle : 2 * (n : ℝ) * (D_A : ℝ) * C ≤ K_inf :=
        le_trans (le_add_of_nonneg_right (by positivity)) hK_inf_ge
      linarith
    calc (D_A : ℝ) * |∑ k : Fin n, (A i k : ℝ) * (y h b k : ℝ)|
        ≤ (D_A : ℝ) * (C * Real.exp (cInf i * q h)) :=
          mul_le_mul_of_nonneg_left (hy_inf h b i) (Nat.cast_nonneg _)
      _ = ((D_A : ℝ) * C) * Real.exp (cInf i * q h) := by ring
      _ ≤ (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h) :=
          mul_le_mul_of_nonneg_right hK_div (Real.exp_pos _).le
  have hA_le : ∀ h i, |(A_int i (i₀ h) : ℝ)| ≤ K_inf / 2 := by
    intro h i
    have h1 : (A_int i (i₀ h)).natAbs ≤ A_int_max := hA_max (i, i₀ h)
    have h2 : |(A_int i (i₀ h) : ℝ)| ≤ (A_int_max : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    have h3 : 2 * (A_int_max : ℝ) ≤ K_inf :=
      le_trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith [hC]))) hK_inf_ge
    linarith
  let M_inf : ℝ := Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
    (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)
  have hsup_le : ∀ γ ∈ Q.support,
      (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h +
        (j h : ℝ) * cAbs * q h)) ≤ M_inf := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := hQ_supp γ hγ
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum_split : (∑ h : Fin m, ((∑ i : Fin n, (toMvMonomial γ' (h, i) : ℝ) * cInf i) * q h +
          (j h : ℝ) * cAbs * q h)) =
        (∑ i : Fin n, ∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) +
          ∑ h : Fin m, (j h : ℝ) * cAbs * q h := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by
        simp [toMvMonomial]
    rw [hsum_split]
    have hbal_i : ∀ i : Fin n,
        (∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) ≤
          ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot := by
      intro i
      have hbal := hBInf_bal γ' hγ' i
      have hsum_wt : (∑ h : Fin m, wt h * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) =
          (∑ h : Fin m, (r h : ℝ) * q h * ((γ' h i : ℝ) / (r h : ℝ))) / Q_tot - 1 / (n : ℝ) := by
        have hwt_sum : ∑ h : Fin m, wt h = 1 := by
          dsimp only [wt]
          rw [← Finset.sum_div, ← hQ_tot_eq, div_self hQ_tot_pos.ne']
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt_sum, one_mul]
        dsimp only [wt]
        congr 1
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      change (∑ h : Fin m, wt h * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) |> (|·| ≤ δ) at hbal
      rw [hsum_wt] at hbal
      have heq_sum : (∑ h : Fin m, (r h : ℝ) * q h * ((γ' h i : ℝ) / (r h : ℝ))) =
          ∑ h : Fin m, (γ' h i : ℝ) * q h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hr_ne : (r h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hr_pos h)).ne'
        field_simp
      have hlow : (1 / (n : ℝ) - δ) * Q_tot ≤ ∑ h : Fin m, (γ' h i : ℝ) * q h := by
        rw [← heq_sum, ← le_div_iff₀ hQ_tot_pos]
        linarith [(abs_le.mp hbal).1]
      have hhigh : ∑ h : Fin m, (γ' h i : ℝ) * q h ≤ (1 / (n : ℝ) + δ) * Q_tot := by
        rw [← heq_sum, ← div_le_iff₀ hQ_tot_pos]
        linarith [(abs_le.mp hbal).2]
      have hmul_c : (∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) =
          cInf i * ∑ h : Fin m, (γ' h i : ℝ) * q h := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      rw [hmul_c]
      rcases le_or_gt 0 (cInf i) with hc0 | hc0
      · have h1 := mul_le_mul_of_nonneg_left hhigh hc0
        have hc_abs : cInf i ≤ cAbs := le_trans (le_abs_self _) (hcInf_abs i)
        calc cInf i * ∑ h : Fin m, (γ' h i : ℝ) * q h
            ≤ cInf i * ((1 / (n : ℝ) + δ) * Q_tot) := h1
          _ = (1 / (n : ℝ)) * cInf i * Q_tot + cInf i * δ * Q_tot := by ring
          _ ≤ (1 / (n : ℝ)) * cInf i * Q_tot + cAbs * δ * Q_tot := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_abs hδ.le)
                hQ_tot_pos.le
              linarith
          _ = ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot := by ring
      · have h1 := mul_le_mul_of_nonpos_left hlow hc0.le
        have hc_abs : -cInf i ≤ cAbs := neg_le.mp (abs_le.mp (hcInf_abs i)).1
        calc cInf i * ∑ h : Fin m, (γ' h i : ℝ) * q h
            ≤ cInf i * ((1 / (n : ℝ) - δ) * Q_tot) := h1
          _ = (1 / (n : ℝ)) * cInf i * Q_tot + (-cInf i) * δ * Q_tot := by ring
          _ ≤ (1 / (n : ℝ)) * cInf i * Q_tot + cAbs * δ * Q_tot := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_abs hδ.le)
                hQ_tot_pos.le
              linarith
          _ = ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot := by ring
    have hsum_i : (∑ i : Fin n, ∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) ≤
        ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs) * Q_tot := by
      calc (∑ i : Fin n, ∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h)
          ≤ ∑ i : Fin n, ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot :=
            Finset.sum_le_sum fun i _ => hbal_i i
        _ = ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs) * Q_tot := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith [hsum_i, hj_sum_q_le]
  have hcoeff_le := abs_coeff_hyperplaneSubst_mvHasseDeriv_linSubst_le A_int Q r hQ_hom i₀ j y
    cInf q (fun h => (hq_pos h).le) hcInf_abs hK_inf_nn hy_inf_A hA_le
    M_inf (by positivity) hsup_le β
  have hK_prod : (∏ h : Fin m, K_inf ^ r h) ≤ K_inf ^ (m * r ⟨0, hm_pos⟩) := by
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hK_inf_ge1 ?_
    calc ∑ h : Fin m, r h ≤ ∑ _h : Fin m, r ⟨0, hm_pos⟩ :=
          Finset.sum_le_sum fun h _ => by exact_mod_cast hr_le0 h
      _ = m * r ⟨0, hm_pos⟩ := by simp [Finset.sum_const, smul_eq_mul]
  refine hval_le.trans (hcoeff_le.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK_prod (Nat.cast_nonneg _)) (by positivity)

private lemma hyperplane_finiteness_eval {m n : ℕ} (hm_pos : 0 < m) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (cInf c2 c3 : Fin n → ℝ)
    (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (C : ℝ) (hC : 1 ≤ C)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ_eq : ρ = -(∑ i, cInf i + ∑ i, c2 i + ∑ i, c3 i))
    (D_A : ℕ) (A_int B_int : Matrix (Fin n) (Fin n) ℤ)
    (hA_int_eq : ∀ i j : Fin n, (A_int i j : ℚ) = (D_A : ℚ) * A i j)
    (hA_int_det : A_int.det ≠ 0)
    (hBA_int : B_int * A_int = A_int.det • 1)
    (cAbs : ℝ) (hcAbs_nn : 0 ≤ cAbs)
    (hcInf_abs : ∀ i, |cInf i| ≤ cAbs) (hc2_abs : ∀ i, |c2 i| ≤ cAbs)
    (hc3_abs : ∀ i, |c3 i| ≤ cAbs)
    (δ : ℝ) (hδ : 0 < δ) (hδ_eq : δ = ρ / (12 * (n : ℝ) * (n : ℝ) * (cAbs + 1)))
    (η : ℝ) (hη_le : η ≤ ρ / (24 * (n : ℝ) * (m : ℝ) * (cAbs + 1)))
    (C_B : ℕ) (hCB_pos : 1 ≤ C_B)
    (hCB_eq : C_B = max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (B_int j i).natAbs))
    (A_int_max : ℕ) (hA_max : ∀ p : Fin n × Fin n, (A_int p.1 p.2).natAbs ≤ A_int_max)
    (K_inf : ℝ) (hK_inf_ge1 : 1 ≤ K_inf) (hK_inf_nn : 0 ≤ K_inf)
    (hK_inf_ge : 2 * (n : ℝ) * (D_A : ℝ) * C + 2 * (A_int_max : ℝ) ≤ K_inf)
    (C_pre : ℝ) (hC_pre_pos : 0 < C_pre)
    (hC_pre_eq : C_pre = 2 * (m : ℝ) * Real.log (C_B : ℝ) +
      3 * (m : ℝ) * Real.log (C * K_inf) + 4 * (m : ℝ) + 2)
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (hq_Cpre : 8 * (n : ℝ) * C_pre / ρ ≤ q ⟨0, hm_pos⟩)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (hli : ∀ h, LinearIndependent ℚ (fun b i => (y h b i : ℚ)))
    (hy_inf : ∀ h b i, |∑ j, (A i j : ℝ) * (y h b j : ℝ)| ≤ C * Real.exp (cInf i * q h))
    (hy_2 : ∀ h b i, (padicNorm 2 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q h))
    (hy_3 : ∀ h b i, (padicNorm 3 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q h))
    (w : Fin m → Fin n → ℤ) (hw_orth : ∀ h b, ∑ i, w h i * y h b i = 0)
    (i₀ : Fin m → Fin n) (hw_nz : ∀ h, w h (i₀ h) ≠ 0)
    (Q_num : ℝ) (hQ_num_pos : 0 < Q_num)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h)
    (hr_le0 : ∀ h, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (hrq_le : ∀ h, (r h : ℝ) * q h ≤ Q_num)
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (hQ_tot_eq : Q_tot = ∑ h, (r h : ℝ) * q h)
    (hQ_tot_ge : (m : ℝ) * Q_num / 2 ≤ Q_tot)
    (B_23 B_Inf : Finset (Fin m → Fin n → ℕ))
    (hB23_sub : B_23 ⊆ multiMono m n r)
    (hB23_bal : ∀ α' ∈ B_23, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (hBInf_bal : ∀ γ' ∈ B_Inf, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (P : MvPolynomial (Fin m × Fin n) ℤ) (hP0 : P ≠ 0)
    (hP_hom : IsMultiHomogeneous r P)
    (hP_supp : ∀ e ∈ P.support, ∃ α ∈ B_23, e = toMvMonomial α)
    (hQ_supp : ∀ γ ∈ (linSubst B_int P).support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m)
    (hlogP_le : Real.log (polyL1Norm P : ℝ) ≤
      (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ))
    (j : Fin m → ℕ) (hj_sum : (∑ h : Fin m, (j h : ℝ) / (r h : ℝ)) ≤ 2 * (m : ℝ) * η)
    (x_rat : Fin m → Fin n → ℚ) (hx_orth : ∀ h, ∑ i, (w h i : ℚ) * x_rat h i = 0)
    (hx_ne : MvPolynomial.aeval (fun p : Fin m × Fin n => x_rat p.1 p.2)
      (mvHasseDeriv (pureIndex i₀ j) P) ≠ 0) : False := by
  let Q : MvPolynomial (Fin m × Fin n) ℤ := linSubst B_int P
  have hQ_hom : IsMultiHomogeneous r Q :=
    linSubst_multiHomogeneous B_int r P hP_hom
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  let D := mvHasseDeriv (pureIndex i₀ j) P
  let R_poly : MvPolynomial (Fin m × Fin (n - 1)) ℤ := hyperplaneSubst y D
  have hR_ne : R_poly ≠ 0 := by
    have hx_span : ∀ h : Fin m,
        x_rat h ∈ Submodule.span ℚ (Set.range (fun b i => (y h b i : ℚ))) := by
      intro h
      have hker : x_rat h ∈ LinearMap.ker (dotLinear (w h)) := by
        rw [LinearMap.mem_ker]; exact hx_orth h
      have hw_ne : w h ≠ 0 := fun heq => hw_nz h (congr_fun heq (i₀ h))
      rwa [span_eq_ker_dotLinear hn (y h) (hli h) (w h) hw_ne (hw_orth h)]
    have hex_t : ∀ h : Fin m, ∃ t : Fin (n - 1) → ℚ,
        ∀ i : Fin n, x_rat h i = ∑ b : Fin (n - 1), t b * (y h b i : ℚ) := by
      intro h
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hx_span h)
      refine ⟨c, fun i => ?_⟩
      have hci : (∑ b ∈ c.support, (c b • fun i_1 : Fin n => (y h b i_1 : ℚ))) i = x_rat h i :=
        congrFun hc i
      rw [Finset.sum_apply] at hci
      simp only [Pi.smul_apply, smul_eq_mul] at hci
      rw [← hci]
      exact Finset.sum_subset (f := fun b : Fin (n - 1) => c b * (y h b i : ℚ))
        (Finset.subset_univ c.support) fun b _ hb => by
          rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
    choose t ht using hex_t
    have heval_eq : MvPolynomial.aeval (fun p : Fin m × Fin (n - 1) => t p.1 p.2) R_poly =
        MvPolynomial.aeval (fun p : Fin m × Fin n => x_rat p.1 p.2) D := by
      dsimp only [R_poly, hyperplaneSubst]
      induction D using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p u hp =>
        simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, map_sum]
        rw [hp]
        congr 1
        rw [ht u.1 u.2]
        refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
    intro h0
    apply hx_ne
    rw [← heval_eq, h0, map_zero]
  obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hR_ne
  let val : ℤ := R_poly.coeff β
  have hval_ne : val ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  have hprod_ge : 1 ≤ |(val : ℝ)| * (padicNorm 2 (val : ℚ) : ℝ) * (padicNorm 3 (val : ℚ) : ℝ) :=
    int_three_place_prod_ge_one val hval_ne
  have hj_le_all : ∀ h : Fin m, (j h : ℝ) ≤ 2 * (m : ℝ) * η * (r h : ℝ) := by
    intro h
    have h1 : (j h : ℝ) / (r h : ℝ) ≤ ∑ h' : Fin m, (j h' : ℝ) / (r h' : ℝ) :=
      Finset.single_le_sum (f := fun h' : Fin m => (j h' : ℝ) / (r h' : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ h)
    have h2 : (j h : ℝ) / (r h : ℝ) ≤ 2 * (m : ℝ) * η := h1.trans hj_sum
    have hr_posR : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
    rwa [div_le_iff₀ hr_posR] at h2
  have hj_sum_q_le : (∑ h : Fin m, (j h : ℝ) * cAbs * q h) ≤ 2 * (m : ℝ) * η * cAbs * Q_tot := by
    calc (∑ h : Fin m, (j h : ℝ) * cAbs * q h)
        ≤ ∑ h : Fin m, (2 * (m : ℝ) * η * (r h : ℝ)) * cAbs * q h := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hj_le_all h) hcAbs_nn) (hq_pos h).le
      _ = 2 * (m : ℝ) * η * cAbs * Q_tot := by
          rw [hQ_tot_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
  have h2_bound : (padicNorm 2 (val : ℚ) : ℝ) ≤
      C ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
    hyperplane_finiteness_padic_bound hm_pos C hC cAbs δ η hδ q hq_pos y i₀ r hr_pos hr_le0
      Q_tot hQ_tot_pos hQ_tot_eq B_23 hB23_sub hB23_bal P hP_supp j hj_sum_q_le β 2 c2 hc2 hc2_abs
      hy_2
  have h3_bound : (padicNorm 3 (val : ℚ) : ℝ) ≤
      C ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
    hyperplane_finiteness_padic_bound hm_pos C hC cAbs δ η hδ q hq_pos y i₀ r hr_pos hr_le0
      Q_tot hQ_tot_pos hQ_tot_eq B_23 hB23_sub hB23_bal P hP_supp j hj_sum_q_le β 3 c3 hc3 hc3_abs
      hy_3
  have hinf_bound : |(val : ℝ)| ≤
      (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
    hyperplane_finiteness_inf_bound hm_pos hn A cInf C hC D_A A_int B_int hA_int_eq hA_int_det
      hBA_int cAbs hcInf_abs δ η hδ A_int_max hA_max K_inf hK_inf_ge1 hK_inf_nn hK_inf_ge q hq_pos y
      hy_inf i₀ r hr_pos hr_le0 Q_tot hQ_tot_pos hQ_tot_eq B_Inf hBInf_bal P hP_hom hQ_supp j
      hj_sum_q_le β
  have hQ_l1 : (polyL1Norm Q : ℝ) ≤ (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) := by
    have h1 := polyL1Norm_linSubst_le B_int r P hP_hom
    dsimp only at h1
    rw [← hCB_eq] at h1
    have h2 : ((polyL1Norm P * C_B ^ (∑ h : Fin m, r h) : ℕ) : ℝ) ≤
        (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) := by
      push_cast
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hCB_pos) ?_)
        (Nat.cast_nonneg _)
      calc ∑ h : Fin m, r h ≤ ∑ _h : Fin m, r ⟨0, hm_pos⟩ :=
            Finset.sum_le_sum fun h _ => by exact_mod_cast hr_le0 h
        _ = m * r ⟨0, hm_pos⟩ := by simp [Finset.sum_const, smul_eq_mul]
    exact (Nat.cast_le.mpr h1).trans h2
  have hpref_le : (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
      C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩) ≤
      Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) := by
    have hP_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := Nat.cast_pos.mpr ((polyL1Norm_pos_iff P).mpr hP0)
    have hCK_ge1 : 1 ≤ C * K_inf := by nlinarith
    have hC_le_CK : C ≤ C * K_inf := le_mul_of_one_le_right (by linarith) hK_inf_ge1
    have hK_le_CK : K_inf ≤ C * K_inf := le_mul_of_one_le_left hK_inf_nn hC
    have hprod_le : (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
        C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩) ≤
        (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
          (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := by
      calc (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
            C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)
          ≤ ((polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩)) *
              (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) *
              (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) * (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) := by
            gcongr
        _ = (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
              (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := by
            have hpow3 : (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) * (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) *
                (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) =
                (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
            rw [← hpow3]; ring
    have hlog_tot : Real.log ((polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
        (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩))) ≤ C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
      have hCB_posR : (0 : ℝ) < (C_B : ℝ) := by exact_mod_cast hCB_pos
      have hCK_pos : 0 < C * K_inf := by positivity
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      have h1 : Real.log (polyL1Norm P : ℝ) +
          (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) * Real.log (C_B : ℝ) +
          3 * ((m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ)) * Real.log (C * K_inf) ≤
          (2 + 2 * (m : ℝ) * Real.log (C_B : ℝ) + 3 * (m : ℝ) * Real.log (C * K_inf)) *
            (r ⟨0, hm_pos⟩ : ℝ) := by
        linarith [hlogP_le]
      have h2 : (2 + 2 * (m : ℝ) * Real.log (C_B : ℝ) + 3 * (m : ℝ) * Real.log (C * K_inf)) *
          (r ⟨0, hm_pos⟩ : ℝ) ≤ C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [hC_pre_eq]
        linarith [show (0 : ℝ) ≤ 4 * (m : ℝ) by positivity]
      exact h1.trans h2
    calc (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
          C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)
        ≤ (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
            (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := hprod_le
      _ ≤ Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) :=
          (Real.log_le_iff_le_exp (by positivity)).mp hlog_tot
  have hexp_total : ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs +
        2 * (m : ℝ) * η * cAbs) +
      ((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) +
      ((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) + (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) ≤
      -(ρ / (2 * (n : ℝ))) := by
    have hsum_eq : (1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
        (1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (1 / (n : ℝ)) * (∑ i : Fin n, c3 i) =
        -(ρ / (n : ℝ)) := by
      rw [hρ_eq]; ring
    have hδ_bound : 3 * (n : ℝ) * δ * cAbs ≤ ρ / (4 * (n : ℝ)) := by
      rw [hδ_eq]
      have hc_le : cAbs / (cAbs + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc 3 * (n : ℝ) * (ρ / (12 * (n : ℝ) * (n : ℝ) * (cAbs + 1))) * cAbs
          = (ρ / (4 * (n : ℝ))) * (cAbs / (cAbs + 1)) := by field_simp; ring
        _ ≤ (ρ / (4 * (n : ℝ))) * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = ρ / (4 * (n : ℝ)) := mul_one _
    have hη_bound : 6 * (m : ℝ) * η * cAbs ≤ ρ / (4 * (n : ℝ)) := by
      have hc_le : cAbs / (cAbs + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc 6 * (m : ℝ) * η * cAbs
          ≤ 6 * (m : ℝ) * (ρ / (24 * (n : ℝ) * (m : ℝ) * (cAbs + 1))) * cAbs := by
            gcongr
        _ = (ρ / (4 * (n : ℝ))) * (cAbs / (cAbs + 1)) := by field_simp; ring
        _ ≤ (ρ / (4 * (n : ℝ))) * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = ρ / (4 * (n : ℝ)) := mul_one _
    calc ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs +
            2 * (m : ℝ) * η * cAbs) +
          ((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (n : ℝ) * δ * cAbs +
            2 * (m : ℝ) * η * cAbs) +
          ((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) + (n : ℝ) * δ * cAbs +
            2 * (m : ℝ) * η * cAbs)
        = ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
            (1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
            (1 / (n : ℝ)) * (∑ i : Fin n, c3 i)) +
          (3 * (n : ℝ) * δ * cAbs) + (6 * (m : ℝ) * η * cAbs) := by ring
      _ ≤ -(ρ / (n : ℝ)) + ρ / (4 * (n : ℝ)) + ρ / (4 * (n : ℝ)) :=
          add_le_add (add_le_add hsum_eq.le hδ_bound) hη_bound
      _ = -(ρ / (2 * (n : ℝ))) := by ring
  have hprod_lt : |(val : ℝ)| * (padicNorm 2 (val : ℚ) : ℝ) * (padicNorm 3 (val : ℚ) : ℝ) < 1 := by
    have h2_nn : (0 : ℝ) ≤ (padicNorm 2 (val : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have h3_nn : (0 : ℝ) ≤ (padicNorm 3 (val : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have hmul_3 := mul_le_mul (mul_le_mul hinf_bound h2_bound h2_nn (by positivity))
      h3_bound h3_nn (by positivity)
    have hrearr : ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
        (C ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
        (C ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) ≤
        Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) * Real.exp (-(ρ / (2 * (n : ℝ))) * Q_tot) := by
      have heq_lhs : ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
            Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
              (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
          (C ^ (m * r ⟨0, hm_pos⟩) *
            Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
              (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
          (C ^ (m * r ⟨0, hm_pos⟩) *
            Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
              (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) =
          ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
            C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)) *
          Real.exp ((((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs +
              2 * (m : ℝ) * η * cAbs) +
            ((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (n : ℝ) * δ * cAbs +
              2 * (m : ℝ) * η * cAbs) +
            ((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) + (n : ℝ) * δ * cAbs +
              2 * (m : ℝ) * η * cAbs)) * Q_tot) := by
        calc ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
            (C ^ (m * r ⟨0, hm_pos⟩) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
            (C ^ (m * r ⟨0, hm_pos⟩) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot))
            = ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
                C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)) *
              (Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) := by ring
          _ = _ := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2; ring
      rw [heq_lhs]
      refine mul_le_mul hpref_le ?_ (by positivity) (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_total hQ_tot_pos.le)
    have hQ_tot_ge_r0 : (r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ / 2 ≤ Q_tot := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h1 : Q_num / 2 ≤ (m : ℝ) * Q_num / 2 := by
        have h1' : Q_num ≤ (m : ℝ) * Q_num := le_mul_of_one_le_left hQ_num_pos.le hm1
        exact div_le_div_of_nonneg_right h1' zero_le_two
      have h2 : (r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ / 2 ≤ Q_num / 2 :=
        div_le_div_of_nonneg_right (hrq_le ⟨0, hm_pos⟩) zero_le_two
      exact h2.trans (h1.trans hQ_tot_ge)
    have hexp_neg : C_pre * (r ⟨0, hm_pos⟩ : ℝ) + -(ρ / (2 * (n : ℝ))) * Q_tot < 0 := by
      have h1 : 8 * (n : ℝ) * C_pre ≤ ρ * q ⟨0, hm_pos⟩ := by
        rw [div_le_iff₀ hρ] at hq_Cpre
        linarith only [hq_Cpre]
      have h2 : 4 * (n : ℝ) * C_pre * (r ⟨0, hm_pos⟩ : ℝ) ≤ ρ * Q_tot := by
        calc 4 * (n : ℝ) * C_pre * (r ⟨0, hm_pos⟩ : ℝ)
            = (8 * (n : ℝ) * C_pre) * (r ⟨0, hm_pos⟩ : ℝ) / 2 := by ring
          _ ≤ (ρ * q ⟨0, hm_pos⟩) * (r ⟨0, hm_pos⟩ : ℝ) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (r ⟨0, hm_pos⟩))) zero_le_two
          _ = ρ * ((r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ / 2) := by ring
          _ ≤ ρ * Q_tot := mul_le_mul_of_nonneg_left hQ_tot_ge_r0 hρ.le
      have h3 : 2 * C_pre * (r ⟨0, hm_pos⟩ : ℝ) ≤ (ρ / (2 * (n : ℝ))) * Q_tot := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
        have h2' : 2 * C_pre * (r ⟨0, hm_pos⟩ : ℝ) * (2 * (n : ℝ)) =
            4 * (n : ℝ) * C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by ring
        linarith only [h2, h2']
      have hr0_pos : (0 : ℝ) < (r ⟨0, hm_pos⟩ : ℝ) := Nat.cast_pos.mpr (hr_pos ⟨0, hm_pos⟩)
      have hC_r0_pos : 0 < C_pre * (r ⟨0, hm_pos⟩ : ℝ) := mul_pos hC_pre_pos hr0_pos
      linarith only [h3, hC_r0_pos]
    calc |(val : ℝ)| * (padicNorm 2 (val : ℚ) : ℝ) * (padicNorm 3 (val : ℚ) : ℝ)
        ≤ Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) * Real.exp (-(ρ / (2 * (n : ℝ))) * Q_tot) :=
          hmul_3.trans hrearr
      _ = Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ) + -(ρ / (2 * (n : ℝ))) * Q_tot) :=
          (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  linarith [hprod_ge, hprod_lt]

private lemma hyperplane_finiteness_seq {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (_hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C)
    (hcontra : ∀ S : Finset (Submodule ℚ (Fin n → ℚ)), (∀ W ∈ S, W ≠ ⊤) →
      ∃ q ≥ 0, ∃ y : Fin (n - 1) → (Fin n → ℤ),
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) ∧
        (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) ∧
        (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) ∧
        (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) ∧
        Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∉ S)
    (ρ K Q₀ step_q : ℝ) (hQ₀_pos : 0 < Q₀)
    (hdich : ∀ (q : ℝ), 0 ≤ q → ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
      LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
      (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
      (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
      (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
      Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ exceptionalHyperplanes n A ∨
      ∃ w : Fin n → ℤ,
        Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
        (∀ b, ∑ i, w i * y b i = 0) ∧
        ρ * q / 4 - K ≤ Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (q : Fin k → ℝ) (y : Fin k → Fin (n - 1) → (Fin n → ℤ)) (w : Fin k → Fin n → ℤ),
      (∀ h, Q₀ ≤ q h ∧ 0 ≤ q h) ∧
      (∀ h : Fin (k - 1), step_q * q ⟨h.1, by omega⟩ ≤ q ⟨h.1 + 1, by omega⟩) ∧
      (∀ h, LinearIndependent ℚ (fun b i => (y h b i : ℚ))) ∧
      (∀ h b i, |∑ j, (A i j : ℝ) * (y h b j : ℝ)| ≤ C * Real.exp (cInf i * q h)) ∧
      (∀ h b i, (padicNorm 2 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q h)) ∧
      (∀ h b i, (padicNorm 3 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q h)) ∧
      (∀ h, Finset.univ.gcd (fun i => (w h i).natAbs) = 1) ∧
      (∀ h b, ∑ i, w h i * y h b i = 0) ∧
      (∀ h, ρ * q h / 4 - K ≤
        Real.log ((Finset.univ.sup (fun i => (w h i).natAbs) : ℕ) : ℝ)) := by
  have hex_large : ∀ Q_min : ℝ, Q₀ ≤ Q_min →
      ∃ (q : ℝ) (y : Fin (n - 1) → (Fin n → ℤ)),
        Q_min ≤ q ∧ 0 ≤ q ∧
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) ∧
        (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) ∧
        (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) ∧
        (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) ∧
        ∃ w : Fin n → ℤ,
          Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
          (∀ b, ∑ i, w i * y b i = 0) ∧
          ρ * q / 4 - K ≤ Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ) := by
    intro Q_min hQmin
    have hQmin_nn : 0 ≤ Q_min := le_trans hQ₀_pos.le hQmin
    obtain ⟨Sq, hSq_ne, hSq_mem⟩ := exists_finset_bounded_q hn A hA cInf C hC Q_min hQmin_nn
    let S_all := exceptionalHyperplanes n A ∪ Sq
    have hS_ne : ∀ W ∈ S_all, W ≠ ⊤ := by
      intro W hW
      rcases Finset.mem_union.mp hW with hE | hQ
      · exact exceptionalHyperplanes_ne_top n A hE
      · exact hSq_ne W hQ
    obtain ⟨q, hq0, y, hli, hy_inf, hy_2, hy_3, hnot⟩ := hcontra S_all hS_ne
    have hq_ge : Q_min ≤ q := by
      by_contra hlt
      push Not at hlt
      exact hnot (Finset.mem_union_right _ (hSq_mem q hq0 hlt.le y hli hy_inf))
    have hnotE : Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∉
        exceptionalHyperplanes n A :=
      fun hE => hnot (Finset.mem_union_left _ hE)
    rcases hdich q hq0 y hli hy_inf hy_2 hy_3 with hE | hw
    · exact absurd hE hnotE
    · exact ⟨q, y, hq_ge, hq0, hli, hy_inf, hy_2, hy_3, hw⟩
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨q0, y0, hq0_ge, hq0_nn, hli0, hinf0, h20, h30, w0, hw0_p, hw0_o, hw0_l⟩ :=
        hex_large Q₀ le_rfl
      refine ⟨fun _ => q0, fun _ => y0, fun _ => w0,
        fun _ => ⟨hq0_ge, hq0_nn⟩, fun h => Fin.elim0 h,
        fun _ => hli0, fun _ => hinf0, fun _ => h20, fun _ => h30,
        fun _ => hw0_p, fun _ => hw0_o, fun _ => hw0_l⟩
    · obtain ⟨q_p, y_p, w_p, hqp, hstep_p, hli_p, hinf_p, h2_p, h3_p, hwp, hwo, hwl⟩ :=
        ih (by omega)
      let q_last := q_p ⟨k - 1, by omega⟩
      have hQ_next : Q₀ ≤ max Q₀ (step_q * q_last) := le_max_left _ _
      obtain ⟨qn, yn, hqn_ge, hqn_nn, hlin, hinfn, h2n, h3n, wn, hwn_p, hwn_o, hwn_l⟩ :=
        hex_large (max Q₀ (step_q * q_last)) hQ_next
      refine ⟨fun h => if hlt : h.1 < k then q_p ⟨h.1, hlt⟩ else qn,
        fun h => if hlt : h.1 < k then y_p ⟨h.1, hlt⟩ else yn,
        fun h => if hlt : h.1 < k then w_p ⟨h.1, hlt⟩ else wn,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; by_cases hlt : h.1 < k
        · simp [hlt, hqp]
        · simp [hlt, le_trans hQ_next hqn_ge, hqn_nn]
      · intro h
        by_cases hlt : h.1 + 1 < k
        · have hlt0 : h.1 < k := by omega
          simp only [hlt, hlt0, ↓reduceDIte]
          exact hstep_p ⟨h.1, by omega⟩
        · have hk_eq : h.1 = k - 1 := by omega
          have hlt0 : h.1 < k := by omega
          simp only [hlt, hlt0, ↓reduceDIte]
          have heq : (⟨h.1, hlt0⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hk_eq
          rw [heq]
          exact le_trans (le_max_right Q₀ _) hqn_ge
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hli_p, hlin]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hinf_p, hinfn]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, h2_p, h2n]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, h3_p, h3n]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hwp, hwn_p]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hwo, hwn_o]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hwl, hwn_l]

private lemma hyperplane_finiteness_poly {m n : ℕ} (hm_pos : 0 < m) (hn : 2 ≤ n)
    (B_int : Matrix (Fin n) (Fin n) ℤ)
    (δ : ℝ) (hδ : 0 < δ) (hm_gt : 120 / δ ^ 2 < (m : ℝ))
    (C_B : ℕ) (hCB_pos : 1 ≤ C_B)
    (hCB_eq : C_B = max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (B_int j i).natAbs))
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (q_last : ℝ) (hq_le_last : ∀ h : Fin m, q h ≤ q_last)
    (R_base : ℕ) (hR_ceil : 2 * Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ R_base)
    (Q_num : ℝ) (_hQ_num_pos : 0 < Q_num) (hQ_num_eq : Q_num = q_last * (R_base : ℝ))
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h)
    (hr_ge : ∀ h : Fin m, Q_num / (2 * q h) ≤ (r h : ℝ))
    (hr_le0 : ∀ h : Fin m, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (hrq_le : ∀ h : Fin m, (r h : ℝ) * q h ≤ Q_num)
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (_hQ_tot_eq : Q_tot = ∑ h : Fin m, (r h : ℝ) * q h)
    (hQ_tot_ge : (m : ℝ) * Q_num / 2 ≤ Q_tot) :
    ∃ (B_23 B_Inf : Finset (Fin m → Fin n → ℕ)) (P : MvPolynomial (Fin m × Fin n) ℤ),
      B_23 ⊆ multiMono m n r ∧
      (∀ α' ∈ B_23, ∀ i : Fin n,
        |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ) ∧
      (∀ γ' ∈ B_Inf, ∀ i : Fin n,
        |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ) ∧
      P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      (∀ e ∈ P.support, ∃ α ∈ B_23, e = toMvMonomial α) ∧
      (∀ γ ∈ (linSubst B_int P).support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m) ∧
      Real.log (polyL1Norm P : ℝ) ≤ (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) := by
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  have hwt_sum_sq : (∑ h : Fin m, (wt h) ^ 2) ≤ 4 / (m : ℝ) := by
    have hwt_le : ∀ h : Fin m, wt h ≤ 2 / (m : ℝ) := fun h => by
      dsimp only [wt]
      rw [div_le_div_iff₀ hQ_tot_pos (by positivity)]
      calc (r h : ℝ) * q h * (m : ℝ) ≤ Q_num * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (hrq_le h) (by positivity)
        _ = 2 * ((m : ℝ) * Q_num / 2) := by ring
        _ ≤ 2 * Q_tot := mul_le_mul_of_nonneg_left hQ_tot_ge zero_le_two
    have hwt_nn : ∀ h : Fin m, 0 ≤ wt h := fun h => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hq_pos h).le) hQ_tot_pos.le
    calc ∑ h : Fin m, (wt h) ^ 2
        ≤ ∑ _h : Fin m, (2 / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun h _ => pow_le_pow_left₀ (hwt_nn h) (hwt_le h) 2
      _ = (m : ℝ) * (2 / (m : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 4 / (m : ℝ) := by field_simp; ring
  let weights23 : Fin (2 * n) → Fin m → ℝ := fun _ => wt
  let coords23 : Fin (2 * n) → Fin n := fun j => ⟨j.1 % n, Nat.mod_lt _ (by omega)⟩
  let B_23 := balancedMono m n r weights23 coords23 δ
  let weightsInf : Fin n → Fin m → ℝ := fun _ => wt
  let coordsInf : Fin n → Fin n := id
  let B_Inf := balancedMono m n r weightsInf coordsInf δ
  have hB23_ge : (1 - (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) *
      ((multiMono m n r).card : ℝ) ≤ (B_23.card : ℝ) := by
    have hge := balancedMono_card_ge (by omega : 0 < n) r hr_pos weights23 coords23 hδ
    refine le_trans ?_ hge
    gcongr
    calc ∑ _j : Fin (2 * n), (∑ h : Fin m, (wt h) ^ 2) / ((n : ℝ) * δ ^ 2)
        ≤ ∑ _j : Fin (2 * n), (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
          Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right hwt_sum_sq (by positivity)
      _ = (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hBInf_ge : (1 - (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) *
      ((multiMono m n r).card : ℝ) ≤ (B_Inf.card : ℝ) := by
    have hge := balancedMono_card_ge (by omega : 0 < n) r hr_pos weightsInf coordsInf hδ
    refine le_trans ?_ hge
    gcongr
    calc ∑ _j : Fin n, (∑ h : Fin m, (wt h) ^ 2) / ((n : ℝ) * δ ^ 2)
        ≤ ∑ _j : Fin n, (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
          Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right hwt_sum_sq (by positivity)
      _ = (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  let N_tot : ℕ := (multiMono m n r).card
  have hN_pos : 0 < N_tot := Finset.Nonempty.card_pos (multiMono_nonempty (by omega) r)
  let Bad_Inf : Finset (Fin m → Fin n → ℕ) := multiMono m n r \ B_Inf
  let M_eq : ℕ := Bad_Inf.card
  have hBInf_sub : B_Inf ⊆ multiMono m n r := Finset.filter_subset _ _
  have hM_eq_real : (M_eq : ℝ) = (N_tot : ℝ) - (B_Inf.card : ℝ) := by
    have hsub : M_eq = N_tot - B_Inf.card := Finset.card_sdiff_of_subset hBInf_sub
    rw [hsub, Nat.cast_sub (Finset.card_le_card hBInf_sub)]
  have h3_lt : (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) < 1 / 10 := by
    have hmn : (n : ℝ) ≠ 0 := by positivity
    have heq : (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) = 12 / ((m : ℝ) * δ ^ 2) := by
      field_simp; ring
    rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 120 < (m : ℝ) * δ ^ 2 := (div_lt_iff₀ (by positivity)).mp hm_gt
    linarith only [h1]
  have hM_lt : (M_eq : ℝ) < (1 / 10 : ℝ) * (N_tot : ℝ) := by
    have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 : (M_eq : ℝ) ≤ ((n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) * (N_tot : ℝ) := by
      linarith [hBInf_ge, hM_eq_real]
    have h2 : (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) < 1 / 10 := by
      have : (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) ≤
          (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity)
      linarith only [this, h3_lt]
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 hN_real)
  have hB23_gt : (9 / 10 : ℝ) * (N_tot : ℝ) < (B_23.card : ℝ) := by
    have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
    have h2 : (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) < 1 / 10 := by
      have : (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) ≤
          (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity)
      linarith only [this, h3_lt]
    have h1 : (9 / 10 : ℝ) * (N_tot : ℝ) <
        (1 - (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) * (N_tot : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [h2]) hN_real
    exact lt_of_lt_of_le h1 hB23_ge
  have hMB : M_eq < B_23.card := by
    exact_mod_cast lt_trans hM_lt (lt_trans (by
      have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      linarith only [hN_real]) hB23_gt)
  let eBad : Fin M_eq ≃ Bad_Inf := (Finset.equivFin Bad_Inf).symm
  let L : Matrix (Fin M_eq) B_23 ℤ := Matrix.of fun k α =>
    (linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1)).coeff
      (toMvMonomial (eBad k).1)
  have hB23_sub : B_23 ⊆ multiMono m n r := Finset.filter_subset _ _
  obtain ⟨P, hP0, hP_hom, hP_supp, hP_van, hP_l1⟩ :=
    exists_balanced_aux_poly B_23 hB23_sub hMB L
  let Q : MvPolynomial (Fin m × Fin n) ℤ := linSubst B_int P
  have hQ_hom : IsMultiHomogeneous r Q := linSubst_multiHomogeneous B_int r P hP_hom
  have hQ_supp : ∀ γ ∈ Q.support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m := by
    intro γ hγ
    have hγ_hom := hQ_hom γ hγ
    let δ_m : Fin m → Fin n → ℕ := fun h i => γ (h, i)
    have hδ_mem : δ_m ∈ multiMono m n r := mem_multiMono.mpr hγ_hom
    have hγ_eq : γ = toMvMonomial δ_m := by
      ext ⟨h, i⟩; simp [toMvMonomial, δ_m]
    refine ⟨δ_m, ?_, hγ_eq⟩
    by_contra hnot_inf
    have hbad : δ_m ∈ Bad_Inf := Finset.mem_sdiff.mpr ⟨hδ_mem, hnot_inf⟩
    let k := eBad.symm ⟨δ_m, hbad⟩
    have hk_eq : (eBad k).1 = δ_m := by simp [k]
    have hcoeff0 : Q.coeff (toMvMonomial δ_m) = 0 := by
      rw [← hk_eq]
      have hvan_k := hP_van k
      have hQ_coeff : Q.coeff (toMvMonomial (eBad k).1) =
          ∑ α : B_23, L k α * P.coeff (toMvMonomial α.1) := by
        dsimp only [Q]
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hsub_supp : P.support ⊆ B_23.image (fun α : Fin m → Fin n → ℕ => toMvMonomial α) := by
          intro e he
          obtain ⟨α, hα, rfl⟩ := hP_supp e he
          exact Finset.mem_image_of_mem _ hα
        rw [Finset.sum_subset hsub_supp (fun e _ he => by
          simp [MvPolynomial.notMem_support_iff.mp he])]
        rw [Finset.sum_image (fun _ _ _ _ h => toMvMonomial_injective h)]
        rw [← Finset.sum_attach (s := B_23)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← mul_one (P.coeff (toMvMonomial α.1)), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
        have hsmul : linSubst B_int (P.coeff (toMvMonomial α.1) •
            MvPolynomial.monomial (toMvMonomial α.1) 1) =
            P.coeff (toMvMonomial α.1) •
              linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1) :=
          map_zsmul (linSubst B_int) _ _
        rw [hsmul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
        simp [L]
      rw [hQ_coeff, hvan_k]
    rw [← hγ_eq] at hcoeff0
    exact MvPolynomial.mem_support_iff.mp hγ hcoeff0
  have hL_norm : ‖L‖ ≤ (C_B : ℝ) ^ (∑ h : Fin m, r h) := by
    rw [Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg C_B) _)]
    intro k α
    have h1 := natAbs_coeff_le_polyL1Norm
      (linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1))
      (toMvMonomial (eBad k).1)
    have hα_hom : ∀ h, ∑ i : Fin n, (toMvMonomial α.1) (h, i) = r h := by
      intro h
      simpa [toMvMonomial] using mem_multiMono.mp (hB23_sub α.2) h
    have h2 := le_trans h1 (polyL1Norm_linSubst_monomial_le B_int r (toMvMonomial α.1) hα_hom)
    have h3 : (L k α).natAbs ≤ C_B ^ (∑ h : Fin m, r h) := by
      have hL_eq : L k α =
          (linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1)).coeff
            (toMvMonomial (eBad k).1) := rfl
      rw [hL_eq, hCB_eq]
      exact h2
    have h4 : ‖L k α‖ = ((L k α).natAbs : ℝ) := by simp [Int.norm_eq_abs]
    rw [h4]
    exact_mod_cast h3
  have hN_le_pow : (N_tot : ℝ) ≤ ((r ⟨0, hm_pos⟩ : ℝ) + 1) ^ (m * n) := by
    have hsub : multiMono m n r ⊆ Fintype.piFinset fun h : Fin m =>
        Fintype.piFinset fun _ : Fin n => Finset.range (r ⟨0, hm_pos⟩ + 1) := by
      intro α hα
      rw [Fintype.mem_piFinset]
      intro h
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hr_le0' : r h ≤ r ⟨0, hm_pos⟩ := by exact_mod_cast hr_le0 h
      have hsum_h := mem_multiMono.mp hα h
      have hle_sum : α h i ≤ ∑ i' : Fin n, α h i' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hcard : N_tot ≤ (r ⟨0, hm_pos⟩ + 1) ^ (m * n) := by
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
      rw [mul_comm m n, pow_mul]
    exact_mod_cast hcard
  have hlogN_le : Real.log (N_tot : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ) := by
    have hr0_ge : (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ (r ⟨0, hm_pos⟩ : ℝ) := by
      have h1 : (2 * Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 : ℝ) ≤ (R_base : ℝ) := by
        exact_mod_cast hR_ceil
      have h2 : (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ (R_base : ℝ) / 2 := by
        have hceil := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (m : ℝ) * (n : ℝ) + 2)
          (Nat.le_ceil _) 2
        have h1' : 2 * ((Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) : ℝ) ^ 2) ≤ (R_base : ℝ) := by
          exact_mod_cast h1
        linarith only [h1', hceil]
      have h3 : (R_base : ℝ) / 2 ≤ Q_num / (2 * q ⟨0, hm_pos⟩) := by
        have hle := hq_le_last ⟨0, hm_pos⟩
        have hq0 := hq_pos ⟨0, hm_pos⟩
        rw [le_div_iff₀ (by positivity)]
        rw [hQ_num_eq]
        have h4 : (R_base : ℝ) * q ⟨0, hm_pos⟩ ≤ (R_base : ℝ) * q_last :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        linarith only [h4]
      exact le_trans h2 (le_trans h3 (hr_ge ⟨0, hm_pos⟩))
    have hlog1 : Real.log (N_tot : ℝ) ≤ (m : ℝ) * (n : ℝ) * Real.log ((r ⟨0, hm_pos⟩ : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      calc Real.log (N_tot : ℝ)
          ≤ Real.log (((r ⟨0, hm_pos⟩ : ℝ) + 1) ^ (m * n)) := Real.log_le_log hpos hN_le_pow
        _ = (m : ℝ) * (n : ℝ) * Real.log ((r ⟨0, hm_pos⟩ : ℝ) + 1) := by
            rw [Real.log_pow]; push_cast; ring
    have hlog2 := real_log_add_one_le_two_sqrt (r ⟨0, hm_pos⟩ : ℝ) (Nat.cast_nonneg _)
    have hsqrt : 2 * (m : ℝ) * (n : ℝ) * Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1) ≤
        (r ⟨0, hm_pos⟩ : ℝ) := by
      set t : ℝ := Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = (r ⟨0, hm_pos⟩ : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have ht_ge : 2 * (m : ℝ) * (n : ℝ) + 2 ≤ t := by
        refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ht_pos.le ?_
        linarith only [hr0_ge, ht_sq]
      have hmul : 2 * (m : ℝ) * (n : ℝ) * t ≤ (t - 2) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [ht_ge]) ht_pos.le
      have h2t : 2 ≤ t := by linarith [show (0 : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ) by positivity, ht_ge]
      calc 2 * (m : ℝ) * (n : ℝ) * t ≤ (t - 2) * t := hmul
        _ = t ^ 2 - 2 * t := by ring
        _ ≤ (r ⟨0, hm_pos⟩ : ℝ) := by linarith only [ht_sq, h2t]
    calc Real.log (N_tot : ℝ)
        ≤ (m : ℝ) * (n : ℝ) * Real.log ((r ⟨0, hm_pos⟩ : ℝ) + 1) := hlog1
      _ ≤ (m : ℝ) * (n : ℝ) * (2 * Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 2 * (m : ℝ) * (n : ℝ) * Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1) := by ring
      _ ≤ (r ⟨0, hm_pos⟩ : ℝ) := hsqrt
  have hsum_r_le : (∑ h : Fin m, (r h : ℝ)) ≤ (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) := by
    calc (∑ h : Fin m, (r h : ℝ))
        ≤ ∑ _h : Fin m, (r ⟨0, hm_pos⟩ : ℝ) := Finset.sum_le_sum fun h _ => hr_le0 h
      _ = (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hlogP_le : Real.log (polyL1Norm P : ℝ) ≤
      (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) := by
    have hP_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := Nat.cast_pos.mpr ((polyL1Norm_pos_iff P).mpr hP0)
    have hB_pos : 0 < B_23.card := by omega
    have hB_leN : (B_23.card : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Finset.card_le_card hB23_sub
    have hBM_pos : (0 : ℝ) < (B_23.card : ℝ) - (M_eq : ℝ) := by
      have : (M_eq : ℝ) < (B_23.card : ℝ) := by exact_mod_cast hMB
      linarith only [this]
    have hM_le_BM : (M_eq : ℝ) ≤ (B_23.card : ℝ) - (M_eq : ℝ) := by
      have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      linarith only [hM_lt, hB23_gt, hN_real]
    have hexp_le1 : (M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ)) ≤ 1 :=
      (div_le_one hBM_pos).mpr hM_le_BM
    have hL_max_ge1 : (1 : ℝ) ≤ max 1 ‖L‖ := le_max_left _ _
    have hL_max_le : max 1 ‖L‖ ≤ (C_B : ℝ) ^ (∑ h : Fin m, r h) := by
      refine max_le ?_ hL_norm
      exact_mod_cast Nat.one_le_pow _ _ hCB_pos
    have hbase_ge1 : (1 : ℝ) ≤ (B_23.card : ℝ) * max 1 ‖L‖ :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB_pos) hL_max_ge1
    have hrpow_le : ((B_23.card : ℝ) * max 1 ‖L‖) ^
        ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ))) ≤ (B_23.card : ℝ) * max 1 ‖L‖ := by
      calc ((B_23.card : ℝ) * max 1 ‖L‖) ^ ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ)))
          ≤ ((B_23.card : ℝ) * max 1 ‖L‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
        _ = (B_23.card : ℝ) * max 1 ‖L‖ := Real.rpow_one _
    have hP_le_prod : (polyL1Norm P : ℝ) ≤
        (N_tot : ℝ) ^ 2 * (C_B : ℝ) ^ (∑ h : Fin m, r h) := by
      have hB_nn : (0 : ℝ) ≤ (B_23.card : ℝ) := Nat.cast_nonneg _
      have hN_nn : (0 : ℝ) ≤ (N_tot : ℝ) := Nat.cast_nonneg _
      have hL_nn : (0 : ℝ) ≤ max 1 ‖L‖ := zero_le_one.trans hL_max_ge1
      have hP_eq : (polyL1Norm P : ℝ) = ∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)| := by
        unfold polyL1Norm
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hP_l1' : (polyL1Norm P : ℝ) ≤ (B_23.card : ℝ) * ((B_23.card : ℝ) * max 1 ‖L‖) ^
          ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ))) := hP_eq.trans_le hP_l1
      calc (polyL1Norm P : ℝ)
          ≤ (B_23.card : ℝ) * ((B_23.card : ℝ) * max 1 ‖L‖) ^
              ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ))) := hP_l1'
        _ ≤ (B_23.card : ℝ) * ((B_23.card : ℝ) * max 1 ‖L‖) :=
            mul_le_mul_of_nonneg_left hrpow_le hB_nn
        _ ≤ (N_tot : ℝ) * ((N_tot : ℝ) * (C_B : ℝ) ^ (∑ h : Fin m, r h)) :=
            mul_le_mul hB_leN (mul_le_mul hB_leN hL_max_le hL_nn hN_nn)
              (mul_nonneg hB_nn hL_nn) hN_nn
        _ = (N_tot : ℝ) ^ 2 * (C_B : ℝ) ^ (∑ h : Fin m, r h) := by ring
    have hlog_prod : Real.log (polyL1Norm P : ℝ) ≤
        2 * Real.log (N_tot : ℝ) + ((∑ h : Fin m, r h : ℕ) : ℝ) * Real.log (C_B : ℝ) := by
      have hN_posR : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      have hCB_posR : (0 : ℝ) < (C_B : ℝ) := by exact_mod_cast hCB_pos
      calc Real.log (polyL1Norm P : ℝ)
          ≤ Real.log ((N_tot : ℝ) ^ 2 * (C_B : ℝ) ^ (∑ h : Fin m, r h)) :=
            Real.log_le_log hP_pos hP_le_prod
        _ = 2 * Real.log (N_tot : ℝ) + ((∑ h : Fin m, r h : ℕ) : ℝ) * Real.log (C_B : ℝ) := by
            rw [Real.log_mul (pow_pos hN_posR 2).ne' (pow_pos hCB_posR _).ne',
              Real.log_pow, Real.log_pow]
            push_cast; ring
    have hlogCB_nn : 0 ≤ Real.log (C_B : ℝ) := Real.log_nonneg (by exact_mod_cast hCB_pos)
    have hsum_nat : ((∑ h : Fin m, r h : ℕ) : ℝ) ≤ (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) := by
      push_cast; exact hsum_r_le
    calc Real.log (polyL1Norm P : ℝ)
        ≤ 2 * Real.log (N_tot : ℝ) + ((∑ h : Fin m, r h : ℕ) : ℝ) * Real.log (C_B : ℝ) :=
          hlog_prod
      _ ≤ 2 * (r ⟨0, hm_pos⟩ : ℝ) + ((m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ)) * Real.log (C_B : ℝ) :=
          add_le_add (by linarith only [hlogN_le]) (mul_le_mul_of_nonneg_right hsum_nat hlogCB_nn)
      _ = (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) := by ring
  refine ⟨B_23, B_Inf, P, hB23_sub, ?_, ?_, hP0, hP_hom, hP_supp, hQ_supp, hlogP_le⟩
  · intro α' hα' i
    have h := (Finset.mem_filter.mp hα').2 ⟨i.1, by omega⟩
    have hcoords : coords23 ⟨i.1, by omega⟩ = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    simpa [hcoords, weights23, wt] using h.le
  · intro γ' hγ' i
    simpa [weightsInf, coordsInf, wt] using ((Finset.mem_filter.mp hγ').2 i).le

/-- **Hyperplane Finiteness (Theorem 7.1, hyperplane case)**:
for `n ≥ 2`, `A ∈ GL_n(ℚ)`, and three-place exponents `cInf, c2, c3` with `c2, c3 ≤ 0` and
`∑ (cInf + c2 + c3) < 0`, all hyperplanes `span_ℚ(y₀, …, y_{n-2})` spanned by `(n - 1)`
linearly independent integer solutions to the three-place bounds at parameter `q ≥ 0` with
factor `C ≥ 1` belong to a finite family of proper `ℚ`-subspaces. -/
public theorem hyperplane_finiteness {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hcontra
  push Not at hcontra
  set ρ : ℝ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
  have hρ : 0 < ρ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨D_A, A_int, hDA_pos, hA_int_eq, hA_int_det⟩ := exists_int_matrix_mul A hA
  let B_int : Matrix (Fin n) (Fin n) ℤ := A_int.adjugate
  have hBA_int : B_int * A_int = A_int.det • (1 : Matrix (Fin n) (Fin n) ℤ) :=
    Matrix.adjugate_mul A_int
  obtain ⟨K, hK, hdich⟩ :=
    three_place_height_dichotomy_exists_normal hn A hA cInf c2 c3 hc2 hc3 hsum hC
  let i_zero : Fin n := ⟨0, by omega⟩
  let cAbs : ℝ := Finset.univ.sup' ⟨i_zero, Finset.mem_univ _⟩
    (fun i => |cInf i| + |c2 i| + |c3 i|)
  have hcAbs_nn : 0 ≤ cAbs := le_trans (by positivity)
    (Finset.le_sup' (fun i => |cInf i| + |c2 i| + |c3 i|) (Finset.mem_univ i_zero))
  have hcInf_abs : ∀ i, |cInf i| ≤ cAbs := fun i =>
    le_trans (by linarith [abs_nonneg (c2 i), abs_nonneg (c3 i)])
      (Finset.le_sup' (fun l => |cInf l| + |c2 l| + |c3 l|) (Finset.mem_univ i))
  have hc2_abs : ∀ i, |c2 i| ≤ cAbs := fun i =>
    le_trans (by linarith [abs_nonneg (cInf i), abs_nonneg (c3 i)])
      (Finset.le_sup' (fun l => |cInf l| + |c2 l| + |c3 l|) (Finset.mem_univ i))
  have hc3_abs : ∀ i, |c3 i| ≤ cAbs := fun i =>
    le_trans (by linarith [abs_nonneg (cInf i), abs_nonneg (c2 i)])
      (Finset.le_sup' (fun l => |cInf l| + |c2 l| + |c3 l|) (Finset.mem_univ i))
  let δ : ℝ := ρ / (12 * (n : ℝ) * (n : ℝ) * (cAbs + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm_pos, hm_gt⟩ : ∃ m : ℕ, 0 < m ∧ 120 / δ ^ 2 < (m : ℝ) := by
    refine ⟨Nat.ceil (120 / δ ^ 2) + 1, Nat.succ_pos _, ?_⟩
    have := Nat.le_ceil (120 / δ ^ 2)
    push_cast
    linarith
  let η : ℝ := min (1 / 2) (ρ / (24 * (n : ℝ) * (m : ℝ) * (cAbs + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  let C_B : ℕ := max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (B_int j i).natAbs)
  have hCB_pos : 1 ≤ C_B := le_max_left _ _
  let A_int_max : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (A_int p.1 p.2).natAbs
  let K_inf : ℝ := max 1 (2 * (n : ℝ) * (D_A : ℝ) * C + 2 * (A_int_max : ℝ))
  have hK_inf_ge1 : 1 ≤ K_inf := le_max_left _ _
  have hK_inf_nn : 0 ≤ K_inf := by linarith
  let C_pre : ℝ :=
    2 * (m : ℝ) * Real.log (C_B : ℝ) + 3 * (m : ℝ) * Real.log (C * K_inf) +
      4 * (m : ℝ) + 2
  have hC_pre_pos : 0 < C_pre := by
    have h1 : 0 ≤ Real.log (C_B : ℝ) := Real.log_nonneg (by exact_mod_cast hCB_pos)
    have h2 : 0 ≤ Real.log (C * K_inf) := Real.log_nonneg (by nlinarith)
    positivity
  let step_q : ℝ := 2 / η ^ (2 ^ (m - 1))
  have hstep_gt1 : 1 < step_q := by
    have hpow_le : η ^ (2 ^ (m - 1)) ≤ 1 / 2 := by
      have h1 : η ^ (2 ^ (m - 1)) ≤ η ^ 1 :=
        pow_le_pow_of_le_one hη0.le (le_trans hη1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
      linarith [h1, hη1]
    have hpow_pos : 0 < η ^ (2 ^ (m - 1)) := pow_pos hη0 _
    rw [one_lt_div hpow_pos]
    linarith
  let Q₀ : ℝ := max 1 (max (8 * K / ρ + 8 / ρ)
    (max (16 * ((n : ℝ) - 1) * C_pre / (η ^ (2 ^ (m - 1)) * ρ))
      (8 * (n : ℝ) * C_pre / ρ)))
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, y, w, hq_ge, hq_step, hli, hy_inf, hy_2, hy_3, hw_prim, hw_orth, hw_log⟩ :=
    hyperplane_finiteness_seq hn A hA cInf c2 c3 hc2 hc3 hsum hC hcontra ρ K Q₀ step_q
      hQ₀_pos hdich m hm_pos
  -- Choose `i₀ h` maximizing `(w h i).natAbs` and `j₀ h ≠ i₀ h` via `exists_large_ratio_coord`.
  have hex_i₀ : ∀ h : Fin m, ∃ i₀ : Fin n,
      (w h i₀).natAbs = Finset.univ.sup (fun i => (w h i).natAbs) := by
    intro h
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => (w h i).natAbs)
    exact ⟨i₀, hi₀.symm⟩
  choose i₀ hi₀_max using hex_i₀
  have hw_M_gt1 : ∀ h : Fin m, 1 < (w h (i₀ h)).natAbs := by
    intro h
    have hq_K : 8 * K / ρ + 8 / ρ ≤ q h :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hq_ge h).1
    have hlog_ge : 2 ≤ Real.log ((w h (i₀ h)).natAbs : ℝ) := by
      have hmul : 8 * K + 8 ≤ ρ * q h := by
        have h1 := mul_le_mul_of_nonneg_left hq_K hρ.le
        have h1' : ρ * (8 * K / ρ + 8 / ρ) = 8 * K + 8 := by field_simp
        linarith
      have h1 : 2 ≤ ρ * q h / 4 - K := by linarith
      have hlog_h := hw_log h
      rw [← hi₀_max h] at hlog_h
      exact h1.trans hlog_h
    have hreal_gt1 : (1 : ℝ) < ((w h (i₀ h)).natAbs : ℝ) := by
      by_contra hle
      push Not at hle
      have hpos_w : 0 < (w h (i₀ h)).natAbs := by
        by_contra h0
        have h0' : (w h (i₀ h)).natAbs = 0 := by omega
        have hall0 : ∀ i, w h i = 0 := fun i => by
          have := Finset.le_sup (f := fun i => (w h i).natAbs) (Finset.mem_univ i)
          rw [← hi₀_max h, h0', Nat.le_zero] at this
          exact Int.natAbs_eq_zero.mp this
        have hgcd := hw_prim h
        have hgcd0 : (Finset.univ.gcd fun i : Fin n => (w h i).natAbs) = 0 :=
          Finset.gcd_eq_zero_iff.mpr fun i _ => by simp [hall0 i]
        omega
      have hlog_le0 : Real.log ((w h (i₀ h)).natAbs : ℝ) ≤ 0 :=
        Real.log_nonpos (Nat.cast_nonneg _) hle
      linarith
    exact_mod_cast hreal_gt1
  have hex_j₀ : ∀ h : Fin m, ∃ j₀ : Fin n, j₀ ≠ i₀ h ∧
      Real.log ((w h (i₀ h)).natAbs : ℝ) / ((n : ℝ) - 1) ≤
        ratLogHeight (-(w h j₀ : ℚ) / (w h (i₀ h) : ℚ)) := fun h =>
    exists_large_ratio_coord hn (w h) (hw_prim h) (i₀ h) (hi₀_max h) (hw_M_gt1 h)
  choose j₀ hj₀_ne hj₀_log using hex_j₀
  have hw_nz : ∀ h : Fin m, w h (i₀ h) ≠ 0 := fun h =>
    Int.natAbs_ne_zero.mp (by have := hw_M_gt1 h; omega)
  have hrat_ge : ∀ h : Fin m,
      ρ * q h / (8 * ((n : ℝ) - 1)) ≤ ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by
    intro h
    have hq_K : 8 * K / ρ ≤ q h := by
      have hq_K' : 8 * K / ρ + 8 / ρ ≤ q h :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hq_ge h).1
      linarith [hq_K', show (0 : ℝ) < 8 / ρ by positivity]
    have h1 : ρ * q h / 8 ≤ ρ * q h / 4 - K := by
      have hmul := mul_le_mul_of_nonneg_left hq_K hρ.le
      have hmul' : ρ * (8 * K / ρ) = 8 * K := by field_simp
      linarith
    have h2 : ρ * q h / 8 ≤ Real.log ((w h (i₀ h)).natAbs : ℝ) := by
      have hlog_h := hw_log h
      rw [← hi₀_max h] at hlog_h
      exact h1.trans hlog_h
    have h3 : (ρ * q h / 8) / ((n : ℝ) - 1) ≤
        Real.log ((w h (i₀ h)).natAbs : ℝ) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right h2 hn1_pos.le
    calc ρ * q h / (8 * ((n : ℝ) - 1)) = (ρ * q h / 8) / ((n : ℝ) - 1) := by field_simp
      _ ≤ Real.log ((w h (i₀ h)).natAbs : ℝ) / ((n : ℝ) - 1) := h3
      _ ≤ ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := hj₀_log h
  -- Choose `R_base` large enough for `r h := Nat.floor (Q_num / q h)`.
  have hq_mono : ∀ h₁ h₂ : Fin m, h₁ ≤ h₂ → q h₁ ≤ q h₂ := by
    intro h₁ h₂ hle
    have haux : ∀ k : ℕ, (hk : h₁.1 + k < m) → q h₁ ≤ q ⟨h₁.1 + k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        have hk' : h₁.1 + k < m := by omega
        have hstep := hq_step ⟨h₁.1 + k, by omega⟩
        have h1 : q ⟨h₁.1 + k, hk'⟩ ≤ step_q * q ⟨h₁.1 + k, hk'⟩ :=
          le_mul_of_one_le_left (hq_ge _).2 hstep_gt1.le
        exact (ih hk').trans (h1.trans hstep)
    have hdiff : h₁.1 + (h₂.1 - h₁.1) = h₂.1 := Nat.add_sub_of_le hle
    have hk : h₁.1 + (h₂.1 - h₁.1) < m := by omega
    simpa [Fin.ext_iff, hdiff] using haux (h₂.1 - h₁.1) hk
  let q_last := q ⟨m - 1, by omega⟩
  have hq_le_last : ∀ h : Fin m, q h ≤ q_last := fun h =>
    hq_mono h ⟨m - 1, by omega⟩ (Nat.le_sub_one_of_lt h.2)
  have hq_pos : ∀ h : Fin m, 0 < q h := fun h => lt_of_lt_of_le hQ₀_pos (hq_ge h).1
  obtain ⟨R_base, hR_ge4, hR_ceil⟩ :
      ∃ R_base : ℕ, 4 ≤ R_base ∧ 2 * Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ R_base :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  let Q_num : ℝ := q_last * (R_base : ℝ)
  have hQ_num_pos : 0 < Q_num := mul_pos (hq_pos _) (by positivity)
  let r : Fin m → ℕ := fun h => Nat.floor (Q_num / q h)
  have hr_ge : ∀ h : Fin m, Q_num / (2 * q h) ≤ (r h : ℝ) := by
    intro h
    have h1 : Q_num / q h - 1 < (r h : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 2 ≤ Q_num / q h := by
      rw [le_div_iff₀ (hq_pos h)]
      have hR4 : (4 : ℝ) ≤ (R_base : ℝ) := by exact_mod_cast hR_ge4
      calc 2 * q h ≤ 2 * q_last := by linarith [hq_le_last h]
        _ ≤ q_last * 4 := by linarith [(hq_pos ⟨m - 1, by omega⟩).le]
        _ ≤ Q_num := mul_le_mul_of_nonneg_left hR4 (hq_pos _).le
    have h3 : Q_num / (2 * q h) ≤ Q_num / q h - 1 := by
      have : Q_num / (2 * q h) = (Q_num / q h) / 2 := by ring
      linarith
    linarith
  have hr_le : ∀ h : Fin m, (r h : ℝ) ≤ Q_num / q h := fun h =>
    Nat.floor_le (div_nonneg hQ_num_pos.le (hq_pos h).le)
  have hr_pos : ∀ h : Fin m, 0 < r h := by
    intro h
    have : (0 : ℝ) < (r h : ℝ) :=
      lt_of_lt_of_le (div_pos hQ_num_pos (mul_pos (by norm_num) (hq_pos h))) (hr_ge h)
    exact_mod_cast this
  have hr_dec : ∀ h : Fin (m - 1),
      (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ) := by
    intro h
    have hstep := hq_step h
    have h1 := hr_le ⟨h.1 + 1, by omega⟩
    have h2 := hr_ge ⟨h.1, by omega⟩
    have h3 : Q_num / q ⟨h.1 + 1, by omega⟩ ≤ Q_num / (step_q * q ⟨h.1, by omega⟩) :=
      div_le_div_of_nonneg_left hQ_num_pos.le (mul_pos (by linarith) (hq_pos _)) hstep
    have h4 : Q_num / (step_q * q ⟨h.1, by omega⟩) =
        η ^ (2 ^ (m - 1)) * (Q_num / (2 * q ⟨h.1, by omega⟩)) := by
      dsimp only [step_q]
      have hpow_ne : η ^ (2 ^ (m - 1)) ≠ 0 := (pow_pos hη0 _).ne'
      field_simp
    calc (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ Q_num / q ⟨h.1 + 1, by omega⟩ := h1
      _ ≤ Q_num / (step_q * q ⟨h.1, by omega⟩) := h3
      _ = η ^ (2 ^ (m - 1)) * (Q_num / (2 * q ⟨h.1, by omega⟩)) := h4
      _ ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hη0.le _)
  have hrq_ge : ∀ h : Fin m, Q_num / 2 ≤ (r h : ℝ) * q h := by
    intro h
    have := mul_le_mul_of_nonneg_right (hr_ge h) (hq_pos h).le
    have hq_ne : q h ≠ 0 := (hq_pos h).ne'
    have heq : Q_num / (2 * q h) * q h = Q_num / 2 := by field_simp
    linarith
  have hrq_le : ∀ h : Fin m, (r h : ℝ) * q h ≤ Q_num := by
    intro h
    have := mul_le_mul_of_nonneg_right (hr_le h) (hq_pos h).le
    have hq_ne : q h ≠ 0 := (hq_pos h).ne'
    have heq : Q_num / q h * q h = Q_num := by field_simp
    linarith
  let Q_tot : ℝ := ∑ h : Fin m, (r h : ℝ) * q h
  have hQ_tot_ge : (m : ℝ) * Q_num / 2 ≤ Q_tot := by
    calc (m : ℝ) * Q_num / 2 = ∑ _h : Fin m, Q_num / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Q_tot := Finset.sum_le_sum fun h _ => hrq_ge h
  have hQ_tot_pos : 0 < Q_tot := lt_of_lt_of_le (by positivity) hQ_tot_ge
  have hr_le0 : ∀ h : Fin m, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ) := fun h => by
    exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_left hQ_num_pos.le (hq_pos _)
      (hq_mono ⟨0, hm_pos⟩ h (Nat.zero_le _)))
  obtain ⟨B_23, B_Inf, P, hB23_sub, hB23_bal, hBInf_bal, hP0, hP_hom, hP_supp, hQ_supp, hlogP_le⟩ :=
    hyperplane_finiteness_poly hm_pos hn B_int δ hδ hm_gt C_B hCB_pos rfl q hq_pos q_last
      hq_le_last R_base hR_ceil Q_num hQ_num_pos rfl r hr_pos hr_ge hr_le0 hrq_le Q_tot
      hQ_tot_pos rfl hQ_tot_ge
  -- Apply `hyperplane_roth_lemma` to `P`!
  have hH_roth : ∀ h : Fin m,
      Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) ≤
        η ^ (2 ^ (m - 1)) * (r h : ℝ) * ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by
    intro h
    have hlogCB_nn : 0 ≤ Real.log (C_B : ℝ) := Real.log_nonneg (by exact_mod_cast hCB_pos)
    have hlogCK_nn : 0 ≤ Real.log (C * K_inf) := Real.log_nonneg (by nlinarith)
    have hLHS : Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) ≤
        C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
      have h1 : (2 + (m : ℝ) * Real.log (C_B : ℝ) + 4 * (m : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) ≤
          C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        dsimp only [C_pre]
        nlinarith
      linarith [hlogP_le, h1]
    have hr0_Q : (r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ ≤ Q_num := hrq_le ⟨0, hm_pos⟩
    have hQ0_le : 16 * ((n : ℝ) - 1) * C_pre / (η ^ (2 ^ (m - 1)) * ρ) ≤ q ⟨0, hm_pos⟩ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (hq_ge ⟨0, hm_pos⟩).1
    have hpow_pos : 0 < η ^ (2 ^ (m - 1)) := pow_pos hη0 _
    have hQ_Cpre : C_pre * (r ⟨0, hm_pos⟩ : ℝ) ≤
        η ^ (2 ^ (m - 1)) * (Q_num * ρ / (16 * ((n : ℝ) - 1))) := by
      have h1 : 16 * ((n : ℝ) - 1) * C_pre ≤ η ^ (2 ^ (m - 1)) * ρ * q ⟨0, hm_pos⟩ := by
        rw [div_le_iff₀ (mul_pos hpow_pos hρ)] at hQ0_le
        linarith
      have h2 : 16 * ((n : ℝ) - 1) * (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) ≤
          η ^ (2 ^ (m - 1)) * ρ * ((r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩) := by
        calc 16 * ((n : ℝ) - 1) * (C_pre * (r ⟨0, hm_pos⟩ : ℝ))
            = (16 * ((n : ℝ) - 1) * C_pre) * (r ⟨0, hm_pos⟩ : ℝ) := by ring
          _ ≤ (η ^ (2 ^ (m - 1)) * ρ * q ⟨0, hm_pos⟩) * (r ⟨0, hm_pos⟩ : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = η ^ (2 ^ (m - 1)) * ρ * ((r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩) := by ring
      have h3 : 16 * ((n : ℝ) - 1) * (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) ≤
          η ^ (2 ^ (m - 1)) * ρ * Q_num :=
        h2.trans (mul_le_mul_of_nonneg_left hr0_Q (by positivity))
      rw [← le_div_iff₀' (by positivity : 0 < 16 * ((n : ℝ) - 1))] at h3
      calc C_pre * (r ⟨0, hm_pos⟩ : ℝ)
          ≤ η ^ (2 ^ (m - 1)) * ρ * Q_num / (16 * ((n : ℝ) - 1)) := h3
        _ = η ^ (2 ^ (m - 1)) * (Q_num * ρ / (16 * ((n : ℝ) - 1))) := by ring
    have hRHS : Q_num * ρ / (16 * ((n : ℝ) - 1)) ≤
        (r h : ℝ) * ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by
      have h1 := mul_le_mul (hr_ge h) (hrat_ge h)
        (div_nonneg (mul_nonneg hρ.le (hq_pos h).le) (by linarith [hn1_pos])) (Nat.cast_nonneg _)
      have hq_ne : q h ≠ 0 := (hq_pos h).ne'
      have heq : (Q_num / (2 * q h)) * (ρ * q h / (8 * ((n : ℝ) - 1))) =
          Q_num * ρ / (16 * ((n : ℝ) - 1)) := by field_simp; ring
      linarith
    calc Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ)
        ≤ C_pre * (r ⟨0, hm_pos⟩ : ℝ) := hLHS
      _ ≤ η ^ (2 ^ (m - 1)) * (Q_num * ρ / (16 * ((n : ℝ) - 1))) := hQ_Cpre
      _ ≤ η ^ (2 ^ (m - 1)) * ((r h : ℝ) *
            ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ))) :=
          mul_le_mul_of_nonneg_left hRHS hpow_pos.le
      _ = η ^ (2 ^ (m - 1)) * (r h : ℝ) *
            ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by ring
  obtain ⟨j, hj_sum, x_rat, hx_orth, hx_ne⟩ :=
    hyperplane_roth_lemma hm_pos P hP0 r hr_pos hP_hom w i₀ j₀ hj₀_ne hw_nz η hη0 hη1 hr_dec
      hH_roth
  exact hyperplane_finiteness_eval hm_pos hn A cInf c2 c3 hc2 hc3 C hC ρ hρ rfl D_A A_int B_int
    hA_int_eq hA_int_det hBA_int cAbs hcAbs_nn hcInf_abs hc2_abs hc3_abs δ hδ rfl η
    (min_le_right _ _) C_B hCB_pos rfl A_int_max
    (fun p => Finset.le_sup (f := fun p : Fin n × Fin n => (A_int p.1 p.2).natAbs)
      (Finset.mem_univ p))
    K_inf hK_inf_ge1 hK_inf_nn (le_max_right _ _) C_pre hC_pre_pos rfl q hq_pos
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (hq_ge ⟨0, hm_pos⟩).1)
    y hli hy_inf hy_2 hy_3 w hw_orth i₀ hw_nz Q_num hQ_num_pos r hr_pos hr_le0 hrq_le Q_tot
    hQ_tot_pos rfl hQ_tot_ge B_23 B_Inf hB23_sub hB23_bal hBInf_bal
    P hP0 hP_hom hP_supp hQ_supp hlogP_le j hj_sum x_rat hx_orth hx_ne

end MainTheorem

end Erdos1062Hyperplane

