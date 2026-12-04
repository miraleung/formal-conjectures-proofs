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
public import Erdos1062.Ws43.Erdos1062Compound
public import Erdos1062.Ws43.Erdos1062Lattice
public import Erdos1062.Ws43.Erdos1062Davenport
public import Erdos1062.Ws43.Erdos1062HyperplaneFiniteness

/-!
# Proof of the Three-Place Rational Subspace Theorem

This module proves `Erdos1062.ThreePlaceSubspaceHypothesis` (Theorem 7.1) by combining:
- `Erdos1062Lattice` (`step3_succMin_gap`, LLL reduction, and Davenport rounding),
- `Erdos1062Davenport` (Davenport's lemma in `ℝ^N` and lattice successive-minima bounds),
- `Erdos1062Compound` (exterior compound reduction and `hyperplane_recovery`), and
- `Erdos1062HyperplaneFiniteness` (`hyperplane_finiteness`).
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators Matrix
open Erdos1062Davenport Erdos1062Hyperplane

section Helpers

private lemma lambdaMem_of_padicNorm_le {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ)
    (x : Fin d → ℤ)
    (hx2 : ∀ i, (padicNorm 2 (x i) : ℝ) ≤ Real.exp (c2 i * q))
    (hx3 : ∀ i, (padicNorm 3 (x i) : ℝ) ≤ Real.exp (c3 i * q)) :
    LambdaMem c2 c3 q x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro i
  by_cases hxi : x i = 0
  · simp [hxi]
  · have h_padic_dvd : ∀ (p : ℕ) [Fact p.Prime] (cp : ℝ),
        (padicNorm p (x i) : ℝ) ≤ Real.exp (cp * q) →
        (p : ℤ) ^ Nat.ceil (-cp * q / Real.log p) ∣ x i := by
      intro p _ cp hxp
      have hx_q : (x i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxi
      have hx_nat : (x i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hxi
      have hp_gt1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hlogp : 0 < Real.log p := Real.log_pos hp_gt1
      have hval_eq : padicValRat p (x i : ℚ) = (padicValNat p (x i).natAbs : ℤ) := by
        rw [padicValRat.of_int]
        rfl
      have hnorm_eq : (padicNorm p (x i) : ℝ) = (p : ℝ) ^ (-(padicValNat p (x i).natAbs : ℤ)) := by
        rw [padicNorm.eq_zpow_of_nonzero hx_q, hval_eq]
        push_cast
        rfl
      rw [hnorm_eq] at hxp
      have hexp_p : Real.exp (-(padicValNat p (x i).natAbs : ℝ) * Real.log p) =
          (p : ℝ) ^ (-(padicValNat p (x i).natAbs : ℤ)) := by
        rw [← Real.rpow_intCast (p : ℝ) (-(padicValNat p (x i).natAbs : ℤ)),
          Real.rpow_def_of_pos (by positivity)]
        simp only [Int.cast_neg, Int.cast_natCast]
        ring
      rw [← hexp_p] at hxp
      have harg_le : -(padicValNat p (x i).natAbs : ℝ) * Real.log p ≤ cp * q :=
        Real.exp_le_exp.mp hxp
      have hdiv_le : -cp * q / Real.log p ≤ (padicValNat p (x i).natAbs : ℝ) := by
        rw [div_le_iff₀ hlogp]
        linarith
      have hceil_le : Nat.ceil (-cp * q / Real.log p) ≤ padicValNat p (x i).natAbs :=
        Nat.ceil_le.mpr hdiv_le
      have hdvd_nat : p ^ Nat.ceil (-cp * q / Real.log p) ∣ (x i).natAbs :=
        (pow_dvd_pow p hceil_le).trans pow_padicValNat_dvd
      exact Int.natCast_dvd.mpr hdvd_nat
    have h2 : (2 : ℤ) ^ uExp c2 q i ∣ x i := h_padic_dvd 2 (c2 i) (hx2 i)
    have h3 : (3 : ℤ) ^ vExp c3 q i ∣ x i := h_padic_dvd 3 (c3 i) (hx3 i)
    have hcop : IsCoprime ((2 : ℤ) ^ uExp c2 q i) ((3 : ℤ) ^ vExp c3 q i) := by
      refine IsCoprime.pow ?_
      exact (by decide : IsCoprime (2 : ℤ) 3)
    exact hcop.mul_dvd h2 h3

private lemma proper_span_singleton {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℚ) :
    Submodule.span ℚ ({v} : Set (Fin d → ℚ)) ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin d → ℚ))) ≤ 1 :=
    finrank_span_le_card ({v} : Set (Fin d → ℚ)) |>.trans (by simp)
  have h2 : Module.finrank ℚ (Fin d → ℚ) = d := Module.finrank_fin_fun ℚ
  rw [htop, finrank_top, h2] at h1
  omega

private lemma small_q_finset {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : IsUnit A.det) (cInf : Fin d → ℝ) (Q₀ : ℝ) (_hQ₀ : 0 ≤ Q₀) :
    ∃ S : Finset (Submodule ℚ (Fin d → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → q ≤ Q₀ → ∀ (x : Fin d → ℤ),
        (∀ i, |(∑ j, (A i j : ℝ) * (x j : ℝ))| ≤ Real.exp (cInf i * q)) →
        ∃ W ∈ S, (fun i => (x i : ℚ)) ∈ W := by
  let Ainv := A⁻¹
  let M : ℝ := ∑ r : Fin d, ∑ i : Fin d, |(Ainv r i : ℝ)|
  let cMax : ℝ := ∑ i : Fin d, |cInf i|
  let B : ℕ := Nat.ceil (M * Real.exp (cMax * Q₀)) + 1
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S : Finset (Submodule ℚ (Fin d → ℚ)) :=
    box.image (fun x => Submodule.span ℚ ({(fun i => (x i : ℚ))} : Set (Fin d → ℚ)))
  refine ⟨S, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨x, _, rfl⟩
    exact proper_span_singleton hd _
  · intro q hq hqQ x hx_inf
    have hAx_le : ∀ i : Fin d, |∑ j, (A i j : ℝ) * (x j : ℝ)| ≤ Real.exp (cMax * Q₀) := by
      intro i
      refine (hx_inf i).trans (Real.exp_le_exp.mpr ?_)
      have hci : cInf i ≤ cMax :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |cInf j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i))
      have hq_nn : 0 ≤ q := hq
      have hcMax_nn : 0 ≤ cMax := Finset.sum_nonneg fun j _ => abs_nonneg _
      calc cInf i * q ≤ cMax * q := mul_le_mul_of_nonneg_right hci hq_nn
        _ ≤ cMax * Q₀ := mul_le_mul_of_nonneg_left hqQ hcMax_nn
    have hx_eq : (fun j => (x j : ℝ)) =
        Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ (A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) := by
      have hmul : Ainv.map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ) = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, ← Rat.cast_mul,
          ← Rat.cast_sum]
        have h1 : (∑ k, Ainv i k * A k j) = (Ainv * A) i j := rfl
        rw [h1, Matrix.nonsing_inv_mul A hA, Matrix.one_apply]
        split_ifs <;> simp
      rw [Matrix.mulVec_mulVec, hmul]
      ext j; simp
    have hx_mem : x ∈ box := by
      rw [Fintype.mem_piFinset]
      intro r
      rw [Finset.mem_Icc]
      have hxr : |(x r : ℝ)| ≤ M * Real.exp (cMax * Q₀) := by
        have hcomp := congrFun hx_eq r
        rw [hcomp, Matrix.mulVec_eq_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i : Fin d,
            |(Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r *
              (A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) i| ≤
            |(Ainv r i : ℝ)| * Real.exp (cMax * Q₀) := by
          intro i
          rw [abs_mul]
          have hT : (Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r = (Ainv r i : ℝ) := rfl
          rw [hT]
          have hAi : |(A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) i| ≤
              Real.exp (cMax * Q₀) := by
            simpa [Matrix.mulVec, dotProduct] using hAx_le i
          exact mul_le_mul_of_nonneg_left hAi (abs_nonneg _)
        refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
        rw [← Finset.sum_mul]
        have hsum_le : ∑ i : Fin d, |(Ainv r i : ℝ)| ≤ M :=
          Finset.single_le_sum (f := fun s => ∑ i : Fin d, |(Ainv s i : ℝ)|)
            (fun s _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        exact mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
      have hx_le_B : |(x r : ℝ)| ≤ (B : ℝ) := by
        have h1 : M * Real.exp (cMax * Q₀) ≤ Nat.ceil (M * Real.exp (cMax * Q₀)) := Nat.le_ceil _
        have h2 : (Nat.ceil (M * Real.exp (cMax * Q₀)) : ℝ) ≤ (B : ℝ) := by
          dsimp [B]; push_cast; linarith
        linarith
      have hxZ : |x r| ≤ (B : ℤ) := by exact_mod_cast hx_le_B
      exact abs_le.mp hxZ
    refine ⟨Submodule.span ℚ ({(fun i => (x i : ℚ))} : Set (Fin d → ℚ)),
      Finset.mem_image_of_mem _ hx_mem, Submodule.subset_span rfl⟩

private lemma lll_davenport_with_norms {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (q : ℝ)
    (k : Fin (d - 1))
    (hgap : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
      succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩) :
    ∃ (Z : Matrix (Fin d) (Fin d) ℤ), IsUnit Z.det ∧
      let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
      (∀ i, LambdaMem c2 c3 q (h i)) ∧
      LinearIndependent ℚ (fun i r => (h i r : ℚ)) ∧
      (∀ i, euclidNorm (TqMat A cInf q *ᵥ (fun r => (h i r : ℝ))) ≤
        (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin (BqMat A cInf c2 c3 q) i) ∧
      ∀ x : Fin d → ℤ, LambdaMem c2 c3 q x →
        (∀ i, |(TqMat A cInf q *ᵥ (fun r => (x r : ℝ))) i| ≤ 1) →
        (fun r => (x r : ℚ)) ∈ Submodule.span ℚ
          (Set.range fun j : Fin (k.val + 1) => fun r => (h ⟨j.val, by omega⟩ r : ℚ)) := by
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced Bq hBq
  refine ⟨Z, hZ, ?_⟩
  let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
  refine ⟨fun i => (lambdaMem_iff_exists_mulVec c2 c3 q (h i)).mpr ⟨Z i, rfl⟩, ?_, ?_, ?_⟩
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
      intro i; ext r
      simp [Mq, h, DqInt, Matrix.mul_apply, Matrix.mulVec_diagonal, Matrix.diagonal_apply, mul_comm]
    have hMq_eq : (fun i r => (h i r : ℚ)) = Mq := (funext hrow).symm
    rwa [hMq_eq]
  · intro i
    have hb_eq : zRowBasis Bq Z i = TqMat A cInf q *ᵥ (fun r => (h i r : ℝ)) := by
      dsimp [zRowBasis, Bq, BqMat, h]
      rw [← Matrix.mulVec_mulVec]
      congr 1; ext r; simp [DqInt, Matrix.mulVec_diagonal]
    rw [← hb_eq]
    exact euclidNorm_zRowBasis_le_pow_succMin (by omega) Bq hBq Z hZ hred hlov i
  · intro x hx_mem hx_box
    obtain ⟨y, rfl⟩ := (lambdaMem_iff_exists_mulVec c2 c3 q x).mp hx_mem
    let z : Fin d → ℤ := Z.det • (Zᵀ.adjugate *ᵥ y)
    have hz_eq : Zᵀ *ᵥ z = y := by
      have h1 : Zᵀ * Zᵀ.adjugate = Z.det • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        rw [Matrix.mul_adjugate, Matrix.det_transpose]
      calc Zᵀ *ᵥ z
          = Z.det • (Zᵀ *ᵥ (Zᵀ.adjugate *ᵥ y)) := by dsimp only [z]; rw [Matrix.mulVec_smul]
        _ = Z.det • ((Zᵀ * Zᵀ.adjugate) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = (Z.det * Z.det) • y := by rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
        _ = y := by rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hx_sum : DqInt c2 c3 q *ᵥ y = ∑ i : Fin d, z i • h i := by
      ext r
      have hy_r : y r = ∑ i : Fin d, Z i r * z i := by
        have := congrFun hz_eq r
        simpa [Matrix.mulVec, dotProduct] using this.symm
      simp only [h, DqInt, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    let b := zRowBasis Bq Z
    have hb_eq : ∀ i : Fin d, b i = TqMat A cInf q *ᵥ (fun r => (h i r : ℝ)) := by
      intro i; dsimp only [b, zRowBasis, Bq]; rw [BqMat, ← Matrix.mulVec_mulVec]
      congr 1; ext r; simp [h, DqInt, Matrix.mulVec_diagonal]
    let v : Fin d → ℝ := TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ))
    have hv_sum : v = ∑ i : Fin d, (z i : ℝ) • b i := by
      have hcast : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) =
          ∑ i : Fin d, (z i : ℝ) • (fun r => (h i r : ℝ)) := by
        ext r; have := congrFun hx_sum r; simp [this]
      rw [show v = TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) from rfl, hcast,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, hb_eq i]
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
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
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
            have ht' : d - 1 - j.val < t := by have : i.val < j.val := hij; omega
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
              rw [h0, add_zero]; rfl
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
          simp_rw [hterm]; simp
        have hcs := abs_dotProduct_le_euclidNorm v (gsVec b i)
        rw [hdot, abs_mul, abs_of_nonneg (euclidNormSq_nonneg _), ← euclidNorm_sq] at hcs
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
      · rw [ite_eq_left hik]; rfl
      · rw [ite_eq_right hik]
        have hzi : z i = 0 := hz_zero (d - 1 - i.val) i (by omega) (by omega)
        simp [hzi]
    rw [hx_rat]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.val ≤ k.val
    · rw [ite_eq_left hik]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i.val, by omega⟩, rfl⟩
    · rw [ite_eq_right hik]; exact Submodule.zero_mem _

private lemma compoundMatrix_diagonal {R : Type*} [CommRing R] {d m : ℕ} (f : Fin d → R) :
    compoundMatrix m (Matrix.diagonal f) =
      Matrix.diagonal (fun I : MultiIndex d m => ∏ a : Fin m, f (I.1 a)) := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [ite_eq_left rfl]
    have hsub : (Matrix.diagonal f).submatrix I.1 I.1 = Matrix.diagonal (fun a => f (I.1 a)) := by
      ext a b
      simp [Matrix.diagonal_apply, I.2.injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
  · rw [ite_eq_right hIJ]
    have hne : ∃ a : Fin m, I.1 a ∉ Set.range J.1 := by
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
        ext x; simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
      exact hIJ (Subtype.ext ((StrictMono.range_inj_of_wellFoundedLT I.2 J.2).mp hrange))
    rcases hne with ⟨a, ha⟩
    have hrow : ∀ b : Fin m, ((Matrix.diagonal f).submatrix I.1 J.1) a b = 0 := by
      intro b
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      rw [ite_eq_right]
      intro heq
      exact ha ⟨b, heq.symm⟩
    exact Matrix.det_eq_zero_of_row_eq_zero a hrow

private lemma abs_det_compoundMatrix_isUnit_int {d m : ℕ} (Z : Matrix (Fin d) (Fin d) ℤ)
    (hZ : IsUnit Z.det) :
    |(compoundMatrix m Z).det| = 1 := by
  let Zinv : Matrix (Fin d) (Fin d) ℤ := Z.det • Z.adjugate
  have hmul : Z * Zinv = 1 := by
    dsimp [Zinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases Int.isUnit_iff.mp hZ with h | h <;> simp [h]
  have hcm : compoundMatrix m Z * compoundMatrix m Zinv = 1 := by
    rw [← compoundMatrix_mul, hmul, compoundMatrix_one]
  have hdet : (compoundMatrix m Z).det * (compoundMatrix m Zinv).det = 1 := by
    rw [← Matrix.det_mul, hcm, Matrix.det_one]
  have hunit : IsUnit (compoundMatrix m Z).det := IsUnit.of_mul_eq_one _ hdet
  rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]

private lemma prod_multiIndex_prod_eq_pow {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (g : Fin d → ℝ) (hg : ∀ j, 0 < g j) :
    ∏ J : MultiIndex d m, ∏ a : Fin m, g (J.1 a) =
      (∏ j : Fin d, g j) ^ Nat.choose (d - 1) (m - 1) := by
  have hsum := sum_compoundProfile hm1 hmd (fun j => Real.log (g j))
  have hexp := congrArg Real.exp hsum
  have hL : Real.exp (∑ I : MultiIndex d m, compoundProfile m (fun j => Real.log (g j)) I) =
      ∏ I : MultiIndex d m, ∏ a : Fin m, g (I.1 a) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun I _ => ?_
    dsimp [compoundProfile]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => Real.exp_log (hg (I.1 a))
  have hR : Real.exp ((Nat.choose (d - 1) (m - 1) : ℝ) * ∑ i : Fin d, Real.log (g i)) =
      (∏ i : Fin d, g i) ^ Nat.choose (d - 1) (m - 1) := by
    rw [Real.exp_nat_mul, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (hg i)
  rw [hL, hR] at hexp
  exact hexp

private lemma multiIndex_le_compPrefixIndex {d k' : ℕ} (hk' : k' < d)
    (J : MultiIndex d (d - k')) (a : Fin (d - k')) :
    J.1 a ≤ (compPrefixIndex d k' hk'.le).1 a := by
  change (J.1 a).val ≤ k' + a.val
  have hmono : ∀ t (ht : a.val + t < d - k'),
      (J.1 a).val + t ≤ (J.1 ⟨a.val + t, ht⟩).val := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hlt : (⟨a.val + t, by omega⟩ : Fin (d - k')) < ⟨a.val + (t + 1), ht⟩ := by
        change a.val + t < a.val + (t + 1); omega
      have h2 := J.2 hlt
      change (J.1 ⟨a.val + t, by omega⟩).val < (J.1 ⟨a.val + (t + 1), ht⟩).val at h2
      omega
  have hlast := hmono (d - k' - 1 - a.val) (by omega)
  have hlt_d : (J.1 ⟨a.val + (d - k' - 1 - a.val), by omega⟩).val < d := Fin.isLt _
  omega

private lemma multiIndex_ne_compPrefixIndex_zero {d k' : ℕ} (hk' : k' < d)
    (J : MultiIndex d (d - k')) (hJ : J ≠ compPrefixIndex d k' hk'.le) :
    (J.1 ⟨0, by omega⟩).val < k' := by
  by_contra hge
  push Not at hge
  apply hJ
  apply Subtype.ext
  ext a
  have hle : (J.1 a).val ≤ k' + a.val := multiIndex_le_compPrefixIndex hk' J a
  have hmono : ∀ t : ℕ, (ht : t < d - k') → k' + t ≤ (J.1 ⟨t, ht⟩).val := by
    intro t
    induction t with
    | zero => intro _; simpa using hge
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hlt : (⟨t, by omega⟩ : Fin (d - k')) < ⟨t + 1, ht⟩ := by
        change t < t + 1; omega
      have h2 := J.2 hlt
      change (J.1 ⟨t, by omega⟩).val < (J.1 ⟨t + 1, ht⟩).val at h2
      omega
  have hge_a := hmono a.val a.isLt
  have h_eq : (⟨a.val, a.isLt⟩ : Fin (d - k')) = a := Fin.ext rfl
  rw [h_eq] at hge_a
  change (J.1 a).val = k' + a.val
  omega

private lemma exists_sorted_equiv_with_last {N : ℕ} (hN : 1 ≤ N)
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = N)
    (f : α → ℝ) (a_max : α) (hmax : ∀ a, f a ≤ f a_max) :
    ∃ τ : Fin N ≃ α, τ ⟨N - 1, by omega⟩ = a_max ∧ Monotone (f ∘ τ) := by
  classical
  let S : Finset α := Finset.univ.erase a_max
  let r : α → α → Bool := fun x y => decide (f x ≤ f y)
  let L₁ : List α := S.toList.mergeSort (fun x y => r x y)
  have hperm₁ : L₁.Perm S.toList := List.mergeSort_perm _ _
  have hnodup₁ : L₁.Nodup := hperm₁.nodup_iff.mpr S.nodup_toList
  have hsorted₁ : L₁.Pairwise (fun x y => f x ≤ f y) := by
    have hpw := List.pairwise_mergeSort (le := fun x y => r x y)
      (fun a b c => by simp only [r, decide_eq_true_eq]; exact le_trans)
      (fun a b => by simp only [r, decide_eq_true_eq, Bool.or_eq_true]; exact le_total (f a) (f b))
      S.toList
    exact hpw.imp (fun {x y} h => by simpa [r, decide_eq_true_eq] using h)
  let L : List α := L₁ ++ [a_max]
  have hnot : a_max ∉ L₁ := by
    rw [hperm₁.mem_iff, Finset.mem_toList]
    exact Finset.notMem_erase a_max Finset.univ
  have hnodup : L.Nodup := hnodup₁.append (List.nodup_singleton a_max) (by
    intro x hx hy; rw [List.mem_singleton] at hy; subst hy; exact hnot hx)
  have hlen₁ : L₁.length = N - 1 := by
    rw [hperm₁.length_eq, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ a_max),
      Finset.card_univ, hcard]
  have hlen : L.length = N := by
    dsimp [L]; rw [List.length_append, hlen₁, List.length_singleton]; omega
  have hsorted : L.Pairwise (fun x y => f x ≤ f y) := by
    rw [List.pairwise_append]
    refine ⟨hsorted₁, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    exact hmax x
  let g : Fin N → α := fun i => L[i.val]'(by rw [hlen]; exact i.isLt)
  have hg_inj : Function.Injective g := by
    intro i j hij
    ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  let τ : Fin N ≃ α := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Fintype.card_fin, hcard]⟩)
  refine ⟨τ, ?_, ?_⟩
  · show L[N - 1]'(by rw [hlen]; omega) = a_max
    dsimp [L]
    rw [List.getElem_append_right (by rw [hlen₁])]
    simp [hlen₁]
  · intro i j hij
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
      exact List.pairwise_iff_getElem.mp hsorted i.val j.val (by rw [hlen]; exact i.isLt)
        (by rw [hlen]; exact j.isLt) hlt

private def intRoundVec {N M : ℕ} (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ) :
    ℕ → (Fin M → ℤ)
  | 0 => if h : 0 < N then y ⟨0, h⟩ else 0
  | b + 1 =>
    if hb : b + 1 < N then
      y ⟨b + 1, hb⟩ -
        ∑ a : Fin (b + 1), c ⟨a.val, by omega⟩ ⟨b + 1, hb⟩ • intRoundVec y c a.val
    else 0

private lemma intRoundVec_eq {N M : ℕ} (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ)
    (b : Fin N) :
    intRoundVec y c b.val =
      y b - ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < b),
        c a b • intRoundVec y c a.val := by
  rcases b with ⟨b, hb⟩
  cases b with
  | zero =>
    have h0 : Finset.univ.filter (fun a : Fin N => a < ⟨0, hb⟩) = ∅ := by
      ext a; simp [Fin.lt_def]
    simp [intRoundVec, hb, h0]
  | succ b =>
    simp only [intRoundVec, dite_eq_left hb]
    congr 1
    symm
    refine (Finset.sum_bij (s := Finset.univ)
      (t := Finset.univ.filter (fun a : Fin N => a < ⟨b + 1, hb⟩))
      (fun (a : Fin (b + 1)) _ => (⟨a.val, Nat.lt_of_lt_of_le a.isLt hb.le⟩ : Fin N))
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun a ha => ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)).symm

private lemma padicNorm_intRoundVec_le {N M : ℕ} (p : ℕ) [Fact p.Prime]
    (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ) (I : Fin M) (B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ b : Fin N, (padicNorm p (y b I : ℚ) : ℝ) ≤ B) :
    ∀ k : ℕ, k < N → (padicNorm p (intRoundVec y c k I : ℚ) : ℝ) ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [show intRoundVec y c k = intRoundVec y c (⟨k, hk⟩ : Fin N).val from rfl,
      intRoundVec_eq y c ⟨k, hk⟩]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_sum, Int.cast_mul]
    have h1 : (padicNorm p ((y ⟨k, hk⟩ I : ℚ) -
        ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
          (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) ≤
        max (padicNorm p (y ⟨k, hk⟩ I : ℚ) : ℝ)
          (padicNorm p (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
            (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) := by
      have hna : padicNorm p ((y ⟨k, hk⟩ I : ℚ) -
          ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
            (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) ≤
          max (padicNorm p (y ⟨k, hk⟩ I : ℚ))
            (padicNorm p (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
              (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ))) := by
        rw [sub_eq_add_neg]
        exact (padicNorm.nonarchimedean (p := p)).trans_eq (by rw [padicNorm.neg])
      exact_mod_cast hna
    refine h1.trans (max_le (hy ⟨k, hk⟩) ?_)
    have hsum_padic : ∀ s : Finset (Fin N),
        (∀ a ∈ s, (padicNorm p ((c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) ≤ B) →
        (padicNorm p (∑ a ∈ s, (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) ≤ B := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa [padicNorm.zero] using hB
      | @insert a s has ihs =>
        rw [Finset.sum_insert has]
        have hna' : (padicNorm p ((c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ) +
            ∑ x ∈ s, (c x ⟨k, hk⟩ : ℚ) * (intRoundVec y c x.val I : ℚ)) : ℝ) ≤
            max (padicNorm p ((c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ)
              (padicNorm p (∑ x ∈ s, (c x ⟨k, hk⟩ : ℚ) * (intRoundVec y c x.val I : ℚ)) : ℝ) := by
          simpa only [Rat.cast_max] using
            Rat.cast_le (K := ℝ).mpr (padicNorm.nonarchimedean (p := p) (q := _) (r := _))
        exact hna'.trans (max_le (hs a (Finset.mem_insert_self a s))
          (ihs fun x hx => hs x (Finset.mem_insert_of_mem hx)))
    refine hsum_padic _ fun a ha => ?_
    have hak : a.val < k := (Finset.mem_filter.mp ha).2
    rw [padicNorm.mul]
    push_cast
    have hc_le : (padicNorm p (c a ⟨k, hk⟩ : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast padicNorm.of_int (c a ⟨k, hk⟩)
    have ha_le : (padicNorm p (intRoundVec y c a.val I : ℚ) : ℝ) ≤ B :=
      ih a.val hak a.isLt
    calc (padicNorm p (c a ⟨k, hk⟩ : ℚ) : ℝ) *
          (padicNorm p (intRoundVec y c a.val I : ℚ) : ℝ)
        ≤ 1 * B := mul_le_mul hc_le ha_le (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by norm_num)
      _ = B := one_mul B

private lemma span_intRoundVec_eq {N M : ℕ} (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ)
    (k : ℕ) (hk : k ≤ N) :
    Submodule.span ℚ (Set.range fun b : Fin k =>
      fun I => (intRoundVec y c b.val I : ℚ)) =
    Submodule.span ℚ (Set.range fun b : Fin k =>
      fun I => (y ⟨b.val, by omega⟩ I : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      by_cases hbk : b.val < k
      · have hmem : (fun I => (intRoundVec y c b.val I : ℚ)) ∈
            Submodule.span ℚ (Set.range fun a : Fin k =>
              fun I => (intRoundVec y c a.val I : ℚ)) :=
          Submodule.subset_span ⟨⟨b.val, hbk⟩, rfl⟩
        rw [ih'] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨a.val, by omega⟩, rfl⟩
      · have hbk_eq : b.val = k := by omega
        have heq := intRoundVec_eq y c ⟨b.val, by omega⟩
        have hcast : (fun I => (intRoundVec y c b.val I : ℚ)) =
            (fun I => (y ⟨b.val, by omega⟩ I : ℚ)) -
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨b.val, by omega⟩),
              (c a ⟨b.val, by omega⟩ : ℚ) • (fun I => (intRoundVec y c a.val I : ℚ)) := by
          ext I; have := congrFun heq I; simp [this]
        dsimp only
        rw [hcast]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨b, rfl⟩)
          (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
        have hak : a.val < k := by
          have := (Finset.mem_filter.mp ha).2
          change a.val < b.val at this
          omega
        have hmem : (fun I => (intRoundVec y c a.val I : ℚ)) ∈
            Submodule.span ℚ (Set.range fun a' : Fin k =>
              fun I => (intRoundVec y c a'.val I : ℚ)) :=
          Submodule.subset_span ⟨⟨a.val, hak⟩, rfl⟩
        rw [ih'] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a', rfl⟩
        exact ⟨⟨a'.val, by omega⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      by_cases hbk : b.val < k
      · have hmem : (fun I => (y ⟨b.val, by omega⟩ I : ℚ)) ∈
            Submodule.span ℚ (Set.range fun a : Fin k =>
              fun I => (y ⟨a.val, by omega⟩ I : ℚ)) :=
          Submodule.subset_span ⟨⟨b.val, hbk⟩, rfl⟩
        rw [← ih'] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨a.val, by omega⟩, rfl⟩
      · have hbk_eq : b.val = k := by omega
        have heq := intRoundVec_eq y c ⟨b.val, by omega⟩
        have hcast : (fun I => (y ⟨b.val, by omega⟩ I : ℚ)) =
            (fun I => (intRoundVec y c b.val I : ℚ)) +
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨b.val, by omega⟩),
              (c a ⟨b.val, by omega⟩ : ℚ) • (fun I => (intRoundVec y c a.val I : ℚ)) := by
          ext I; have := congrFun heq I; simp [this]
        dsimp only
        rw [hcast]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨b, rfl⟩)
          (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
        have hak : a.val < k := by
          have := (Finset.mem_filter.mp ha).2
          change a.val < b.val at this
          omega
        exact Submodule.subset_span ⟨⟨a.val, by omega⟩, rfl⟩

private lemma linearIndependent_intRoundVec {N M : ℕ} (y : Fin N → (Fin M → ℤ))
    (c : Fin N → Fin N → ℤ) (k : ℕ) (hk : k ≤ N)
    (hli : LinearIndependent ℚ (fun b : Fin k => fun I => (y ⟨b.val, by omega⟩ I : ℚ))) :
    LinearIndependent ℚ (fun b : Fin k => fun I => (intRoundVec y c b.val I : ℚ)) := by
  have hspan := span_intRoundVec_eq y c k hk
  have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range fun b : Fin k =>
      fun I => (intRoundVec y c b.val I : ℚ))) = k := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (by dsimp [Set.finrank]; rw [Fintype.card_fin, hfin])

end Helpers

section MainProof

private lemma sum_cInf_grid_lt_zero {d m' N : ℕ} (hm'_pos : 1 ≤ m') (hm'_le : m' ≤ d)
    (hN_ge2 : 2 ≤ N) (hN_card : N = Fintype.card (MultiIndex d m'))
    (σ_coord : Fin N ≃ MultiIndex d m')
    (cInf c2 c3 : Fin d → ℝ) (ρ γ η C_cov q : ℝ) (hγ_pos : 0 < γ) (hη_pos : 0 < η)
    (hη_def : η = γ / (4 * (N : ℝ) * (m' : ℝ)))
    (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ)
    (π : Equiv.Perm (Fin N)) (τ : Fin N ≃ MultiIndex d m') (u : Fin d → ℤ) (μ : Fin d → ℝ)
    (hu_def : ∀ j, u j = ⌈μ j / η⌉)
    (h_sum_μ : ∑ j : Fin d, μ j ≤ ρ + |Real.log C_cov| / q)
    (h_logC_q : (Nat.choose (d - 1) (m' - 1) : ℝ) * (|Real.log C_cov| / q) ≤ γ / 4) :
    (∑ I : Fin N, (compoundProfile m' cInf (σ_coord I) +
        (∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η) -
        (if (π.symm I).val = N - 1 then γ else 0))) +
      (∑ I : Fin N, compoundProfile m' c2 (σ_coord I)) +
      (∑ I : Fin N, compoundProfile m' c3 (σ_coord I)) < 0 := by
  have h_inf_sum : (∑ I : Fin N, (compoundProfile m' cInf (σ_coord I) +
        (∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η) -
        (if (π.symm I).val = N - 1 then γ else 0))) =
      (∑ J : MultiIndex d m', compoundProfile m' cInf J) +
        (Nat.choose (d - 1) (m' - 1) : ℝ) * (∑ j : Fin d, (u j : ℝ) * η) - γ := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
    have h1 : ∑ I : Fin N, compoundProfile m' cInf (σ_coord I) =
        ∑ J : MultiIndex d m', compoundProfile m' cInf J :=
      Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
    have h2 : ∑ I : Fin N, ∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η =
        (Nat.choose (d - 1) (m' - 1) : ℝ) * ∑ j : Fin d, (u j : ℝ) * η := by
      have h_eq1 : ∑ I : Fin N, ∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η =
          ∑ J : MultiIndex d m', compoundProfile m' (fun j => (u j : ℝ) * η) J :=
        Fintype.sum_equiv (π.symm.trans τ) _ _ (fun _ => rfl)
      rw [h_eq1, sum_compoundProfile hm'_pos hm'_le]
    have h3 : ∑ I : Fin N, -(if (π.symm I).val = N - 1 then γ else 0) = -γ := by
      have h_eq1 : ∑ I : Fin N, -(if (π.symm I).val = N - 1 then γ else 0) =
          ∑ i : Fin N, -(if i.val = N - 1 then γ else 0) :=
        Fintype.sum_equiv π.symm _ _ (fun _ => rfl)
      rw [h_eq1, Finset.sum_neg_distrib]
      have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN_ge2
      have h_ite : (fun i : Fin N => if i.val = N - 1 then γ else 0) =
          (fun i : Fin N => if i = ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ then γ else 0) := by
        funext i; simp only [Fin.ext_iff]
      rw [h_ite, Finset.sum_ite_eq' Finset.univ (⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ : Fin N)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, h3]
  have h_c2_sum : ∑ I : Fin N, compoundProfile m' c2 (σ_coord I) =
      ∑ J : MultiIndex d m', compoundProfile m' c2 J :=
    Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
  have h_c3_sum : ∑ I : Fin N, compoundProfile m' c3 (σ_coord I) =
      ∑ J : MultiIndex d m', compoundProfile m' c3 J :=
    Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
  have h_prof_sum : (∑ J : MultiIndex d m', compoundProfile m' cInf J) +
      (∑ J : MultiIndex d m', compoundProfile m' c2 J) +
      (∑ J : MultiIndex d m', compoundProfile m' c3 J) =
      -(Nat.choose (d - 1) (m' - 1) : ℝ) * ρ := by
    rw [sum_compoundProfile hm'_pos hm'_le, sum_compoundProfile hm'_pos hm'_le,
      sum_compoundProfile hm'_pos hm'_le]
    have hsum_split : (∑ i : Fin d, cInf i) + (∑ i : Fin d, c2 i) + (∑ i : Fin d, c3 i) = -ρ := by
      simpa only [Finset.sum_add_distrib] using hsum
    rw [← mul_add, ← mul_add, hsum_split]; ring
  have h_u_sum : ∑ j : Fin d, (u j : ℝ) * η ≤ (∑ j : Fin d, μ j) + (d : ℝ) * η := by
    have hterm : ∀ j : Fin d, (u j : ℝ) * η ≤ μ j + η := by
      intro j
      have h1 : (u j : ℝ) < μ j / η + 1 := by rw [hu_def j]; exact Int.ceil_lt_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 hη_pos
      have hη_ne : η ≠ 0 := hη_pos.ne'
      rw [add_mul, one_mul, div_mul_cancel₀ _ hη_ne] at h2
      exact h2.le
    calc ∑ j : Fin d, (u j : ℝ) * η
        ≤ ∑ j : Fin d, (μ j + η) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin d, μ j) + (d : ℝ) * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have h_choose_d : (Nat.choose (d - 1) (m' - 1) : ℝ) * (d : ℝ) = (N : ℝ) * (m' : ℝ) := by
    have h1 := sum_compoundProfile hm'_pos hm'_le (fun _ : Fin d => (1 : ℝ))
    simp only [compoundProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    rw [← hN_card] at h1
    linarith
  have h_choose_η : (Nat.choose (d - 1) (m' - 1) : ℝ) * ((d : ℝ) * η) = γ / 4 := by
    rw [← mul_assoc, h_choose_d, hη_def]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hm'_ne : (m' : ℝ) ≠ 0 := by positivity
    field_simp
  have h_mul_le := mul_le_mul_of_nonneg_left (h_u_sum.trans (add_le_add_left h_sum_μ _))
    (Nat.cast_nonneg (Nat.choose (d - 1) (m' - 1)))
  rw [h_inf_sum, h_c2_sum, h_c3_sum]
  nlinarith [h_prof_sum, h_choose_η, h_logC_q, h_mul_le]

private lemma map_funCongrLeft_ne_top {d k' N : ℕ}
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) {H_fin : Submodule ℚ (Fin N → ℚ)}
    (hH : H_fin ≠ ⊤) :
    H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap ≠ ⊤ := by
  intro htop
  apply hH
  have h1 := congrArg (Submodule.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord).toLinearMap) htop
  have hback : (H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap).map
      (LinearEquiv.funCongrLeft ℚ ℚ σ_coord).toLinearMap = H_fin := by
    ext v
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hcomp : (y ∘ ⇑σ_coord.symm) ∘ ⇑σ_coord = y := by ext i; simp
      simpa [LinearEquiv.funCongrLeft, LinearMap.funLeft, hcomp] using hy
    · intro hv
      refine ⟨(LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm) v, ⟨v, hv, rfl⟩, ?_⟩
      ext i; simp [LinearEquiv.funCongrLeft]
  rw [hback, Submodule.map_top,
    LinearMap.range_eq_top.mpr (LinearEquiv.funCongrLeft ℚ ℚ σ_coord).surjective] at h1
  exact h1

private noncomputable def recoverFromHyperplane {d k' N : ℕ} (hk'_lt : k' < d)
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) (H_fin : Submodule ℚ (Fin N → ℚ)) :
    Submodule ℚ (Fin d → ℚ) :=
  if hH : H_fin = ⊤ then ⊥
  else
    (hyperplane_recovery hk'_lt _ (map_funCongrLeft_ne_top σ_coord hH)).choose

private lemma recoverFromHyperplane_ne_top {d k' N : ℕ} (hk'_lt : k' < d)
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) {H_fin : Submodule ℚ (Fin N → ℚ)}
    (hH : H_fin ≠ ⊤) : recoverFromHyperplane hk'_lt σ_coord H_fin ≠ ⊤ := by
  dsimp only [recoverFromHyperplane]
  rw [dite_eq_right hH]
  exact (hyperplane_recovery hk'_lt _ (map_funCongrLeft_ne_top σ_coord hH)).choose_spec.1

private lemma recoverFromHyperplane_spec {d k' N : ℕ} (hk'_lt : k' < d)
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) {H_fin : Submodule ℚ (Fin N → ℚ)}
    (hH : H_fin ≠ ⊤) :
    ∀ (h_rat : Fin d → (Fin d → ℚ)),
      (Matrix.of fun i j => h_rat j i).det ≠ 0 →
      (∀ J : MultiIndex d (d - k'), J ≠ compPrefixIndex d k' hk'_lt.le →
        wedgeVec (fun b => h_rat (J.1 b)) ∈
          H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap) →
      Submodule.span ℚ (Set.range fun a : Fin k' =>
        h_rat (Fin.cast (Nat.add_sub_of_le hk'_lt.le) (Fin.castAdd (d - k') a))) ≤
        recoverFromHyperplane hk'_lt σ_coord H_fin := by
  dsimp only [recoverFromHyperplane]
  rw [dite_eq_right hH]
  exact (hyperplane_recovery hk'_lt _ (map_funCongrLeft_ne_top σ_coord hH)).choose_spec.2

private noncomputable def cInfGrid {d m' N : ℕ} (σ_coord : Fin N ≃ MultiIndex d m')
    (cInf : Fin d → ℝ) (η γ : ℝ)
    (p : Equiv.Perm (Fin N) × (Fin N ≃ MultiIndex d m') × (Fin d → ℤ)) : Fin N → ℝ :=
  fun I =>
    let i := p.1.symm I
    compoundProfile m' cInf (σ_coord I) +
      (∑ a : Fin m', (p.2.2 ((p.2.1 i).1 a) : ℝ) * η) -
      (if i.val = N - 1 then γ else 0)

private lemma compound_euclidNorm_le {d m' N : ℕ} (σ_coord : Fin N ≃ MultiIndex d m')
    (A : Matrix (Fin d) (Fin d) ℚ) (cInf : Fin d → ℝ) (q : ℝ)
    (Bq : Matrix (Fin d) (Fin d) ℝ) (_hBq : IsUnit Bq.det)
    (h : Fin d → (Fin d → ℤ))
    (hh_norm : ∀ i : Fin d,
      euclidNorm (TqMat A cInf q *ᵥ (fun r => (h i r : ℝ))) ≤
        (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq i)
    (J : MultiIndex d m') :
    euclidNorm (fun i : Fin N =>
      (Matrix.mulVec (compoundMatrix m' (TqMat A cInf q))
        (fun I => ((wedgeVec (fun b => h (J.1 b)) I : ℤ) : ℝ))) (σ_coord i)) ≤
      (Real.sqrt N * (Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m') *
        ∏ a : Fin m', succMin Bq (J.1 a) := by
  let v_raw := Matrix.mulVec (compoundMatrix m' (TqMat A cInf q))
    (fun I => ((wedgeVec (fun b => h (J.1 b)) I : ℤ) : ℝ))
  have hsq_eq : euclidNormSq (fun i : Fin N => v_raw (σ_coord i)) =
      ∑ I : MultiIndex d m', (v_raw I) ^ 2 := by
    unfold euclidNormSq
    exact Fintype.sum_equiv σ_coord _ _ (fun i => by simp [sq])
  let u : Fin m' → (Fin d → ℝ) := fun a => TqMat A cInf q *ᵥ (fun r => (h (J.1 a) r : ℝ))
  have hv_wedge : v_raw = wedgeVec u := by
    dsimp [v_raw, u]
    have hcast : (fun I : MultiIndex d m' => ((wedgeVec (fun a => h (J.1 a)) I : ℤ) : ℝ)) =
        wedgeVec (fun a r => (h (J.1 a) r : ℝ)) := by
      ext I; unfold wedgeVec; rw [Int.cast_det]; rfl
    rw [hcast, ← compoundMatrix_mulVec_wedgeVec]
  have hcoord_le : ∀ I : MultiIndex d m',
      |v_raw I| ≤ (Nat.factorial m' : ℝ) *
        ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' * ∏ a : Fin m', succMin Bq (J.1 a) := by
    intro I
    rw [hv_wedge]
    have h_abs := abs_wedgeVec_le u (fun _ => 1)
      (fun a => (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq (J.1 a))
      (fun _ => zero_le_one)
      (fun a => mul_nonneg (by positivity) (succMin_nonneg Bq _))
      (fun a r => by
        have h1 : |(u a) r| ≤ euclidNorm (u a) := by
          have hsq : (u a r) ^ 2 ≤ euclidNormSq (u a) := by
            dsimp [euclidNormSq, dotProduct]
            simp_rw [← sq]
            exact Finset.single_le_sum (fun j _ => sq_nonneg (u a j)) (Finset.mem_univ r)
          have hsq' := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs] at hsq'
        have h2 := hh_norm (J.1 a)
        linarith [show (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq (J.1 a) * 1 =
          (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq (J.1 a) by ring]) I
    simp only [Finset.prod_const_one, mul_one] at h_abs
    refine h_abs.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsq_sum : ∑ I : MultiIndex d m', (v_raw I) ^ 2 ≤
      (N : ℝ) * ((Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
        ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 := by
    have hterm : ∀ I : MultiIndex d m', (v_raw I) ^ 2 ≤
        ((Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
          ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 := by
      intro I
      exact sq_le_sq' (abs_le.mp (hcoord_le I)).1 (abs_le.mp (hcoord_le I)).2
    calc ∑ I : MultiIndex d m', (v_raw I) ^ 2
        ≤ ∑ _I : MultiIndex d m', ((Nat.factorial m' : ℝ) *
            ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
            ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 :=
          Finset.sum_le_sum fun I _ => hterm I
      _ = (N : ℝ) * ((Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
            ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Fintype.card_fin N,
            Fintype.card_congr σ_coord]
  have hsqrt := Real.sqrt_le_sqrt (hsq_eq.trans_le hsq_sum)
  rw [← euclidNorm, Real.sqrt_mul (Nat.cast_nonneg N),
    Real.sqrt_sq (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun a _ => succMin_nonneg Bq _))] at hsqrt
  refine hsqrt.trans_eq ?_
  ring

private lemma large_q_finset_for_k {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ)
    (k : Fin (d - 1)) :
    ∃ (Q_k : ℝ) (S_k : Finset (Submodule ℚ (Fin d → ℚ))),
      1 ≤ Q_k ∧ (∀ W ∈ S_k, W ≠ ⊤) ∧
      ∀ (q : ℝ), Q_k ≤ q →
        Real.exp (ρ / (2 * (d : ℝ) * ((d : ℝ) - 1)) * q) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ /
            succMin (BqMat A cInf c2 c3 q) ⟨k.val, by omega⟩ →
        Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ →
        ∀ (x : Fin d → ℤ), LambdaMem c2 c3 q x →
          (∀ i, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1) →
          ∃ W ∈ S_k, (fun i => (x i : ℚ)) ∈ W := by
  classical
  let k' : ℕ := k.val + 1
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_lt : k' < d := by omega
  let m' : ℕ := d - k'
  have hm'_pos : 1 ≤ m' := by omega
  have hm'_le : m' ≤ d := by omega
  let N : ℕ := Fintype.card (MultiIndex d m')
  have hN_card : N = Nat.choose d m' := card_multiIndex d m'
  have hN_ge2 : 2 ≤ N := by
    let J₁ : MultiIndex d m' := compPrefixIndex d k' hk'_lt.le
    let J₂ : MultiIndex d m' := ⟨fun a => if a.val = 0 then ⟨k' - 1, by omega⟩ else J₁.1 a, by
      intro a b hab
      rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
      · have hb_pos : 0 < b.val := by omega
        simp only [ha0, ↓reduceIte, ite_eq_right (by omega : b.val ≠ 0)]
        change k' - 1 < (J₁.1 b).val
        have hJ₁ : (J₁.1 b).val = k' + b.val := rfl
        omega
      · simp only [ite_eq_right (by omega : a.val ≠ 0), ite_eq_right (by omega : b.val ≠ 0)]
        exact J₁.2 hab⟩
    have hne : J₁ ≠ J₂ := by
      intro heq
      have h0 := congrFun (congrArg Subtype.val heq) ⟨0, by omega⟩
      have h0' : (J₁.1 ⟨0, by omega⟩).val = (J₂.1 ⟨0, by omega⟩).val := congrArg Fin.val h0
      simp only [J₁, J₂, compPrefixIndex, ↓reduceIte] at h0'
      change k' + 0 = k' - 1 at h0'
      omega
    exact Fintype.one_lt_card_iff.mpr ⟨J₁, J₂, hne⟩
  let σ_coord : Fin N ≃ MultiIndex d m' := (Fintype.equivFin (MultiIndex d m')).symm
  let A_comp : Matrix (Fin N) (Fin N) ℚ := (compoundMatrix m' A).reindex σ_coord.symm σ_coord.symm
  have hA_comp : IsUnit A_comp.det := by
    rw [Matrix.det_reindex_self]
    exact compoundMatrix_isUnit_det m' A hA
  let C_R : ℝ := Real.sqrt N * (Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m'
  have hC_R_pos : 0 < C_R := by positivity
  let C_cov : ℝ := (Real.sqrt 2) ^ (d * (d - 1) / 2) * (6 : ℝ) ^ d * |(A.det : ℝ)|
  have hC_cov_pos : 0 < C_cov := by
    have hAdet : |(A.det : ℝ)| > 0 := abs_pos.mpr (Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA))
    positivity
  let c₀ : ℝ :=
    |((compoundMatrix m' A).det : ℝ)| / (C_R ^ N * C_cov ^ Nat.choose (d - 1) (m' - 1))
  have hc₀_pos : 0 < c₀ := by
    have hAdet : |((compoundMatrix m' A).det : ℝ)| > 0 :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr (IsUnit.ne_zero (compoundMatrix_isUnit_det m' A hA)))
    positivity
  let C_dav : ℝ := davenportRecConst N c₀ N
  let C_hyper : ℝ := max 1 (C_dav * C_R)
  have hC_hyper : 1 ≤ C_hyper := le_max_left _ _
  let γ : ℝ := ρ / (2 * (d : ℝ) * ((d : ℝ) - 1))
  have hγ_pos : 0 < γ := by
    have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  let η : ℝ := γ / (4 * (N : ℝ) * (m' : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨cLow, hcLow_pos, hsucc_zero⟩ := succMin_BqMat_zero_ge (by omega : 0 < d) A hA cInf c2 c3
  let cMax : ℝ := ∑ i : Fin d, |cInf i|
  have hcMax_nn : 0 ≤ cMax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B_μ : ℝ := cMax + |Real.log cLow| + |Real.log C_cov| + ρ +
    (d : ℝ) * (cMax + |Real.log cLow|) + 1
  have hB_μ_pos : 0 < B_μ := by
    have : 0 ≤ cMax + |Real.log cLow| + |Real.log C_cov| + ρ +
      (d : ℝ) * (cMax + |Real.log cLow|) := by positivity
    linarith
  let U_bound : ℕ := Nat.ceil (B_μ / η) + 1
  let Q_k : ℝ := max 1 (Nat.choose (d - 1) (m' - 1) * |Real.log C_cov| / (γ / 4) + 1)
  have hQ_k : 1 ≤ Q_k := le_max_left _ _
  let gridBox : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(U_bound : ℤ)) (U_bound : ℤ)
  let params : Finset (Equiv.Perm (Fin N) × (Fin N ≃ MultiIndex d m') × (Fin d → ℤ)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ gridBox)
  let c2_comp : Fin N → ℝ := fun I => compoundProfile m' c2 (σ_coord I)
  let c3_comp : Fin N → ℝ := fun I => compoundProfile m' c3 (σ_coord I)
  have hc2_comp : ∀ I, c2_comp I ≤ 0 := fun I => compoundProfile_nonpos m' hc2 (σ_coord I)
  have hc3_comp : ∀ I, c3_comp I ≤ 0 := fun I => compoundProfile_nonpos m' hc3 (σ_coord I)
  let cInf_grid := cInfGrid σ_coord cInf η γ
  let S_for_param :
      Equiv.Perm (Fin N) × (Fin N ≃ MultiIndex d m') × (Fin d → ℤ) →
      Finset (Submodule ℚ (Fin d → ℚ)) := fun p =>
    if hsum_p : (∑ I, cInf_grid p I) + (∑ I, c2_comp I) + (∑ I, c3_comp I) < 0 then
      let S_H := (hyperplane_finiteness hN_ge2 A_comp hA_comp (cInf_grid p) c2_comp c3_comp
        hc2_comp hc3_comp hsum_p hC_hyper).choose
      S_H.image (recoverFromHyperplane hk'_lt σ_coord)
    else ∅
  let S_k : Finset (Submodule ℚ (Fin d → ℚ)) := params.biUnion S_for_param
  refine ⟨Q_k, S_k, hQ_k, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_biUnion.mp hW with ⟨p, _, hpW⟩
    dsimp [S_for_param] at hpW
    split_ifs at hpW with hsum_p
    · rcases Finset.mem_image.mp hpW with ⟨H_fin, hH_mem, rfl⟩
      have hH_spec := (hyperplane_finiteness hN_ge2 A_comp hA_comp (cInf_grid p) c2_comp c3_comp
        hc2_comp hc3_comp hsum_p hC_hyper).choose_spec.1 H_fin hH_mem
      exact recoverFromHyperplane_ne_top hk'_lt σ_coord hH_spec
    · simp at hpW
  · intro q hq hgap_ratio hgap_lb x hx_mem hx_box
    have hq_ge1 : 1 ≤ q := le_trans hQ_k hq
    have hq_pos : 0 < q := by linarith
    let Bq := BqMat A cInf c2 c3 q
    have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
    obtain ⟨Z, hZ, hh_mem, hh_li, hh_norm, hx_span⟩ :=
      lll_davenport_with_norms hd A hA cInf c2 c3 q k hgap_lb
    let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
    have : NeZero d := ⟨by omega⟩
    let J_max : MultiIndex d m' := compPrefixIndex d k' hk'_lt.le
    let R_raw : MultiIndex d m' → ℝ :=
      fun J => C_R * ∏ a : Fin m', succMin Bq (J.1 a)
    have hR_raw_pos : ∀ J, 0 < R_raw J := fun J =>
      mul_pos hC_R_pos (Finset.prod_pos fun a _ =>
        lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
          (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le (J.1 a))))
    have hR_raw_max : ∀ J, R_raw J ≤ R_raw J_max := by
      intro J
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ =>
        succMin_nonneg Bq (J.1 a)) fun a _ =>
        succMin_mono Bq hBq (multiIndex_le_compPrefixIndex hk'_lt J a)) hC_R_pos.le
    obtain ⟨τ, hτ_last, hτ_mono⟩ := exists_sorted_equiv_with_last (by omega : 1 ≤ N)
      rfl R_raw J_max hR_raw_max
    let v_raw : MultiIndex d m' → (MultiIndex d m' → ℝ) := fun J =>
      Matrix.mulVec (compoundMatrix m' (TqMat A cInf q))
        (fun I => ((wedgeVec (fun b => h (J.1 b)) I : ℤ) : ℝ))
    let v : Fin N → (Fin N → ℝ) := fun b i => v_raw (τ b) (σ_coord i)
    let R : Fin N → ℝ := fun b => R_raw (τ b)
    have hR_pos : ∀ b, 0 < R b := fun b => hR_raw_pos (τ b)
    have hR_mono : Monotone R := hτ_mono
    have hsq_coord : ∀ (w : Fin N → ℝ) (i : Fin N), |w i| ≤ euclidNorm w := by
      intro w i
      have h1 : (w i) ^ 2 ≤ euclidNormSq w := by
        dsimp [euclidNormSq, dotProduct]
        simp_rw [← sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs] at h2
    have hv_bound : ∀ b, euclidNorm (v b) ≤ R b := fun b =>
      compound_euclidNorm_le σ_coord A cInf q Bq hBq h hh_norm (τ b)
    have hdet_lb : c₀ * (∏ b : Fin N, R b) ≤ |(Matrix.of v).det| := by
      have hprod_R : ∏ b : Fin N, R b =
          C_R ^ N * (∏ j : Fin d, succMin Bq j) ^ Nat.choose (d - 1) (m' - 1) := by
        calc ∏ b : Fin N, R b
            = ∏ J : MultiIndex d m', R_raw J :=
              Fintype.prod_equiv τ _ R_raw (fun _ => rfl)
          _ = ∏ J : MultiIndex d m', C_R * ∏ a : Fin m', succMin Bq (J.1 a) := rfl
          _ = C_R ^ N * ∏ J : MultiIndex d m', ∏ a : Fin m', succMin Bq (J.1 a) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          _ = C_R ^ N * (∏ j : Fin d, succMin Bq j) ^ Nat.choose (d - 1) (m' - 1) := by
              rw [prod_multiIndex_prod_eq_pow hm'_pos hm'_le _ (fun j =>
                lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                  (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le j)))]
      have hprod_succ := prod_succMin_BqMat_le A hA cInf c2 c3 hc2 hc3 ρ hsum hq_pos.le
      have hprod_R_le : ∏ b : Fin N, R b ≤
          C_R ^ N * C_cov ^ Nat.choose (d - 1) (m' - 1) *
            Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) := by
        rw [hprod_R]
        have hpow : (∏ j : Fin d, succMin Bq j) ^ Nat.choose (d - 1) (m' - 1) ≤
            (C_cov * Real.exp (ρ * q)) ^ Nat.choose (d - 1) (m' - 1) :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => succMin_nonneg Bq j) hprod_succ _
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        have h1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hC_R_pos.le N)
        refine h1.trans_eq ?_
        ring
      have hc₀_prod_le : c₀ * (∏ b : Fin N, R b) ≤
          |((compoundMatrix m' A).det : ℝ)| *
            Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_R_le hc₀_pos.le
        refine h1.trans_eq ?_
        dsimp [c₀]
        have hden : C_R ^ N * C_cov ^ Nat.choose (d - 1) (m' - 1) ≠ 0 := by positivity
        field_simp
      have hdet_v_eq : |(Matrix.of v).det| = |(Matrix.of v_raw).det| := by
        let π₀ : Equiv.Perm (Fin N) := τ.trans σ_coord.symm
        have hsub : Matrix.of v =
            ((Matrix.of v_raw).reindex σ_coord.symm σ_coord.symm).submatrix π₀ id := by
          ext b i; simp [v, π₀]
        rw [hsub, Matrix.det_permute, Matrix.det_reindex_self]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with hs | hs <;> simp [hs]
      have hdet_v_raw : |((compoundMatrix m' A).det : ℝ)| *
          Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) ≤ |(Matrix.of v_raw).det| := by
        let H_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => h j i
        have hH_eq : H_int = DqInt c2 c3 q * Zᵀ := by
          ext i j
          simp [H_int, h, DqInt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec_diagonal,
            mul_comm]
        have hV_tr : (Matrix.of v_raw)ᵀ =
            compoundMatrix m' (TqMat A cInf q) * (compoundMatrix m' H_int).map Int.cast := by
          ext I J
          simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
            v_raw, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun K _ => ?_
          congr 1
        have hTq_eq : compoundMatrix m' (TqMat A cInf q) =
            compoundMatrix m' (Matrix.diagonal (fun i => Real.exp (-cInf i * q))) *
              compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) := by
          rw [TqMat, compoundMatrix_mul]
        have hH_comp : compoundMatrix m' H_int =
            compoundMatrix m' (DqInt c2 c3 q) * compoundMatrix m' Zᵀ := by
          rw [hH_eq, compoundMatrix_mul]
        have hZ_unit : IsUnit (Zᵀ).det := by rw [Matrix.det_transpose]; exact hZ
        have hZ_det : |((compoundMatrix m' Zᵀ).det : ℝ)| = 1 := by
          exact_mod_cast abs_det_compoundMatrix_isUnit_int Zᵀ hZ_unit
        have hA_cast : (compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ))).det =
            ((compoundMatrix m' A).det : ℝ) := by
          have hmap : compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) =
              (compoundMatrix m' A).map (Rat.cast : ℚ → ℝ) := by
            ext I J; dsimp [compoundMatrix]; rw [Rat.cast_det]; congr 1
          rw [hmap]
          simpa using ((Rat.castHom ℝ).map_det (compoundMatrix m' A)).symm
        have hH_det_cast : ((compoundMatrix m' H_int).map (Int.cast : ℤ → ℝ)).det =
            ((compoundMatrix m' (DqInt c2 c3 q)).det : ℝ) * ((compoundMatrix m' Zᵀ).det : ℝ) := by
          rw [hH_comp, show ((compoundMatrix m' (DqInt c2 c3 q) * compoundMatrix m' Zᵀ).map
            (Int.cast : ℤ → ℝ)).det =
            ((compoundMatrix m' (DqInt c2 c3 q) * compoundMatrix m' Zᵀ).det : ℝ) from
            ((Int.castRingHom ℝ).map_det _).symm, Matrix.det_mul, Int.cast_mul]
        rw [← Matrix.det_transpose (Matrix.of v_raw), hV_tr, Matrix.det_mul, hTq_eq, Matrix.det_mul,
          hA_cast, hH_det_cast]
        rw [abs_mul, abs_mul, abs_mul, hZ_det, mul_one]
        rw [compoundMatrix_diagonal, Matrix.det_diagonal]
        dsimp [DqInt]
        rw [compoundMatrix_diagonal, Matrix.det_diagonal]
        have hexp_pos : 0 < ∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q) :=
          Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _
        have h23_pos : (0 : ℝ) <
            ((∏ I : MultiIndex d m', ∏ a : Fin m',
              ((2 : ℤ) ^ uExp c2 q (I.1 a) * (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ) := by
          push_cast
          refine Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
            mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
        rw [abs_of_pos hexp_pos, abs_of_pos h23_pos]
        have h2_ge : ∀ i : Fin d, Real.exp (-c2 i * q) ≤ (2 : ℝ) ^ uExp c2 q i := by
          intro i
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hmul : -c2 i * q ≤ (uExp c2 q i : ℝ) * Real.log 2 :=
            (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
          have hexp := Real.exp_le_exp.mpr hmul
          rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
        have h3_ge : ∀ i : Fin d, Real.exp (-c3 i * q) ≤ (3 : ℝ) ^ vExp c3 q i := by
          intro i
          have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
          have hmul : -c3 i * q ≤ (vExp c3 q i : ℝ) * Real.log 3 :=
            (div_le_iff₀ hlog3).mp (Nat.le_ceil _)
          have hexp := Real.exp_le_exp.mpr hmul
          rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
        have hprod_ge : Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) ≤
            (∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q)) *
            ((∏ I : MultiIndex d m', ∏ a : Fin m',
              ((2 : ℤ) ^ uExp c2 q (I.1 a) * (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ) := by
          push_cast
          simp_rw [← Finset.prod_mul_distrib]
          have hexp_eq : Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) =
              ∏ I : MultiIndex d m', ∏ a : Fin m',
                Real.exp (-(cInf (I.1 a) + c2 (I.1 a) + c3 (I.1 a)) * q) := by
            simp_rw [← Real.exp_sum]
            congr 1
            have hsum_cp := sum_compoundProfile hm'_pos hm'_le (fun i => -(cInf i + c2 i + c3 i))
            have hsum_neg : ∑ i : Fin d, -(cInf i + c2 i + c3 i) = ρ := by
              rw [Finset.sum_neg_distrib, hsum, neg_neg]
            rw [hsum_neg] at hsum_cp
            have hsum_mul : ∑ I : MultiIndex d m', ∑ a : Fin m',
                -(cInf (I.1 a) + c2 (I.1 a) + c3 (I.1 a)) * q =
                (∑ I : MultiIndex d m', compoundProfile m' (fun i => -(cInf i + c2 i + c3 i)) I) *
                  q := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun I _ => ?_
              dsimp [compoundProfile]; rw [Finset.sum_mul]
            rw [hsum_mul, hsum_cp]
          rw [hexp_eq]
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ =>
            (Real.exp_pos _).le) fun I _ => Finset.prod_le_prod₀ (fun _ _ =>
            (Real.exp_pos _).le) fun a _ => ?_
          rw [show -(cInf (I.1 a) + c2 (I.1 a) + c3 (I.1 a)) * q =
            -cInf (I.1 a) * q + (-c2 (I.1 a) * q + -c3 (I.1 a) * q) by ring, Real.exp_add,
            Real.exp_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (h2_ge _) (h3_ge _) (Real.exp_pos _).le
            (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le
        calc |((compoundMatrix m' A).det : ℝ)| *
              Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q)
            ≤ |((compoundMatrix m' A).det : ℝ)| *
                ((∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q)) *
                ((∏ I : MultiIndex d m', ∏ a : Fin m',
                  ((2 : ℤ) ^ uExp c2 q (I.1 a) *
                    (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_ge (abs_nonneg _)
          _ = (∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q)) *
                |((compoundMatrix m' A).det : ℝ)| *
                ((∏ I : MultiIndex d m', ∏ a : Fin m',
                  ((2 : ℤ) ^ uExp c2 q (I.1 a) *
                    (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ) := by ring
      rw [hdet_v_eq]
      exact hc₀_prod_le.trans hdet_v_raw
    -- Apply Davenport's lemma in `ℝ^N`.
    obtain ⟨π, w, c_int, hw_eq, hw_bound⟩ :=
      davenport_rounding (by omega : 1 ≤ N) v R hR_pos hR_mono
        (fun b i => (hsq_coord (v b) i).trans (hv_bound b)) hc₀_pos hdet_lb
    let y_int : Fin N → (Fin N → ℤ) := fun b I => wedgeVec (fun a => h ((τ b).1 a)) (σ_coord I)
    let z_vec : Fin (N - 1) → (Fin N → ℤ) := fun b => intRoundVec y_int c_int b.val
    have hz_w : ∀ b : Fin N, ∀ I : Fin N,
        ((compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm *ᵥ
          fun K => (intRoundVec y_int c_int b.val K : ℝ)) I = w b I := by
      intro b
      rcases b with ⟨bval, hbval⟩
      induction bval using Nat.strong_induction_on with
      | h bval ih =>
        intro I
        have hstep := intRoundVec_eq y_int c_int ⟨bval, hbval⟩
        have hw_s := hw_eq ⟨bval, hbval⟩
        have hcast_eq : (fun K : Fin N => (intRoundVec y_int c_int bval K : ℝ)) =
            (fun K => (y_int ⟨bval, hbval⟩ K : ℝ)) -
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨bval, hbval⟩),
              (c_int a ⟨bval, hbval⟩ : ℝ) •
                (fun K => (intRoundVec y_int c_int a.val K : ℝ)) := by
          ext K; have := congrFun hstep K; simp [this]
        rw [hcast_eq, Matrix.mulVec_sub, Matrix.mulVec_sum]
        have hy_s : ((compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm *ᵥ
            fun K => (y_int ⟨bval, hbval⟩ K : ℝ)) I = v ⟨bval, hbval⟩ I := by
          simp only [v, v_raw, y_int, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm]
          exact Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
        have hsum_s : (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨bval, hbval⟩),
            ((compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm *ᵥ
              ((c_int a ⟨bval, hbval⟩ : ℝ) •
                fun K => (intRoundVec y_int c_int a.val K : ℝ)))) I =
            (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨bval, hbval⟩),
              (c_int a ⟨bval, hbval⟩ : ℝ) • w a) I := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hal : a.val < bval := (Finset.mem_filter.mp ha).2
          have h_ih := ih a.val hal a.isLt I
          dsimp only at h_ih
          rw [h_ih]
        rw [Pi.sub_apply, hy_s, hsum_s]
        have h1 := congrFun hw_s I
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_filter] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact h1.symm
    have hz_li : LinearIndependent ℚ (fun b : Fin (N - 1) => fun I => (z_vec b I : ℚ)) := by
      let H_q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (h j i : ℚ)
      have hH_det : H_q.det ≠ 0 := by
        intro hdet0
        have hdep := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        rcases hdep with ⟨u, hu_ne, hu_eq⟩
        have hsum0 : ∑ j : Fin d, u j • (fun i => (h j i : ℚ)) = 0 := by
          ext i
          have := congrFun hu_eq i
          simpa [H_q, Matrix.mulVec, dotProduct, mul_comm] using this
        have hu_zero := (Fintype.linearIndependent_iff.mp hh_li) u hsum0
        exact hu_ne (funext hu_zero)
      have hcomp_det : (compoundMatrix m' H_q).det ≠ 0 :=
        IsUnit.ne_zero (compoundMatrix_isUnit_det m' H_q (isUnit_iff_ne_zero.mpr hH_det))
      have hY_li : LinearIndependent ℚ (fun b : Fin N => fun I => (y_int b I : ℚ)) := by
        let M_y : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun b I => (y_int b I : ℚ)
        have hM_tr : M_yᵀ = (compoundMatrix m' H_q).submatrix σ_coord τ := by
          ext I b
          simp only [M_y, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
            y_int, compoundMatrix, H_q]
          unfold wedgeVec
          rw [Int.cast_det]
          congr 1
        have hM_det : M_y.det ≠ 0 := by
          let π₀ : Equiv.Perm (Fin N) := τ.trans σ_coord.symm
          have hsub : M_yᵀ =
              ((compoundMatrix m' H_q).reindex σ_coord.symm σ_coord.symm).submatrix id π₀ := by
            rw [hM_tr]; ext I b; simp [π₀]
          rw [← Matrix.det_transpose M_y, hsub]
          have htr : (((compoundMatrix m' H_q).reindex σ_coord.symm σ_coord.symm).submatrix
              id π₀).det =
              (Equiv.Perm.sign π₀ : ℚ) * (compoundMatrix m' H_q).det := by
            rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
              Matrix.det_transpose, Matrix.det_reindex_self]
          rw [htr]
          have hsign : (Equiv.Perm.sign π₀ : ℚ) ≠ 0 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with hs | hs <;> simp [hs]
          exact mul_ne_zero hsign hcomp_det
        exact Matrix.linearIndependent_rows_of_det_ne_zero hM_det
      refine linearIndependent_intRoundVec y_int c_int (N - 1) (by omega) ?_
      exact hY_li.comp (fun b : Fin (N - 1) => (⟨b.val, by omega⟩ : Fin N))
        (fun a b hab => Fin.ext (congrArg (Fin.val : Fin N → ℕ) hab))
    have hh_padic : ∀ (p : ℕ) [Fact p.Prime] (cp : Fin d → ℝ),
        (∀ i, cp i ≤ 0) →
        (∀ j i, (padicNorm p (h j i : ℚ) : ℝ) ≤ Real.exp (cp i * q)) →
        ∀ b : Fin (N - 1), ∀ I : Fin N,
          (padicNorm p (z_vec b I : ℚ) : ℝ) ≤
            C_hyper * Real.exp (compoundProfile m' cp (σ_coord I) * q) := by
      intro p _ cp _ hhp b I
      have hy_p : ∀ a : Fin N, (padicNorm p (y_int a I : ℚ) : ℝ) ≤
          Real.exp (compoundProfile m' cp (σ_coord I) * q) := by
        intro a
        have hcast : (y_int a I : ℚ) =
            wedgeVec (fun r s => (h ((τ a).1 r) s : ℚ)) (σ_coord I) := by
          simp [y_int, wedgeVec_int_cast]
        rw [hcast]
        have h1 := padicNorm_wedgeVec_exp p (fun r s => (h ((τ a).1 r) s : ℚ)) cp q
          (fun _ => 1) (fun _ => zero_le_one) (fun r s => by simpa using hhp ((τ a).1 r) s)
          (σ_coord I)
        simpa using h1
      have h1 := padicNorm_intRoundVec_le p y_int c_int I
        (Real.exp (compoundProfile m' cp (σ_coord I) * q)) (Real.exp_pos _).le hy_p b.val
        (by omega)
      calc (padicNorm p (z_vec b I : ℚ) : ℝ)
          ≤ Real.exp (compoundProfile m' cp (σ_coord I) * q) := h1
        _ = 1 * Real.exp (compoundProfile m' cp (σ_coord I) * q) := (one_mul _).symm
        _ ≤ C_hyper * Real.exp (compoundProfile m' cp (σ_coord I) * q) :=
            mul_le_mul_of_nonneg_right hC_hyper (Real.exp_pos _).le
    have hz_2 : ∀ b : Fin (N - 1), ∀ I : Fin N,
        (padicNorm 2 (z_vec b I : ℚ) : ℝ) ≤ C_hyper * Real.exp (c2_comp I * q) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine hh_padic 2 c2 hc2 (fun j i => ?_)
      have hdvd : (2 : ℤ) ^ uExp c2 q i ∣ h j i := dvd_trans (dvd_mul_right _ _) (hh_mem j i)
      rcases hdvd with ⟨t, ht⟩
      by_cases h0 : h j i = 0
      · simp [h0]; exact (Real.exp_pos _).le
      · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : -c2 i * q ≤ (uExp c2 q i : ℝ) * Real.log 2 :=
          (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
        have hexp : (2 : ℝ) ^ (-(uExp c2 q i : ℤ)) ≤ Real.exp (c2 i * q) := by
          rw [← Real.rpow_intCast (2 : ℝ) (-(uExp c2 q i : ℤ)),
            Real.rpow_def_of_pos (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          simp only [Int.cast_neg, Int.cast_natCast]
          linarith
        have hpn : (padicNorm 2 (h j i : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-(uExp c2 q i : ℤ)) := by
          rw [ht]
          push_cast
          rw [padicNorm.mul]
          have h2p : (padicNorm 2 ((2 : ℚ) ^ uExp c2 q i) : ℝ) =
              (2 : ℝ) ^ (-(uExp c2 q i : ℤ)) := by
            have hz : (2 : ℚ) ^ uExp c2 q i ≠ 0 := pow_ne_zero _ (by norm_num)
            have hvp : padicValRat 2 ((2 : ℚ) ^ uExp c2 q i) = (uExp c2 q i : ℤ) := by
              rw [show (2 : ℚ) ^ uExp c2 q i = ((2 ^ uExp c2 q i : ℕ) : ℚ) by push_cast; rfl,
                padicValRat.of_nat, padicValNat.prime_pow]
            rw [padicNorm.eq_zpow_of_nonzero hz, hvp]
            push_cast; simp
          have ht_le : (padicNorm 2 (t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int t
          push_cast
          rw [h2p]
          exact mul_le_of_le_one_right (by positivity) ht_le
        exact hpn.trans hexp
    have hz_3 : ∀ b : Fin (N - 1), ∀ I : Fin N,
        (padicNorm 3 (z_vec b I : ℚ) : ℝ) ≤ C_hyper * Real.exp (c3_comp I * q) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine hh_padic 3 c3 hc3 (fun j i => ?_)
      have hdvd : (3 : ℤ) ^ vExp c3 q i ∣ h j i := dvd_trans (dvd_mul_left _ _) (hh_mem j i)
      rcases hdvd with ⟨t, ht⟩
      by_cases h0 : h j i = 0
      · simp [h0]; exact (Real.exp_pos _).le
      · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hmul : -c3 i * q ≤ (vExp c3 q i : ℝ) * Real.log 3 :=
          (div_le_iff₀ hlog3).mp (Nat.le_ceil _)
        have hexp : (3 : ℝ) ^ (-(vExp c3 q i : ℤ)) ≤ Real.exp (c3 i * q) := by
          rw [← Real.rpow_intCast (3 : ℝ) (-(vExp c3 q i : ℤ)),
            Real.rpow_def_of_pos (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          simp only [Int.cast_neg, Int.cast_natCast]
          linarith
        have hpn : (padicNorm 3 (h j i : ℚ) : ℝ) ≤ (3 : ℝ) ^ (-(vExp c3 q i : ℤ)) := by
          rw [ht]; push_cast; rw [padicNorm.mul]
          have h3p : (padicNorm 3 ((3 : ℚ) ^ vExp c3 q i) : ℝ) =
              (3 : ℝ) ^ (-(vExp c3 q i : ℤ)) := by
            have hz : (3 : ℚ) ^ vExp c3 q i ≠ 0 := pow_ne_zero _ (by norm_num)
            have hvp : padicValRat 3 ((3 : ℚ) ^ vExp c3 q i) = (vExp c3 q i : ℤ) := by
              rw [show (3 : ℚ) ^ vExp c3 q i = ((3 ^ vExp c3 q i : ℕ) : ℚ) by push_cast; rfl,
                padicValRat.of_nat, padicValNat.prime_pow]
            rw [padicNorm.eq_zpow_of_nonzero hz, hvp]
            push_cast; simp
          have ht_le : (padicNorm 3 (t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int t
          push_cast; rw [h3p]
          exact mul_le_of_le_one_right (by positivity) ht_le
        exact hpn.trans hexp
    let μ : Fin d → ℝ := fun j => (1 / q) * Real.log (succMin Bq j)
    have hμ_lb : ∀ j : Fin d, -(cMax + |Real.log cLow|) ≤ μ j := by
      intro j
      have h1 : cLow * Real.exp (-cMax * q) ≤ succMin Bq j :=
        (hsucc_zero q hq_pos.le).trans (succMin_mono Bq hBq (Fin.zero_le j))
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hcLow_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      have hlog_cLow : -|Real.log cLow| ≤ Real.log cLow := neg_abs_le _
      have h2 : -(cMax + |Real.log cLow|) * q ≤ Real.log (succMin Bq j) := by
        have hq1 : |Real.log cLow| ≤ |Real.log cLow| * q :=
          le_mul_of_one_le_right (abs_nonneg _) hq_ge1
        linarith
      dsimp [μ]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_pos]
      exact h2
    have hμ_ub : ∀ j : Fin d, μ j ≤ |Real.log C_cov| + ρ + (d : ℝ) * (cMax + |Real.log cLow|) := by
      intro j
      have hsucc_pos : ∀ r : Fin d, 0 < succMin Bq r := fun r =>
        lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
          (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le r))
      have hprod_le := prod_succMin_BqMat_le A hA cInf c2 c3 hc2 hc3 ρ hsum hq_pos.le
      have hlog_prod := Real.log_le_log (Finset.prod_pos fun r _ => hsucc_pos r) hprod_le
      have hlog_sum : Real.log (∏ r : Fin d, succMin Bq r) =
          ∑ r : Fin d, Real.log (succMin Bq r) :=
        Real.log_prod (fun r _ => (hsucc_pos r).ne')
      rw [hlog_sum, Real.log_mul hC_cov_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_prod
      have hsum_μ : ∑ r : Fin d, μ r ≤ ρ + |Real.log C_cov| := by
        have h1 : ∑ r : Fin d, μ r = (1 / q) * ∑ r : Fin d, Real.log (succMin Bq r) := by
          dsimp [μ]; rw [Finset.mul_sum]
        rw [h1, one_div, inv_mul_eq_div, div_le_iff₀ hq_pos]
        have hlogC : Real.log C_cov ≤ |Real.log C_cov| := le_abs_self _
        have hq1 : |Real.log C_cov| ≤ |Real.log C_cov| * q :=
          le_mul_of_one_le_right (abs_nonneg _) hq_ge1
        linarith
      have hμ_split : μ j = (∑ r : Fin d, μ r) - ∑ r ∈ Finset.univ.erase j, μ r := by
        rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j)]; ring
      rw [hμ_split]
      have herase_lb : -((d : ℝ) * (cMax + |Real.log cLow|)) ≤
          ∑ r ∈ Finset.univ.erase j, μ r := by
        have h1 : ∑ r ∈ Finset.univ.erase j, -(cMax + |Real.log cLow|) ≤
            ∑ r ∈ Finset.univ.erase j, μ r :=
          Finset.sum_le_sum fun r _ => hμ_lb r
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have hle_d : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        have hnn : 0 ≤ cMax + |Real.log cLow| := add_nonneg hcMax_nn (abs_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right hle_d hnn
        calc -((d : ℝ) * (cMax + |Real.log cLow|))
            ≤ -(((d - 1 : ℕ) : ℝ) * (cMax + |Real.log cLow|)) := neg_le_neg hmul
          _ = ((d - 1 : ℕ) : ℝ) * -(cMax + |Real.log cLow|) := by ring
          _ ≤ ∑ r ∈ Finset.univ.erase j, μ r := h1
      linarith only [hμ_split, hsum_μ, herase_lb]
    have hμ_abs : ∀ j : Fin d, |μ j| ≤ B_μ := by
      intro j
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have := hμ_lb j
        have hd_nn : 0 ≤ (d : ℝ) * (cMax + |Real.log cLow|) :=
          mul_nonneg (Nat.cast_nonneg d) (add_nonneg hcMax_nn (abs_nonneg _))
        dsimp [B_μ]
        linarith only [this, hd_nn, abs_nonneg (Real.log C_cov), hρ]
      · have := hμ_ub j
        dsimp [B_μ]
        linarith only [this, hcMax_nn, abs_nonneg (Real.log cLow)]
    let u : Fin d → ℤ := fun j => Int.ceil (μ j / η)
    have hu_mem : u ∈ gridBox := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hdiv : |μ j / η| ≤ B_μ / η := by
        rw [abs_div, abs_of_pos hη_pos]
        exact div_le_div_of_nonneg_right (hμ_abs j) hη_pos.le
      have hu_le : (u j : ℝ) < B_μ / η + 1 := by
        have h1 : (u j : ℝ) < μ j / η + 1 := Int.ceil_lt_add_one _
        have h2 : μ j / η ≤ B_μ / η := (abs_le.mp hdiv).2
        linarith
      have hu_ge : -(B_μ / η) ≤ (u j : ℝ) := by
        have h1 : μ j / η ≤ (u j : ℝ) := Int.le_ceil _
        have h2 : -(B_μ / η) ≤ μ j / η := (abs_le.mp hdiv).1
        linarith
      have hU : B_μ / η + 1 ≤ (U_bound : ℝ) := by
        dsimp [U_bound]; push_cast; linarith [Nat.le_ceil (B_μ / η)]
      exact ⟨by exact_mod_cast (by linarith : -(U_bound : ℝ) ≤ (u j : ℝ)),
        by exact_mod_cast (by linarith : (u j : ℝ) ≤ (U_bound : ℝ))⟩
    let p₀ := (π, τ, u)
    have hp₀_mem : p₀ ∈ params := Finset.mk_mem_product (Finset.mem_univ _)
      (Finset.mk_mem_product (Finset.mem_univ _) hu_mem)
    have hz_inf : ∀ b : Fin (N - 1), ∀ I : Fin N,
        |∑ K : Fin N, (A_comp I K : ℝ) * (z_vec b K : ℝ)| ≤
          C_hyper * Real.exp (cInf_grid p₀ I * q) := by
      intro b I
      let i : Fin N := π.symm I
      have hI_eq : I = π i := (Equiv.apply_symm_apply π I).symm
      have hTq_diag : compoundMatrix m' (TqMat A cInf q) =
          Matrix.diagonal (fun J : MultiIndex d m' => Real.exp (-compoundProfile m' cInf J * q)) *
            compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) := by
        rw [TqMat, compoundMatrix_mul, compoundMatrix_diagonal]
        congr 1; ext J
        simp only [compoundProfile, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
          Real.exp_sum]
      have hA_map : compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) =
          (compoundMatrix m' A).map (Rat.cast : ℚ → ℝ) := by
        ext J K; dsimp [compoundMatrix]; rw [Rat.cast_det]; congr 1
      have hmul_rel : ∑ K : Fin N, (A_comp I K : ℝ) * (z_vec b K : ℝ) =
          Real.exp (compoundProfile m' cInf (σ_coord I) * q) * w ⟨b.val, by omega⟩ (π i) := by
        rw [← hI_eq, ← hz_w ⟨b.val, by omega⟩ I]
        have hcomp_re : (compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm =
            Matrix.diagonal (fun J : Fin N =>
              Real.exp (-compoundProfile m' cInf (σ_coord J) * q)) *
              A_comp.map (Rat.cast : ℚ → ℝ) := by
          rw [hTq_diag, hA_map]
          ext J K
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, A_comp, Matrix.map_apply]
        rw [hcomp_re, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        have hsum_eq : (A_comp.map (Rat.cast : ℚ → ℝ) *ᵥ fun K => (z_vec b K : ℝ)) I =
            ∑ K : Fin N, (A_comp I K : ℝ) * (z_vec b K : ℝ) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [hsum_eq, ← mul_assoc, ← Real.exp_add,
          show compoundProfile m' cInf (σ_coord I) * q +
            -compoundProfile m' cInf (σ_coord I) * q = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hmul_rel, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hw_b := hw_bound ⟨b.val, by omega⟩ i
      have hmin_le : min (R ⟨b.val, by omega⟩) (R i) ≤
          C_R * Real.exp ((∑ a : Fin m', μ ((τ i).1 a) -
            (if i.val = N - 1 then γ else 0)) * q) := by
        by_cases hi_last : i.val = N - 1
        · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext hi_last
          have hτi : τ i = J_max := by rw [hi_eq, hτ_last]
          have hb_lt : b.val < N - 1 := b.isLt
          have hb_ne : (⟨b.val, by omega⟩ : Fin N) ≠ i := by
            intro h_eq; rw [hi_eq] at h_eq
            have hv : b.val = N - 1 := congrArg Fin.val h_eq
            omega
          have hτb_ne : τ ⟨b.val, by omega⟩ ≠ J_max := by
            rw [← hτi]; exact τ.injective.ne hb_ne
          have hzero_lt :=
            multiIndex_ne_compPrefixIndex_zero hk'_lt (τ ⟨b.val, by omega⟩) hτb_ne
          have h0_le : succMin Bq ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩) ≤
              Real.exp (-γ * q) * succMin Bq (J_max.1 ⟨0, by omega⟩) := by
            have hle_k : succMin Bq ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩) ≤
                succMin Bq ⟨k.val, by omega⟩ :=
              succMin_mono Bq hBq (show (τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩ ≤ ⟨k.val, by omega⟩
                by change ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩).val ≤ k.val; omega)
            have hk_lt : succMin Bq ⟨k.val, by omega⟩ <
                Real.exp (-γ * q) * succMin Bq ⟨k.val + 1, by omega⟩ := by
              have hpos0 : 0 < succMin Bq ⟨k.val, by omega⟩ :=
                lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                  (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le _))
              have h1 := (lt_div_iff₀ hpos0).mp hgap_ratio
              have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-γ * q))
              rw [← mul_assoc, ← Real.exp_add, show -γ * q + γ * q = 0 by ring, Real.exp_zero,
                one_mul] at h2
              exact h2
            have hJ0 : J_max.1 ⟨0, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              ext; simp [J_max, compPrefixIndex, k']
            rw [hJ0]
            exact hle_k.trans hk_lt.le
          have hR_b_le : R ⟨b.val, by omega⟩ ≤ Real.exp (-γ * q) * R i := by
            dsimp [R, R_raw]
            rw [hτi]
            have hprod_le : ∏ a : Fin m', succMin Bq ((τ ⟨b.val, by omega⟩).1 a) ≤
                Real.exp (-γ * q) * ∏ a : Fin m', succMin Bq (J_max.1 a) := by
              have ha0 : (⟨0, by omega⟩ : Fin m') ∈ Finset.univ := Finset.mem_univ _
              rw [← Finset.mul_prod_erase Finset.univ _ ha0,
                ← Finset.mul_prod_erase Finset.univ (fun a => succMin Bq (J_max.1 a)) ha0]
              have hrest : ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩,
                  succMin Bq ((τ ⟨b.val, by omega⟩).1 a) ≤
                  ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, succMin Bq (J_max.1 a) :=
                Finset.prod_le_prod₀ (fun a _ => succMin_nonneg Bq _) fun a _ =>
                  succMin_mono Bq hBq (multiIndex_le_compPrefixIndex hk'_lt _ a)
              calc succMin Bq ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩) *
                    ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩,
                      succMin Bq ((τ ⟨b.val, by omega⟩).1 a)
                  ≤ (Real.exp (-γ * q) * succMin Bq (J_max.1 ⟨0, by omega⟩)) *
                      ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, succMin Bq (J_max.1 a) :=
                    mul_le_mul h0_le hrest (Finset.prod_nonneg fun _ _ => succMin_nonneg Bq _)
                      (mul_nonneg (Real.exp_pos _).le (succMin_nonneg Bq _))
                _ = Real.exp (-γ * q) * (succMin Bq (J_max.1 ⟨0, by omega⟩) *
                      ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, succMin Bq (J_max.1 a)) := by ring
            calc C_R * ∏ a : Fin m', succMin Bq ((τ ⟨b.val, by omega⟩).1 a)
                ≤ C_R * (Real.exp (-γ * q) * ∏ a : Fin m', succMin Bq (J_max.1 a)) :=
                  mul_le_mul_of_nonneg_left hprod_le hC_R_pos.le
              _ = Real.exp (-γ * q) * (C_R * ∏ a : Fin m', succMin Bq (J_max.1 a)) := by ring
          have hRi_eq : R i = C_R * Real.exp ((∑ a : Fin m', μ ((τ i).1 a)) * q) := by
            change C_R * ∏ a : Fin m', succMin Bq ((τ i).1 a) = _
            rw [Finset.sum_mul, Real.exp_sum]
            refine congrArg (C_R * ·) (Finset.prod_congr rfl fun a _ => ?_)
            have hpos : 0 < succMin Bq ((τ i).1 a) :=
              lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le _))
            have hq_ne : q ≠ 0 := hq_pos.ne'
            change succMin Bq ((τ i).1 a) =
              Real.exp ((1 / q * Real.log (succMin Bq ((τ i).1 a))) * q)
            rw [show (1 / q * Real.log (succMin Bq ((τ i).1 a))) * q =
              Real.log (succMin Bq ((τ i).1 a)) by field_simp, Real.exp_log hpos]
          refine (min_le_left _ _).trans (hR_b_le.trans (le_of_eq ?_))
          rw [hRi_eq, ite_eq_left hi_last, mul_left_comm, ← Real.exp_add,
            show -γ * q + (∑ a : Fin m', μ ((τ i).1 a)) * q =
              (∑ a : Fin m', μ ((τ i).1 a) - γ) * q by ring]
        · have hRi_eq : R i = C_R * Real.exp ((∑ a : Fin m', μ ((τ i).1 a)) * q) := by
            change C_R * ∏ a : Fin m', succMin Bq ((τ i).1 a) = _
            rw [Finset.sum_mul, Real.exp_sum]
            refine congrArg (C_R * ·) (Finset.prod_congr rfl fun a _ => ?_)
            have hpos : 0 < succMin Bq ((τ i).1 a) :=
              lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le _))
            have hq_ne : q ≠ 0 := hq_pos.ne'
            change succMin Bq ((τ i).1 a) =
              Real.exp ((1 / q * Real.log (succMin Bq ((τ i).1 a))) * q)
            rw [show (1 / q * Real.log (succMin Bq ((τ i).1 a))) * q =
              Real.log (succMin Bq ((τ i).1 a)) by field_simp, Real.exp_log hpos]
          refine (min_le_right _ _).trans ?_
          rw [hRi_eq, ite_eq_right hi_last, sub_zero]
      have hμ_le_u : ∑ a : Fin m', μ ((τ i).1 a) ≤
          ∑ a : Fin m', (u ((τ i).1 a) : ℝ) * η := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := Int.le_ceil (μ ((τ i).1 a) / η)
        exact (div_le_iff₀ hη_pos).mp this
      have hexp_le : Real.exp ((∑ a : Fin m', μ ((τ i).1 a) -
            (if i.val = N - 1 then γ else 0)) * q) ≤
          Real.exp ((∑ a : Fin m', (u ((τ i).1 a) : ℝ) * η -
            (if i.val = N - 1 then γ else 0)) * q) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_right hμ_le_u _) hq_pos.le)
      calc Real.exp (compoundProfile m' cInf (σ_coord I) * q) * |w ⟨b.val, by omega⟩ (π i)|
          ≤ Real.exp (compoundProfile m' cInf (σ_coord I) * q) *
              (C_dav * min (R ⟨b.val, by omega⟩) (R i)) :=
            mul_le_mul_of_nonneg_left hw_b (Real.exp_pos _).le
        _ ≤ Real.exp (compoundProfile m' cInf (σ_coord I) * q) *
              (C_dav * (C_R * Real.exp ((∑ a : Fin m', (u ((τ i).1 a) : ℝ) * η -
                (if i.val = N - 1 then γ else 0)) * q))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin_le.trans
              (mul_le_mul_of_nonneg_left hexp_le hC_R_pos.le))
              (le_trans zero_le_one (one_le_davenportRecConst N hc₀_pos N))) (Real.exp_pos _).le
        _ = (C_dav * C_R) * Real.exp (cInf_grid p₀ I * q) := by
            have hi_eq : (Equiv.symm π) I = i := rfl
            dsimp [cInf_grid, cInfGrid, p₀]
            rw [hi_eq, ← mul_assoc C_dav C_R, mul_left_comm, ← Real.exp_add, ← add_mul,
              ← add_sub_assoc]
        _ ≤ C_hyper * Real.exp (cInf_grid p₀ I * q) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hsum_p₀ : (∑ I : Fin N, cInf_grid p₀ I) + (∑ I : Fin N, c2_comp I) +
        (∑ I : Fin N, c3_comp I) < 0 := by
      have h_sum_μ : ∑ j : Fin d, μ j ≤ ρ + |Real.log C_cov| / q := by
        have hsucc_pos : ∀ r : Fin d, 0 < succMin Bq r := fun r =>
          lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
            (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le r))
        have hprod_le := prod_succMin_BqMat_le A hA cInf c2 c3 hc2 hc3 ρ hsum hq_pos.le
        have hlog_prod := Real.log_le_log (Finset.prod_pos fun r _ => hsucc_pos r) hprod_le
        have hlog_sum : Real.log (∏ r : Fin d, succMin Bq r) =
            ∑ r : Fin d, Real.log (succMin Bq r) :=
          Real.log_prod (fun r _ => (hsucc_pos r).ne')
        rw [hlog_sum, Real.log_mul hC_cov_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_prod
        have h1 : ∑ r : Fin d, μ r = (1 / q) * ∑ r : Fin d, Real.log (succMin Bq r) := by
          dsimp [μ]; rw [Finset.mul_sum]
        rw [h1, one_div, inv_mul_eq_div, div_le_iff₀ hq_pos]
        have hlogC : Real.log C_cov ≤ |Real.log C_cov| := le_abs_self _
        have hdiv : |Real.log C_cov| / q * q = |Real.log C_cov| := div_mul_cancel₀ _ hq_pos.ne'
        linarith only [hlog_prod, hlogC, hdiv]
      have h_logC_q : (Nat.choose (d - 1) (m' - 1) : ℝ) * (|Real.log C_cov| / q) ≤ γ / 4 := by
        have hq_Qk : (Nat.choose (d - 1) (m' - 1) : ℝ) * |Real.log C_cov| / (γ / 4) ≤ q :=
          le_trans (le_add_of_nonneg_right zero_le_one) ((le_max_right (1 : ℝ) _).trans hq)
        have h1 : (Nat.choose (d - 1) (m' - 1) : ℝ) * |Real.log C_cov| ≤ (γ / 4) * q := by
          have h0 := (div_le_iff₀ (div_pos hγ_pos (by norm_num))).mp hq_Qk
          rwa [mul_comm q] at h0
        rw [← mul_div_assoc, div_le_iff₀ hq_pos]
        exact h1
      exact sum_cInf_grid_lt_zero hm'_pos hm'_le hN_ge2 rfl σ_coord cInf c2 c3 ρ γ η C_cov q
        hγ_pos hη_pos rfl hsum π τ u μ (fun _ => rfl) h_sum_μ h_logC_q
    have hS_H := (hyperplane_finiteness hN_ge2 A_comp hA_comp (cInf_grid p₀) c2_comp c3_comp
      hc2_comp hc3_comp hsum_p₀ hC_hyper).choose_spec
    let S_H := (hyperplane_finiteness hN_ge2 A_comp hA_comp (cInf_grid p₀) c2_comp c3_comp
      hc2_comp hc3_comp hsum_p₀ hC_hyper).choose
    have hH_mem : Submodule.span ℚ (Set.range (fun b : Fin (N - 1) =>
        fun I => (z_vec b I : ℚ))) ∈ S_H :=
      hS_H.2 q hq_pos.le z_vec hz_li hz_inf hz_2 hz_3
    let H_fin := Submodule.span ℚ (Set.range (fun b : Fin (N - 1) => fun I => (z_vec b I : ℚ)))
    have hH_ne : H_fin ≠ ⊤ := hS_H.1 H_fin hH_mem
    let W := recoverFromHyperplane hk'_lt σ_coord H_fin
    have hW_mem : W ∈ S_k := by
      refine Finset.mem_biUnion.mpr ⟨p₀, hp₀_mem, ?_⟩
      dsimp only [S_for_param]
      rw [dite_eq_left hsum_p₀]
      exact Finset.mem_image_of_mem _ hH_mem
    refine ⟨W, hW_mem, ?_⟩
    have hW_spec := recoverFromHyperplane_spec hk'_lt σ_coord hH_ne
    let h_rat : Fin d → (Fin d → ℚ) := fun j i => (h j i : ℚ)
    have hdet_hq : (Matrix.of fun i j => h_rat j i).det ≠ 0 := by
      intro hdet0
      have hdep := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      rcases hdep with ⟨u, hu_ne, hu_eq⟩
      have hsum0 : ∑ j : Fin d, u j • h_rat j = 0 := by
        ext i; have := congrFun hu_eq i; simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      exact hu_ne (funext ((Fintype.linearIndependent_iff.mp hh_li) u hsum0))
    have hmem_mi : ∀ J : MultiIndex d m', J ≠ J_max →
        wedgeVec (fun b => h_rat (J.1 b)) ∈
          H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap := by
      intro J hJ
      let b_idx := τ.symm J
      have hb_lt : b_idx.val < N - 1 := by
        have hne : b_idx ≠ ⟨N - 1, by omega⟩ := by
          intro heq
          apply hJ
          rw [← hτ_last, ← heq]
          exact (Equiv.apply_symm_apply τ J).symm
        have hne_val : b_idx.val ≠ N - 1 := fun h => hne (Fin.ext h)
        have := b_idx.isLt
        omega
      have hy_mem : (fun I => (y_int b_idx I : ℚ)) ∈ H_fin := by
        have hspan_eq := span_intRoundVec_eq y_int c_int (N - 1) (by omega)
        have h_in : (fun I => (y_int ⟨b_idx.val, by omega⟩ I : ℚ)) ∈ H_fin := by
          dsimp [H_fin]
          rw [hspan_eq]
          exact Submodule.subset_span ⟨⟨b_idx.val, hb_lt⟩, rfl⟩
        simpa using h_in
      refine ⟨fun I => (y_int b_idx I : ℚ), hy_mem, ?_⟩
      ext K
      simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
      have hτb : τ b_idx = J := Equiv.apply_symm_apply τ J
      simp only [LinearMap.funLeft_apply, y_int, hτb, h_rat, wedgeVec_int_cast,
        Equiv.apply_symm_apply]
    have hpref_le := hW_spec h_rat hdet_hq hmem_mi
    have hx_in_pref : (fun r => (x r : ℚ)) ∈ Submodule.span ℚ (Set.range fun a : Fin k' =>
        h_rat (Fin.cast (Nat.add_sub_of_le hk'_lt.le) (Fin.castAdd m' a))) := by
      have hx_s := hx_span x hx_mem hx_box
      refine Submodule.span_mono ?_ hx_s
      rintro _ ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      congr 1
    exact hpref_le hx_in_pref

end MainProof

section MainTheorem

/-- **Proof of Theorem 7.1** (`Erdos1062.ThreePlaceSubspaceHypothesis`). -/
theorem threePlaceSubspaceHypothesis_proof : ThreePlaceSubspaceHypothesis := by
  intro d hd A hA cInf c2 c3 hc2 hc3 hsum
  classical
  let ρ : ℝ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
  have hρ : 0 < ρ := by linarith
  have hsum_eq : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ := by
    simp only [Finset.sum_add_distrib, ρ]
    ring
  obtain ⟨q₀, hq₀_nn, hgap_all⟩ := step3_succMin_gap hd A hA cInf c2 c3 hc2 hc3 ρ hρ hsum_eq
  choose Q_fn S_fn hQ_fn hS_ne hS_cov using fun k : Fin (d - 1) =>
    large_q_finset_for_k hd A hA cInf c2 c3 hc2 hc3 ρ hρ hsum_eq k
  let Q_max : ℝ := max q₀ (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Q_fn)
  have hQ_max_nn : 0 ≤ Q_max := le_trans hq₀_nn (le_max_left _ _)
  obtain ⟨S_small, hS_small_ne, hS_small_cov⟩ := small_q_finset hd A hA cInf Q_max hQ_max_nn
  let S : Finset (Submodule ℚ (Fin d → ℚ)) :=
    S_small ∪ Finset.univ.biUnion S_fn
  refine ⟨S, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_union.mp hW with hW | hW
    · exact hS_small_ne W hW
    · rcases Finset.mem_biUnion.mp hW with ⟨k, _, hkW⟩
      exact hS_ne k W hkW
  · intro q hq x hx_inf hx_2 hx_3
    by_cases hq_le : q ≤ Q_max
    · obtain ⟨W, hW_mem, hxW⟩ := hS_small_cov q hq hq_le x hx_inf
      exact ⟨W, Finset.mem_union_left _ hW_mem, hxW⟩
    · have hq_gt : Q_max < q := not_le.mp hq_le
      have hq_ge_q₀ : q₀ ≤ q := le_trans (le_max_left _ _) hq_gt.le
      by_cases hx0 : x = 0
      · subst hx0
        obtain ⟨W, hW_mem, _⟩ := hS_small_cov 0 le_rfl hQ_max_nn 0 (fun i => by simp)
        exact ⟨W, Finset.mem_union_left _ hW_mem, W.zero_mem⟩
      · have hx_mem : LambdaMem c2 c3 q x := lambdaMem_of_padicNorm_le c2 c3 q x hx_2 hx_3
        have hx_box : ∀ i : Fin d, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1 := by
          intro i
          have h1 : (TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i =
              Real.exp (-cInf i * q) * ∑ j, (A i j : ℝ) * (x j : ℝ) := by
            simp [TqMat, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-cInf i * q) * |∑ j, (A i j : ℝ) * (x j : ℝ)|
              ≤ Real.exp (-cInf i * q) * Real.exp (cInf i * q) :=
                mul_le_mul_of_nonneg_left (hx_inf i) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        obtain ⟨k, hgap_ratio, hgap_lb⟩ := hgap_all q hq_ge_q₀ ⟨x, hx0, hx_mem, hx_box⟩
        have hq_ge_Qk : Q_fn k ≤ q := by
          have hk_le : Q_fn k ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Q_fn :=
            Finset.le_sup' Q_fn (Finset.mem_univ k)
          exact le_trans hk_le (le_trans (le_max_right _ _) hq_gt.le)
        obtain ⟨W, hW_mem, hxW⟩ := hS_cov k q hq_ge_Qk hgap_ratio hgap_lb x hx_mem hx_box
        exact ⟨W, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hW_mem⟩),
          hxW⟩

end MainTheorem

end Erdos1062
