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
import Erdos1062.Ws43.Erdos1062Dichotomy

/-!
# Roth's Lemma via Generalized Wronskians (Step 6 of Theorem 7.1)

This file formalizes Step (6) of Theorem 7.1 from Kruer–Kohlmeyer:
- Logarithmic height `ratLogHeight` of a rational number `β : ℚ`.
- Coefficient `ℓ₁`-norm `polyL1Norm` of an integer multivariate polynomial.
- Hasse derivatives `mvHasseDeriv` and the weighted index `polyIndex` at `β`.
- Generalized Wronskian determinant, the fundamental Wronskian nonvanishing lemma for
  `ℚ`-linearly independent polynomials, the index lower bound, and the `ℓ₁`-norm upper bound.
- Roth's lemma (`roth_lemma`) and its product-of-hyperplanes extension.
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators

section HeightAndNorm

/-- Logarithmic height `h(β) = log max(|a|, b)` for `β = a / b ∈ ℚ` in lowest terms
(`gcd(|a|, b) = 1`, `b > 0`). -/
noncomputable def ratLogHeight (β : ℚ) : ℝ :=
  Real.log (max β.num.natAbs β.den : ℝ)

lemma ratLogHeight_nonneg (β : ℚ) : 0 ≤ ratLogHeight β := by
  unfold ratLogHeight
  apply Real.log_nonneg
  have hden : (1 : ℝ) ≤ (β.den : ℝ) := by exact_mod_cast β.pos
  exact hden.trans (by exact_mod_cast le_max_right β.num.natAbs β.den)

lemma ratLogHeight_eq_of_coprime (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : a.natAbs.Coprime b) :
    ratLogHeight ((a : ℚ) / b) = Real.log (max a.natAbs b : ℝ) := by
  set q : ℚ := (a : ℚ) / b
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hq : q * b = a := div_mul_cancel₀ (a : ℚ) hb0
  have hnum_eq : (q.num : ℤ) * b = a * q.den := by
    have hmul := Rat.mul_den_eq_num (q := q)
    have hq' : (q.num : ℚ) * b = a * q.den := by
      calc (q.num : ℚ) * b = (q * q.den) * b := by rw [hmul]
        _ = (q * b) * q.den := by ring
        _ = a * q.den := by rw [hq]
    exact_mod_cast hq'
  have hnat : q.num.natAbs * b = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hnum_eq
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd1 : b ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith [hnat]⟩
  have hdvd2 : q.den ∣ b :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith [hnat]⟩
  have hden : q.den = b := Nat.dvd_antisymm hdvd2 hdvd1
  have hnum : q.num.natAbs = a.natAbs := by
    rw [hden] at hnat
    exact Nat.eq_of_mul_eq_mul_right hb hnat
  unfold ratLogHeight
  rw [hnum, hden]

/-- The `ℓ₁`-norm `‖P‖₁ = ∑ α, |c_α|` of an integer multivariate polynomial. -/
def polyL1Norm {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ α ∈ P.support, (P.coeff α).natAbs

@[simp]
lemma polyL1Norm_zero {σ : Type*} : polyL1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [polyL1Norm]

lemma polyL1Norm_eq_sum_of_support_subset {σ : Type*} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    polyL1Norm P = ∑ α ∈ s, (P.coeff α).natAbs := by
  unfold polyL1Norm
  apply Finset.sum_subset hs
  intro α _ hα
  simp [MvPolynomial.notMem_support_iff.mp hα]

lemma polyL1Norm_eq_zero_iff {σ : Type*} (P : MvPolynomial σ ℤ) :
    polyL1Norm P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext α
    by_contra hα
    have hmem : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hα
    have hpos : 0 < (P.coeff α).natAbs := Int.natAbs_pos.mpr hα
    have hle : (P.coeff α).natAbs ≤ polyL1Norm P := by
      unfold polyL1Norm
      exact Finset.single_le_sum (f := fun α => (P.coeff α).natAbs)
        (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl; simp

lemma polyL1Norm_pos_of_ne_zero {σ : Type*} {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    0 < polyL1Norm P :=
  Nat.pos_of_ne_zero (mt (polyL1Norm_eq_zero_iff P).mp hP)

lemma one_le_polyL1Norm_of_ne_zero {σ : Type*} {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    1 ≤ polyL1Norm P :=
  polyL1Norm_pos_of_ne_zero hP

lemma natAbs_coeff_le_polyL1Norm {σ : Type*} (P : MvPolynomial σ ℤ) (α : σ →₀ ℕ) :
    (P.coeff α).natAbs ≤ polyL1Norm P := by
  by_cases hα : α ∈ P.support
  · unfold polyL1Norm
    exact Finset.single_le_sum (f := fun α => (P.coeff α).natAbs)
      (fun _ _ => Nat.zero_le _) hα
  · simp [MvPolynomial.notMem_support_iff.mp hα]

lemma polyL1Norm_add_le {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  classical
  have hPQ : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [polyL1Norm_eq_sum_of_support_subset (P + Q) hPQ,
    polyL1Norm_eq_sum_of_support_subset P Finset.subset_union_left,
    polyL1Norm_eq_sum_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

@[simp]
lemma polyL1Norm_neg {σ : Type*} (P : MvPolynomial σ ℤ) :
    polyL1Norm (-P) = polyL1Norm P := by
  simp [polyL1Norm, MvPolynomial.support_neg]

@[simp]
lemma polyL1Norm_smul {σ : Type*} (c : ℤ) (P : MvPolynomial σ ℤ) :
    polyL1Norm (c • P) = c.natAbs * polyL1Norm P := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have hsup : (c • P).support ⊆ P.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    intro h0
    apply hα
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
  rw [polyL1Norm_eq_sum_of_support_subset (c • P) hsup, polyL1Norm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]

@[simp]
lemma polyL1Norm_monomial {σ : Type*} (α : σ →₀ ℕ) (c : ℤ) :
    polyL1Norm (MvPolynomial.monomial α c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [polyL1Norm, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

lemma polyL1Norm_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyL1Norm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, polyL1Norm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma polyL1Norm_mul_le {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    polyL1Norm (P * Q) ≤ polyL1Norm P * polyL1Norm Q := by
  classical
  conv_lhs => rw [P.as_sum, Finset.sum_mul]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have hterm : ∀ α ∈ P.support,
      polyL1Norm (MvPolynomial.monomial α (P.coeff α) * Q) =
        (P.coeff α).natAbs * polyL1Norm Q := by
    intro α _
    have hmon : MvPolynomial.monomial α (P.coeff α) =
        P.coeff α • MvPolynomial.monomial α (1 : ℤ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hmon, smul_mul_assoc, polyL1Norm_smul]
    congr 1
    have hsup : (MvPolynomial.monomial α (1 : ℤ) * Q).support ⊆
        Q.support.image (α + ·) := by
      intro γ hγ
      rw [MvPolynomial.mem_support_iff] at hγ
      have : ∃ β ∈ Q.support, α + β = γ := by
        by_contra hnone
        push Not at hnone
        apply hγ
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases hx1 : x.1 = α
        · subst hx1
          have hqx : x.2 ∉ Q.support := fun h => hnone x.2 h hx
          simp [MvPolynomial.notMem_support_iff.mp hqx]
        · simp [MvPolynomial.coeff_monomial, Ne.symm hx1]
      rcases this with ⟨β, hβ, rfl⟩
      exact Finset.mem_image_of_mem _ hβ
    rw [polyL1Norm_eq_sum_of_support_subset _ hsup, Finset.sum_image]
    · rw [polyL1Norm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [MvPolynomial.coeff_monomial_mul']
      simp
    · intro x _ y _ hxy
      exact add_left_cancel hxy
  calc ∑ α ∈ P.support, polyL1Norm (MvPolynomial.monomial α (P.coeff α) * Q)
      ≤ ∑ α ∈ P.support, (P.coeff α).natAbs * polyL1Norm Q :=
        Finset.sum_le_sum fun α hα => (hterm α hα).le
    _ = polyL1Norm P * polyL1Norm Q := by
        simp only [polyL1Norm, Finset.sum_mul]

lemma polyL1Norm_prod_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyL1Norm (∏ x ∈ s, f x) ≤ ∏ x ∈ s, polyL1Norm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [polyL1Norm, MvPolynomial.support_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma polyL1Norm_pow_le {σ : Type*} (P : MvPolynomial σ ℤ) (n : ℕ) :
    polyL1Norm (P ^ n) ≤ polyL1Norm P ^ n := by
  have h : P ^ n = ∏ _i ∈ Finset.range n, P := by simp
  rw [h]
  refine (polyL1Norm_prod_le (Finset.range n) (fun _ => P)).trans ?_
  simp

end HeightAndNorm

section HasseDeriv

/-- Multivariate Hasse derivative `∂^[j] P` on `MvPolynomial σ R`, mapping
`∑ α, c_α X^α` to `∑ α, c_α * (∏ i, choose (α i) (j i)) * X^(α - j)`. -/
noncomputable def mvHasseDeriv {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ α ∈ p.support,
    MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm j)
      (p.coeff α * ∏ i : σ, ((α i).choose (j i) : R))

lemma coeff_mvHasseDeriv {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (mvHasseDeriv j p).coeff γ =
      p.coeff (γ + Finsupp.equivFunOnFinite.symm j) *
        ∏ i : σ, ((γ i + j i).choose (j i) : R) := by
  classical
  set j' : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm j
  have hj' : ∀ i, j' i = j i := fun i => rfl
  rw [mvHasseDeriv, MvPolynomial.coeff_sum]
  by_cases hmem : γ + j' ∈ p.support
  · rw [Finset.sum_eq_single (γ + j')]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left (add_tsub_cancel_right γ j')]
      simp [hj']
    · intro α hα hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hsub
      · by_cases hle : j' ≤ α
        · exfalso; apply hne
          rw [← hsub, tsub_add_cancel_of_le hle]
        · rw [Finsupp.le_def] at hle
          push Not at hle
          rcases hle with ⟨i, hi⟩
          have h0 : ((α i).choose (j i) : R) = 0 := by
            rw [Nat.choose_eq_zero_of_lt (by simpa [hj'] using hi), Nat.cast_zero]
          have hprod0 : (∏ k : σ, ((α k).choose (j k) : R)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) h0
          simp [hprod0]
      · rfl
    · intro habs; exact absurd hmem habs
  · have hzero : p.coeff (γ + j') = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hsub
    · by_cases hle : j' ≤ α
      · exfalso; apply hmem
        have : α = γ + j' := by rw [← hsub, tsub_add_cancel_of_le hle]
        rwa [← this]
      · rw [Finsupp.le_def] at hle
        push Not at hle
        rcases hle with ⟨i, hi⟩
        have h0 : ((α i).choose (j i) : R) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by simpa [hj'] using hi), Nat.cast_zero]
        have hprod0 : (∏ k : σ, ((α k).choose (j k) : R)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        simp [hprod0]
    · rfl

@[simp]
lemma mvHasseDeriv_zero {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ R) : mvHasseDeriv (0 : σ → ℕ) p = p := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : σ → ℕ) = 0 := by ext i; rfl
  ext γ
  simp [coeff_mvHasseDeriv, h0]

@[simp]
lemma mvHasseDeriv_add {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p q : MvPolynomial σ R) :
    mvHasseDeriv j (p + q) = mvHasseDeriv j p + mvHasseDeriv j q := by
  ext γ
  simp [coeff_mvHasseDeriv, add_mul]

@[simp]
lemma mvHasseDeriv_smul {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (c : R) (p : MvPolynomial σ R) :
    mvHasseDeriv j (c • p) = c • mvHasseDeriv j p := by
  ext γ
  simp [coeff_mvHasseDeriv, mul_assoc]

@[simp]
lemma mvHasseDeriv_neg {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) :
    mvHasseDeriv j (-p) = -mvHasseDeriv j p := by
  ext γ
  simp [coeff_mvHasseDeriv]

lemma mvHasseDeriv_sum {R : Type*} [CommSemiring R] {σ ι : Type*} [Fintype σ]
    (j : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    mvHasseDeriv j (∑ x ∈ s, f x) = ∑ x ∈ s, mvHasseDeriv j (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext γ; simp [coeff_mvHasseDeriv]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvHasseDeriv_add, ih]

lemma mvHasseDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} [Fintype σ] (f : R →+* S) (j : σ → ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map f (mvHasseDeriv j p) = mvHasseDeriv j (MvPolynomial.map f p) := by
  ext γ
  simp [coeff_mvHasseDeriv, MvPolynomial.coeff_map]

lemma mvHasseDeriv_monomial {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (α : σ →₀ ℕ) (c : R) :
    mvHasseDeriv j (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm j)
        (c * ∏ i : σ, ((α i).choose (j i) : R)) := by
  classical
  ext γ
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · subst h1
    simp
  · exfalso; apply h2
    rw [h1, add_tsub_cancel_right]
  · by_cases hle : Finsupp.equivFunOnFinite.symm j ≤ α
    · exfalso; apply h1
      rw [← h2, tsub_add_cancel_of_le hle]
    · rw [Finsupp.le_def] at hle
      push Not at hle
      rcases hle with ⟨i, hi⟩
      have hi' : α i < j i := hi
      have h0 : ((α i).choose (j i) : R) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hi', Nat.cast_zero]
      have hprod0 : (∏ k : σ, ((α k).choose (j k) : R)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [hprod0]
  · simp

lemma mvHasseDeriv_comp {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (k j : σ → ℕ) (p : MvPolynomial σ R) :
    mvHasseDeriv k (mvHasseDeriv j p) =
      (∏ i : σ, ((k i + j i).choose (j i) : R)) • mvHasseDeriv (k + j) p := by
  ext γ
  simp only [coeff_mvHasseDeriv, MvPolynomial.coeff_smul, smul_eq_mul, Pi.add_apply]
  have hadd : (γ + Finsupp.equivFunOnFinite.symm k) + Finsupp.equivFunOnFinite.symm j =
      γ + Finsupp.equivFunOnFinite.symm (k + j) := by
    ext i; simp [add_assoc]
  rw [hadd]
  have hprod : (∏ i : σ, ((γ i + k i + j i).choose (j i) : R)) *
      (∏ i : σ, ((γ i + k i).choose (k i) : R)) =
      (∏ i : σ, ((k i + j i).choose (j i) : R)) *
        (∏ i : σ, ((γ i + (k i + j i)).choose (k i + j i) : R)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnat : (γ i + k i + j i).choose (j i) * (γ i + k i).choose (k i) =
        (k i + j i).choose (j i) * (γ i + (k i + j i)).choose (k i + j i) := by
      have h1 := Nat.choose_mul (n := γ i + k i + j i) (k := k i + j i) (s := j i)
        (Nat.le_add_left _ _)
      have h2 : γ i + k i + j i - j i = γ i + k i := by omega
      have h3 : k i + j i - j i = k i := by omega
      have h4 : γ i + k i + j i = γ i + (k i + j i) := by omega
      rw [h2, h3, h4] at h1
      rw [Nat.add_assoc]
      linarith [h1]
    have hR := congrArg (Nat.cast : ℕ → R) hnat
    simpa only [Nat.cast_mul] using hR
  calc p.coeff (γ + Finsupp.equivFunOnFinite.symm (k + j)) *
        (∏ i : σ, ((γ i + k i + j i).choose (j i) : R)) *
        (∏ i : σ, ((γ i + k i).choose (k i) : R))
      = p.coeff (γ + Finsupp.equivFunOnFinite.symm (k + j)) *
          ((∏ i : σ, ((γ i + k i + j i).choose (j i) : R)) *
            (∏ i : σ, ((γ i + k i).choose (k i) : R))) := by ring
    _ = p.coeff (γ + Finsupp.equivFunOnFinite.symm (k + j)) *
          ((∏ i : σ, ((k i + j i).choose (j i) : R)) *
            (∏ i : σ, ((γ i + (k i + j i)).choose (k i + j i) : R))) := by rw [hprod]
    _ = _ := by ring

lemma prod_sum_eq_sum_piFinset {R : Type*} [CommSemiring R] {σ τ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (t : σ → Finset τ) (f : σ → τ → R) :
    (∏ i : σ, ∑ x ∈ t i, f i x) =
      ∑ g ∈ Fintype.piFinset t, ∏ i : σ, f i (g i) := by
  classical
  have h1 : (∏ i : σ, ∑ x ∈ t i, f i x) = ∏ i : σ, ∑ x : t i, f i x.1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (Finset.sum_coe_sort (t i) (f i)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun g _ i => (g i).1) ?_ ?_ ?_ ?_
  · intro g _
    rw [Fintype.mem_piFinset]
    intro i; exact (g i).2
  · intro g₁ _ g₂ _ h
    ext i
    exact congrFun h i
  · intro g hg
    rw [Fintype.mem_piFinset] at hg
    exact ⟨fun i => ⟨g i, hg i⟩, Finset.mem_univ _, rfl⟩
  · intro g _; rfl

lemma mvHasseDeriv_mul {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (j : σ → ℕ) (p q : MvPolynomial σ R) :
    mvHasseDeriv j (p * q) =
      ∑ a ∈ Fintype.piFinset (fun i => Finset.Iic (j i)),
        mvHasseDeriv a p * mvHasseDeriv (j - a) q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [add_mul, mvHasseDeriv_add, hp₁, hp₂, Finset.sum_add_distrib]
  | monomial α c =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [mul_add, mvHasseDeriv_add, hq₁, hq₂, Finset.sum_add_distrib]
    | monomial β d =>
      ext γ
      rw [MvPolynomial.monomial_mul_monomial, mvHasseDeriv_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_sum]
      simp only [mvHasseDeriv_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
        Pi.sub_apply]
      by_cases hγ : α + β - Finsupp.equivFunOnFinite.symm j = γ
      · subst hγ
        by_cases hle : Finsupp.equivFunOnFinite.symm j ≤ α + β
        · rw [ite_eq_left rfl]
          have hterm : ∀ a ∈ Fintype.piFinset (fun i => Finset.Iic (j i)),
              (if α - Finsupp.equivFunOnFinite.symm a +
                  (β - Finsupp.equivFunOnFinite.symm (j - a)) =
                  α + β - Finsupp.equivFunOnFinite.symm j then
                (c * ∏ i : σ, ((α i).choose (a i) : R)) *
                  (d * ∏ i : σ, ((β i).choose (j i - a i) : R))
              else 0) =
                (c * d) * ∏ i : σ, (((α i).choose (a i) * (β i).choose (j i - a i) : ℕ) :
                  R) := by
            intro a ha
            rw [Fintype.mem_piFinset] at ha
            by_cases ha_le : ∀ i, a i ≤ α i ∧ j i - a i ≤ β i
            · have heq : α - Finsupp.equivFunOnFinite.symm a +
                  (β - Finsupp.equivFunOnFinite.symm (j - a)) =
                  α + β - Finsupp.equivFunOnFinite.symm j := by
                ext i
                have hi := ha i
                rw [Finset.mem_Iic] at hi
                have h1 := (ha_le i).1
                have h2 := (ha_le i).2
                simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
                change α i - a i + (β i - (j i - a i)) = α i + β i - j i
                omega
              rw [ite_eq_left heq]
              simp only [Nat.cast_mul, Finset.prod_mul_distrib]
              ring
            · push Not at ha_le
              rcases ha_le with ⟨i, hi⟩
              have h0 : ((α i).choose (a i) * (β i).choose (j i - a i) : R) = 0 := by
                by_cases h1 : α i < a i
                · simp [Nat.choose_eq_zero_of_lt h1]
                · have h2 : β i < j i - a i := hi (Nat.le_of_not_lt h1)
                  simp [Nat.choose_eq_zero_of_lt h2]
              have hprod0 :
                  (∏ k : σ, (((α k).choose (a k) * (β k).choose (j k - a k) : ℕ) : R)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)
              have hprod0' :
                  (c * ∏ k : σ, ((α k).choose (a k) : R)) *
                    (d * ∏ k : σ, ((β k).choose (j k - a k) : R)) = 0 := by
                rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
                simpa [Nat.cast_mul] using congrArg (c * d * ·) hprod0
              rw [hprod0', ite_self, hprod0, mul_zero]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          rw [← prod_sum_eq_sum_piFinset (fun i => Finset.Iic (j i))
            (fun i a_i => (((α i).choose a_i * (β i).choose (j i - a_i) : ℕ) : R))]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Nat.cast_sum]
          congr 1
          have hv := Nat.add_choose_eq (α i) (β i) (j i)
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y => (α i).choose x * (β i).choose y)] at hv
          simp only [Finsupp.coe_add, Pi.add_apply]
          rw [hv, Nat.range_succ_eq_Iic]
        · rw [ite_eq_left rfl]
          rw [Finsupp.le_def] at hle
          push Not at hle
          rcases hle with ⟨i, hi⟩
          have hi' : α i + β i < j i := hi
          have h0 : (((α i + β i).choose (j i) : ℕ) : R) = 0 := by
            simp [Nat.choose_eq_zero_of_lt hi']
          have hprod0 : (∏ k : σ, (((α + β) k).choose (j k) : R)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)
          rw [hprod0, mul_zero]
          symm
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [Fintype.mem_piFinset] at ha
          have ha_i : a i ≤ j i := Finset.mem_Iic.mp (ha i)
          have h0' : (α i < a i ∨ β i < j i - a i) := by omega
          rcases h0' with h1 | h2
          · have : ((α i).choose (a i) : R) = 0 := by simp [Nat.choose_eq_zero_of_lt h1]
            have hp : (∏ k : σ, ((α k).choose (a k) : R)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) this
            simp [hp]
          · have : ((β i).choose (j i - a i) : R) = 0 := by simp [Nat.choose_eq_zero_of_lt h2]
            have hp : (∏ k : σ, ((β k).choose (j k - a k) : R)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) this
            simp [hp]
      · rw [ite_eq_right hγ]
        symm
        refine Finset.sum_eq_zero fun a ha => ?_
        split_ifs with heq
        · by_cases ha_le : ∀ i, a i ≤ α i ∧ j i - a i ≤ β i
          · exfalso; apply hγ
            rw [← heq]
            ext i
            rw [Fintype.mem_piFinset] at ha
            have hi := Finset.mem_Iic.mp (ha i)
            have h1 := (ha_le i).1
            have h2 := (ha_le i).2
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            change α i + β i - j i = α i - a i + (β i - (j i - a i))
            omega
          · push Not at ha_le
            rcases ha_le with ⟨i, hi⟩
            by_cases h1 : α i < a i
            · have : ((α i).choose (a i) : R) = 0 := by simp [Nat.choose_eq_zero_of_lt h1]
              have hp : (∏ k : σ, ((α k).choose (a k) : R)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) this
              simp [hp]
            · have h2 : β i < j i - a i := hi (Nat.le_of_not_lt h1)
              have : ((β i).choose (j i - a i) : R) = 0 := by simp [Nat.choose_eq_zero_of_lt h2]
              have hp : (∏ k : σ, ((β k).choose (j k - a k) : R)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) this
              simp [hp]
        · rfl

lemma degreeOf_mvHasseDeriv_le {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) (i : σ) :
    (mvHasseDeriv j p).degreeOf i ≤ p.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro γ hγ
  rw [MvPolynomial.mem_support_iff, coeff_mvHasseDeriv] at hγ
  have hne : p.coeff (γ + Finsupp.equivFunOnFinite.symm j) ≠ 0 := fun h0 => by
    simp [h0] at hγ
  have hmem : γ + Finsupp.equivFunOnFinite.symm j ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle : (γ + Finsupp.equivFunOnFinite.symm j) i ≤ p.degreeOf i :=
    MvPolynomial.degreeOf_le_iff.mp le_rfl _ hmem
  exact (Nat.le_add_right (γ i) (j i)).trans (by simpa using hle)

lemma mvHasseDeriv_eq_zero_of_degreeOf_lt {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) {i : σ} (hi : p.degreeOf i < j i) :
    mvHasseDeriv j p = 0 := by
  ext γ
  rw [coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hmem : γ + Finsupp.equivFunOnFinite.symm j ∈ p.support
  · have hle : (γ + Finsupp.equivFunOnFinite.symm j) i ≤ p.degreeOf i :=
      MvPolynomial.degreeOf_le_iff.mp le_rfl _ hmem
    simp only [Finsupp.coe_add, Pi.add_apply] at hle
    have hjle : j i ≤ p.degreeOf i := (Nat.le_add_left (j i) (γ i)).trans (by simpa using hle)
    omega
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

lemma polyL1Norm_mvHasseDeriv_le {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ ℤ) (r : σ → ℕ) (hr : ∀ i, p.degreeOf i ≤ r i) :
    polyL1Norm (mvHasseDeriv j p) ≤ 2 ^ (∑ i : σ, r i) * polyL1Norm p := by
  classical
  rw [mvHasseDeriv]
  refine (polyL1Norm_sum_le _ _).trans ?_
  calc ∑ α ∈ p.support, polyL1Norm (MvPolynomial.monomial
        (α - Finsupp.equivFunOnFinite.symm j)
        (p.coeff α * ∏ i : σ, ((α i).choose (j i) : ℤ)))
      = ∑ α ∈ p.support, (p.coeff α).natAbs * ∏ i : σ, (α i).choose (j i) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [polyL1Norm_monomial, Int.natAbs_mul]
        congr 1
        induction (Finset.univ : Finset σ) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
          simp [Int.natAbs_natCast]
    _ ≤ ∑ α ∈ p.support, (p.coeff α).natAbs * 2 ^ (∑ i : σ, r i) := by
        refine Finset.sum_le_sum fun α hα => Nat.mul_le_mul_left _ ?_
        calc ∏ i : σ, (α i).choose (j i)
            ≤ ∏ i : σ, 2 ^ (α i) := by
              refine Finset.prod_le_prod fun i _ => ?_
              exact Nat.choose_le_two_pow (α i) (j i)
          _ ≤ ∏ i : σ, 2 ^ (r i) := by
              refine Finset.prod_le_prod fun i _ => ?_
              have hle : α i ≤ p.degreeOf i := MvPolynomial.degreeOf_le_iff.mp le_rfl _ hα
              exact Nat.pow_le_pow_right (by omega) (hle.trans (hr i))
          _ = 2 ^ (∑ i : σ, r i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = 2 ^ (∑ i : σ, r i) * polyL1Norm p := by
        rw [← Finset.sum_mul, mul_comm, polyL1Norm]

lemma eval_add_eq_sum_mvHasseDeriv {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ R) (x y : σ → R) (r : σ → ℕ)
    (hr : ∀ i, p.degreeOf i ≤ r i) :
    MvPolynomial.eval (x + y) p =
      ∑ j ∈ Fintype.piFinset (fun i => Finset.Iic (r i)),
        MvPolynomial.eval x (mvHasseDeriv j p) * ∏ i : σ, (y i) ^ (j i) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  have hmon : ∀ α ∈ p.support,
      MvPolynomial.eval (x + y) (MvPolynomial.monomial α (p.coeff α)) =
        ∑ j ∈ Fintype.piFinset (fun i => Finset.Iic (r i)),
          MvPolynomial.eval x (mvHasseDeriv j (MvPolynomial.monomial α (p.coeff α))) *
            ∏ i : σ, (y i) ^ (j i) := by
    intro α hα
    rw [MvPolynomial.eval_monomial]
    have hα_le : ∀ i, α i ≤ r i := fun i =>
      (MvPolynomial.degreeOf_le_iff.mp le_rfl _ hα).trans (hr i)
    have hprod : (∏ i : σ, (x i + y i) ^ (α i)) =
        ∏ i : σ, ∑ j_i ∈ Finset.Iic (r i),
          ((α i).choose j_i : R) * (x i) ^ (α i - j_i) * (y i) ^ j_i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [add_comm (x i) (y i), add_pow]
      have hsub : Finset.range (α i + 1) ⊆ Finset.Iic (r i) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Iic]
        have := hα_le i
        omega
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => by ring
      · intro k _ hk
        rw [Finset.mem_range, not_lt] at hk
        simp [Nat.choose_eq_zero_of_lt hk]
    have hpow : (α.prod fun n e => (x + y) n ^ e) = ∏ i : σ, (x i + y i) ^ (α i) := by
      simp [Finsupp.prod_fintype, Pi.add_apply]
    rw [hpow, hprod, prod_sum_eq_sum_piFinset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvHasseDeriv_monomial, MvPolynomial.eval_monomial]
    change p.coeff α * ∏ i : σ, ((α i).choose (j i) : R) * (x i) ^ (α i - j i) * (y i) ^ (j
      i) =
      (p.coeff α * ∏ i : σ, ((α i).choose (j i) : R)) *
        (α - Finsupp.equivFunOnFinite.symm j).prod (fun n e => x n ^ e) *
        (∏ i : σ, (y i) ^ (j i))
    have hx : (α - Finsupp.equivFunOnFinite.symm j).prod (fun n e => x n ^ e) =
        ∏ i : σ, (x i) ^ (α i - j i) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hx]
    simp only [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hmon, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum, ← mvHasseDeriv_sum, ← p.as_sum]

lemma exists_mvHasseDeriv_eval_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {p : MvPolynomial σ ℚ} (hp : p ≠ 0) (β : σ → ℚ) :
    ∃ j : σ → ℕ, (∀ i, j i ≤ p.degreeOf i) ∧ MvPolynomial.eval β (mvHasseDeriv j p)
      ≠ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  have hev : ∀ y : σ → ℚ, MvPolynomial.eval y p = 0 := by
    intro y
    have hy : y = β + (y - β) := by ext i; simp [Pi.add_apply, Pi.sub_apply]
    rw [hy, eval_add_eq_sum_mvHasseDeriv p β (y - β) p.degreeOf (fun _ => le_rfl)]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Fintype.mem_piFinset] at hj
    have hj' : ∀ i, j i ≤ p.degreeOf i := fun i => Finset.mem_Iic.mp (hj i)
    rw [hnone j hj', zero_mul]
  exact hp (MvPolynomial.funext hev)

end HasseDeriv

section Index

/-- The weighted index `ind(P; β, r)` for `P : MvPolynomial (Fin m) ℚ`. -/
noncomputable def polyIndexQ {m : ℕ} (P : MvPolynomial (Fin m) ℚ)
    (β : Fin m → ℚ) (r : Fin m → ℕ) : ℝ :=
  sInf { x : ℝ | ∃ j : Fin m → ℕ,
    MvPolynomial.eval β (mvHasseDeriv j P) ≠ 0 ∧
    x = ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) }

/-- The weighted index `ind(P; β, r)` for `P : MvPolynomial (Fin m) ℤ`. -/
noncomputable def polyIndex {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (β : Fin m → ℚ) (r : Fin m → ℕ) : ℝ :=
  polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) P) β r

lemma polyIndexQ_nonneg {m : ℕ} (P : MvPolynomial (Fin m) ℚ)
    (β : Fin m → ℚ) (r : Fin m → ℕ) :
    0 ≤ polyIndexQ P β r := by
  unfold polyIndexQ
  apply Real.sInf_nonneg
  rintro x ⟨j, _, rfl⟩
  exact Finset.sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma polyIndexQ_le_of_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℚ}
    {β : Fin m → ℚ} {r : Fin m → ℕ} {j : Fin m → ℕ}
    (hj : MvPolynomial.eval β (mvHasseDeriv j P) ≠ 0) :
    polyIndexQ P β r ≤ ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨k, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact ⟨j, hj, rfl⟩

lemma le_polyIndexQ {m : ℕ} {P : MvPolynomial (Fin m) ℚ} (hP : P ≠ 0)
    (β : Fin m → ℚ) (r : Fin m → ℕ) {c : ℝ}
    (hc : ∀ j : Fin m → ℕ, ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) < c →
      MvPolynomial.eval β (mvHasseDeriv j P) = 0) :
    c ≤ polyIndexQ P β r := by
  rcases exists_mvHasseDeriv_eval_ne_zero hP β with ⟨j₀, _, hj₀⟩
  have hne : ({ x : ℝ | ∃ j : Fin m → ℕ,
      MvPolynomial.eval β (mvHasseDeriv j P) ≠ 0 ∧
      x = ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) }).Nonempty :=
    ⟨∑ i : Fin m, (j₀ i : ℝ) / (r i : ℝ), j₀, hj₀, rfl⟩
  apply le_csInf hne
  rintro x ⟨j, hj, rfl⟩
  by_contra hlt
  push Not at hlt
  exact hj (hc j hlt)

lemma polyIndexQ_le_card {m : ℕ} {P : MvPolynomial (Fin m) ℚ} (hP : P ≠ 0)
    (β : Fin m → ℚ) (r : Fin m → ℕ) (hr : ∀ i, 0 < r i)
    (hdeg : ∀ i, P.degreeOf i ≤ r i) :
    polyIndexQ P β r ≤ m := by
  rcases exists_mvHasseDeriv_eval_ne_zero hP β with ⟨j, hjdeg, hj⟩
  refine (polyIndexQ_le_of_ne_zero hj).trans ?_
  calc ∑ i : Fin m, (j i : ℝ) / (r i : ℝ)
      ≤ ∑ _i : Fin m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [div_le_one (by exact_mod_cast hr i)]
        exact_mod_cast (hjdeg i).trans (hdeg i)
    _ = m := by simp

lemma mvHasseDeriv_C_mul {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (c : R) (p : MvPolynomial σ R) :
    mvHasseDeriv j (MvPolynomial.C c * p) = MvPolynomial.C c * mvHasseDeriv j p := by
  rw [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul]

lemma polyIndexQ_smul {m : ℕ} {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial (Fin m) ℚ)
    (β : Fin m → ℚ) (r : Fin m → ℕ) :
    polyIndexQ (c • P) β r = polyIndexQ P β r := by
  unfold polyIndexQ
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, MvPolynomial.smul_eq_C_mul, mvHasseDeriv_C_mul,
    map_mul, MvPolynomial.eval_C, ne_eq, mul_eq_zero, hc, false_or]

lemma polyIndexQ_mul_ge {m : ℕ} {P Q : MvPolynomial (Fin m) ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (β : Fin m → ℚ) (r : Fin m → ℕ) :
    polyIndexQ P β r + polyIndexQ Q β r ≤ polyIndexQ (P * Q) β r := by
  apply le_polyIndexQ (mul_ne_zero hP hQ)
  intro j hj
  rw [mvHasseDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Fintype.mem_piFinset] at ha
  rw [map_mul]
  have hsum : (∑ i : Fin m, (a i : ℝ) / (r i : ℝ)) +
      (∑ i : Fin m, ((j - a) i : ℝ) / (r i : ℝ)) =
      ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hai : a i ≤ j i := Finset.mem_Iic.mp (ha i)
    simp only [Pi.sub_apply]
    have hnat : (a i : ℝ) + ((j i - a i : ℕ) : ℝ) = (j i : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hai
    rw [← add_div, hnat]
  have hlt : ∑ i : Fin m, (a i : ℝ) / (r i : ℝ) < polyIndexQ P β r ∨
      ∑ i : Fin m, ((j - a) i : ℝ) / (r i : ℝ) < polyIndexQ Q β r := by
    by_contra hge
    push Not at hge
    linarith
  rcases hlt with h1 | h2
  · have hz : MvPolynomial.eval β (mvHasseDeriv a P) = 0 := by
      by_contra hnz
      exact absurd (polyIndexQ_le_of_ne_zero (r := r) hnz) (not_le_of_gt h1)
    simp [hz]
  · have hz : MvPolynomial.eval β (mvHasseDeriv (j - a) Q) = 0 := by
      by_contra hnz
      exact absurd (polyIndexQ_le_of_ne_zero (r := r) hnz) (not_le_of_gt h2)
    simp [hz]

lemma polyIndexQ_prod_ge {m ι : ℕ} (f : Fin ι → MvPolynomial (Fin m) ℚ)
    (hf : ∀ a, f a ≠ 0) (β : Fin m → ℚ) (r : Fin m → ℕ) :
    ∑ a : Fin ι, polyIndexQ (f a) β r ≤ polyIndexQ (∏ a : Fin ι, f a) β r := by
  have hgen : ∀ s : Finset (Fin ι),
      ∑ a ∈ s, polyIndexQ (f a) β r ≤ polyIndexQ (∏ a ∈ s, f a) β r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact polyIndexQ_nonneg _ _ _
    | @insert a s has ihs =>
      rw [Finset.sum_insert has, Finset.prod_insert has]
      have hs_ne : (∏ x ∈ s, f x) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro x _
        exact hf x
      exact (add_le_add_right ihs _).trans (polyIndexQ_mul_ge (hf a) hs_ne β r)
  exact hgen Finset.univ

lemma polyIndexQ_sum_ge {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℚ)
    (hsum : ∑ x ∈ s, f x ≠ 0) (β : Fin m → ℚ) (r : Fin m → ℕ) {c : ℝ}
    (hc : ∀ x ∈ s, f x ≠ 0 → c ≤ polyIndexQ (f x) β r) :
    c ≤ polyIndexQ (∑ x ∈ s, f x) β r := by
  apply le_polyIndexQ hsum
  intro j hj
  rw [mvHasseDeriv_sum, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases hfx : f x = 0
  · simp [hfx, mvHasseDeriv]
  · have hcx : c ≤ polyIndexQ (f x) β r := hc x hx hfx
    by_contra hnz
    have hle := polyIndexQ_le_of_ne_zero (r := r) hnz
    linarith

lemma polyIndexQ_det_ge {m k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    (hM : M.det ≠ 0) (β : Fin m → ℚ) (r : Fin m → ℕ) (c : ℝ)
    (hc : ∀ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) *
        ∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a) ≠ 0 →
      c ≤ polyIndexQ (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) *
        ∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r) :
    c ≤ polyIndex M.det β r := by
  unfold polyIndex
  have hdet : MvPolynomial.map (Int.castRingHom ℚ) M.det =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) *
          ∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a) := by
    rw [Matrix.det_apply', map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
  have hne : MvPolynomial.map (Int.castRingHom ℚ) M.det ≠ 0 := by
    intro h
    apply hM
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by rw [h, map_zero])
  rw [hdet] at hne ⊢
  exact polyIndexQ_sum_ge Finset.univ _ hne β r (fun σ _ hσ => hc σ hσ)

lemma polyIndexQ_hasseDeriv_ge {m : ℕ} {P : MvPolynomial (Fin m) ℚ}
    (j : Fin m → ℕ) (hderiv : mvHasseDeriv j P ≠ 0) (β : Fin m → ℚ) (r : Fin m → ℕ) :
    polyIndexQ P β r - ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) ≤
      polyIndexQ (mvHasseDeriv j P) β r := by
  apply le_polyIndexQ hderiv
  intro k hk
  by_contra hnz
  have hcomp : MvPolynomial.eval β (mvHasseDeriv k (mvHasseDeriv j P)) =
      (∏ i : Fin m, ((k i + j i).choose (j i) : ℚ)) *
        MvPolynomial.eval β (mvHasseDeriv (k + j) P) := by
    rw [mvHasseDeriv_comp, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [hcomp] at hnz
  have hnz' : MvPolynomial.eval β (mvHasseDeriv (k + j) P) ≠ 0 := right_ne_zero_of_mul hnz
  have hle := polyIndexQ_le_of_ne_zero (r := r) hnz'
  have hsum : ∑ i : Fin m, ((k + j) i : ℝ) / (r i : ℝ) =
      (∑ i : Fin m, (k i : ℝ) / (r i : ℝ)) + (∑ i : Fin m, (j i : ℝ) / (r i : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.add_apply, add_div]
  linarith

end Index

section GeneralizedWronskian

/-- The generalized Wronskian determinant of `f : Fin k → MvPolynomial (Fin m) R` with respect
to differential operators `∂^[J a]`. -/
noncomputable def genWronskian {m k : ℕ} {R : Type*} [CommRing R]
    (J : Fin k → (Fin m → ℕ)) (f : Fin k → MvPolynomial (Fin m) R) :
    MvPolynomial (Fin m) R :=
  Matrix.det (fun a b => mvHasseDeriv (J a) (f b))

lemma pderiv_eq_mvHasseDeriv_single {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (i : σ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i p = mvHasseDeriv (Pi.single i (1 : ℕ)) p := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | monomial α c =>
    rw [MvPolynomial.pderiv_monomial, mvHasseDeriv_monomial]
    have hsub : α - Finsupp.single i 1 =
        α - Finsupp.equivFunOnFinite.symm (Pi.single i (1 : ℕ)) := by
      ext l
      simp [Finsupp.single_apply]
    have hprod : (∏ l : σ, ((α l).choose (Pi.single (M := fun _ => ℕ) i 1 l) : R)) =
        (α i : R) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro l _ hli
        simp [hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsub, hprod]

lemma pderiv_mvHasseDeriv {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (j : σ → ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (mvHasseDeriv j p) =
      ((j i + 1 : ℕ) : R) • mvHasseDeriv (j + Pi.single (M := fun _ => ℕ) i 1) p := by
  rw [pderiv_eq_mvHasseDeriv_single, mvHasseDeriv_comp,
    add_comm (Pi.single (M := fun _ => ℕ) i 1) j]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [add_comm 1 (j i)]
  · intro l _ hli
    simp [hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma clear_denom_finset {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} (s : Finset ι) (c : ι → FractionRing R) :
    ∃ (q : R) (p : ι → R), q ≠ 0 ∧
      ∀ x ∈ s, c x = algebraMap R (FractionRing R) (p x) / algebraMap R (FractionRing R) q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, one_ne_zero, fun _ h => by simp at h⟩
  | @insert a s ha ih =>
    rcases ih with ⟨q₁, p₁, hq₁, hp₁⟩
    rcases IsFractionRing.div_surjective (A := R) (c a) with ⟨na, da, hda, hca⟩
    have hda0 : da ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hda
    refine ⟨q₁ * da, fun x => if x = a then na * q₁ else p₁ x * da,
      mul_ne_zero hq₁ hda0, fun x hx => ?_⟩
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxs
    · dsimp only
      rw [ite_eq_left rfl, ← hca, map_mul, map_mul]
      have hq₁F : algebraMap R (FractionRing R) q₁ ≠ 0 := by
        rw [← map_zero (algebraMap R (FractionRing R))]
        exact (FaithfulSMul.algebraMap_injective R (FractionRing R)).ne hq₁
      field_simp [hq₁F]
    · have hne : x ≠ a := fun h => ha (h ▸ hxs)
      dsimp only
      rw [ite_eq_right hne, hp₁ x hxs, map_mul, map_mul]
      have hdaF : algebraMap R (FractionRing R) da ≠ 0 := by
        rw [← map_zero (algebraMap R (FractionRing R))]
        exact (FaithfulSMul.algebraMap_injective R (FractionRing R)).ne hda0
      field_simp [hdaF]

/-- Fundamental Wronskian nonvanishing lemma: if `f : Fin k → MvPolynomial (Fin m) ℚ` is
`ℚ`-linearly independent, then there exists `J : Fin k → (Fin m → ℕ)` with
`∑ i, J a i ≤ a` for all `a` (hence `∑ a, ∑ i, J a i ≤ k * (k - 1) / 2`) such that
`genWronskian J f ≠ 0`. -/
theorem exists_genWronskian_ne_zero {m k : ℕ}
    (f : Fin k → MvPolynomial (Fin m) ℚ) (hf : LinearIndependent ℚ f) :
    ∃ J : Fin k → (Fin m → ℕ),
      genWronskian J f ≠ 0 ∧
      (∀ a : Fin k, ∑ i : Fin m, J a i ≤ a) ∧
      (∑ a : Fin k, ∑ i : Fin m, J a i ≤ k * (k - 1) / 2) := by
  classical
  let A := MvPolynomial (Fin m) ℚ
  let F := FractionRing A
  let ι : A →+* F := algebraMap A F
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A F
  let v : (Fin m → ℕ) → (Fin k → F) := fun j b => ι (mvHasseDeriv j (f b))
  let W : ℕ → Submodule F (Fin k → F) :=
    fun d => Submodule.span F (v '' { j : Fin m → ℕ | ∑ i, j i ≤ d })
  have hv_mem : ∀ d j, ∑ i : Fin m, j i ≤ d → v j ∈ W d := fun d j hj =>
    Submodule.subset_span ⟨j, hj, rfl⟩
  have hW_mono : ∀ {d₁ d₂}, d₁ ≤ d₂ → W d₁ ≤ W d₂ := fun h =>
    Submodule.span_mono (Set.image_mono fun _ hj => hj.trans h)
  have hW_step : ∀ d, W d = W (d + 1) → W (d + 1) = W (d + 2) := by
    intro d hEq
    refine le_antisymm (hW_mono (by omega)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨j', hj', rfl⟩
    change ∑ i, j' i ≤ d + 2 at hj'
    by_cases hle : ∑ i, j' i ≤ d + 1
    · exact hv_mem (d + 1) j' hle
    · have hsum : ∑ i, j' i = d + 2 := by omega
      have hex : ∃ i : Fin m, 0 < j' i := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ i : Fin m, j' i = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h0 i)
        omega
      rcases hex with ⟨i, hi⟩
      let j : Fin m → ℕ := fun l => if l = i then j' l - 1 else j' l
      have hj'_eq : j' = j + Pi.single (M := fun _ => ℕ) i 1 := by
        ext l
        by_cases hl : l = i
        · subst hl; simp [j]; omega
        · simp [j, hl]
      have hj_sum : ∑ l : Fin m, j l = d + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ j' (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ j (Finset.mem_univ i)
        have hrest : ∑ l ∈ Finset.univ.erase i, j l = ∑ l ∈ Finset.univ.erase i, j' l := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hne : l ≠ i := (Finset.mem_erase.mp hl).1
          simp [j, hne]
        have hji : j i = j' i - 1 := by simp [j]
        rw [hji, hrest] at h2
        omega
      have hvj : v j ∈ W d := by
        rw [hEq]
        exact hv_mem (d + 1) j hj_sum.le
      rw [Submodule.mem_span_set] at hvj
      rcases hvj with ⟨c, hc_supp, hc_eq⟩
      let pick : (Fin k → F) → (Fin m → ℕ) := fun y =>
        if hy : y ∈ v '' { α : Fin m → ℕ | ∑ l, α l ≤ d } then Classical.choose hy
          else 0
      have hpick : ∀ y ∈ c.support,
          (∑ l, pick y l ≤ d) ∧ v (pick y) = y := by
        intro y hy
        have hyS : y ∈ v '' { α : Fin m → ℕ | ∑ l, α l ≤ d } := hc_supp hy
        have hspec := Classical.choose_spec hyS
        simp only [pick, dite_eq_left hyS]
        exact ⟨hspec.1, hspec.2⟩
      let s := c.support
      rcases clear_denom_finset s c with ⟨q, p, hq0, hcp⟩
      have hpoly : ∀ b : Fin k,
          q * mvHasseDeriv j (f b) = ∑ y ∈ s, p y * mvHasseDeriv (pick y) (f b) := by
        intro b
        apply hι
        have hb := congrFun hc_eq.symm b
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb
        rw [map_mul, map_sum]
        have hqF : ι q ≠ 0 := by
          rw [← map_zero ι]
          exact hι.ne hq0
        have h1 : ι q * ∑ y ∈ s, c y * y b =
            ∑ y ∈ s, ι (p y) * ι (mvHasseDeriv (pick y) (f b)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyb : y b = ι (mvHasseDeriv (pick y) (f b)) :=
            (congrFun (hpick y hy).2 b).symm
          rw [hcp y hy, ← mul_assoc, mul_div_cancel₀ _ hqF, hyb]
        simp only [map_mul]
        rw [← h1, ← hb]
      have hderiv : ∀ b : Fin k,
          MvPolynomial.pderiv i q * mvHasseDeriv j (f b) +
            q * (((j i + 1 : ℕ) : ℚ) • mvHasseDeriv j' (f b)) =
          ∑ y ∈ s, (MvPolynomial.pderiv i (p y) * mvHasseDeriv (pick y) (f b) +
            p y * (((pick y i + 1 : ℕ) : ℚ) •
              mvHasseDeriv (pick y + Pi.single (M := fun _ => ℕ) i 1) (f b))) := by
        intro b
        have hd := congrArg (MvPolynomial.pderiv i) (hpoly b)
        simp only [Derivation.leibniz, map_sum, pderiv_mvHasseDeriv, ← hj'_eq, smul_eq_mul] at hd
        calc MvPolynomial.pderiv i q * mvHasseDeriv j (f b) +
              q * (((j i + 1 : ℕ) : ℚ) • mvHasseDeriv j' (f b))
            = q * (((j i + 1 : ℕ) : ℚ) • mvHasseDeriv j' (f b)) +
              mvHasseDeriv j (f b) * MvPolynomial.pderiv i q := by ring
          _ = ∑ x ∈ s, (p x * (((pick x i + 1 : ℕ) : ℚ) •
                mvHasseDeriv (pick x + Pi.single (M := fun _ => ℕ) i 1) (f b)) +
                mvHasseDeriv (pick x) (f b) * MvPolynomial.pderiv i (p x)) := hd
          _ = _ := Finset.sum_congr rfl fun y _ => by ring
      have hj'F : (ι q * ((j i + 1 : ℕ) : F)) ≠ 0 := by
        refine mul_ne_zero (by rw [← map_zero ι]; exact hι.ne hq0) ?_
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (j i))
      have hv_expr : v j' =
          (-(ι (MvPolynomial.pderiv i q) / (ι q * ((j i + 1 : ℕ) : F)))) • v j +
          ∑ y ∈ s,
            ((ι (MvPolynomial.pderiv i (p y)) / (ι q * ((j i + 1 : ℕ) : F))) • v (pick y) +
             ((ι (p y) * ((pick y i + 1 : ℕ) : F)) / (ι q * ((j i + 1 : ℕ) : F))) •
               v (pick y + Pi.single (M := fun _ => ℕ) i 1)) := by
        ext b
        have hb := congrArg ι (hderiv b)
        simp only [map_add, map_mul, map_sum, MvPolynomial.smul_eq_C_mul, map_natCast] at hb
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, v]
        have hmul : (ι q * ((j i + 1 : ℕ) : F)) * ι (mvHasseDeriv j' (f b)) =
            -(ι (MvPolynomial.pderiv i q) * ι (mvHasseDeriv j (f b))) +
            ∑ y ∈ s, (ι (MvPolynomial.pderiv i (p y)) * ι (mvHasseDeriv (pick y) (f b)) +
              (ι (p y) * ((pick y i + 1 : ℕ) : F)) *
                ι (mvHasseDeriv (pick y + Pi.single (M := fun _ => ℕ) i 1) (f b))) := by
          simp only [mul_assoc]
          linear_combination hb
        calc ι (mvHasseDeriv j' (f b))
            = ((ι q * ((j i + 1 : ℕ) : F)) * ι (mvHasseDeriv j' (f b))) /
                (ι q * ((j i + 1 : ℕ) : F)) := (mul_div_cancel_left₀ _ hj'F).symm
          _ = (-(ι (MvPolynomial.pderiv i q) * ι (mvHasseDeriv j (f b))) +
                ∑ y ∈ s, (ι (MvPolynomial.pderiv i (p y)) * ι (mvHasseDeriv (pick y) (f b)) +
                  (ι (p y) * ((pick y i + 1 : ℕ) : F)) *
                    ι (mvHasseDeriv (pick y + Pi.single (M := fun _ => ℕ) i 1) (f b)))) /
                (ι q * ((j i + 1 : ℕ) : F)) := by rw [hmul]
          _ = _ := by
                simp only [add_div, Finset.sum_div]
                congr 1
                · ring
                · refine Finset.sum_congr rfl fun y _ => by ring
      rw [hv_expr]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hv_mem (d + 1) j hj_sum.le)) ?_
      refine Submodule.sum_mem _ fun y hy => Submodule.add_mem _ ?_ ?_
      · have hα_le : ∑ l, pick y l ≤ d := (hpick y hy).1
        exact Submodule.smul_mem _ _ (hv_mem (d + 1) (pick y) (hα_le.trans (by omega)))
      · have hα_le : ∑ l, pick y l ≤ d := (hpick y hy).1
        have hα1 : ∑ l, (pick y + Pi.single (M := fun _ => ℕ) i 1) l ≤ d + 1 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          omega
        exact Submodule.smul_mem _ _
          (hv_mem (d + 1) (pick y + Pi.single (M := fun _ => ℕ) i 1) hα1)
  have hW_const : ∀ d n, W d = W (d + 1) → d ≤ n → W n = W d := by
    intro d n hEq hdn
    have hstep : ∀ t, W (d + t) = W (d + t + 1) := by
      intro t
      induction t with
      | zero => exact hEq
      | succ t ih => exact hW_step (d + t) ih
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdn
    induction t with
    | zero => simp
    | succ t ih => rw [← add_assoc, ← hstep t, ih (by omega)]
  have hiSup : (⨆ d : ℕ, W d) = ⊤ := by
    by_contra hlt
    rcases Submodule.exists_isCompl (⨆ d : ℕ, W d) with ⟨V, hcompl⟩
    have hVne : V ≠ ⊥ := by
      intro hV
      apply hlt
      have hsup := hcompl.sup_eq_top
      rw [hV, sup_bot_eq] at hsup
      exact hsup
    obtain ⟨v₀, hv₀V, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    obtain ⟨b₀, hb₀_ne⟩ := Function.ne_iff.mp hv₀0
    let φ : (Fin k → F) →ₗ[F] F :=
      (LinearMap.proj b₀).comp
        (V.subtype.comp (V.projectionOnto (⨆ d : ℕ, W d) hcompl.symm))
    have hφ0 : φ ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg DFunLike.coe h0) v₀
      simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply,
        LinearMap.zero_apply] at h1
      have hproj : V.projectionOnto (⨆ d : ℕ, W d) hcompl.symm v₀ = ⟨v₀, hv₀V⟩ :=
        Submodule.projectionOnto_apply_left hcompl.symm ⟨v₀, hv₀V⟩
      rw [hproj] at h1
      exact hb₀_ne h1
    have hφ_ker : (⨆ d : ℕ, W d) ≤ LinearMap.ker φ := by
      intro x hx
      rw [LinearMap.mem_ker]
      have hproj : V.projectionOnto (⨆ d : ℕ, W d) hcompl.symm x = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨x, hx⟩
      simp [φ, hproj]
    let u : Fin k → F := fun b => φ (Pi.single b 1)
    have hu0 : u ≠ 0 := by
      intro hu
      apply hφ0
      refine LinearMap.ext fun x => ?_
      have hx : x = ∑ b : Fin k, x b • Pi.single b (1 : F) := by
        ext b'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      have hux : ∀ b : Fin k, φ (Pi.single b 1) = 0 := fun b => congrFun hu b
      simp [hux]
    rcases clear_denom_finset Finset.univ u with ⟨q, w, hq0, hwu⟩
    have hw0 : w ≠ 0 := by
      intro hw
      apply hu0
      ext b
      rw [hwu b (Finset.mem_univ b), hw]
      simp
    have hbw : ∃ b₀ : Fin k, w b₀ ≠ 0 := Function.ne_iff.mp hw0
    rcases hbw with ⟨b₀, hb₀⟩
    have hx₀ : ∃ x₀ : Fin m → ℚ, MvPolynomial.eval x₀ (w b₀) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hb₀ (MvPolynomial.funext hnone)
    rcases hx₀ with ⟨x₀, hx₀⟩
    have hsum_zero : ∀ j : Fin m → ℕ, ∑ b : Fin k, w b * mvHasseDeriv j (f b) = 0 := by
      intro j
      apply hι
      have hv_ker : v j ∈ LinearMap.ker φ := hφ_ker (Submodule.mem_iSup_of_mem (∑ i, j i)
        (hv_mem _ j le_rfl))
      rw [LinearMap.mem_ker] at hv_ker
      have hv_eq : v j = ∑ b : Fin k, v j b • Pi.single b (1 : F) := by
        ext b'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq, map_sum] at hv_ker
      simp only [map_smul, smul_eq_mul] at hv_ker
      have hqF : ι q ≠ 0 := by rw [← map_zero ι]; exact hι.ne hq0
      have h1 : ι q * ∑ b : Fin k, v j b * u b =
          ∑ b : Fin k, ι (w b) * ι (mvHasseDeriv j (f b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hwu b (Finset.mem_univ b), mul_comm (v j b), ← mul_assoc, mul_div_cancel₀ _ hqF]
      simp only [map_sum, map_mul]
      rw [← h1, hv_ker, mul_zero, map_zero]
    let c : Fin k → ℚ := fun b => MvPolynomial.eval x₀ (w b)
    have hcomb : ∑ b : Fin k, c b • f b = 0 := by
      by_contra hne
      rcases exists_mvHasseDeriv_eval_ne_zero hne x₀ with ⟨j, _, hj⟩
      apply hj
      rw [mvHasseDeriv_sum, map_sum]
      have hev : ∑ b : Fin k, MvPolynomial.eval x₀ (mvHasseDeriv j (c b • f b)) =
          MvPolynomial.eval x₀ (∑ b : Fin k, w b * mvHasseDeriv j (f b)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.eval_C]
      rw [hev, hsum_zero j, map_zero]
    have hc_zero := linearIndependent_iff'.mp hf Finset.univ c hcomb
    exact hx₀ (hc_zero b₀ (Finset.mem_univ b₀))
  have hfinrank_ge : ∀ d : ℕ, Module.finrank F (W d) = k ∨ d + 1 ≤ Module.finrank F (W d)
    := by
    intro d
    induction d with
    | zero =>
      by_cases hk0 : k = 0
      · left; subst hk0; exact Module.finrank_zero_of_subsingleton
      · right
        have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hf0 : f ⟨0, hpos⟩ ≠ 0 := hf.ne_zero ⟨0, hpos⟩
        have hv0 : v (0 : Fin m → ℕ) ≠ 0 := by
          intro h0
          apply hf0
          have h1 := congrFun h0 ⟨0, hpos⟩
          simp only [v, mvHasseDeriv_zero, Pi.zero_apply] at h1
          apply hι
          rw [map_zero]
          exact h1
        have hspan : Submodule.span F {v 0} ≤ W 0 :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_mem 0 0 (by simp)))
        have h1 : Module.finrank F (Submodule.span F {v 0}) = 1 :=
          finrank_span_singleton hv0
        have h2 := Submodule.finrank_mono hspan
        omega
    | succ d ih =>
      rcases ih with hEqk | hge
      · left
        have htop : W d = ⊤ := Submodule.eq_top_of_finrank_eq
          (hEqk.trans (Module.finrank_fin_fun F).symm)
        have htop1 : W (d + 1) = ⊤ := top_unique (htop ▸ hW_mono (Nat.le_succ d))
        rw [htop1, finrank_top, Module.finrank_fin_fun]
      · by_cases hEq : W d = W (d + 1)
        · left
          have htop : W d = ⊤ := by
            refine le_antisymm le_top ?_
            rw [← hiSup]
            refine iSup_le fun n => ?_
            by_cases hdn : d ≤ n
            · exact (hW_const d n hEq hdn).le
            · exact hW_mono (Nat.le_of_not_le hdn)
          have htop1 : W (d + 1) = ⊤ := top_unique (htop ▸ hW_mono (Nat.le_succ d))
          rw [htop1, finrank_top, Module.finrank_fin_fun]
        · right
          have hlt : W d < W (d + 1) := lt_of_le_of_ne (hW_mono (Nat.le_succ d)) hEq
          have hlt_fr : Module.finrank F (W d) < Module.finrank F (W (d + 1)) :=
            Submodule.finrank_lt_finrank_of_lt hlt
          omega
  have hind : ∀ n ≤ k, ∃ J : Fin n → (Fin m → ℕ),
      LinearIndependent F (fun a => v (J a)) ∧ ∀ a : Fin n, ∑ i : Fin m, J a i ≤ a := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
    | succ n ih =>
      intro hnk
      rcases ih (Nat.le_of_succ_le hnk) with ⟨J, hJ_li, hJ_deg⟩
      have hsp_le : Submodule.span F (Set.range (fun a => v (J a))) ≤ W n := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact hv_mem n (J a) ((hJ_deg a).trans (Nat.le_of_lt a.isLt))
      have hsp_fr : Module.finrank F (Submodule.span F (Set.range (fun a => v (J a)))) = n := by
        rw [finrank_span_eq_card hJ_li, Fintype.card_fin]
      have hW_fr : n < Module.finrank F (W n) := by
        rcases hfinrank_ge n with hEqk | hge
        · omega
        · omega
      have hsp_lt : Submodule.span F (Set.range (fun a => v (J a))) < W n := by
        refine lt_of_le_of_ne hsp_le fun hEq => ?_
        rw [hEq] at hsp_fr
        omega
      have hex_j : ∃ j : Fin m → ℕ, (∑ i, j i ≤ n) ∧
          v j ∉ Submodule.span F (Set.range (fun a => v (J a))) := by
        by_contra hnone
        push Not at hnone
        have hle : W n ≤ Submodule.span F (Set.range (fun a => v (J a))) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, hj, rfl⟩
          exact hnone j hj
        exact hsp_lt.not_ge hle
      rcases hex_j with ⟨j, hj_deg, hj_not⟩
      refine ⟨Fin.snoc (α := fun _ => Fin m → ℕ) J j, ?_, ?_⟩
      · rw [show (fun a => v (Fin.snoc (α := fun _ => Fin m → ℕ) J j a)) =
            Fin.snoc (fun a => v (J a)) (v j) from by
          ext a b; refine Fin.lastCases ?_ ?_ a <;> simp]
        rw [Fintype.linearIndependent_iff]
        intro c hc a
        rw [Fin.sum_univ_castSucc] at hc
        have hc_last : c (Fin.last n) = 0 := by
          by_contra hnz
          have hmem : v j ∈ Submodule.span F (Set.range fun a => v (J a)) := by
            have heq : v j = ∑ i : Fin n, (-(c (Fin.last n))⁻¹ * c i.castSucc) • v (J i) :=
              by
              have h1 := congrArg (fun z => (-(c (Fin.last n))⁻¹) • z) hc
              simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at h1
              have h2 : -(c (Fin.last n))⁻¹ * c (Fin.last n) = -1 := by
                rw [neg_mul, inv_mul_cancel₀ hnz]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, h2, neg_one_smul] at h1
              ext b
              have hb1 := congrFun h1 b
              simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hb1
              linear_combination -hb1
            rw [heq]
            exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          exact hj_not hmem
        simp only [hc_last, zero_smul, add_zero, Fin.snoc_castSucc] at hc
        have hci := Fintype.linearIndependent_iff.mp hJ_li (fun i => c i.castSucc) hc
        refine Fin.lastCases hc_last (fun i => hci i) a
      · intro a
        refine Fin.lastCases ?_ ?_ a
        · simpa using hj_deg
        · intro a'
          simpa using hJ_deg a'
  rcases hind k le_rfl with ⟨J, hJ_li, hJ_deg⟩
  refine ⟨J, ?_, hJ_deg, ?_⟩
  · intro hdet0
    have hdetF : (Matrix.of (fun a b => v (J a) b)).det = 0 := by
      have : Matrix.of (fun a b => v (J a) b) =
          ι.mapMatrix (Matrix.of (fun a b => mvHasseDeriv (J a) (f b))) := rfl
      change (Matrix.of (fun a b => mvHasseDeriv (J a) (f b))).det = 0 at hdet0
      rw [this, ← RingHom.map_det, hdet0, map_zero]
    have hunit : IsUnit (Matrix.of (fun a b => v (J a) b)) := by
      rw [← Matrix.linearIndependent_rows_iff_isUnit]
      exact hJ_li
    exact (Matrix.isUnit_iff_isUnit_det (Matrix.of fun a b => v (J a) b)).mp hunit |>.ne_zero hdetF
  · calc ∑ a : Fin k, ∑ i : Fin m, J a i
        ≤ ∑ a : Fin k, (a : ℕ) := Finset.sum_le_sum fun a _ => hJ_deg a
      _ = ∑ a ∈ Finset.range k, a := Fin.sum_univ_eq_sum_range (fun a => a) k
      _ = k * (k - 1) / 2 := Finset.sum_range_id k

lemma polyL1Norm_det_le {m k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    {B : ℕ} (hB : ∀ a b, polyL1Norm (M a b) ≤ B) :
    polyL1Norm M.det ≤ k.factorial * B ^ k := by
  rw [Matrix.det_apply']
  refine (polyL1Norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      polyL1Norm (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℤ) *
        ∏ a : Fin k, M (σ a) a) ≤ B ^ k := by
    intro σ
    have hsign : polyL1Norm (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℤ) *
        ∏ a : Fin k, M (σ a) a) = polyL1Norm (∏ a : Fin k, M (σ a) a) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, polyL1Norm_neg]
    rw [hsign]
    refine (polyL1Norm_prod_le _ _).trans ?_
    calc ∏ a : Fin k, polyL1Norm (M (σ a) a)
        ≤ ∏ _a : Fin k, B := Finset.prod_le_prod fun a _ => hB (σ a) a
      _ = B ^ k := by simp
  calc ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        polyL1Norm (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℤ) *
          ∏ a : Fin k, M (σ a) a)
      ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), B ^ k :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = k.factorial * B ^ k := by simp [Fintype.card_perm]

lemma genWronskian_polyL1Norm_le {m k : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (r : Fin m → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ r i)
    (K : Fin k → Fin k → (Fin m → ℕ)) :
    polyL1Norm (Matrix.det fun a b => mvHasseDeriv (K a b) P) ≤
      k.factorial * (2 ^ (∑ i : Fin m, r i) * polyL1Norm P) ^ k :=
  polyL1Norm_det_le _ fun a b => polyL1Norm_mvHasseDeriv_le (K a b) P r hdeg

noncomputable def liftInit {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

noncomputable def liftLast {m : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.rename (fun _ => Fin.last m)).toRingHom

lemma liftInit_ne_zero {m : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin m) R} (hp : p ≠ 0) : liftInit p ≠ 0 := by
  intro h
  apply hp
  exact MvPolynomial.rename_injective _ (Fin.castSucc_injective m)
    (by unfold liftInit at h; rw [map_zero]; exact h)

lemma liftLast_ne_zero {m : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 1) R} (hp : p ≠ 0) : liftLast (m := m) p ≠ 0 := by
  intro h
  apply hp
  have hinj : Function.Injective (fun _ : Fin 1 => Fin.last m) :=
    fun a b _ => by rw [Fin.eq_zero a, Fin.eq_zero b]
  exact MvPolynomial.rename_injective _ hinj
    (by unfold liftLast at h; rw [map_zero]; exact h)

lemma degreeOf_liftInit_last {m : ℕ} {R : Type*} [CommRing R] (p : MvPolynomial (Fin m) R) :
    (liftInit p).degreeOf (Fin.last m) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, ← Nat.le_zero]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (by omega)
  | monomial α c =>
    change (MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial α c)).degreeOf
      (Fin.last m) = 0
    rw [MvPolynomial.rename_monomial, ← Nat.le_zero, MvPolynomial.degreeOf_le_iff]
    intro γ hγ
    have hγ' : γ = Finsupp.mapDomain Fin.castSucc α :=
      MvPolynomial.support_monomial_subset hγ |> Finset.mem_singleton.mp
    rw [hγ', Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi

lemma degreeOf_liftLast_castSucc {m : ℕ} {R : Type*} [CommRing R]
    (q : MvPolynomial (Fin 1) R) (i : Fin m) :
    (liftLast q).degreeOf i.castSucc = 0 := by
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ =>
    rw [map_add, ← Nat.le_zero]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (by omega)
  | monomial α c =>
    change (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)
      (MvPolynomial.monomial α c)).degreeOf i.castSucc = 0
    rw [MvPolynomial.rename_monomial, ← Nat.le_zero, MvPolynomial.degreeOf_le_iff]
    intro γ hγ
    have hγ' : γ = Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) α :=
      MvPolynomial.support_monomial_subset hγ |> Finset.mem_singleton.mp
    rw [hγ', Finsupp.mapDomain_of_notMem_range]
    rintro ⟨_, hi⟩
    exact Fin.castSucc_ne_last i hi.symm

lemma mvHasseDeriv_liftInit {m : ℕ} {R : Type*} [CommRing R]
    (u : Fin m → ℕ) (p : MvPolynomial (Fin m) R) :
    mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) u 0) (liftInit p) =
      liftInit (mvHasseDeriv u p) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | monomial α c =>
    change mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) u 0)
        (MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial α c)) =
      MvPolynomial.rename Fin.castSucc
        (mvHasseDeriv u (MvPolynomial.monomial α c))
    rw [MvPolynomial.rename_monomial, mvHasseDeriv_monomial,
      mvHasseDeriv_monomial, MvPolynomial.rename_monomial]
    have hsub : Finsupp.mapDomain Fin.castSucc α -
        Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) u 0) =
        Finsupp.mapDomain Fin.castSucc (α - Finsupp.equivFunOnFinite.symm u) := by
      ext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · have hnotin : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := by
          rintro ⟨i, hi⟩
          exact Fin.castSucc_ne_last i hi
        rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapDomain_of_notMem_range,
          Finsupp.mapDomain_of_notMem_range]
        · simp
        · exact hnotin
        · exact hnotin
      · simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m)]
    have hprod : (∏ l : Fin (m + 1),
        (((Finsupp.mapDomain Fin.castSucc α) l).choose
          (Fin.snoc (α := fun _ => ℕ) u 0 l) : R)) =
        ∏ i : Fin m, ((α i).choose (u i) : R) := by
      rw [Fin.prod_univ_castSucc]
      have hlast : (((Finsupp.mapDomain Fin.castSucc α) (Fin.last m)).choose
          (Fin.snoc (α := fun _ => ℕ) u 0 (Fin.last m)) : R) = 1 := by
        simp
      rw [hlast, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m)]
    rw [hsub, hprod]

lemma mvHasseDeriv_liftLast {m : ℕ} {R : Type*} [CommRing R]
    (v : ℕ) (q : MvPolynomial (Fin 1) R) :
    mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (0 : Fin m → ℕ) v) (liftLast q) =
      liftLast (mvHasseDeriv (fun _ => v) q) := by
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ => simp [map_add, hq₁, hq₂]
  | monomial α c =>
    change mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (0 : Fin m → ℕ) v)
        (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) (MvPolynomial.monomial α c)) =
      MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)
        (mvHasseDeriv (fun _ => v) (MvPolynomial.monomial α c))
    rw [MvPolynomial.rename_monomial, mvHasseDeriv_monomial,
      mvHasseDeriv_monomial, MvPolynomial.rename_monomial]
    have hmap : ∀ (β : Fin 1 →₀ ℕ),
        Finsupp.mapDomain (fun _ : Fin 1 => Fin.last m) β =
          Finsupp.single (Fin.last m) (β 0) := by
      intro β
      have hβ : β = Finsupp.single 0 (β 0) := by
        refine Finsupp.ext fun i => ?_
        rw [Fin.eq_zero i]; simp
      conv_lhs => rw [hβ, Finsupp.mapDomain_single]
    rw [hmap α, hmap (α - Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => v))]
    have hsub : Finsupp.single (Fin.last m) (α 0) -
        Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) (0 : Fin m → ℕ) v) =
        Finsupp.single (Fin.last m)
          ((α - Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => v)) 0) := by
      ext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp
      · simp
    have hprod : (∏ l : Fin (m + 1),
        (((Finsupp.single (Fin.last m) (α 0)) l).choose
          (Fin.snoc (α := fun _ => ℕ) (0 : Fin m → ℕ) v l) : R)) =
        ∏ i : Fin 1, ((α i).choose v : R) := by
      rw [Fin.prod_univ_castSucc]
      have hinit : (∏ i : Fin m,
          (((Finsupp.single (Fin.last m) (α 0)) i.castSucc).choose
            (Fin.snoc (α := fun _ => ℕ) (0 : Fin m → ℕ) v i.castSucc) : R)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        simp
      rw [hinit, one_mul, Fintype.prod_unique]
      simp [Fin.default_eq_zero]
    rw [hsub, hprod]

lemma genWronskian_prod_factor {m k : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin (m + 1)) R)
    (f : Fin k → MvPolynomial (Fin m) R)
    (g : Fin k → MvPolynomial (Fin 1) R)
    (hP : P = ∑ l : Fin k, liftInit (f l) * liftLast (g l))
    (I : Fin k → (Fin m → ℕ)) (j : Fin k → ℕ) :
    Matrix.det (fun a b => mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (I a) (j b)) P) =
      liftInit (genWronskian I f) * liftLast (genWronskian (fun b _ => j b) g) := by
  have hentry : ∀ a b : Fin k,
      mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (I a) (j b)) P =
        ∑ l : Fin k, liftInit (mvHasseDeriv (I a) (f l)) *
          liftLast (mvHasseDeriv (fun _ => j b) (g l)) := by
    intro a b
    rw [hP, mvHasseDeriv_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mvHasseDeriv_mul]
    let u₀ : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (I a) 0
    have hu₀ : u₀ ∈
        Fintype.piFinset (fun t => Finset.Iic (Fin.snoc (α := fun _ => ℕ) (I a) (j b) t)) := by
      rw [Fintype.mem_piFinset]
      intro t
      refine Fin.lastCases ?_ (fun i => ?_) t <;> simp [u₀]
    rw [Finset.sum_eq_single u₀]
    · have hsub : Fin.snoc (α := fun _ => ℕ) (I a) (j b) - u₀ =
          Fin.snoc (α := fun _ => ℕ) (0 : Fin m → ℕ) (j b) := by
        ext t
        refine Fin.lastCases ?_ (fun i => ?_) t <;> simp [u₀]
      rw [hsub, mvHasseDeriv_liftInit, mvHasseDeriv_liftLast]
    · intro u hu hne
      rw [Fintype.mem_piFinset] at hu
      have hu_le : ∀ t, u t ≤ Fin.snoc (α := fun _ => ℕ) (I a) (j b) t :=
        fun t => Finset.mem_Iic.mp (hu t)
      by_cases hlast : u (Fin.last m) = 0
      · have hex : ∃ i : Fin m, u i.castSucc < I a i := by
          by_contra hnone
          push Not at hnone
          apply hne
          ext t
          refine Fin.lastCases ?_ (fun i => ?_) t
          · simpa [u₀] using hlast
          · exact Nat.le_antisymm
              (by simpa [u₀] using hu_le i.castSucc)
              (by simpa [u₀] using hnone i)
        rcases hex with ⟨i, hi⟩
        have hsub : (Fin.snoc (α := fun _ => ℕ) (I a) (j b) - u) i.castSucc > 0 := by
          simp only [Pi.sub_apply, Fin.snoc_castSucc]
          omega
        have hzero : mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (I a) (j b) - u)
            (liftLast (g l)) = 0 := by
          refine mvHasseDeriv_eq_zero_of_degreeOf_lt _ _ (i := i.castSucc) ?_
          rw [degreeOf_liftLast_castSucc]
          exact hsub
        rw [hzero, mul_zero]
      · have hzero : mvHasseDeriv u (liftInit (f l)) = 0 := by
          refine mvHasseDeriv_eq_zero_of_degreeOf_lt _ _ (i := Fin.last m) ?_
          rw [degreeOf_liftInit_last]
          exact Nat.pos_of_ne_zero hlast
        rw [hzero, zero_mul]
    · intro hnot
      exact absurd hu₀ hnot
  have hmat : Matrix.of (fun a b => mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (I a) (j b)) P) =
      Matrix.of (fun a l => liftInit (mvHasseDeriv (I a) (f l))) *
        Matrix.of (fun l b => liftLast (mvHasseDeriv (fun _ => j b) (g l))) := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    exact hentry a b
  change (Matrix.of (fun a b => mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (I a) (j b)) P)).det = _
  rw [hmat, Matrix.det_mul]
  have hA : (Matrix.of fun a l => liftInit (mvHasseDeriv (I a) (f l))).det =
      liftInit (genWronskian I f) := by
    change (liftInit.mapMatrix (Matrix.of fun a l => mvHasseDeriv (I a) (f l))).det = _
    rw [← RingHom.map_det]
    rfl
  have hB : (Matrix.of fun l b => liftLast (m := m) (mvHasseDeriv (fun _ => j b) (g l))).det =
      liftLast (m := m) (genWronskian (fun b _ => j b) g) := by
    rw [← Matrix.det_transpose]
    change (liftLast.mapMatrix
      (Matrix.of fun b l => mvHasseDeriv (fun _ => j b) (g l))).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hA, hB]

end GeneralizedWronskian

section RothLemma

private lemma sum_max_sub_div_ge (k rₘ : ℕ) (hk : 0 < k) (hr : 0 < rₘ) (hkr : k ≤ rₘ + 1)
    {α : ℝ} (hα : 0 ≤ α) :
    (α ≤ 1 → (k : ℝ) * (α ^ 2 / 2) ≤
      ∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ))) ∧
    (1 < α → (k : ℝ) * (α - 1 / 2) ≤
      ∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ))) := by
  have hrpos : (0 : ℝ) < (rₘ : ℝ) := by exact_mod_cast hr
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro hα1
    let N : ℕ := min k (Nat.floor (α * (rₘ : ℝ)) + 1)
    have hNk : N ≤ k := min_le_left _ _
    have hN_nonneg : ∑ b ∈ Finset.range k \ Finset.range N,
        max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ)) ≥ 0 :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hsplit : ∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ)) =
        (∑ b ∈ Finset.range N, max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ))) +
          ∑ b ∈ Finset.range k \ Finset.range N, max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ))
            := by
      rw [← Finset.sum_sdiff (Finset.range_mono hNk), add_comm]
    have hge_N : ∑ b ∈ Finset.range N, (α - (b : ℝ) / (rₘ : ℝ)) ≤
        ∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ)) := by
      rw [hsplit]
      refine le_add_of_le_of_nonneg ?_ hN_nonneg
      refine Finset.sum_le_sum fun b hb => ?_
      exact le_max_right _ _
    have hsum_nat : (∑ b ∈ Finset.range N, (b : ℝ)) =
        ((N * (N - 1) : ℕ) : ℝ) / 2 := by
      have h2 := Finset.sum_range_id N
      have h3 : 2 * ∑ b ∈ Finset.range N, b = N * (N - 1) := by
        rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
      have h4 : (2 : ℝ) * ∑ b ∈ Finset.range N, (b : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast h3
      linarith
    have hsum_N : ∑ b ∈ Finset.range N, (α - (b : ℝ) / (rₘ : ℝ)) =
        (N : ℝ) * α - ((N * (N - 1) : ℕ) : ℝ) / (2 * (rₘ : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, hsum_nat, div_div]
    have hN_cast : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      rcases N with _ | n
      · simp
      · push_cast; ring
    rw [hsum_N, hN_cast] at hge_N
    by_cases hNeq : N = k
    · have hk_le : k ≤ Nat.floor (α * (rₘ : ℝ)) + 1 := by
        rw [← hNeq]; exact min_le_right _ _
      have hk1 : (k : ℝ) - 1 ≤ α * (rₘ : ℝ) := by
        have hfl : (Nat.floor (α * (rₘ : ℝ)) : ℝ) ≤ α * (rₘ : ℝ) :=
          Nat.floor_le (mul_nonneg hα hrpos.le)
        have hk1_nat : 1 ≤ k := hk
        have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub hk1_nat
        have : ((k - 1 : ℕ) : ℝ) ≤ (Nat.floor (α * (rₘ : ℝ)) : ℝ) := by
          exact_mod_cast (Nat.sub_le_of_le_add hk_le)
        linarith
      rw [hNeq] at hge_N
      refine le_trans ?_ hge_N
      have h1 : (k : ℝ) * ((k : ℝ) - 1) / (2 * (rₘ : ℝ)) ≤ (k : ℝ) * α / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith [mul_nonneg hkpos.le (mul_nonneg hα (sub_nonneg.mpr hα1))]
    · have hNlt : N < k := lt_of_le_of_ne hNk hNeq
      have hNdef : N = Nat.floor (α * (rₘ : ℝ)) + 1 := by
        dsimp [N] at hNlt ⊢
        omega
      have hfl_le : (N : ℝ) - 1 ≤ α * (rₘ : ℝ) := by
        rw [hNdef]; push_cast
        have := Nat.floor_le (mul_nonneg hα hrpos.le)
        linarith
      have hlt_fl : α * (rₘ : ℝ) < (N : ℝ) := by
        rw [hNdef]; push_cast
        exact Nat.lt_floor_add_one _
      set x : ℝ := α * (rₘ : ℝ)
      have hx_nonneg : 0 ≤ x := mul_nonneg hα hrpos.le
      have hx_le_r : x ≤ (rₘ : ℝ) := by nlinarith
      have hkr_real : (k : ℝ) ≤ (rₘ : ℝ) + 1 := by exact_mod_cast hkr
      have halg : (N : ℝ) * (2 * x - ((N : ℝ) - 1)) =
          x ^ 2 + x + ((N : ℝ) - x) * (1 - ((N : ℝ) - x)) := by ring
      have hquad : 0 ≤ ((N : ℝ) - x) * (1 - ((N : ℝ) - x)) :=
        mul_nonneg (by linarith) (by linarith)
      have hx_sq : x ^ 2 / (rₘ : ℝ) ≤ x := by
        rw [div_le_iff₀ hrpos]
        nlinarith
      have hnum : (k : ℝ) * α ^ 2 * (rₘ : ℝ) ≤ (N : ℝ) * (2 * x - ((N : ℝ) - 1)) := by
        calc (k : ℝ) * α ^ 2 * (rₘ : ℝ)
            ≤ ((rₘ : ℝ) + 1) * α ^ 2 * (rₘ : ℝ) := by nlinarith
          _ = x ^ 2 + x ^ 2 / (rₘ : ℝ) := by
              field_simp [hrpos.ne']
              simp only [x]; ring
          _ ≤ x ^ 2 + x := by linarith
          _ ≤ x ^ 2 + x + ((N : ℝ) - x) * (1 - ((N : ℝ) - x)) := by linarith
          _ = (N : ℝ) * (2 * x - ((N : ℝ) - 1)) := halg.symm
      refine le_trans ?_ hge_N
      rw [le_sub_iff_add_le]
      have hmul_le : ((k : ℝ) * (α ^ 2 / 2) +
          (N : ℝ) * ((N : ℝ) - 1) / (2 * (rₘ : ℝ))) * (2 * (rₘ : ℝ)) ≤
          ((N : ℝ) * α) * (2 * (rₘ : ℝ)) := by
        have hN_mul : (N : ℝ) * α * (2 * (rₘ : ℝ)) = (N : ℝ) * (2 * x) := by
          simp only [x]; ring
        have hr2 : (2 * (rₘ : ℝ)) ≠ 0 := by positivity
        field_simp [hr2]
        linarith
      exact le_of_mul_le_mul_right hmul_le (by positivity)
  · intro hα1
    have hmax : ∀ b ∈ Finset.range k,
        max (0 : ℝ) (α - (b : ℝ) / (rₘ : ℝ)) = α - (b : ℝ) / (rₘ : ℝ) := by
      intro b hb
      rw [Finset.mem_range] at hb
      have hbr : (b : ℝ) ≤ (rₘ : ℝ) := by
        have : b ≤ rₘ := by omega
        exact_mod_cast this
      have hdiv : (b : ℝ) / (rₘ : ℝ) ≤ 1 := (div_le_one hrpos).mpr hbr
      exact max_eq_right (by linarith)
    rw [Finset.sum_congr rfl hmax, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
    have hsum_nat : (∑ b ∈ Finset.range k, (b : ℝ)) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      have h2 := Finset.sum_range_id k
      have h3 : 2 * ∑ b ∈ Finset.range k, b = k * (k - 1) := by
        rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h4 : (2 : ℝ) * ∑ b ∈ Finset.range k, (b : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast h3
      linarith
    have hk_cast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | n
      · omega
      · push_cast; ring
    rw [hsum_nat, hk_cast, div_div]
    have hk1_le : (k : ℝ) - 1 ≤ (rₘ : ℝ) := by
      have hk1_nat : 1 ≤ k := hk
      have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1_nat
      have : ((k - 1 : ℕ) : ℝ) ≤ (rₘ : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ rₘ)
      linarith
    have hle : (k : ℝ) * ((k : ℝ) - 1) / (2 * (rₘ : ℝ)) ≤ (k : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma hasseDeriv_X_sub_C_pow_eval (β : ℚ) (k i : ℕ) (hik : i < k) :
    (Polynomial.hasseDeriv i ((Polynomial.X - Polynomial.C β) ^ k)).eval β = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [Polynomial.eval_mul]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Polynomial.hasseDeriv_zero', Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul]
    · by_cases ha1 : a = 1
      · subst ha1
        have hbk : b < k := by omega
        rw [ih b hbk, mul_zero]
      · have ha_gt : 1 < a := by omega
        have hlin : Polynomial.hasseDeriv a (Polynomial.X - Polynomial.C β) = 0 := by
          rw [map_sub, Polynomial.hasseDeriv_X a ha_gt, Polynomial.hasseDeriv_C a β (by omega),
            sub_zero]
        simp [hlin]

private lemma dvd_pow_of_hasseDeriv_eval_zero (p : Polynomial ℚ) (β : ℚ) (k : ℕ)
    (hk : ∀ j < k, (Polynomial.hasseDeriv j p).eval β = 0) :
    (Polynomial.X - Polynomial.C β) ^ k ∣ p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hdvd : (Polynomial.X - Polynomial.C β) ^ k ∣ p :=
      ih p (fun j hj => hk j (Nat.lt_succ_of_lt hj))
    rcases hdvd with ⟨q, rfl⟩
    have hderiv : (Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C β) ^ k * q)).eval β =
        q.eval β := by
      rw [Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single (k, 0)]
      · have hmon : ((Polynomial.X - Polynomial.C β) ^ k).Monic :=
          (Polynomial.monic_X_sub_C β).pow k
        have hdeg : ((Polynomial.X - Polynomial.C β) ^ k).natDegree = k := by
          simp
        have hlead : Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C β) ^ k) = 1 := by
          nth_rw 1 [← hdeg]
          rw [Polynomial.hasseDeriv_natDegree_eq_C, hmon.leadingCoeff, Polynomial.C_1]
        simp [hlead]
      · rintro ⟨i, j⟩ hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have hi : i < k := by
          by_contra hge
          have hik : i = k := by omega
          have hj0 : j = 0 := by omega
          exact hne (by ext <;> simp [hik, hj0])
        rw [Polynomial.eval_mul, hasseDeriv_X_sub_C_pow_eval β k i hi, zero_mul]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal, add_zero]
    have hq0 : q.eval β = 0 := by
      rw [← hderiv]
      exact hk k (Nat.lt_succ_self k)
    obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    refine ⟨r, ?_⟩
    rw [pow_succ]
    ring

private noncomputable def toPoly1 : MvPolynomial (Fin 1) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private noncomputable def ofPoly1 : Polynomial ℤ →+* MvPolynomial (Fin 1) ℤ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private lemma ofPoly1_toPoly1 (P : MvPolynomial (Fin 1) ℤ) : ofPoly1 (toPoly1 P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPoly1, ofPoly1]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Fin.eq_zero i]
    rw [map_mul, map_mul, hp]
    simp [toPoly1, ofPoly1]

private lemma toPoly1_ne_zero_iff (P : MvPolynomial (Fin 1) ℤ) : toPoly1 P ≠ 0 ↔ P ≠ 0 := by
  constructor
  · intro h hP; apply h; simp [hP]
  · intro h h0; apply h; rw [← ofPoly1_toPoly1 P, h0, map_zero]

private lemma toPoly1_coeff (P : MvPolynomial (Fin 1) ℤ) (d : ℕ) :
    (toPoly1 P).coeff d = P.coeff (Finsupp.single 0 d) := by
  induction P using MvPolynomial.induction_on' generalizing d with
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | monomial α c =>
    have hα : α = Finsupp.single 0 (α 0) := by
      refine Finsupp.ext fun i => ?_
      rw [Fin.eq_zero i]; simp
    conv_rhs => rw [hα]
    have hto : toPoly1 (MvPolynomial.monomial α c) = Polynomial.C c * Polynomial.X ^ (α 0) := by
      simp [toPoly1, MvPolynomial.eval₂Hom_monomial, Fin.default_eq_zero]
    rw [hto, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : α 0 = d
    · subst h; simp
    · have hne : Finsupp.single (0 : Fin 1) (α 0) ≠ Finsupp.single (0 : Fin 1) d := by
        intro heq
        have := congrFun (congrArg DFunLike.coe heq) 0
        simp at this
        exact h this
      rw [ite_eq_right (Ne.symm h), ite_eq_right hne]

private lemma toPoly1_coeff_natAbs_le (P : MvPolynomial (Fin 1) ℤ) (d : ℕ) :
    ((toPoly1 P).coeff d).natAbs ≤ polyL1Norm P := by
  rw [toPoly1_coeff]
  exact natAbs_coeff_le_polyL1Norm P _

private lemma toPoly1_hasseDeriv_eval (P : MvPolynomial (Fin 1) ℤ) (j : ℕ) (β : ℚ) :
    (Polynomial.hasseDeriv j (Polynomial.map (Int.castRingHom ℚ) (toPoly1 P))).eval β =
      MvPolynomial.eval (fun _ => β)
        (mvHasseDeriv (fun _ => j) (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
  induction P using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, mvHasseDeriv_add, hp₁, hp₂]
  | monomial α c =>
    have hto : toPoly1 (MvPolynomial.monomial α c) = Polynomial.monomial (α 0) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [toPoly1, MvPolynomial.eval₂Hom_monomial, Fin.default_eq_zero]
    rw [hto, Polynomial.map_monomial, Polynomial.hasseDeriv_monomial,
      MvPolynomial.map_monomial, mvHasseDeriv_monomial]
    simp only [Polynomial.eval_monomial, eq_intCast, MvPolynomial.eval_monomial,
      Fintype.prod_unique, Fin.default_eq_zero, Fin.isValue]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fintype.prod_unique]
    have hsub : (α - Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => j)) 0 = α 0 - j := by
      simp
    simp only [Fin.default_eq_zero, Fin.isValue, hsub]
    ring

/-- Base case `m = 1` of Roth's lemma. -/
theorem roth_lemma_one (P : MvPolynomial (Fin 1) ℤ) (hP : P ≠ 0)
    (r₀ : ℕ) (hr₀ : 0 < r₀) (_hdeg : P.degreeOf 0 ≤ r₀)
    (β : ℚ) (η : ℝ) (hη0 : 0 < η) (_hη1 : η ≤ 1 / 2)
    (hH : Real.log (polyL1Norm P : ℝ) + 4 * (r₀ : ℝ) ≤ η * (r₀ : ℝ) * ratLogHeight
      β) :
    polyIndex P (fun _ => β) (fun _ => r₀) ≤ 2 * η := by
  by_contra hlt
  push Not at hlt
  have hPnorm_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := by
    exact_mod_cast polyL1Norm_pos_of_ne_zero hP
  have hlogP_nonneg : 0 ≤ Real.log (polyL1Norm P : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_polyL1Norm_of_ne_zero hP)
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
  have hh_pos : 0 < ratLogHeight β := by
    have : 0 < η * (r₀ : ℝ) * ratLogHeight β := by linarith
    have h1 : 0 < η * (r₀ : ℝ) := mul_pos hη0 hr₀_pos
    exact pos_of_mul_pos_right this h1.le
  have hnum0 : β.num ≠ 0 := by
    intro h0
    have hden1 : β.den = 1 := by
      have hcop := β.reduced
      rw [h0, Int.natAbs_zero, Nat.coprime_zero_left] at hcop
      exact hcop
    have hlog0 : ratLogHeight β = 0 := by
      simp [ratLogHeight, h0, hden1]
    linarith
  let k : ℕ := Nat.floor (2 * η * (r₀ : ℝ)) + 1
  have hk_gt : 2 * η * (r₀ : ℝ) < (k : ℝ) := by
    dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
  have hzero : ∀ j < k,
      (Polynomial.hasseDeriv j (Polynomial.map (Int.castRingHom ℚ) (toPoly1 P))).eval β = 0 := by
    intro j hj
    rw [toPoly1_hasseDeriv_eval]
    by_contra hnz
    have hle := polyIndexQ_le_of_ne_zero (r := fun _ => r₀) hnz
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hle
    have hj_le : (j : ℝ) ≤ 2 * η * (r₀ : ℝ) := by
      have : j ≤ Nat.floor (2 * η * (r₀ : ℝ)) := by dsimp [k] at hj; omega
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
    have hdiv : (j : ℝ) / (r₀ : ℝ) ≤ 2 * η := (div_le_iff₀ hr₀_pos).mpr hj_le
    change 2 * η < polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun _ => β) (fun _ => r₀) at hlt
    linarith
  have hdvdQ : (Polynomial.X - Polynomial.C β) ^ k ∣
      Polynomial.map (Int.castRingHom ℚ) (toPoly1 P) :=
    dvd_pow_of_hasseDeriv_eval_zero _ β k hzero
  let Q : Polynomial ℤ := Polynomial.C (β.den : ℤ) * Polynomial.X - Polynomial.C β.num
  have hQ_prim : Q.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hd
    have h1 : d ∣ Q.coeff 1 := hd 1
    have h0 : d ∣ Q.coeff 0 := hd 0
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h1 h0
    simp only [↓reduceIte, sub_zero, one_ne_zero] at h1 h0
    have h0' : d ∣ β.num := by
      simp [dvd_neg] at h0 ⊢
      exact h0
    have hcop : Nat.gcd β.num.natAbs β.den = 1 := β.reduced
    have hd_nat : d.natAbs ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h0') (Int.natAbs_dvd_natAbs.mpr h1)
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hd_nat)
  have hQk_prim : (Q ^ k).IsPrimitive := by
    induction k with
    | zero => simp [Polynomial.isPrimitive_one]
    | succ k ih => rw [pow_succ]; exact ih.mul hQ_prim
  have hdvdQ' : Polynomial.map (Int.castRingHom ℚ) (Q ^ k) ∣
      Polynomial.map (Int.castRingHom ℚ) (toPoly1 P) := by
    have hden0 : (β.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β.den_nz
    have hQmap : Polynomial.map (Int.castRingHom ℚ) Q =
        Polynomial.C (β.den : ℚ) * (Polynomial.X - Polynomial.C β) := by
      simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast]
      have hβ : (β.num : ℚ) = (β.den : ℚ) * β := by
        rw [mul_comm]
        exact ((div_eq_iff hden0).mp (Rat.num_div_den β))
      rw [hβ, Polynomial.C_mul]
      ring
    have hC_dvd : Polynomial.C ((β.den : ℚ) ^ k) ∣ 1 := by
      exact ⟨Polynomial.C (((β.den : ℚ) ^ k)⁻¹), by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero k hden0), Polynomial.C_1]⟩
    have hmul := mul_dvd_mul hC_dvd hdvdQ
    rw [Polynomial.C_pow, ← mul_pow, ← hQmap, ← Polynomial.map_pow, one_mul] at hmul
    exact hmul
  have hdvdZ : Q ^ k ∣ toPoly1 P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (Q ^ k) (toPoly1 P) hQk_prim).mpr
      hdvdQ'
  rcases hdvdZ with ⟨R, hR⟩
  have hR0 : R ≠ 0 := by
    intro h0
    apply (toPoly1_ne_zero_iff P).mpr hP
    rw [hR, h0, mul_zero]
  have hQ_lead : Q.leadingCoeff = (β.den : ℤ) := by
    have hdenZ0 : (β.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr β.den_nz
    have hdegCX : (Polynomial.C (β.den : ℤ) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hdenZ0) Polynomial.X_ne_zero,
        Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
    have hdeg1 : Q.natDegree = 1 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact hdegCX
      · rw [Polynomial.natDegree_C, hdegCX]; exact Nat.zero_lt_one
    rw [Polynomial.leadingCoeff, hdeg1]
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ↓reduceIte,
      Polynomial.coeff_C_succ, sub_zero]
  have hQk_lead : (Q ^ k).leadingCoeff = (β.den : ℤ) ^ k := by
    rw [Polynomial.leadingCoeff_pow, hQ_lead]
  have hlead : (toPoly1 P).leadingCoeff = (β.den : ℤ) ^ k * R.leadingCoeff := by
    rw [hR, Polynomial.leadingCoeff_mul, hQk_lead]
  have hRlead0 : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
  have hden_pow_le : β.den ^ k ≤ polyL1Norm P := by
    have h1 : β.den ^ k ≤ ((toPoly1 P).leadingCoeff).natAbs := by
      rw [hlead, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hRlead0)
    exact h1.trans (toPoly1_coeff_natAbs_le P _)
  have hQk_c0 : (Q ^ k).coeff 0 = (-β.num) ^ k := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, zero_sub]
  have hQk_ntd : (Q ^ k).natTrailingDegree = 0 := by
    rw [Polynomial.natTrailingDegree_eq_zero]
    right; rw [hQk_c0]; exact pow_ne_zero k (neg_ne_zero.mpr hnum0)
  have hQk_trail : (Q ^ k).trailingCoeff = (-β.num) ^ k := by
    rw [Polynomial.trailingCoeff, hQk_ntd, hQk_c0]
  have htrail : (toPoly1 P).trailingCoeff = (-β.num) ^ k * R.trailingCoeff := by
    rw [hR, Polynomial.trailingCoeff_mul, hQk_trail]
  have hRtrail0 : R.trailingCoeff ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hR0
  have hnum_pow_le : β.num.natAbs ^ k ≤ polyL1Norm P := by
    have h1 : β.num.natAbs ^ k ≤ ((toPoly1 P).trailingCoeff).natAbs := by
      rw [htrail, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hRtrail0)
    exact h1.trans (toPoly1_coeff_natAbs_le P _)
  have hmax_pow_le : (max β.num.natAbs β.den) ^ k ≤ polyL1Norm P := by
    rcases le_total β.num.natAbs β.den with h | h
    · simpa [max_eq_right h] using hden_pow_le
    · simpa [max_eq_left h] using hnum_pow_le
  have hlog_le : (k : ℝ) * ratLogHeight β ≤ Real.log (polyL1Norm P : ℝ) := by
    have hmax_pos : (0 : ℝ) < (max β.num.natAbs β.den : ℝ) := by
      have : 0 < max β.num.natAbs β.den := lt_of_lt_of_le β.pos (le_max_right _ _)
      exact_mod_cast this
    have hpow_le : (max β.num.natAbs β.den : ℝ) ^ k ≤ (polyL1Norm P : ℝ) := by
      exact_mod_cast hmax_pow_le
    calc (k : ℝ) * ratLogHeight β
        = Real.log ((max β.num.natAbs β.den : ℝ) ^ k) := by
          rw [ratLogHeight, Real.log_pow]
      _ ≤ Real.log (polyL1Norm P : ℝ) := Real.log_le_log (pow_pos hmax_pos k) hpow_le
  have h1 : 2 * η * (r₀ : ℝ) * ratLogHeight β < (k : ℝ) * ratLogHeight β :=
    mul_lt_mul_of_pos_right hk_gt hh_pos
  have h2 : 0 ≤ η * (r₀ : ℝ) * ratLogHeight β :=
    mul_nonneg (mul_nonneg hη0.le hr₀_pos.le) hh_pos.le
  linarith

private noncomputable def coeffLast {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin (m + 1)) R) (d : ℕ) : MvPolynomial (Fin m) R :=
  ∑ α ∈ P.support with α (Fin.last m) = d,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => α i.castSucc) (P.coeff α)

private lemma snoc_liftInit_mul_liftLast_monomial {m : ℕ} {R : Type*} [CommRing R]
    (α : Fin m →₀ ℕ) (d : ℕ) (c : R) :
    liftInit (MvPolynomial.monomial α c) * liftLast (MvPolynomial.X 0 ^ d) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) α d)) c := by
  have h1 : liftInit (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc α) c := by
    simp [liftInit, MvPolynomial.rename_monomial]
  have h2 : liftLast (m := m) (MvPolynomial.X (0 : Fin 1) ^ d : MvPolynomial (Fin 1) R) =
      MvPolynomial.monomial (Finsupp.single (Fin.last m) d) 1 := by
    simp [liftLast, MvPolynomial.X_pow_eq_monomial, MvPolynomial.rename_monomial,
      Finsupp.mapDomain_single]
  rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun x => MvPolynomial.monomial x c) (Finsupp.ext fun l => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) l
  · simp [Finsupp.mapDomain_of_notMem_range]
  · simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
      Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]

private lemma eq_sum_coeffLast {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin (m + 1)) R) (rₘ : ℕ) (hr : P.degreeOf (Fin.last m) ≤ rₘ) :
    P = ∑ d ∈ Finset.range (rₘ + 1),
      liftInit (coeffLast P d) * liftLast (MvPolynomial.X 0 ^ d) := by
  conv_lhs => rw [P.as_sum]
  simp only [coeffLast, map_sum, Finset.sum_mul]
  have hterm : ∀ d, ∑ α ∈ P.support with α (Fin.last m) = d,
      liftInit (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i => α i.castSucc) (P.coeff α)) *
        liftLast (MvPolynomial.X 0 ^ d) =
      ∑ α ∈ P.support with α (Fin.last m) = d, MvPolynomial.monomial α (P.coeff α) := by
    intro d
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mem_filter] at hα
    rw [snoc_liftInit_mul_liftLast_monomial]
    refine congrArg (fun x => MvPolynomial.monomial x (P.coeff α)) (Finsupp.ext fun l => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [hα.2]
    · simp
  simp_rw [hterm]
  symm
  refine Finset.sum_fiberwise_of_maps_to ?_ _
  intro α hα
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (MvPolynomial.degreeOf_le_iff.mp le_rfl _ hα).trans hr

private lemma exists_max_linearIndependent_sub {m : ℕ} (n : ℕ)
    (v : ℕ → MvPolynomial (Fin m) ℚ) (hne : ∃ d ∈ Finset.range n, v d ≠ 0) :
    ∃ S : Finset ℕ, S ∈ (Finset.range n).powerset ∧
      0 < S.card ∧
      LinearIndependent ℚ (fun d : S => v d.1) ∧
      ∀ d ∈ Finset.range n, v d ∈ Submodule.span ℚ (Set.range fun s : S => v s.1) := by
  classical
  let cands : Finset (Finset ℕ) := (Finset.range n).powerset.filter
    (fun (S : Finset ℕ) => LinearIndependent ℚ (fun d : S => v d.1))
  have hcands_ne : cands.Nonempty := by
    rcases hne with ⟨d, hd, hvd⟩
    refine ⟨({d} : Finset ℕ), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hd), ?_⟩⟩
    rw [linearIndependent_unique_iff]
    exact hvd
  obtain ⟨S, hScands, hSmax⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  rw [Finset.mem_filter] at hScands
  rcases hScands with ⟨hSpow, hSli⟩
  refine ⟨S, hSpow, ?_, hSli, ?_⟩
  · rcases hne with ⟨d, hd, hvd⟩
    have hmem : ({d} : Finset ℕ) ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hd),
        linearIndependent_unique_iff.mpr hvd⟩
    have := hSmax ({d} : Finset ℕ) hmem
    simpa using this
  · intro d hd
    by_contra hnot
    by_cases hdS : d ∈ S
    · exact hnot (Submodule.subset_span ⟨⟨d, hdS⟩, rfl⟩)
    · have hS'li : LinearIndependent ℚ (fun x : ↥(insert d S) => v x.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc x
        have hsum : c ⟨d, Finset.mem_insert_self d S⟩ • v d +
            ∑ s : S, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • v s.1 = 0 := by
          rw [← hc]
          have hfin : (Finset.univ : Finset ↥(insert d S)) =
              insert ⟨d, Finset.mem_insert_self d S⟩
                (Finset.univ.image fun s : S => ⟨s.1, Finset.mem_insert_of_mem s.2⟩) := by
            ext ⟨y, hy⟩
            simp only [Finset.mem_univ, Finset.mem_insert, Subtype.mk.injEq, Finset.mem_image,
              Subtype.exists, true_iff]
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · left; rfl
            · right; exact ⟨y, hyS, trivial, rfl⟩
          rw [hfin, Finset.sum_insert]
          · congr 1
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact Subtype.ext (congrArg (fun z : ↥(insert d S) => z.1) hab)
          · simp only [Finset.mem_image, Subtype.exists, not_exists, not_and]
            intro y hy _ heq
            exact hdS (by rw [Subtype.mk.injEq] at heq; rw [← heq]; exact hy)
        have hcd0 : c ⟨d, Finset.mem_insert_self d S⟩ = 0 := by
          by_contra hnz
          apply hnot
          have hveq : v d = ∑ s : S,
              (-(c ⟨d, Finset.mem_insert_self d S⟩)⁻¹ *
                c ⟨s.1, Finset.mem_insert_of_mem s.2⟩) • v s.1 := by
            have h1 := congrArg (fun z => (-(c ⟨d, Finset.mem_insert_self d S⟩)⁻¹) • z)
              hsum
            simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at h1
            have h2 : -(c ⟨d, Finset.mem_insert_self d S⟩)⁻¹ *
                c ⟨d, Finset.mem_insert_self d S⟩ = -1 := by
              rw [neg_mul, inv_mul_cancel₀ hnz]
            rw [h2, neg_one_smul] at h1
            exact eq_of_neg_add_eq_zero h1
          rw [hveq]
          exact Submodule.sum_mem _ fun s _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
        simp only [hcd0, zero_smul, zero_add] at hsum
        have hcs := Fintype.linearIndependent_iff.mp hSli
          (fun s : S => c ⟨s.1, Finset.mem_insert_of_mem s.2⟩) hsum
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · have : x = ⟨d, Finset.mem_insert_self d S⟩ := Subtype.ext hx
          rw [this]; exact hcd0
        · exact hcs ⟨x.1, hx⟩
      have hS'mem : insert d S ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hd, Finset.mem_powerset.mp
          hSpow⟩),
          hS'li⟩
      have hle := hSmax (insert d S) hS'mem
      rw [Finset.card_insert_of_notMem hdS] at hle
      omega

private noncomputable def mergeExp {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) α (β 0))

private lemma mergeExp_injective {m : ℕ} :
    Function.Injective (fun p : (Fin m →₀ ℕ) × (Fin 1 →₀ ℕ) => mergeExp p.1 p.2) := by
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  have hfn : Fin.snoc (α := fun _ => ℕ) α₁ (β₁ 0) =
      Fin.snoc (α := fun _ => ℕ) α₂ (β₂ 0) :=
    Finsupp.equivFunOnFinite.symm.injective h
  ext1
  · refine Finsupp.ext fun i => ?_
    have := congrFun hfn i.castSucc
    simpa using this
  · refine Finsupp.ext fun i => ?_
    rw [Fin.eq_zero i]
    have := congrFun hfn (Fin.last m)
    simpa using this

private lemma liftInit_mul_liftLast_monomial {m : ℕ} {R : Type*} [CommRing R]
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) (a b : R) :
    liftInit (MvPolynomial.monomial α a) * liftLast (MvPolynomial.monomial β b) =
      MvPolynomial.monomial (mergeExp α β) (a * b) := by
  have h1 : liftInit (MvPolynomial.monomial α a) =
      MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc α) a := by
    simp [liftInit, MvPolynomial.rename_monomial]
  have hβ : β = Finsupp.single 0 (β 0) := by
    refine Finsupp.ext fun i => ?_
    rw [Fin.eq_zero i]; simp
  have h2 : liftLast (m := m) (MvPolynomial.monomial β b) =
      MvPolynomial.monomial (Finsupp.single (Fin.last m) (β 0)) b := by
    conv_lhs => rw [hβ]
    simp [liftLast, MvPolynomial.rename_monomial, Finsupp.mapDomain_single]
  rw [h1, h2, MvPolynomial.monomial_mul_monomial]
  refine congrArg (fun x => MvPolynomial.monomial x (a * b)) (Finsupp.ext fun l => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) l
  · simp [mergeExp, Finsupp.mapDomain_of_notMem_range]
  · simp [mergeExp, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
      Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]

private lemma coeff_liftInit_mul_liftLast {m : ℕ} {R : Type*} [CommRing R]
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    (liftInit U * liftLast V).coeff (mergeExp α β) = U.coeff α * V.coeff β := by
  classical
  conv_lhs => rw [U.as_sum, V.as_sum, map_sum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, liftInit_mul_liftLast_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte]
    · intro β' _ hne
      rw [ite_eq_right]
      intro heq
      exact hne (Prod.ext_iff.mp (@mergeExp_injective m (α, β') (α, β) heq)).2
    · intro hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  · intro α' _ hne
    refine Finset.sum_eq_zero fun β' _ => ?_
    rw [ite_eq_right]
    intro heq
    exact hne (Prod.ext_iff.mp (@mergeExp_injective m (α', β') (α, β) heq)).1
  · intro hnot
    simp [MvPolynomial.notMem_support_iff.mp hnot]

private lemma support_liftInit_mul_liftLast {m : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    (liftInit U * liftLast V).support =
      (U.support ×ˢ V.support).image (fun p => mergeExp p.1 p.2) := by
  classical
  ext γ
  rw [MvPolynomial.mem_support_iff, Finset.mem_image]
  constructor
  · intro hγ
    have hsum : liftInit U * liftLast V = ∑ α ∈ U.support, ∑ β ∈ V.support,
        MvPolynomial.monomial (mergeExp α β) (U.coeff α * V.coeff β) := by
      conv_lhs => rw [U.as_sum, V.as_sum, map_sum, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, liftInit_mul_liftLast_monomial]
    rw [hsum, MvPolynomial.coeff_sum] at hγ
    obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨β, hβ, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_monomial] at hne2
    split_ifs at hne2 with h
    · exact ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, h⟩
    · exact absurd rfl hne2
  · rintro ⟨⟨α, β⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    rw [coeff_liftInit_mul_liftLast]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hp.1)
      (MvPolynomial.mem_support_iff.mp hp.2)

private lemma polyL1Norm_liftInit_mul_liftLast {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    polyL1Norm (liftInit U * liftLast V) = polyL1Norm U * polyL1Norm V := by
  classical
  rw [polyL1Norm, support_liftInit_mul_liftLast, Finset.sum_image]
  · simp_rw [coeff_liftInit_mul_liftLast, Int.natAbs_mul]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, polyL1Norm]
  · intro p _ q _ hpq
    exact mergeExp_injective hpq

private lemma clear_denom_mvPoly {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) :
    ∃ (d : ℕ) (P₀ : MvPolynomial σ ℤ), 0 < d ∧
      MvPolynomial.map (Int.castRingHom ℚ) P₀ = (d : ℚ) • P := by
  classical
  let d : ℕ := ∏ α ∈ P.support, (P.coeff α).den
  have hd : 0 < d := Finset.prod_pos fun α _ => (P.coeff α).pos
  let P₀ : MvPolynomial σ ℤ := ∑ α ∈ P.support,
    MvPolynomial.monomial α ((P.coeff α).num * (∏ β ∈ P.support.erase α, (P.coeff β).den
      : ℕ))
  refine ⟨d, P₀, hd, ?_⟩
  ext γ
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hγ : γ ∈ P.support
  · dsimp [P₀]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single γ]
    · rw [ite_eq_left rfl, Int.cast_mul, Int.cast_natCast]
      have hd_eq : (P.coeff γ).den * ∏ β ∈ P.support.erase γ, (P.coeff β).den = d :=
        Finset.mul_prod_erase P.support (fun α => (P.coeff α).den) hγ
      have hden0 : ((P.coeff γ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff γ).den_nz
      have hnum : ((P.coeff γ).num : ℚ) = (P.coeff γ) * ((P.coeff γ).den : ℚ) := by
        nth_rw 2 [← Rat.num_div_den (P.coeff γ)]
        rw [div_mul_cancel₀ _ hden0]
      have hd_q : ((P.coeff γ).den : ℚ) *
          ((∏ β ∈ P.support.erase γ, (P.coeff β).den : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast hd_eq
      rw [hnum]
      linear_combination (P.coeff γ) * hd_q
    · intro α _ hne
      simp [hne]
    · intro hnot
      exact absurd hγ hnot
  · have hz : P.coeff γ = 0 := MvPolynomial.notMem_support_iff.mp hγ
    rw [hz, mul_zero]
    have hsum0 : P₀.coeff γ = 0 := by
      dsimp [P₀]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne : α ≠ γ := fun h => hγ (h ▸ hα)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
    simp [hsum0]

private lemma factor_liftInit_liftLast {m : ℕ}
    (U : MvPolynomial (Fin m) ℚ) (hU : U ≠ 0)
    (V : MvPolynomial (Fin 1) ℚ) (hV : V ≠ 0)
    (W : MvPolynomial (Fin (m + 1)) ℤ)
    (hW : MvPolynomial.map (Int.castRingHom ℚ) W = liftInit U * liftLast V) :
    ∃ (U₁ : MvPolynomial (Fin m) ℤ) (V₁ : MvPolynomial (Fin 1) ℤ) (c : ℤ),
      U₁ ≠ 0 ∧ V₁ ≠ 0 ∧ c ≠ 0 ∧ W = c • (liftInit U₁ * liftLast V₁) := by
  classical
  rcases clear_denom_mvPoly U with ⟨dU, U₀, hdU, hU₀⟩
  rcases clear_denom_mvPoly V with ⟨dV, V₀, hdV, hV₀⟩
  have hU₀0 : U₀ ≠ 0 := by
    intro h0
    apply hU
    have h1 : (dU : ℚ) • U = 0 := by rw [← hU₀, h0, map_zero]
    exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hdU.ne')).mp h1
  have hV₀0 : V₀ ≠ 0 := by
    intro h0
    apply hV
    have h1 : (dV : ℚ) • V = 0 := by rw [← hV₀, h0, map_zero]
    exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hdV.ne')).mp h1
  let gU : ℕ := U₀.support.gcd fun α => (U₀.coeff α).natAbs
  have hgU : 0 < gU := by
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU₀0
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdvd : gU ∣ (U₀.coeff α).natAbs := Finset.gcd_dvd hα
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact MvPolynomial.mem_support_iff.mp hα hdvd
  let U₁ : MvPolynomial (Fin m) ℤ := ∑ α ∈ U₀.support,
    MvPolynomial.monomial α (U₀.coeff α / (gU : ℤ))
  have hU₁_eq : U₀ = (gU : ℤ) • U₁ := by
    ext α
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    dsimp [U₁]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ U₀.support
    · rw [Finset.sum_eq_single α]
      · simp only [↓reduceIte]
        have hdvd : (gU : ℤ) ∣ U₀.coeff α :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd hα)
        exact (Int.mul_ediv_cancel' hdvd).symm
      · intro β _ hne; simp [hne]
      · intro hnot; exact absurd hα hnot
    · have hz : U₀.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [hz]
      symm
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hne : β ≠ α := fun h => hα (h ▸ hβ)
      simp [hne]
  have hU₁0 : U₁ ≠ 0 := by
    intro h0; apply hU₀0; rw [hU₁_eq, h0, smul_zero]
  have hU₁_gcd : (U₁.support.gcd fun α => (U₁.coeff α).natAbs) = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    set d := U₁.support.gcd fun α => (U₁.coeff α).natAbs
    have hd_all : ∀ α ∈ U₀.support, gU * d ∣ (U₀.coeff α).natAbs := by
      intro α hα
      by_cases hα₁ : α ∈ U₁.support
      · have h1 : d ∣ (U₁.coeff α).natAbs := Finset.gcd_dvd hα₁
        have h2 : (U₀.coeff α).natAbs = gU * (U₁.coeff α).natAbs := by
          rw [hU₁_eq, MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
        rw [h2]
        exact Nat.mul_dvd_mul_left gU h1
      · have hz : U₁.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα₁
        have h2 : U₀.coeff α = 0 := by
          rw [hU₁_eq, MvPolynomial.coeff_smul, smul_eq_mul, hz, mul_zero]
        rw [h2, Int.natAbs_zero]
        exact dvd_zero _
    have hgd : gU * d ∣ gU := Finset.dvd_gcd hd_all
    rcases hgd with ⟨t, ht⟩
    have hdt : d * t = 1 := by
      have : gU * (d * t) = gU * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hgU this
    exact ⟨t, hdt.symm⟩
  let gV : ℕ := V₀.support.gcd fun β => (V₀.coeff β).natAbs
  have hgV : 0 < gV := by
    obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hV₀0
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdvd : gV ∣ (V₀.coeff β).natAbs := Finset.gcd_dvd hβ
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact MvPolynomial.mem_support_iff.mp hβ hdvd
  let V₁ : MvPolynomial (Fin 1) ℤ := ∑ β ∈ V₀.support,
    MvPolynomial.monomial β (V₀.coeff β / (gV : ℤ))
  have hV₁_eq : V₀ = (gV : ℤ) • V₁ := by
    ext β
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    dsimp [V₁]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hβ : β ∈ V₀.support
    · rw [Finset.sum_eq_single β]
      · simp only [↓reduceIte]
        have hdvd : (gV : ℤ) ∣ V₀.coeff β :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd hβ)
        exact (Int.mul_ediv_cancel' hdvd).symm
      · intro γ _ hne; simp [hne]
      · intro hnot; exact absurd hβ hnot
    · have hz : V₀.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [hz]
      symm
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hne : γ ≠ β := fun h => hβ (h ▸ hγ)
      simp [hne]
  have hV₁0 : V₁ ≠ 0 := by
    intro h0; apply hV₀0; rw [hV₁_eq, h0, smul_zero]
  have hV₁_gcd : (V₁.support.gcd fun β => (V₁.coeff β).natAbs) = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    set d := V₁.support.gcd fun β => (V₁.coeff β).natAbs
    have hd_all : ∀ β ∈ V₀.support, gV * d ∣ (V₀.coeff β).natAbs := by
      intro β hβ
      by_cases hβ₁ : β ∈ V₁.support
      · have h1 : d ∣ (V₁.coeff β).natAbs := Finset.gcd_dvd hβ₁
        have h2 : (V₀.coeff β).natAbs = gV * (V₁.coeff β).natAbs := by
          rw [hV₁_eq, MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
        rw [h2]
        exact Nat.mul_dvd_mul_left gV h1
      · have hz : V₁.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ₁
        have h2 : V₀.coeff β = 0 := by
          rw [hV₁_eq, MvPolynomial.coeff_smul, smul_eq_mul, hz, mul_zero]
        rw [h2, Int.natAbs_zero]
        exact dvd_zero _
    have hgd : gV * d ∣ gV := Finset.dvd_gcd hd_all
    rcases hgd with ⟨t, ht⟩
    have hdt : d * t = 1 := by
      have : gV * (d * t) = gV * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hgV this
    exact ⟨t, hdt.symm⟩
  have hW_eq : ((dU * dV : ℕ) : ℤ) • W =
      ((gU * gV : ℕ) : ℤ) • (liftInit U₁ * liftLast V₁) := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [map_zsmul, map_mul]
    have h1 : MvPolynomial.map (Int.castRingHom ℚ) (liftInit U₀) = liftInit ((dU : ℚ) • U)
      := by
      rw [← hU₀]
      simp [liftInit, MvPolynomial.map_rename]
    have h2 : MvPolynomial.map (Int.castRingHom ℚ) (liftLast V₀) =
        liftLast (m := m) ((dV : ℚ) • V) := by
      rw [← hV₀]
      simp [liftLast, MvPolynomial.map_rename]
    have h3 : ((dU * dV : ℕ) : ℤ) • W = liftInit U₀ * liftLast V₀ := by
      apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [map_zsmul, map_mul, h1, h2, hW]
      simp [MvPolynomial.smul_eq_C_mul]
      ring
    rw [← map_zsmul, h3, hU₁_eq, hV₁_eq]
    simp only [zsmul_eq_mul, map_mul, Int.cast_natCast, map_natCast, Nat.cast_mul, Int.cast_mul]
    ring
  have hdvd : dU * dV ∣ gU * gV := by
    have hdvd_all : ∀ γ ∈ (liftInit U₁ * liftLast V₁).support,
        dU * dV ∣ gU * gV * ((liftInit U₁ * liftLast V₁).coeff γ).natAbs := by
      intro γ _
      have hcoeff := congrArg (fun p : MvPolynomial (Fin (m + 1)) ℤ => (p.coeff γ).natAbs) hW_eq
      simp only [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hcoeff
      exact ⟨(W.coeff γ).natAbs, hcoeff.symm⟩
    have hprod_gcd :
        ((liftInit U₁ * liftLast V₁).support.gcd
          fun γ => ((liftInit U₁ * liftLast V₁).coeff γ).natAbs) = 1 := by
      refine Nat.eq_one_of_dvd_one ?_
      set D := (liftInit U₁ * liftLast V₁).support.gcd
        fun γ => ((liftInit U₁ * liftLast V₁).coeff γ).natAbs
      have hD_all : ∀ α ∈ U₁.support, D ∣ (U₁.coeff α).natAbs := by
        intro α hα
        have hD_prod : ∀ β ∈ V₁.support, D ∣ (U₁.coeff α).natAbs * (V₁.coeff
          β).natAbs := by
          intro β hβ
          have hmem : mergeExp α β ∈ (liftInit U₁ * liftLast V₁).support := by
            rw [support_liftInit_mul_liftLast]
            exact Finset.mem_image.mpr ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩
          have hd : D ∣ ((liftInit U₁ * liftLast V₁).coeff (mergeExp α β)).natAbs :=
            Finset.gcd_dvd hmem
          rwa [coeff_liftInit_mul_liftLast, Int.natAbs_mul] at hd
        have hgcd_mul := Finset.dvd_gcd hD_prod
        rw [Finset.gcd_mul_left] at hgcd_mul
        simpa [hV₁_gcd] using hgcd_mul
      have hD_u := Finset.dvd_gcd hD_all
      rwa [hU₁_gcd] at hD_u
    have hgcd := Finset.dvd_gcd hdvd_all
    rw [Finset.gcd_mul_left, hprod_gcd, mul_one] at hgcd
    simpa using hgcd
  rcases hdvd with ⟨c, hc⟩
  refine ⟨U₁, V₁, (c : ℤ), hU₁0, hV₁0, ?_, ?_⟩
  · intro hc0
    have hc0' : c = 0 := Int.natCast_eq_zero.mp hc0
    have h0 : gU * gV = 0 := by rw [hc, hc0', mul_zero]
    have hpos : 0 < gU * gV := Nat.mul_pos hgU hgV
    omega
  · have hpos : (0 : ℤ) < ((dU * dV : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hdU hdV
    ext γ
    have h1 := congrArg (fun p : MvPolynomial (Fin (m + 1)) ℤ => p.coeff γ) hW_eq
    simp only [MvPolynomial.coeff_smul, smul_eq_mul] at h1
    rw [hc] at h1
    push_cast at h1 ⊢
    have h2 : ((dU * dV : ℕ) : ℤ) * W.coeff γ =
        ((dU * dV : ℕ) : ℤ) * ((c : ℤ) * (liftInit U₁ * liftLast V₁).coeff γ) := by
      push_cast; linarith
    exact mul_left_cancel₀ hpos.ne' h2

private lemma mvHasseDeriv_liftInit_mul_liftLast {m : ℕ} {R : Type*} [CommRing R]
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (jU : Fin m → ℕ) (jV : Fin 1 → ℕ) :
    mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) jU (jV 0)) (liftInit U * liftLast V) =
      liftInit (mvHasseDeriv jU U) * liftLast (mvHasseDeriv jV V) := by
  classical
  rw [mvHasseDeriv_mul]
  let jUV : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) jU (jV 0)
  let a₀ : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) jU 0
  change ∑ a ∈ Fintype.piFinset (fun i => Finset.Iic (jUV i)),
      mvHasseDeriv a (liftInit U) * mvHasseDeriv (jUV - a) (liftLast V) =
    liftInit (mvHasseDeriv jU U) * liftLast (mvHasseDeriv jV V)
  have ha₀ : a₀ ∈ Fintype.piFinset (fun i => Finset.Iic (jUV i)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [a₀, jUV]
    · simp [a₀, jUV]
  rw [Finset.sum_eq_single a₀]
  · have hsub : jUV - a₀ = Fin.snoc (α := fun _ => ℕ) (fun _ => 0) (jV 0) := by
      ext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp [a₀, jUV]
      · simp [a₀, jUV]
    rw [hsub]
    have h1 : mvHasseDeriv a₀ (liftInit U) = liftInit (mvHasseDeriv jU U) := by
      simpa [a₀] using mvHasseDeriv_liftInit jU U
    have h2 : mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) (fun _ => 0) (jV 0))
        (liftLast (m := m) V) = liftLast (m := m) (mvHasseDeriv jV V) := by
      have hjV : jV = fun _ => jV 0 := by ext i; rw [Fin.eq_zero i]
      rw [hjV]
      change mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) 0 (jV 0)) (liftLast (m := m) V) = _
      simpa using mvHasseDeriv_liftLast (jV 0) V
    rw [h1, h2]
  · intro a ha hne
    rw [Fintype.mem_piFinset] at ha
    by_cases hal : a (Fin.last m) = 0
    · have hdiff : ∃ l : Fin m, a l.castSucc ≠ jU l := by
        by_contra hall
        push Not at hall
        apply hne
        ext i
        refine Fin.lastCases ?_ (fun l => ?_) i
        · simp [a₀, hal]
        · simp [a₀, hall l]
      rcases hdiff with ⟨l, hl⟩
      have hbl : (jUV - a) l.castSucc ≠ 0 := by
        have hle := Finset.mem_Iic.mp (ha l.castSucc)
        have hsnoc : jUV l.castSucc = jU l := by simp [jUV]
        simp only [Pi.sub_apply, hsnoc] at hle ⊢
        omega
      have hV0 : mvHasseDeriv (jUV - a) (liftLast V) = 0 := by
        have hdeg : (liftLast V).degreeOf l.castSucc = 0 := degreeOf_liftLast_castSucc V l
        classical
        ext γ
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, (liftLast V).as_sum, mvHasseDeriv_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        have hα0 : α l.castSucc = 0 := by
          have := MvPolynomial.degreeOf_le_iff.mp hdeg.le α hα
          omega
        rw [mvHasseDeriv_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hγ
        · have hprod0 : (∏ i : Fin (m + 1),
              ((α i).choose ((jUV - a) i) : R)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ l.castSucc) (by
              rw [hα0]
              have hpos : 0 < (jUV - a) l.castSucc := Nat.pos_of_ne_zero hbl
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              rw [ht, Nat.choose_zero_succ, Nat.cast_zero])
          change (liftLast V).coeff α *
              (∏ i : Fin (m + 1), ((α i).choose ((jUV - a) i) : R)) = 0
          rw [hprod0, mul_zero]
        · rfl
      rw [hV0, mul_zero]
    · have hU0 : mvHasseDeriv a (liftInit U) = 0 := by
        have hdeg : (liftInit U).degreeOf (Fin.last m) = 0 := degreeOf_liftInit_last U
        classical
        ext γ
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, (liftInit U).as_sum, mvHasseDeriv_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        have hα0 : α (Fin.last m) = 0 := by
          have := MvPolynomial.degreeOf_le_iff.mp hdeg.le α hα
          omega
        rw [mvHasseDeriv_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hγ
        · have hprod0 : (∏ i : Fin (m + 1), ((α i).choose (a i) : R)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by
              rw [hα0]
              have hpos : 0 < a (Fin.last m) := Nat.pos_of_ne_zero hal
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              rw [ht, Nat.choose_zero_succ, Nat.cast_zero])
          simp [hprod0]
        · rfl
      rw [hU0, zero_mul]
  · intro hnot
    exact absurd ha₀ hnot

private lemma polyIndexQ_liftInit_mul_liftLast_le {m k : ℕ} (hk : 0 < k)
    (U : MvPolynomial (Fin m) ℤ) (hU : U ≠ 0)
    (V : MvPolynomial (Fin 1) ℤ) (hV : V ≠ 0)
    (β : Fin (m + 1) → ℚ) (r : Fin (m + 1) → ℕ)
    {A B : ℝ}
    (hA : polyIndex U (fun i => β i.castSucc) (fun i => k * r i.castSucc) ≤ A)
    (hB : polyIndex V (fun _ => β (Fin.last m)) (fun _ => k * r (Fin.last m)) ≤ B) :
    polyIndex (liftInit U * liftLast V) β r ≤ (k : ℝ) * (A + B) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hUQ : MvPolynomial.map (Int.castRingHom ℚ) U ≠ 0 := by
    intro h0; apply hU
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0)
  have hVQ : MvPolynomial.map (Int.castRingHom ℚ) V ≠ 0 := by
    intro h0; apply hV
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / (2 * (k : ℝ)) := by positivity
  have hltA : polyIndex U (fun i => β i.castSucc) (fun i => k * r i.castSucc) <
      A + ε / (2 * (k : ℝ)) := lt_of_le_of_lt hA (by linarith)
  have hltB : polyIndex V (fun _ => β (Fin.last m)) (fun _ => k * r (Fin.last m)) <
      B + ε / (2 * (k : ℝ)) := lt_of_le_of_lt hB (by linarith)
  have hneA : ({ x : ℝ | ∃ j : Fin m → ℕ,
      MvPolynomial.eval (fun i => β i.castSucc)
        (mvHasseDeriv j (MvPolynomial.map (Int.castRingHom ℚ) U)) ≠ 0 ∧
      x = ∑ i : Fin m, (j i : ℝ) / ((k * r i.castSucc : ℕ) : ℝ) }).Nonempty := by
    rcases exists_mvHasseDeriv_eval_ne_zero hUQ (fun i => β i.castSucc) with ⟨j, _, hj⟩
    exact ⟨_, j, hj, rfl⟩
  have hneB : ({ x : ℝ | ∃ j : Fin 1 → ℕ,
      MvPolynomial.eval (fun _ => β (Fin.last m))
        (mvHasseDeriv j (MvPolynomial.map (Int.castRingHom ℚ) V)) ≠ 0 ∧
      x = ∑ i : Fin 1, (j i : ℝ) / ((k * r (Fin.last m) : ℕ) : ℝ) }).Nonempty := by
    rcases exists_mvHasseDeriv_eval_ne_zero hVQ (fun _ => β (Fin.last m)) with ⟨j, _, hj⟩
    exact ⟨_, j, hj, rfl⟩
  obtain ⟨xA, ⟨jU, hjU, rfl⟩, hxA⟩ := (csInf_lt_iff
    ⟨0, by rintro _ ⟨j, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => by positivity⟩
      hneA).mp hltA
  obtain ⟨xB, ⟨jV, hjV, rfl⟩, hxB⟩ := (csInf_lt_iff
    ⟨0, by rintro _ ⟨j, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => by positivity⟩
      hneB).mp hltB
  have hderiv : MvPolynomial.eval β (mvHasseDeriv (Fin.snoc (α := fun _ => ℕ) jU (jV 0))
      (MvPolynomial.map (Int.castRingHom ℚ) (liftInit U * liftLast V))) ≠ 0 := by
    rw [map_mul]
    have hli : MvPolynomial.map (Int.castRingHom ℚ) (liftInit U) =
        liftInit (MvPolynomial.map (Int.castRingHom ℚ) U) := by
      simp [liftInit, MvPolynomial.map_rename]
    have hll : MvPolynomial.map (Int.castRingHom ℚ) (liftLast V) =
        liftLast (m := m) (MvPolynomial.map (Int.castRingHom ℚ) V) := by
      simp [liftLast, MvPolynomial.map_rename]
    rw [hli, hll, mvHasseDeriv_liftInit_mul_liftLast, map_mul]
    have hevU : MvPolynomial.eval β (liftInit (mvHasseDeriv jU
        (MvPolynomial.map (Int.castRingHom ℚ) U))) =
        MvPolynomial.eval (fun i => β i.castSucc)
          (mvHasseDeriv jU (MvPolynomial.map (Int.castRingHom ℚ) U)) := by
      simp [liftInit, MvPolynomial.eval_rename]; rfl
    have hevV : MvPolynomial.eval β (liftLast (m := m) (mvHasseDeriv jV
        (MvPolynomial.map (Int.castRingHom ℚ) V))) =
        MvPolynomial.eval (fun _ => β (Fin.last m))
          (mvHasseDeriv jV (MvPolynomial.map (Int.castRingHom ℚ) V)) := by
      simp [liftLast, MvPolynomial.eval_rename, Function.comp_def]
    rw [hevU, hevV]
    exact mul_ne_zero hjU hjV
  have hle := polyIndexQ_le_of_ne_zero (r := r) hderiv
  change polyIndex (liftInit U * liftLast V) β r ≤ _
  unfold polyIndex
  refine hle.trans ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsumU : ∑ i : Fin m, (jU i : ℝ) / (r i.castSucc : ℝ) =
      (k : ℝ) * ∑ i : Fin m, (jU i : ℝ) / ((k * r i.castSucc : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hr0 : (r i.castSucc : ℝ) = 0
    · simp [hr0]
    · push_cast; field_simp [hkpos.ne', hr0]
  have hsumV : (jV 0 : ℝ) / (r (Fin.last m) : ℝ) =
      (k : ℝ) * ∑ i : Fin 1, (jV i : ℝ) / ((k * r (Fin.last m) : ℕ) : ℝ) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    by_cases hr0 : (r (Fin.last m) : ℝ) = 0
    · simp [hr0]
    · push_cast; field_simp [hkpos.ne', hr0]
  rw [hsumU, hsumV]
  have hkε : (k : ℝ) * (ε / (2 * (k : ℝ))) = ε / 2 := by field_simp [hkpos.ne']
  nlinarith

private lemma roth_lemma_contra {m k : ℕ} (hm_pos : 0 < m) (hk_pos : 0 < k)
    {η θ α s w : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hθ_le_sq : θ ≤ η ^ 2)
    (hα_gt : 2 * ((m + 1 : ℕ) : ℝ) * η < α)
    (hw_le : w ≤ 2 * ((m : ℝ) + 1) * (k : ℝ) * η ^ 2)
    (hs_le : s - (k : ℝ) * θ ≤ w)
    (hlow1 : α ≤ 1 → (k : ℝ) * (α ^ 2 / 2) ≤ s)
    (hlow2 : 1 < α → (k : ℝ) * (α - 1 / 2) ≤ s) : False := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  rcases le_or_gt α 1 with hα1 | hα1
  · have hlow := hlow1 hα1
    have hα_sq : 2 * ((m : ℝ) + 1) ^ 2 * η ^ 2 < α ^ 2 / 2 := by
      have h2m : 2 * ((m : ℝ) + 1) * η < α := by
        rw [Nat.cast_add, Nat.cast_one] at hα_gt; exact hα_gt
      have hnn : 0 ≤ 2 * ((m : ℝ) + 1) * η := mul_nonneg (by linarith) hη0.le
      have hsq := mul_self_lt_mul_self hnn h2m
      linarith
    have hgap : 2 * ((m : ℝ) + 1) * η ^ 2 < α ^ 2 / 2 - θ := by
      have hη2_nn : 0 ≤ η ^ 2 := sq_nonneg η
      have h1 : 2 * ((m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) ^ 2 - 1 := by
        have hmnn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
        linarith [hm1, hmnn]
      have h2 : 2 * ((m : ℝ) + 1) * η ^ 2 ≤ (2 * ((m : ℝ) + 1) ^ 2 - 1) * η ^ 2 :=
        mul_le_mul_of_nonneg_right h1 hη2_nn
      linarith [hθ_le_sq]
    have hcontr : 2 * ((m : ℝ) + 1) * (k : ℝ) * η ^ 2 < w := by
      have hmul := mul_lt_mul_of_pos_left hgap hkpos
      have hle : (k : ℝ) * (α ^ 2 / 2 - θ) ≤ w := by
        calc (k : ℝ) * (α ^ 2 / 2 - θ)
            = (k : ℝ) * (α ^ 2 / 2) - (k : ℝ) * θ := by ring
          _ ≤ s - (k : ℝ) * θ := sub_le_sub_right hlow _
          _ ≤ w := hs_le
      linarith
    linarith
  · have hlow := hlow2 hα1
    have hgap : 2 * ((m : ℝ) + 1) * η ^ 2 < α - 1 / 2 - θ := by
      have h1 : (2 * (m : ℝ) + 3) * η ^ 2 + 1 / 2 < α := by
        by_cases hsmall : 2 * ((m : ℝ) + 1) * η ≤ 1
        · have hη_le : η ≤ 1 / (2 * (m : ℝ) + 2) :=
            (le_div_iff₀ (by linarith)).mpr (by linarith)
          have hsq : (2 * (m : ℝ) + 3) * η ^ 2 ≤
              (2 * (m : ℝ) + 3) / (2 * (m : ℝ) + 2) ^ 2 := by
            have hη2_le : η ^ 2 ≤ (1 / (2 * (m : ℝ) + 2)) ^ 2 :=
              pow_le_pow_left₀ hη0.le hη_le 2
            have : (1 / (2 * (m : ℝ) + 2)) ^ 2 = 1 / (2 * (m : ℝ) + 2) ^ 2 := by
              rw [one_div, inv_pow, one_div]
            rw [this] at hη2_le
            have hpos2 : 0 ≤ 2 * (m : ℝ) + 3 := by linarith
            calc (2 * (m : ℝ) + 3) * η ^ 2
                ≤ (2 * (m : ℝ) + 3) * (1 / (2 * (m : ℝ) + 2) ^ 2) :=
                  mul_le_mul_of_nonneg_left hη2_le hpos2
              _ = (2 * (m : ℝ) + 3) / (2 * (m : ℝ) + 2) ^ 2 := by ring
          have hfrac : (2 * (m : ℝ) + 3) / (2 * (m : ℝ) + 2) ^ 2 < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have hmnn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
            linarith [hm1, hmnn]
          linarith
        · push Not at hsmall
          have h2m : (2 * (m : ℝ) + 3) * η ^ 2 + 1 / 2 ≤ 2 * ((m : ℝ) + 1) * η := by
            have hdiff : 2 * ((m : ℝ) + 1) * η - ((2 * (m : ℝ) + 3) * η ^ 2 + 1 / 2) ≥ 0
              := by
              have hquad : ((2 * (m : ℝ) + 2) * η - 1) * (1 / 2 - η) ≥ 0 :=
                mul_nonneg (by linarith) (by linarith)
              have hextra : 0 ≤ η * ((m : ℝ) - η) := mul_nonneg hη0.le (by linarith)
              linarith [hquad, hextra]
            linarith
          rw [Nat.cast_add, Nat.cast_one] at hα_gt
          linarith
      linarith [hθ_le_sq]
    have hcontr : 2 * ((m : ℝ) + 1) * (k : ℝ) * η ^ 2 < w := by
      have hmul := mul_lt_mul_of_pos_left hgap hkpos
      have hle : (k : ℝ) * (α - 1 / 2 - θ) ≤ w := by
        calc (k : ℝ) * (α - 1 / 2 - θ)
            = (k : ℝ) * (α - 1 / 2) - (k : ℝ) * θ := by ring
          _ ≤ s - (k : ℝ) * θ := sub_le_sub_right hlow _
          _ ≤ w := hs_le
      linarith
    linarith

/-- **Roth's lemma** (Step (6) of Theorem 7.1):
If `0 ≠ P ∈ ℤ[t₁,...,tₘ]` (`0 < m`), `P.degreeOf i ≤ r i`, `r (i+1) ≤ θ * r i` with
`θ = η ^ (2 ^ (m - 1))` and `0 < η ≤ 1 / 2`, and `log ‖P‖₁ + 4 * m * r 0 ≤ θ * r i *
  h(β i)`
for all `i`, then `polyIndex P β r ≤ 2 * m * η`. -/
theorem roth_lemma : ∀ (m : ℕ) (_hm : 0 < m)
    (P : MvPolynomial (Fin m) ℤ) (_hP : P ≠ 0)
    (r : Fin m → ℕ) (_hr_pos : ∀ i, 0 < r i)
    (_hdeg : ∀ i, P.degreeOf i ≤ r i)
    (β : Fin m → ℚ) (η : ℝ) (_hη0 : 0 < η) (_hη1 : η ≤ 1 / 2)
    (_hr_dec : ∀ i : Fin (m - 1),
      (r ⟨i.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨i.1, by omega⟩ : ℝ))
    (_hH : ∀ i, Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, _hm⟩ : ℝ) ≤
      η ^ (2 ^ (m - 1)) * (r i : ℝ) * ratLogHeight (β i)),
    polyIndex P β r ≤ 2 * (m : ℝ) * η := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro P hP r hr_pos hdeg β η hη0 hη1 hr_dec hH
    by_cases hm0 : m = 0
    · subst hm0
      have hβ : β = fun _ => β 0 := by ext i; rw [Fin.eq_zero i]
      have hr : r = fun _ => r 0 := by ext i; rw [Fin.eq_zero i]
      rw [hβ, hr]
      have hH0 : Real.log (polyL1Norm P : ℝ) + 4 * (r 0 : ℝ) ≤
          η * (r 0 : ℝ) * ratLogHeight (β 0) := by
        simpa using hH 0
      simpa using roth_lemma_one P hP (r 0) (hr_pos 0) (hdeg 0) (β 0) η hη0 hη1 hH0
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let θ : ℝ := η ^ (2 ^ m)
      have hθ_pos : 0 < θ := pow_pos hη0 _
      have hθ_le_sq : θ ≤ η ^ 2 := by
        have hpow_le : 2 ≤ 2 ^ m := by
          have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_pos
          simpa using this
        exact pow_le_pow_of_le_one hη0.le (by linarith) hpow_le
      have hθ_le_half : θ ≤ 1 / 2 := hθ_le_sq.trans (by nlinarith)
      have hθ_eq_sq : θ = (η ^ 2) ^ (2 ^ (m - 1)) := by
        dsimp [θ]
        rw [← pow_mul]
        congr 1
        have h1 : 2 ^ m = 2 ^ (m - 1 + 1) := by congr 1; omega
        rw [h1, pow_succ']
      let N : ℕ := r (Fin.last m) + 1
      have hP_sum : P = ∑ d ∈ Finset.range N,
          liftInit (coeffLast P d) * liftLast (MvPolynomial.X 0 ^ d) :=
        eq_sum_coeffLast P (r (Fin.last m)) (hdeg (Fin.last m))
      let pQ : ℕ → MvPolynomial (Fin m) ℚ :=
        fun d => MvPolynomial.map (Int.castRingHom ℚ) (coeffLast P d)
      have hpQ_ne : ∃ d ∈ Finset.range N, pQ d ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hP
        rw [hP_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : coeffLast P d = 0 :=
          MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by
            simpa [pQ] using hall d hd)
        simp [hd0]
      rcases exists_max_linearIndependent_sub N pQ hpQ_ne with ⟨S, hS_mem, hS_card, hS_li,
      hS_span⟩
      have hS_sub : S ⊆ Finset.range N := Finset.mem_powerset.mp hS_mem
      have hc_ex : ∀ d ∈ Finset.range N, ∃ u : S → ℚ, ∑ s : S, u s • pQ s.1 = pQ d
        := by
        intro d hd
        have hmem := hS_span d hd
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        rcases hmem with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rwa [← Finsupp.sum_fintype u (fun i a => a • pQ i.1) (fun _ => zero_smul _ _)]
      let c : ℕ → ℕ → ℚ := fun d l =>
        if hd : d ∈ Finset.range N then
          if hl : l ∈ S then (Classical.choose (hc_ex d hd)) ⟨l, hl⟩ else 0
        else 0
      have hc_repr : ∀ d ∈ Finset.range N, pQ d = ∑ l ∈ S, c d l • pQ l := by
        intro d hd
        have hspec := Classical.choose_spec (hc_ex d hd)
        rw [← hspec, ← Finset.sum_attach S (fun l => c d l • pQ l)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hcd : c d s.1 = (Classical.choose (hc_ex d hd)) s := by
          dsimp [c]; rw [dite_eq_left hd, ite_eq_left s.2]
        rw [hcd]
      have hS_ne : S.Nonempty := Finset.card_pos.mp hS_card
      let k : ℕ := S.card
      have hk_pos : 0 < k := Finset.Nonempty.card_pos hS_ne
      have hk_le_N : k ≤ N := by
        calc k = S.card := rfl
          _ ≤ (Finset.range N).card := Finset.card_le_card hS_sub
          _ = N := Finset.card_range N
      let e : Fin k ≃ S := S.equivFin.symm
      let idx : Fin k → ℕ := fun a => (e a).1
      have hidx_mem : ∀ a, idx a ∈ S := fun a => (e a).2
      have hidx_lt : ∀ a, idx a < N := fun a => Finset.mem_range.mp (hS_sub (hidx_mem a))
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        exact e.injective (Subtype.ext hab)
      let f : Fin k → MvPolynomial (Fin m) ℚ := fun a => pQ (idx a)
      have hf_li : LinearIndependent ℚ f := hS_li.comp e e.injective
      have hc_diag : ∀ a₀ a : Fin k, c (idx a₀) (idx a) = if a = a₀ then 1 else 0 := by
        intro a₀ a
        have hrepr := hc_repr (idx a₀) (hS_sub (hidx_mem a₀))
        have hsum_eq : ∑ l ∈ S, c (idx a₀) l • pQ l =
            ∑ b : Fin k, c (idx a₀) (idx b) • f b := by
          rw [← Finset.sum_attach S (fun l => c (idx a₀) l • pQ l)]
          exact (Fintype.sum_equiv e (fun b => c (idx a₀) (idx b) • f b)
            (fun s => c (idx a₀) s.1 • pQ s.1) (fun _ => rfl)).symm
        rw [hsum_eq] at hrepr
        have hzero : ∑ b : Fin k, (c (idx a₀) (idx b) - if b = a₀ then 1 else 0) • f b = 0
          := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          rw [← hrepr]
          have h1 : ∑ b : Fin k, (if b = a₀ then (1 : ℚ) else 0) • f b = f a₀ := by
            rw [Finset.sum_eq_single a₀]
            · simp
            · intro b _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
          rw [h1]
          exact sub_self (f a₀)
        have hcoeff := Fintype.linearIndependent_iff.mp hf_li _ hzero a
        exact sub_eq_zero.mp hcoeff
      let g : Fin k → MvPolynomial (Fin 1) ℚ := fun a =>
        ∑ d ∈ Finset.range N, MvPolynomial.C (c d (idx a)) * MvPolynomial.X 0 ^ d
      have hg_li : LinearIndependent ℚ g := by
        rw [Fintype.linearIndependent_iff]
        intro u hu a₀
        have hcoeff := congrArg
          (fun p : MvPolynomial (Fin 1) ℚ => p.coeff (Finsupp.single 0 (idx a₀))) hu
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
        simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, g, MvPolynomial.coeff_sum] at hcoeff
        have hsingle : ∀ a d,
            (MvPolynomial.C (c d (idx a)) * MvPolynomial.X (0 : Fin 1) ^ d).coeff
              (Finsupp.single 0 (idx a₀)) = if d = idx a₀ then c d (idx a) else 0 := by
          intro a d
          rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.smul_eq_C_mul,
            MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
          by_cases hd : d = idx a₀
          · subst hd; simp
          · have hne : Finsupp.single (0 : Fin 1) d ≠ Finsupp.single 0 (idx a₀) := by
              intro heq
              have := congrFun (congrArg DFunLike.coe heq) 0
              simp at this
              exact hd this
            rw [ite_eq_right hd, ite_eq_right hne, mul_zero]
        simp_rw [hsingle] at hcoeff
        have hsum_d : ∀ a, (∑ d ∈ Finset.range N, if d = idx a₀ then c d (idx a) else 0) =
            c (idx a₀) (idx a) := by
          intro a
          rw [Finset.sum_eq_single (idx a₀)]
          · simp
          · intro d _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (hidx_lt a₀)) hnot
        simp_rw [hsum_d, hc_diag] at hcoeff
        simpa using hcoeff
      have hPQ_sum : MvPolynomial.map (Int.castRingHom ℚ) P =
          ∑ a : Fin k, liftInit (f a) * liftLast (g a) := by
        conv_lhs => rw [hP_sum]
        rw [map_sum]
        have hterm : ∀ d ∈ Finset.range N,
            MvPolynomial.map (Int.castRingHom ℚ)
              (liftInit (coeffLast P d) * liftLast (MvPolynomial.X 0 ^ d)) =
              ∑ a : Fin k, liftInit (f a) *
                (MvPolynomial.C (c d (idx a)) * liftLast (MvPolynomial.X 0 ^ d)) := by
          intro d hd
          rw [map_mul]
          have h1 : MvPolynomial.map (Int.castRingHom ℚ) (liftInit (coeffLast P d)) =
              liftInit (pQ d) := by
            simp [liftInit, pQ, MvPolynomial.map_rename]
          have h2 : MvPolynomial.map (Int.castRingHom ℚ) (liftLast (m := m) (MvPolynomial.X 0 ^
            d))
            =
              liftLast (MvPolynomial.X 0 ^ d) := by
            simp [liftLast]
          rw [h1, h2, hc_repr d hd]
          have hsum_eq : ∑ l ∈ S, c d l • pQ l = ∑ a : Fin k, c d (idx a) • f a := by
            rw [← Finset.sum_attach S (fun l => c d l • pQ l)]
            exact (Fintype.sum_equiv e (fun a => c d (idx a) • f a)
              (fun s => c d s.1 • pQ s.1) (fun _ => rfl)).symm
          rw [hsum_eq, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [MvPolynomial.smul_eq_C_mul, map_mul]
          have hC : liftInit (m := m) (MvPolynomial.C (c d (idx a))) =
              MvPolynomial.C (c d (idx a)) := by
            simp [liftInit]
          rw [hC]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [g, liftLast, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [MvPolynomial.rename_X]
      rcases exists_genWronskian_ne_zero f hf_li with ⟨I, hf_wr, hI_deg, _⟩
      rcases exists_genWronskian_ne_zero g hg_li with ⟨j', hg_wr, hj'_deg, _⟩
      let j : Fin k → ℕ := fun b => j' b 0
      have hj_inj : Function.Injective j := by
        intro b₁ b₂ hjb
        by_contra hne
        have hj'eq : j' b₁ = j' b₂ := by ext i; rw [Fin.eq_zero i]; exact hjb
        apply hg_wr
        unfold genWronskian
        exact Matrix.det_zero_of_row_eq hne (by
          ext a
          simp [hj'eq])
      have hj_lt : ∀ b, j b < k := fun b => by
        have h1 : j b = ∑ i : Fin 1, j' b i := by simp [j]
        have h2 := hj'_deg b
        omega
      have hj_range : Finset.image j Finset.univ = Finset.range k := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
          exact Finset.mem_range.mpr (hj_lt b)
        · rw [Finset.card_image_of_injective _ hj_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_range]
      let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (m + 1)) ℤ) :=
        fun a b => mvHasseDeriv (Fin.snoc (I a) (j b)) P
      let W : MvPolynomial (Fin (m + 1)) ℤ := M.det
      have hW_map : MvPolynomial.map (Int.castRingHom ℚ) W =
          liftInit (genWronskian I f) * liftLast (genWronskian j' g) := by
        have hdet : MvPolynomial.map (Int.castRingHom ℚ) W =
            Matrix.det (fun a b => mvHasseDeriv (Fin.snoc (I a) (j b))
              (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
          dsimp [W]
          change MvPolynomial.map (Int.castRingHom ℚ) (Matrix.det (Matrix.of M)) = _
          rw [RingHom.map_det]
          congr 1
          ext a b
          simp [M, mvHasseDeriv_map]
        rw [hdet]
        have hj'eq : ∀ b, j' b = fun _ => j b := fun b => by ext i; rw [Fin.eq_zero i]
        have hgr : genWronskian j' g = genWronskian (fun b _ => j b) g := by
          unfold genWronskian
          congr 1
          ext b a
          rw [hj'eq b]
        rw [hgr]
        exact genWronskian_prod_factor (MvPolynomial.map (Int.castRingHom ℚ) P) f g hPQ_sum I j
      rcases factor_liftInit_liftLast (genWronskian I f) hf_wr (genWronskian j' g) hg_wr W
        hW_map with ⟨U₁, V₁, cW, hU₁0, hV₁0, hcW0, hW_fac⟩
      have hnorm_U₁ : polyL1Norm U₁ ≤ polyL1Norm W := by
        have h1 : polyL1Norm W = cW.natAbs * (polyL1Norm U₁ * polyL1Norm V₁) := by
          rw [hW_fac, polyL1Norm_smul, polyL1Norm_liftInit_mul_liftLast]
        have hc1 : 1 ≤ cW.natAbs := Int.natAbs_pos.mpr hcW0
        have hV1 : 1 ≤ polyL1Norm V₁ := one_le_polyL1Norm_of_ne_zero hV₁0
        rw [h1]
        have hpos : 0 < cW.natAbs * polyL1Norm V₁ := Nat.mul_pos hc1 hV1
        calc polyL1Norm U₁ ≤ polyL1Norm U₁ * (cW.natAbs * polyL1Norm V₁) :=
              Nat.le_mul_of_pos_right _ hpos
          _ = cW.natAbs * (polyL1Norm U₁ * polyL1Norm V₁) := by ring
      have hnorm_V₁ : polyL1Norm V₁ ≤ polyL1Norm W := by
        have h1 : polyL1Norm W = cW.natAbs * (polyL1Norm U₁ * polyL1Norm V₁) := by
          rw [hW_fac, polyL1Norm_smul, polyL1Norm_liftInit_mul_liftLast]
        have hc1 : 1 ≤ cW.natAbs := Int.natAbs_pos.mpr hcW0
        have hU1 : 1 ≤ polyL1Norm U₁ := one_le_polyL1Norm_of_ne_zero hU₁0
        rw [h1]
        have hpos : 0 < cW.natAbs * polyL1Norm U₁ := Nat.mul_pos hc1 hU1
        calc polyL1Norm V₁ ≤ polyL1Norm V₁ * (cW.natAbs * polyL1Norm U₁) :=
              Nat.le_mul_of_pos_right _ hpos
          _ = cW.natAbs * (polyL1Norm U₁ * polyL1Norm V₁) := by ring
      have hr_step : ∀ l : ℕ, (hl : l < m + 1) →
          (r ⟨l, hl⟩ : ℝ) ≤ (1 / 2 : ℝ) ^ l * (r 0 : ℝ) := by
        intro l
        induction l with
        | zero =>
          intro _; simp
        | succ l ihl =>
          intro hl
          have hl' : l < m + 1 := by omega
          have hdec := hr_dec ⟨l, by omega⟩
          have hle1 : (r ⟨l + 1, hl⟩ : ℝ) ≤ (1 / 2 : ℝ) * (r ⟨l, hl'⟩ : ℝ) := by
            refine hdec.trans ?_
            exact mul_le_mul_of_nonneg_right hθ_le_half (Nat.cast_nonneg _)
          have hle2 := ihl hl'
          rw [pow_succ']
          nlinarith
      have hr_last_le : (r (Fin.last m) : ℝ) ≤ θ * (r ⟨m - 1, by omega⟩ : ℝ) := by
        have hdec := hr_dec ⟨m - 1, by omega⟩
        have h1 : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          ext; simp; omega
        rw [h1] at hdec
        exact hdec
      have hr_last_half : (r (Fin.last m) : ℝ) ≤ (1 / 2 : ℝ) * (r 0 : ℝ) := by
        have h1 := hr_last_le
        have h2 := hr_step (m - 1) (by omega)
        have hpow_le : (1 / 2 : ℝ) ^ (m - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h3 : (r ⟨m - 1, by omega⟩ : ℝ) ≤ (r 0 : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (r 0 : ℝ) from Nat.cast_nonneg _]
        nlinarith [show (0 : ℝ) ≤ (r ⟨m - 1, by omega⟩ : ℝ) from Nat.cast_nonneg _]
      have hk_le_r0 : k ≤ r 0 := by
        have h2r : 2 ≤ r 0 := by
          have hpos_last : (1 : ℝ) ≤ (r (Fin.last m) : ℝ) := by
            exact_mod_cast hr_pos (Fin.last m)
          have : (1 : ℝ) ≤ (1 / 2 : ℝ) * (r 0 : ℝ) := hpos_last.trans hr_last_half
          have : (2 : ℝ) ≤ (r 0 : ℝ) := by linarith
          exact_mod_cast this
        have hlast_le_half_nat : 2 * r (Fin.last m) ≤ r 0 := by
          have : (2 : ℝ) * (r (Fin.last m) : ℝ) ≤ (r 0 : ℝ) := by linarith [hr_last_half]
          exact_mod_cast this
        omega
      have hr_sum_le : (∑ i : Fin (m + 1), (r i : ℝ)) ≤ 2 * (r 0 : ℝ) := by
        have h1 : ∑ i : Fin (m + 1), (r i : ℝ) ≤
            ∑ i : Fin (m + 1), (1 / 2 : ℝ) ^ i.1 * (r 0 : ℝ) :=
          Finset.sum_le_sum fun i _ => hr_step i.1 i.isLt
        have h2 : ∑ i : Fin (m + 1), (1 / 2 : ℝ) ^ i.1 * (r 0 : ℝ) =
            (∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i) * (r 0 : ℝ) := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i)]
        have hgeom : ∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
          rw [geom_sum_eq (by norm_num)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
        nlinarith [show (0 : ℝ) ≤ (r 0 : ℝ) from Nat.cast_nonneg _]
      have hlogW : Real.log (polyL1Norm W : ℝ) ≤
          (k : ℝ) * Real.log (polyL1Norm P : ℝ) + 3 * (k : ℝ) * (r 0 : ℝ) := by
        have hW_le := genWronskian_polyL1Norm_le P r hdeg (fun a b => Fin.snoc (I a) (j b))
        have hW_ne : W ≠ 0 := by
          intro h0
          have h1 : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [h0, map_zero]
          rw [hW_map] at h1
          have hli0 : liftInit (genWronskian I f) ≠ 0 := by
            intro h
            apply hf_wr
            exact MvPolynomial.rename_injective _ (Fin.castSucc_injective m) (by simpa [liftInit]
              using h)
          have hll0 : liftLast (m := m) (genWronskian j' g) ≠ 0 := by
            intro h
            apply hg_wr
            have hinj : Function.Injective (fun _ : Fin 1 => Fin.last m) :=
              fun a b _ => by rw [Fin.eq_zero a, Fin.eq_zero b]
            exact MvPolynomial.rename_injective _ hinj (by simpa [liftLast] using h)
          exact mul_ne_zero hli0 hll0 h1
        have hW_pos : (0 : ℝ) < (polyL1Norm W : ℝ) := by
          exact_mod_cast polyL1Norm_pos_of_ne_zero hW_ne
        have hP_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := by
          exact_mod_cast polyL1Norm_pos_of_ne_zero hP
        have hfac_le : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
        have hW_real : (polyL1Norm W : ℝ) ≤
            (k : ℝ) ^ k * ((2 : ℝ) ^ (∑ i : Fin (m + 1), r i) * (polyL1Norm P : ℝ)) ^ k :=
              by
          have hcomb : polyL1Norm W ≤ k ^ k * (2 ^ (∑ i : Fin (m + 1), r i) * polyL1Norm P) ^
            k :=
            hW_le.trans (Nat.mul_le_mul_right _ hfac_le)
          exact_mod_cast hcomb
        have hlog1 : Real.log (polyL1Norm W : ℝ) ≤
            Real.log ((k : ℝ) ^ k *
              ((2 : ℝ) ^ (∑ i : Fin (m + 1), r i) * (polyL1Norm P : ℝ)) ^ k) :=
          Real.log_le_log hW_pos hW_real
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (∑ i : Fin (m + 1), r i) := by positivity
        rw [Real.log_mul (pow_ne_zero k hkpos.ne') (pow_ne_zero k (mul_pos h2pos hP_pos).ne'),
          Real.log_pow, Real.log_pow, Real.log_mul h2pos.ne' hP_pos.ne', Real.log_pow] at hlog1
        have hlogk : Real.log (k : ℝ) ≤ (r 0 : ℝ) := by
          have h1 : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hkpos
          have h2 : (k : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast hk_le_r0
          linarith
        have hlog2 : Real.log 2 ≤ 1 := by
          have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
          have := Real.log_lt_log (by norm_num) h2lt
          rw [Real.log_exp] at this
          exact this.le
        have hsum_nat : ((∑ i : Fin (m + 1), r i : ℕ) : ℝ) ≤ 2 * (r 0 : ℝ) := by
          push_cast; exact hr_sum_le
        have h2log2 : ((∑ i : Fin (m + 1), r i : ℕ) : ℝ) * Real.log 2 ≤ 2 * (r 0 : ℝ) :=
          by
          calc ((∑ i : Fin (m + 1), r i : ℕ) : ℝ) * Real.log 2
              ≤ (2 * (r 0 : ℝ)) * 1 := mul_le_mul hsum_nat hlog2 (Real.log_nonneg (by norm_num))
                (by positivity)
            _ = 2 * (r 0 : ℝ) := mul_one _
        nlinarith
      have hdeg_W : ∀ l : Fin (m + 1), W.degreeOf l ≤ k * r l := by
        intro l
        dsimp [W]
        rw [Matrix.det_apply']
        refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
        refine Finset.sup_le fun σ _ => ?_
        have hsign : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (m + 1)) ℤ) *
            ∏ a : Fin k, M (σ a) a).degreeOf l ≤
            (∏ a : Fin k, M (σ a) a).degreeOf l := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h]
          · simp [h, MvPolynomial.degreeOf_neg]
        refine hsign.trans ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
        calc ∑ a : Fin k, (M (σ a) a).degreeOf l
            ≤ ∑ _a : Fin k, r l := by
              refine Finset.sum_le_sum fun a _ => ?_
              exact (degreeOf_mvHasseDeriv_le _ P l).trans (hdeg l)
          _ = k * r l := by simp
      have hdeg_U₁ : ∀ i : Fin m, U₁.degreeOf i ≤ k * r i.castSucc := by
        intro i
        rw [MvPolynomial.degreeOf_le_iff]
        intro α hα
        obtain ⟨β₀, hβ₀⟩ := MvPolynomial.support_nonempty.mpr hV₁0
        have hmem : mergeExp α β₀ ∈ W.support := by
          rw [hW_fac, MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul]
          refine mul_ne_zero hcW0 ?_
          rw [← MvPolynomial.mem_support_iff, support_liftInit_mul_liftLast]
          exact Finset.mem_image.mpr ⟨(α, β₀), Finset.mem_product.mpr ⟨hα, hβ₀⟩,
            rfl⟩
        have h1 : α i = mergeExp α β₀ i.castSucc := by
          simp [mergeExp]
        rw [h1]
        exact (MvPolynomial.degreeOf_le_iff.mp (hdeg_W i.castSucc) _ hmem)
      have hdeg_V₁ : V₁.degreeOf 0 ≤ k * r (Fin.last m) := by
        rw [MvPolynomial.degreeOf_le_iff]
        intro β₀ hβ₀
        obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hU₁0
        have hmem : mergeExp α₀ β₀ ∈ W.support := by
          rw [hW_fac, MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul]
          refine mul_ne_zero hcW0 ?_
          rw [← MvPolynomial.mem_support_iff, support_liftInit_mul_liftLast]
          exact Finset.mem_image.mpr ⟨(α₀, β₀), Finset.mem_product.mpr ⟨hα₀,
            hβ₀⟩, rfl⟩
        have h1 : β₀ 0 = mergeExp α₀ β₀ (Fin.last m) := by
          simp [mergeExp]
        rw [h1]
        exact (MvPolynomial.degreeOf_le_iff.mp (hdeg_W (Fin.last m)) _ hmem)
      have hP_norm_nonneg : 0 ≤ Real.log (polyL1Norm P : ℝ) :=
        Real.log_nonneg (by exact_mod_cast one_le_polyL1Norm_of_ne_zero hP)
      have hU₁_norm_pos : (0 : ℝ) < (polyL1Norm U₁ : ℝ) := by
        exact_mod_cast polyL1Norm_pos_of_ne_zero hU₁0
      have hV₁_norm_pos : (0 : ℝ) < (polyL1Norm V₁ : ℝ) := by
        exact_mod_cast polyL1Norm_pos_of_ne_zero hV₁0
      have hW_norm_pos : (0 : ℝ) < (polyL1Norm W : ℝ) :=
        lt_of_lt_of_le hU₁_norm_pos (by exact_mod_cast hnorm_U₁)
      have hU₁_ind : polyIndex U₁ (fun i => β i.castSucc) (fun i => k * r i.castSucc) ≤
          2 * (m : ℝ) * η ^ 2 := by
        refine ih hm_pos U₁ hU₁0 (fun i => k * r i.castSucc)
          (fun i => Nat.mul_pos hk_pos (hr_pos i.castSucc)) hdeg_U₁
          (fun i => β i.castSucc) (η ^ 2) (pow_pos hη0 2) (by nlinarith) ?_ ?_
        · intro i
          have hdec := hr_dec ⟨i.1, by omega⟩
          have hidx0 : (⟨i.1, by omega⟩ : Fin m).castSucc = (⟨i.1, by omega⟩ : Fin (m +
            1)) :=
            Fin.ext rfl
          have hidx1 : (⟨i.1 + 1, by omega⟩ : Fin m).castSucc =
              (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
          rw [hidx0, hidx1]
          calc ((k * r ⟨i.1 + 1, by omega⟩ : ℕ) : ℝ)
              = (k : ℝ) * (r ⟨i.1 + 1, by omega⟩ : ℝ) := by rw [Nat.cast_mul]
            _ ≤ (k : ℝ) * (θ * (r ⟨i.1, by omega⟩ : ℝ)) :=
                mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg k)
            _ = (η ^ 2) ^ 2 ^ (m - 1) * ((k * r ⟨i.1, by omega⟩ : ℕ) : ℝ) := by
                rw [← hθ_eq_sq, Nat.cast_mul]; ring
        · intro i
          have hlogU : Real.log (polyL1Norm U₁ : ℝ) ≤ Real.log (polyL1Norm W : ℝ) :=
            Real.log_le_log hU₁_norm_pos (by exact_mod_cast hnorm_U₁)
          have hHi := hH i.castSucc
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
          have hkr_nn : 0 ≤ (k : ℝ) * (r 0 : ℝ) := mul_nonneg hk_nn (Nat.cast_nonneg _)
          have h0eq : (⟨0, hm_pos⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := Fin.ext rfl
          have h0eq' : (⟨0, hm⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          rw [h0eq]
          rw [h0eq'] at hHi
          have h4m : Real.log (polyL1Norm U₁ : ℝ) + 4 * (m : ℝ) * ((k * r 0 : ℕ) : ℝ) ≤
              (k : ℝ) * (Real.log (polyL1Norm P : ℝ) +
                4 * ((m + 1 : ℕ) : ℝ) * (r 0 : ℝ)) := by
            push_cast
            linarith [hlogU, hlogW, hkr_nn]
          have hHi_k : (k : ℝ) * (Real.log (polyL1Norm P : ℝ) +
              4 * ((m + 1 : ℕ) : ℝ) * (r 0 : ℝ)) ≤
              (k : ℝ) * (θ * (r i.castSucc : ℝ) * ratLogHeight (β i.castSucc)) :=
            mul_le_mul_of_nonneg_left hHi hk_nn
          refine h4m.trans (hHi_k.trans ?_)
          rw [← hθ_eq_sq, Nat.cast_mul]
          exact le_of_eq (by ring)
      have hV₁_ind : polyIndex V₁ (fun _ => β (Fin.last m)) (fun _ => k * r (Fin.last m)) ≤
          2 * θ := by
        refine roth_lemma_one V₁ hV₁0 (k * r (Fin.last m))
          (Nat.mul_pos hk_pos (hr_pos (Fin.last m))) hdeg_V₁ (β (Fin.last m))
          θ hθ_pos hθ_le_half ?_
        have hlogV : Real.log (polyL1Norm V₁ : ℝ) ≤ Real.log (polyL1Norm W : ℝ) :=
          Real.log_le_log hV₁_norm_pos (by exact_mod_cast hnorm_V₁)
        have hHlast := hH (Fin.last m)
        have h0eq' : (⟨0, hm⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
        rw [h0eq'] at hHlast
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have h4_le : (4 : ℝ) * ((k * r (Fin.last m) : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (r 0 :
          ℝ) := by
          push_cast
          have := mul_le_mul_of_nonneg_left hr_last_half hk_nn
          linarith
        have hkr_nn : 0 ≤ (k : ℝ) * (r 0 : ℝ) := mul_nonneg hk_nn (Nat.cast_nonneg _)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hkm_le : 5 * ((k : ℝ) * (r 0 : ℝ)) ≤
            4 * ((m : ℝ) + 1) * ((k : ℝ) * (r 0 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hkr_nn
          linarith [hm1]
        have hsum_le : Real.log (polyL1Norm V₁ : ℝ) + 4 * ((k * r (Fin.last m) : ℕ) : ℝ) ≤
            (k : ℝ) * (Real.log (polyL1Norm P : ℝ) +
              4 * ((m + 1 : ℕ) : ℝ) * (r 0 : ℝ)) := by
          have hlogW' : Real.log (polyL1Norm W : ℝ) ≤
              (k : ℝ) * Real.log (polyL1Norm P : ℝ) + 3 * ((k : ℝ) * (r 0 : ℝ)) := by
            calc Real.log (polyL1Norm W : ℝ)
                ≤ (k : ℝ) * Real.log (polyL1Norm P : ℝ) + 3 * (k : ℝ) * (r 0 : ℝ) := hlogW
              _ = (k : ℝ) * Real.log (polyL1Norm P : ℝ) + 3 * ((k : ℝ) * (r 0 : ℝ)) := by
                ring
          have h4_le' : 4 * ((k * r (Fin.last m) : ℕ) : ℝ) ≤ 2 * ((k : ℝ) * (r 0 : ℝ))
            := by
            calc 4 * ((k * r (Fin.last m) : ℕ) : ℝ)
                ≤ 2 * (k : ℝ) * (r 0 : ℝ) := h4_le
              _ = 2 * ((k : ℝ) * (r 0 : ℝ)) := by ring
          have h1 : Real.log (polyL1Norm V₁ : ℝ) + 4 * ((k * r (Fin.last m) : ℕ) : ℝ) ≤
              (k : ℝ) * Real.log (polyL1Norm P : ℝ) + 5 * ((k : ℝ) * (r 0 : ℝ)) := by
            calc Real.log (polyL1Norm V₁ : ℝ) + 4 * ((k * r (Fin.last m) : ℕ) : ℝ)
                ≤ ((k : ℝ) * Real.log (polyL1Norm P : ℝ) + 3 * ((k : ℝ) * (r 0 : ℝ))) +
                    2 * ((k : ℝ) * (r 0 : ℝ)) := add_le_add (hlogV.trans hlogW') h4_le'
              _ = (k : ℝ) * Real.log (polyL1Norm P : ℝ) + 5 * ((k : ℝ) * (r 0 : ℝ)) := by
                ring
          have h3 : (k : ℝ) * Real.log (polyL1Norm P : ℝ) +
              4 * ((m : ℝ) + 1) * ((k : ℝ) * (r 0 : ℝ)) =
              (k : ℝ) * (Real.log (polyL1Norm P : ℝ) +
                4 * ((m + 1 : ℕ) : ℝ) * (r 0 : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one]; ring
          exact h1.trans ((add_le_add_right hkm_le _).trans h3.le)
        have hHlast_k : (k : ℝ) * (Real.log (polyL1Norm P : ℝ) +
            4 * ((m + 1 : ℕ) : ℝ) * (r 0 : ℝ)) ≤
            (k : ℝ) * (θ * (r (Fin.last m) : ℝ) * ratLogHeight (β (Fin.last m))) :=
          mul_le_mul_of_nonneg_left hHlast hk_nn
        have h_eq : (k : ℝ) * (θ * (r (Fin.last m) : ℝ) * ratLogHeight (β (Fin.last m))) =
            θ * ((k * r (Fin.last m) : ℕ) : ℝ) * ratLogHeight (β (Fin.last m)) := by
          rw [Nat.cast_mul]; ring
        exact hsum_le.trans (hHlast_k.trans h_eq.le)
      have hW_ind : polyIndex W β r ≤ 2 * ((m : ℝ) + 1) * (k : ℝ) * η ^ 2 := by
        have h1 : polyIndex W β r = polyIndex (liftInit U₁ * liftLast V₁) β r := by
          have hW_map_fac : MvPolynomial.map (Int.castRingHom ℚ) W =
              (cW : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) (liftInit U₁ * liftLast
                V₁) := by
            rw [hW_fac, map_zsmul, Int.cast_smul_eq_zsmul]
          unfold polyIndex
          rw [hW_map_fac]
          have hcQ : (cW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcW0
          exact polyIndexQ_smul hcQ (MvPolynomial.map (Int.castRingHom ℚ)
            (liftInit U₁ * liftLast V₁)) β r
        rw [h1]
        have h2 := polyIndexQ_liftInit_mul_liftLast_le hk_pos U₁ hU₁0 V₁ hV₁0 β r
          hU₁_ind hV₁_ind
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have h3 : (k : ℝ) * (2 * (m : ℝ) * η ^ 2 + 2 * θ) ≤
            2 * ((m : ℝ) + 1) * (k : ℝ) * η ^ 2 := by
          calc (k : ℝ) * (2 * (m : ℝ) * η ^ 2 + 2 * θ)
              ≤ (k : ℝ) * (2 * (m : ℝ) * η ^ 2 + 2 * η ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ hk_nn
                linarith [hθ_le_sq]
            _ = 2 * ((m : ℝ) + 1) * (k : ℝ) * η ^ 2 := by ring
        exact h2.trans h3
      by_contra hlt
      push Not at hlt
      set α : ℝ := polyIndex P β r
      have hα_gt : 2 * ((m + 1 : ℕ) : ℝ) * η < α := hlt
      have hα_nn : 0 ≤ α := polyIndexQ_nonneg _ _ _
      have hI_bound : ∀ a : Fin k,
          ∑ i : Fin m, (I a i : ℝ) / (r i.castSucc : ℝ) ≤ θ := by
        intro a
        have hr_min : ∀ i : Fin m, (r ⟨m - 1, by omega⟩ : ℝ) ≤ (r i.castSucc : ℝ) := by
          intro i
          have hsub : ∀ d : ℕ, (hi : i.1 + d ≤ m - 1) →
              (r ⟨i.1 + d, by omega⟩ : ℝ) ≤ (r i.castSucc : ℝ) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ihd =>
              intro hi
              have hdec := hr_dec ⟨i.1 + d, by omega⟩
              have hle1 : (r ⟨i.1 + d + 1, by omega⟩ : ℝ) ≤
                  (1 / 2 : ℝ) * (r ⟨i.1 + d, by omega⟩ : ℝ) :=
                hdec.trans (mul_le_mul_of_nonneg_right hθ_le_half (Nat.cast_nonneg _))
              have hle2 : (r ⟨i.1 + d + 1, by omega⟩ : ℝ) ≤ (r ⟨i.1 + d, by omega⟩ :
                ℝ) := by
                linarith [hle1, show (0 : ℝ) ≤ (r ⟨i.1 + d, by omega⟩ : ℝ) from
                  Nat.cast_nonneg _]
              exact hle2.trans (ihd (by omega))
          have hi_le : i.1 ≤ m - 1 := by omega
          have h := hsub (m - 1 - i.1) (by omega)
          have heq : (⟨i.1 + (m - 1 - i.1), by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩
            := by
            ext; simp; omega
          rw [heq] at h
          exact h
        have hrm1_pos : (0 : ℝ) < (r ⟨m - 1, by omega⟩ : ℝ) := by
          exact_mod_cast hr_pos ⟨m - 1, by omega⟩
        calc ∑ i : Fin m, (I a i : ℝ) / (r i.castSucc : ℝ)
            ≤ ∑ i : Fin m, (I a i : ℝ) / (r ⟨m - 1, by omega⟩ : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrm1_pos (hr_min i)
          _ = ((∑ i : Fin m, I a i : ℕ) : ℝ) / (r ⟨m - 1, by omega⟩ : ℝ) := by
              rw [← Finset.sum_div]; push_cast; rfl
          _ ≤ (r (Fin.last m) : ℝ) / (r ⟨m - 1, by omega⟩ : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hrm1_pos.le
              have h1 : ∑ i : Fin m, I a i ≤ a.1 := hI_deg a
              have h2 : a.1 + 1 ≤ k := a.isLt
              have h3 : ∑ i : Fin m, I a i ≤ r (Fin.last m) := by omega
              exact_mod_cast h3
          _ ≤ θ := (div_le_iff₀ hrm1_pos).mpr hr_last_le
      have hterm_ge : ∀ σ : Equiv.Perm (Fin k),
          (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (m + 1)) ℚ) *
            ∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) ≠ 0 →
          (∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (r (Fin.last m) : ℝ))) -
              (k : ℝ) * θ ≤
            polyIndexQ
              (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (m + 1)) ℚ) *
                ∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a))
              β r := by
        intro σ hσ_ne
        have hprod_ne : (∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) ≠ 0
          :=
          right_ne_zero_of_mul hσ_ne
        have hfac_ne : ∀ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a) ≠ 0 :=
          by
          intro a ha
          apply hprod_ne
          exact Finset.prod_eq_zero (Finset.mem_univ a) ha
        have hsign_eq : polyIndexQ
            (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (m + 1)) ℚ) *
              ∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r =
            polyIndexQ (∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r
              := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h]
          · simp [h]
            have := polyIndexQ_smul (c := (-1 : ℚ)) (by norm_num)
              (∏ a : Fin k, MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r
            simpa using this
        rw [hsign_eq]
        have h1 : ∀ a : Fin k,
            max (0 : ℝ) (α - (j a : ℝ) / (r (Fin.last m) : ℝ)) - θ ≤
              polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r := by
          intro a
          have hderiv_ne : mvHasseDeriv (Fin.snoc (I (σ a)) (j a))
              (MvPolynomial.map (Int.castRingHom ℚ) P) ≠ 0 := by
            have := hfac_ne a
            dsimp [M] at this
            rwa [mvHasseDeriv_map] at this
          have hge1 := polyIndexQ_hasseDeriv_ge (Fin.snoc (I (σ a)) (j a)) hderiv_ne β r
          have hge0 : 0 ≤ polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r :=
            polyIndexQ_nonneg _ _ _
          have hsum_snoc : ∑ i : Fin (m + 1),
              ((Fin.snoc (I (σ a)) (j a) : Fin (m + 1) → ℕ) i : ℝ) / (r i : ℝ) =
              (∑ i : Fin m, (I (σ a) i : ℝ) / (r i.castSucc : ℝ)) +
                (j a : ℝ) / (r (Fin.last m) : ℝ) := by
            rw [Fin.sum_univ_castSucc]
            simp
          have hmap_eq : MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a) =
              mvHasseDeriv (Fin.snoc (I (σ a)) (j a))
                (MvPolynomial.map (Int.castRingHom ℚ) P) := by
            dsimp [M]; simp [mvHasseDeriv_map]
          rw [← hmap_eq, hsum_snoc] at hge1
          have hIa := hI_bound (σ a)
          have hα_def : α = polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) P) β r := rfl
          rw [← hα_def] at hge1
          have hge2 : α - (j a : ℝ) / (r (Fin.last m) : ℝ) - θ ≤
              polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r := by
            linarith
          rcases max_choice (0 : ℝ) (α - (j a : ℝ) / (r (Fin.last m) : ℝ)) with hm0' | hma
          · rw [hm0']; linarith
          · rw [hma]; exact hge2
        have hsum_j : ∑ a : Fin k, max (0 : ℝ) (α - (j a : ℝ) / (r (Fin.last m) : ℝ)) =
            ∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (r (Fin.last m) : ℝ)) := by
          rw [← hj_range, Finset.sum_image (fun x _ y _ hxy => hj_inj hxy)]
        have hsum_ge : (∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (r (Fin.last m)
          : ℝ))) -
            (k : ℝ) * θ ≤
            ∑ a : Fin k, polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a)) β r
              := by
          calc (∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (r (Fin.last m) : ℝ))) -
                (k : ℝ) * θ
              = ∑ a : Fin k, (max (0 : ℝ) (α - (j a : ℝ) / (r (Fin.last m) : ℝ)) - θ) :=
                by
                rw [Finset.sum_sub_distrib, hsum_j, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ a : Fin k, polyIndexQ (MvPolynomial.map (Int.castRingHom ℚ) (M (σ a) a))
              β r :=
                Finset.sum_le_sum fun a _ => h1 a
        exact hsum_ge.trans (polyIndexQ_prod_ge _ hfac_ne β r)
      have hW_ne0 : W ≠ 0 := by
        rw [hW_fac]
        exact smul_ne_zero hcW0 (mul_ne_zero (liftInit_ne_zero hU₁0) (liftLast_ne_zero hV₁0))
      have hW_ge : (∑ b ∈ Finset.range k, max (0 : ℝ) (α - (b : ℝ) / (r (Fin.last m) :
        ℝ))) -
          (k : ℝ) * θ ≤ polyIndex W β r :=
        polyIndexQ_det_ge M hW_ne0 β r _ hterm_ge
      have hsum_min := sum_max_sub_div_ge k (r (Fin.last m)) hk_pos (hr_pos (Fin.last m)) hk_le_N
        hα_nn
      exact roth_lemma_contra hm_pos hk_pos hη0 hη1 hθ_le_sq hα_gt hW_ind hW_ge
        hsum_min.1 hsum_min.2

end RothLemma

section ProductOfHyperplanes

/-- Substitute each block variable `X (i, k)` by the integer affine line `a i k + v i k * tᵢ`. -/
noncomputable def blockSubst {m d : ℕ} (a v : Fin m → Fin d → ℤ) :
    MvPolynomial (Fin m × Fin d) ℤ →+* MvPolynomial (Fin m) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun p => MvPolynomial.C (a p.1 p.2) + MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1)

lemma blockSubst_C {m d : ℕ} (a v : Fin m → Fin d → ℤ) (c : ℤ) :
    blockSubst a v (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [blockSubst, MvPolynomial.eval₂Hom_C]

lemma blockSubst_X {m d : ℕ} (a v : Fin m → Fin d → ℤ) (p : Fin m × Fin d) :
    blockSubst a v (MvPolynomial.X p) =
      MvPolynomial.C (a p.1 p.2) + MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1 := by
  rw [blockSubst, MvPolynomial.eval₂Hom_X']

/-- The block-weighted index `ind_block(P; γ, r)` for `P : MvPolynomial (Fin m × Fin d) ℤ` at
`γ : Fin m × Fin d → ℚ`, minimizing `∑ i, (∑ k, J (i, k)) / r i` over `∂^J P(γ) ≠
  0`. -/
noncomputable def blockIndex {m d : ℕ} (P : MvPolynomial (Fin m × Fin d) ℤ)
    (γ : Fin m × Fin d → ℚ) (r : Fin m → ℕ) : ℝ :=
  sInf { x : ℝ | ∃ J : Fin m × Fin d → ℕ,
    MvPolynomial.eval γ (mvHasseDeriv J (MvPolynomial.map (Int.castRingHom ℚ) P)) ≠ 0 ∧
    x = ∑ i : Fin m, (∑ k : Fin d, (J (i, k) : ℝ)) / (r i : ℝ) }

lemma degreeOf_blockSubst_le {m d : ℕ} (a v : Fin m → Fin d → ℤ)
    (P : MvPolynomial (Fin m × Fin d) ℤ) (r : Fin m → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ i : Fin m, ∑ k : Fin d, α (i, k) ≤ r i)
    (i : Fin m) :
    (blockSubst a v P).degreeOf i ≤ r i := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
  refine Finset.sup_le fun α hα => ?_
  rw [MvPolynomial.monomial_eq, map_mul, blockSubst_C, Finsupp.prod]
  have hC : (MvPolynomial.C (P.coeff α)).degreeOf i = 0 := MvPolynomial.degreeOf_C _ _
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [hC, zero_add]
  have hprod : (blockSubst a v (α.prod fun n e => MvPolynomial.X n ^ e)).degreeOf i ≤
      ∑ p ∈ α.support, (α p) *
        ((MvPolynomial.C (a p.1 p.2) +
          MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1).degreeOf i) := by
    rw [Finsupp.prod, map_prod]
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    refine Finset.sum_le_sum fun p _ => ?_
    rw [map_pow, blockSubst, MvPolynomial.eval₂Hom_X']
    exact MvPolynomial.degreeOf_pow_le _ _ _
  refine hprod.trans ?_
  have hterm : ∀ p ∈ α.support,
      α p * (MvPolynomial.C (a p.1 p.2) +
          MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1).degreeOf i ≤
        if p.1 = i then α p else 0 := by
    intro p _
    by_cases hp : p.1 = i
    · rw [ite_eq_left hp]
      have hd1 : (MvPolynomial.C (a p.1 p.2) +
          MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1).degreeOf i ≤ 1 := by
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
        have h1 : (MvPolynomial.C (a p.1 p.2)).degreeOf i = 0 := MvPolynomial.degreeOf_C _ _
        have h2 : (MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1).degreeOf i ≤ 1 := by
          refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, zero_add, hp, MvPolynomial.degreeOf_X, ite_eq_left rfl]
        omega
      exact (Nat.mul_le_mul_left _ hd1).trans (Nat.mul_one _).le
    · rw [ite_eq_right hp]
      have hd0 : (MvPolynomial.C (a p.1 p.2) +
          MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1).degreeOf i = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans ?_)
        have h1 : (MvPolynomial.C (a p.1 p.2)).degreeOf i = 0 := MvPolynomial.degreeOf_C _ _
        have h2 : (MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1).degreeOf i ≤ 0 := by
          refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X_of_ne (Ne.symm hp)]
        omega
      rw [hd0, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsub : ∑ p ∈ α.support, (if p.1 = i then α p else 0) = ∑ k : Fin d, α (i, k) := by
    change α.sum (fun p e => if p.1 = i then e else 0) = _
    rw [Finsupp.sum_fintype α (fun p e => if p.1 = i then e else 0) (fun _ => by simp)]
    change ∑ p : Fin m × Fin d, (if p.1 = i then α p else 0) = _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [hsub]
  exact hdeg α hα i

lemma polyL1Norm_blockSubst_le {m d : ℕ} (a v : Fin m → Fin d → ℤ)
    (P : MvPolynomial (Fin m × Fin d) ℤ) (r : Fin m → ℕ)
    (hdeg : ∀ α ∈ P.support, ∀ i : Fin m, ∑ k : Fin d, α (i, k) ≤ r i)
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ i k, (a i k).natAbs + (v i k).natAbs ≤ B) :
    polyL1Norm (blockSubst a v P) ≤ polyL1Norm P * B ^ (∑ i : Fin m, r i) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have hterm : ∀ α ∈ P.support,
      polyL1Norm (blockSubst a v (MvPolynomial.monomial α (P.coeff α))) ≤
        (P.coeff α).natAbs * B ^ (∑ i : Fin m, r i) := by
    intro α hα
    rw [MvPolynomial.monomial_eq, map_mul, blockSubst_C, Finsupp.prod, map_prod]
    have hC : polyL1Norm (MvPolynomial.C (σ := Fin m) (P.coeff α)) = (P.coeff α).natAbs := by
      rw [← MvPolynomial.monomial_zero', polyL1Norm_monomial]
    refine (polyL1Norm_mul_le _ _).trans ?_
    rw [hC]
    refine Nat.mul_le_mul_left _ ?_
    refine (polyL1Norm_prod_le _ _).trans ?_
    have hpow_le : ∀ p ∈ α.support,
        polyL1Norm (blockSubst a v (MvPolynomial.X p ^ α p)) ≤ B ^ (α p) := by
      intro p _
      rw [map_pow, blockSubst, MvPolynomial.eval₂Hom_X']
      refine (polyL1Norm_pow_le _ _).trans ?_
      refine Nat.pow_le_pow_left ?_ _
      refine (polyL1Norm_add_le _ _).trans ?_
      have h1 : polyL1Norm (MvPolynomial.C (σ := Fin m) (a p.1 p.2)) = (a p.1 p.2).natAbs := by
        rw [← MvPolynomial.monomial_zero', polyL1Norm_monomial]
      have h2 : polyL1Norm (MvPolynomial.C (v p.1 p.2) * MvPolynomial.X p.1) ≤
          (v p.1 p.2).natAbs := by
        refine (polyL1Norm_mul_le _ _).trans ?_
        have hC' : polyL1Norm (MvPolynomial.C (σ := Fin m) (v p.1 p.2)) =
            (v p.1 p.2).natAbs := by
          rw [← MvPolynomial.monomial_zero', polyL1Norm_monomial]
        have hX' : polyL1Norm (MvPolynomial.X (R := ℤ) p.1) = 1 := by
          change polyL1Norm (MvPolynomial.monomial (Finsupp.single p.1 1) (1 : ℤ)) = 1
          rw [polyL1Norm_monomial]
          rfl
        rw [hC', hX', mul_one]
      exact (add_le_add h1.le h2).trans (hB p.1 p.2)
    refine (Finset.prod_le_prod hpow_le).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine Nat.pow_le_pow_right hB1 ?_
    have hsum_α : ∑ p ∈ α.support, α p = ∑ i : Fin m, ∑ k : Fin d, α (i, k) := by
      change α.sum (fun _ e => e) = _
      rw [Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]
      change ∑ p : Fin m × Fin d, α p = _
      rw [Fintype.sum_prod_type]
    rw [hsum_α]
    exact Finset.sum_le_sum fun i _ => hdeg α hα i
  calc ∑ α ∈ P.support, polyL1Norm (blockSubst a v (MvPolynomial.monomial α (P.coeff α)))
      ≤ ∑ α ∈ P.support, (P.coeff α).natAbs * B ^ (∑ i : Fin m, r i) :=
        Finset.sum_le_sum hterm
    _ = polyL1Norm P * B ^ (∑ i : Fin m, r i) := by
        rw [← Finset.sum_mul, polyL1Norm]

lemma blockIndex_le_polyIndex_blockSubst {m d : ℕ} (a v : Fin m → Fin d → ℤ)
    (P : MvPolynomial (Fin m × Fin d) ℤ) (hQ : blockSubst a v P ≠ 0)
    (β : Fin m → ℚ) (γ : Fin m × Fin d → ℚ)
    (hγ : ∀ i k, γ (i, k) = (a i k : ℚ) + (v i k : ℚ) * β i)
    (r : Fin m → ℕ) :
    blockIndex P γ r ≤ polyIndex (blockSubst a v P) β r := by
  classical
  let P_Q := MvPolynomial.map (Int.castRingHom ℚ) P
  let Q_Q := MvPolynomial.map (Int.castRingHom ℚ) (blockSubst a v P)
  have hQ_Q : Q_Q ≠ 0 := by
    intro h0; apply hQ
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0)
  unfold polyIndex
  change blockIndex P γ r ≤ polyIndexQ Q_Q β r
  apply le_polyIndexQ hQ_Q
  intro j hj
  by_cases hjdeg : ∃ i : Fin m, Q_Q.degreeOf i < j i
  · rcases hjdeg with ⟨i, hi⟩
    rw [mvHasseDeriv_eq_zero_of_degreeOf_lt j Q_Q hi, map_zero]
  · push Not at hjdeg
    let S := MvPolynomial (Fin m) ℚ
    let xQ : Fin m → S := fun i => MvPolynomial.C (β i)
    let yQ : Fin m → S := fun i => MvPolynomial.X i
    let xP : Fin m × Fin d → S := fun p => MvPolynomial.C (γ p)
    let yP : Fin m × Fin d → S := fun p => MvPolynomial.C (v p.1 p.2 : ℚ) * MvPolynomial.X p.1
    let Q_S := MvPolynomial.map (MvPolynomial.C : ℚ →+* S) Q_Q
    let P_S := MvPolynomial.map (MvPolynomial.C : ℚ →+* S) P_Q
    have hdegQ : ∀ i, Q_S.degreeOf i ≤ Q_Q.degreeOf i := fun i =>
      MvPolynomial.degreeOf_le_iff.mpr fun α hα =>
        MvPolynomial.degreeOf_le_iff.mp le_rfl α (MvPolynomial.support_map_subset _ _ hα)
    have hdegP : ∀ p, P_S.degreeOf p ≤ P_Q.degreeOf p := fun p =>
      MvPolynomial.degreeOf_le_iff.mpr fun α hα =>
        MvPolynomial.degreeOf_le_iff.mp le_rfl α (MvPolynomial.support_map_subset _ _ hα)
    have hEQ : MvPolynomial.eval (xQ + yQ) Q_S = MvPolynomial.eval (xP + yP) P_S := by
      have heval_Q : ∀ p : MvPolynomial (Fin m) ℤ,
          MvPolynomial.eval (xQ + yQ)
            (MvPolynomial.map (MvPolynomial.C : ℚ →+* S) (MvPolynomial.map (Int.castRingHom
              ℚ) p)) =
            MvPolynomial.eval₂ ((MvPolynomial.C : ℚ →+* S).comp (Int.castRingHom ℚ))
              (xQ + yQ) p := by
        intro p
        rw [MvPolynomial.map_map, MvPolynomial.eval_map]
      have heval_P : ∀ p : MvPolynomial (Fin m × Fin d) ℤ,
          MvPolynomial.eval (xP + yP)
            (MvPolynomial.map (MvPolynomial.C : ℚ →+* S) (MvPolynomial.map (Int.castRingHom
              ℚ) p)) =
            MvPolynomial.eval₂ ((MvPolynomial.C : ℚ →+* S).comp (Int.castRingHom ℚ))
              (xP + yP) p := by
        intro p
        rw [MvPolynomial.map_map, MvPolynomial.eval_map]
      have heval_gen : ∀ P' : MvPolynomial (Fin m × Fin d) ℤ,
          MvPolynomial.eval₂ ((MvPolynomial.C : ℚ →+* S).comp (Int.castRingHom ℚ))
              (xQ + yQ) (blockSubst a v P') =
            MvPolynomial.eval₂ ((MvPolynomial.C : ℚ →+* S).comp (Int.castRingHom ℚ))
              (xP + yP) P' := by
        intro P'
        induction P' using MvPolynomial.induction_on with
        | C c =>
          rw [blockSubst_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
        | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp₁, hp₂]
        | mul_X p q hp =>
          rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp, blockSubst_X,
            MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
          simp only [Pi.add_apply, xQ, yQ, xP, yP, RingHom.coe_comp, Function.comp_def,
            Int.coe_castRingHom, hγ q.1 q.2, map_add, map_mul, map_intCast]
          ring
      exact (heval_Q (blockSubst a v P)).trans ((heval_gen P).trans (heval_P P).symm)
    have hLHS := eval_add_eq_sum_mvHasseDeriv Q_S xQ yQ Q_Q.degreeOf hdegQ
    have hRHS := eval_add_eq_sum_mvHasseDeriv P_S xP yP P_Q.degreeOf hdegP
    have hcoeffL : (MvPolynomial.eval (xQ + yQ) Q_S).coeff
        (Finsupp.equivFunOnFinite.symm j) = MvPolynomial.eval β (mvHasseDeriv j Q_Q) := by
      rw [hLHS, MvPolynomial.coeff_sum]
      have hjmem : j ∈ Fintype.piFinset fun i => Finset.Iic (Q_Q.degreeOf i) := by
        rw [Fintype.mem_piFinset]
        intro i; exact Finset.mem_Iic.mpr (hjdeg i)
      rw [Finset.sum_eq_single j]
      · have hmap : MvPolynomial.eval xQ (mvHasseDeriv j Q_S) =
            MvPolynomial.C (MvPolynomial.eval β (mvHasseDeriv j Q_Q)) := by
          dsimp [Q_S, xQ]
          rw [← mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
            MvPolynomial.eval_eq, map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, map_prod]
          congr 1
          rw [← Finsupp.prod_fintype α (fun i e => MvPolynomial.C (β i) ^ e)
            (fun _ => pow_zero _)]
          simp only [Finsupp.prod, map_pow]
        rw [hmap]
        have hprodX : (∏ i : Fin m, yQ i ^ j i) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j) (1 : ℚ) := by
          dsimp [yQ]
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        rw [hprodX, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j' _ hne
        have hmap' : MvPolynomial.eval xQ (mvHasseDeriv j' Q_S) =
            MvPolynomial.C (MvPolynomial.eval β (mvHasseDeriv j' Q_Q)) := by
          dsimp [Q_S, xQ]
          rw [← mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
            MvPolynomial.eval_eq, map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, map_prod]
          congr 1
          rw [← Finsupp.prod_fintype α (fun i e => MvPolynomial.C (β i) ^ e)
            (fun _ => pow_zero _)]
          simp only [Finsupp.prod, map_pow]
        have hprodX : (∏ i : Fin m, yQ i ^ j' i) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j') (1 : ℚ) := by
          dsimp [yQ]
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        rw [hmap', hprodX, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_monomial, ite_eq_right]
        · simp
        · intro heq
          apply hne
          ext i
          have := congrFun (congrArg DFunLike.coe heq) i
          simpa using this
      · intro hnot
        exact absurd hjmem hnot
    have hcoeffR : (MvPolynomial.eval (xP + yP) P_S).coeff
        (Finsupp.equivFunOnFinite.symm j) = 0 := by
      rw [hRHS, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun J _ => ?_
      by_cases hJsum : ∀ i : Fin m, ∑ k : Fin d, J (i, k) = j i
      · have hJ_lt : ∑ i : Fin m, (∑ k : Fin d, (J (i, k) : ℝ)) / (r i : ℝ) <
            blockIndex P γ r := by
          have heq : ∑ i : Fin m, (∑ k : Fin d, (J (i, k) : ℝ)) / (r i : ℝ) =
              ∑ i : Fin m, (j i : ℝ) / (r i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (∑ k : Fin d, (J (i, k) : ℝ)) = (j i : ℝ) := by
              exact_mod_cast hJsum i
            rw [h1]
          linarith
        have hJ_zero : MvPolynomial.eval γ (mvHasseDeriv J P_Q) = 0 := by
          by_contra hnz
          have hle : blockIndex P γ r ≤
              ∑ i : Fin m, (∑ k : Fin d, (J (i, k) : ℝ)) / (r i : ℝ) := by
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro x ⟨J', _, rfl⟩
              exact Finset.sum_nonneg fun i _ =>
                div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact ⟨J, hnz, rfl⟩
          linarith
        have hmap : MvPolynomial.eval xP (mvHasseDeriv J P_S) = 0 := by
          have hmap_eq : MvPolynomial.eval xP (mvHasseDeriv J P_S) =
              MvPolynomial.C (MvPolynomial.eval γ (mvHasseDeriv J P_Q)) := by
            dsimp [P_S, xP]
            rw [← mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
              MvPolynomial.eval_eq, map_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_mul, map_prod]
            congr 1
            rw [← Finsupp.prod_fintype α (fun p e => MvPolynomial.C (γ p) ^ e)
              (fun _ => pow_zero _)]
            simp only [Finsupp.prod, map_pow]
          rw [hmap_eq, hJ_zero, map_zero]
        rw [hmap, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · have hprod_yP : (∏ p : Fin m × Fin d, yP p ^ J p) =
            MvPolynomial.C (∏ p : Fin m × Fin d, (v p.1 p.2 : ℚ) ^ J p) *
              MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm (fun i : Fin m => ∑ k : Fin d, J (i, k)))
                (1 : ℚ) := by
          dsimp [yP]
          simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
          congr 1
          rw [Fintype.prod_prod_type]
          simp_rw [Finset.prod_pow_eq_pow_sum]
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        have hmap : MvPolynomial.eval xP (mvHasseDeriv J P_S) =
            MvPolynomial.C (MvPolynomial.eval γ (mvHasseDeriv J P_Q)) := by
          dsimp [P_S, xP]
          rw [← mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
            MvPolynomial.eval_eq, map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, map_prod]
          congr 1
          rw [← Finsupp.prod_fintype α (fun p e => MvPolynomial.C (γ p) ^ e)
            (fun _ => pow_zero _)]
          simp only [Finsupp.prod, map_pow]
        have hne : Finsupp.equivFunOnFinite.symm (fun i : Fin m => ∑ k : Fin d, J (i, k)) ≠
            Finsupp.equivFunOnFinite.symm j := by
          intro heq
          apply hJsum
          intro i
          have := congrFun (congrArg DFunLike.coe heq) i
          simpa using this
        rw [hprod_yP, hmap, ← mul_assoc, ← map_mul, ← MvPolynomial.smul_eq_C_mul,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right hne, smul_zero]
    rw [← hcoeffL, hEQ, hcoeffR]

/-- **Product-of-hyperplanes extension of Roth's lemma** (Step (6) of Theorem 7.1):
If `P ∈ ℤ[X⁽¹⁾, ..., X⁽ᵐ⁾]` has block degrees `≤ r i`, and `Q = blockSubst a v P
  ≠ 0` along
integer affine lines `a i + v i * tᵢ` passing through `γ (i, k) = a i k + v i k * β i`,
with `‖a i k‖ + ‖v i k‖ ≤ B` and `log ‖P‖₁ + 2 r₀ log B + 4 m r₀ ≤ θ rᵢ
  h(βᵢ)`,
then `blockIndex P γ r ≤ 2 m η`. -/
theorem roth_lemma_block_lines {m d : ℕ} (hm : 0 < m)
    (P : MvPolynomial (Fin m × Fin d) ℤ) (a v : Fin m → Fin d → ℤ)
    (hQ : blockSubst a v P ≠ 0)
    (r : Fin m → ℕ) (hr_pos : ∀ i, 0 < r i)
    (hdeg : ∀ α ∈ P.support, ∀ i : Fin m, ∑ k : Fin d, α (i, k) ≤ r i)
    (B : ℕ) (hB1 : 1 ≤ B) (hB : ∀ i k, (a i k).natAbs + (v i k).natAbs ≤ B)
    (β : Fin m → ℚ) (γ : Fin m × Fin d → ℚ)
    (hγ : ∀ i k, γ (i, k) = (a i k : ℚ) + (v i k : ℚ) * β i)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hr_dec : ∀ i : Fin (m - 1),
      (r ⟨i.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨i.1, by omega⟩ : ℝ))
    (hH : ∀ i, Real.log (polyL1Norm P : ℝ) +
      2 * (r ⟨0, hm⟩ : ℝ) * Real.log (B : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm⟩ : ℝ) ≤
      η ^ (2 ^ (m - 1)) * (r i : ℝ) * ratLogHeight (β i)) :
    blockIndex P γ r ≤ 2 * (m : ℝ) * η := by
  refine (blockIndex_le_polyIndex_blockSubst a v P hQ β γ hγ r).trans ?_
  refine roth_lemma m hm (blockSubst a v P) hQ r hr_pos
    (degreeOf_blockSubst_le a v P r hdeg) β η hη0 hη1 hr_dec ?_
  intro i
  have hP0 : P ≠ 0 := by
    intro h0; apply hQ; simp [h0]
  have hQ_pos : (0 : ℝ) < (polyL1Norm (blockSubst a v P) : ℝ) := by
    exact_mod_cast polyL1Norm_pos_of_ne_zero hQ
  have hP_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := by
    exact_mod_cast polyL1Norm_pos_of_ne_zero hP0
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hnorm := polyL1Norm_blockSubst_le a v P r hdeg hB1 hB
  have hlogQ : Real.log (polyL1Norm (blockSubst a v P) : ℝ) ≤
      Real.log (polyL1Norm P : ℝ) + ((∑ l : Fin m, r l : ℕ) : ℝ) * Real.log (B : ℝ) := by
    have h1 : (polyL1Norm (blockSubst a v P) : ℝ) ≤
        (polyL1Norm P : ℝ) * (B : ℝ) ^ (∑ l : Fin m, r l) := by exact_mod_cast hnorm
    have h2 := Real.log_le_log hQ_pos h1
    rw [Real.log_mul hP_pos.ne' (pow_ne_zero _ hB_pos.ne'), Real.log_pow] at h2
    exact h2
  have hsum_le : ((∑ l : Fin m, r l : ℕ) : ℝ) ≤ 2 * (r ⟨0, hm⟩ : ℝ) := by
    have hθ : η ^ (2 ^ (m - 1)) ≤ 1 / 2 := by
      have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      calc η ^ (2 ^ (m - 1)) ≤ η ^ 1 := pow_le_pow_of_le_one hη0.le (by linarith) h1
        _ = η := pow_one η
        _ ≤ 1 / 2 := hη1
    have hr_step : ∀ l : ℕ, (hl : l < m) →
        (r ⟨l, hl⟩ : ℝ) ≤ (1 / 2 : ℝ) ^ l * (r ⟨0, hm⟩ : ℝ) := by
      intro l
      induction l with
      | zero => intro _; simp
      | succ l ihl =>
        intro hl
        have hl' : l < m := by omega
        have hdec := hr_dec ⟨l, by omega⟩
        have hle1 : (r ⟨l + 1, hl⟩ : ℝ) ≤ (1 / 2 : ℝ) * (r ⟨l, hl'⟩ : ℝ) :=
          hdec.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))
        have hle2 := ihl hl'
        rw [pow_succ']
        nlinarith
    have h1 : ∑ l : Fin m, (r l : ℝ) ≤
        ∑ l : Fin m, (1 / 2 : ℝ) ^ l.1 * (r ⟨0, hm⟩ : ℝ) :=
      Finset.sum_le_sum fun l _ => hr_step l.1 l.isLt
    have h2 : ∑ l : Fin m, (1 / 2 : ℝ) ^ l.1 * (r ⟨0, hm⟩ : ℝ) =
        (∑ l ∈ Finset.range m, (1 / 2 : ℝ) ^ l) * (r ⟨0, hm⟩ : ℝ) := by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun l => (1 / 2 : ℝ) ^ l)]
    have hgeom : ∑ l ∈ Finset.range m, (1 / 2 : ℝ) ^ l ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    push_cast
    nlinarith [show (0 : ℝ) ≤ (r ⟨0, hm⟩ : ℝ) from Nat.cast_nonneg _]
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
  have hmul : ((∑ l : Fin m, r l : ℕ) : ℝ) * Real.log (B : ℝ) ≤
      2 * (r ⟨0, hm⟩ : ℝ) * Real.log (B : ℝ) :=
    mul_le_mul_of_nonneg_right hsum_le hlogB_nn
  linarith [hH i, hlogQ, hmul]

end ProductOfHyperplanes

end Erdos1062
