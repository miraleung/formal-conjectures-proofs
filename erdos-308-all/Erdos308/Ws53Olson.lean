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

public import Erdos308.Defs

/-!
# Erdős Problem 308: Subset-Sum Coverage in `ZMod p` via Combinatorial Nullstellensatz

Proves the Alon–Nathanson–Ruzsa / Dias da Silva–Hamidoune subset-sum theorem in `ZMod p`
(`4 * p - 3 ≤ A.card ^ 2 → A.subsetSum = Finset.univ`) and its specialization to
inverse intervals `{m⁻¹ mod p : m ∈ [a, b]}` (including the small primes `p = 3, 5`).
-/

@[expose] public section

namespace Erdos308Ws53Olson

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset MvPolynomial

section Helpers

private lemma coeff_eq_zero_of_totalDegree_lt {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {d : σ →₀ ℕ} (h : f.totalDegree < d.sum (fun _ e => e)) :
    f.coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ f.support := mem_support_iff.mpr hne
  exact absurd (le_totalDegree hmem) (not_le.mpr h)

private lemma totalDegree_sum_X_le {k : ℕ} {R : Type*} [CommSemiring R] :
    (∑ i : Fin k, (X i : MvPolynomial (Fin k) R)).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans ?_
  simp only [Finset.sup_le_iff, mem_univ, forall_true_left]
  intro i
  rw [X]
  exact (totalDegree_monomial_le _ 1).trans (by simp)

private lemma totalDegree_prod_sum_X_sub_C_le {k : ℕ} {R : Type*} [CommRing R]
    (S : Finset R) :
    (∏ c ∈ S, ((∑ i : Fin k, (X i : MvPolynomial (Fin k) R)) - C c)).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ c ∈ S, ((∑ i : Fin k, (X i : MvPolynomial (Fin k) R)) - C c).totalDegree
      ≤ ∑ _c ∈ S, 1 := by
        refine sum_le_sum fun c _ => ?_
        exact (totalDegree_sub _ _).trans (max_le totalDegree_sum_X_le (by simp))
    _ = S.card := by simp

private lemma coeff_prod_sum_X_sub_C_eq_pow {k : ℕ} {R : Type*} [CommRing R]
    (S : Finset R) :
    ∀ d : Fin k →₀ ℕ, S.card ≤ d.sum (fun _ e => e) →
      ((∏ c ∈ S, ((∑ i : Fin k, (X i : MvPolynomial (Fin k) R)) - C c)) -
        (∑ i : Fin k, (X i : MvPolynomial (Fin k) R)) ^ S.card).coeff d = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d _
    simp
  | @insert c S hc ih =>
    intro d hd
    set sX : MvPolynomial (Fin k) R := ∑ i : Fin k, X i
    rw [prod_insert hc, card_insert_of_notMem hc, pow_succ']
    rw [card_insert_of_notMem hc] at hd
    have hsplit :
        (sX - C c) * (∏ b ∈ S, (sX - C b)) - sX * sX ^ S.card =
          sX * ((∏ b ∈ S, (sX - C b)) - sX ^ S.card) - C c * (∏ b ∈ S, (sX - C b)) := by
      ring
    rw [hsplit, coeff_sub]
    have h1 : (sX * ((∏ b ∈ S, (sX - C b)) - sX ^ S.card)).coeff d = 0 := by
      rw [coeff_mul]
      refine sum_eq_zero fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx1 : 1 < x.1.sum (fun _ e => e)
      · rw [coeff_eq_zero_of_totalDegree_lt (totalDegree_sum_X_le.trans_lt hx1), zero_mul]
      · have hx2 : S.card ≤ x.2.sum (fun _ e => e) := by
          have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) =
              d.sum (fun _ e => e) := by
            rw [← hx, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          omega
        rw [ih x.2 hx2, mul_zero]
    have h2 : (C c * (∏ b ∈ S, (sX - C b))).coeff d = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      calc
        (C c * (∏ b ∈ S, (sX - C b))).totalDegree
          ≤ (C c : MvPolynomial (Fin k) R).totalDegree +
              (∏ b ∈ S, (sX - C b)).totalDegree := totalDegree_mul _ _
        _ ≤ 0 + S.card := add_le_add (by simp) (totalDegree_prod_sum_X_sub_C_le S)
        _ < S.card + 1 := by omega
        _ ≤ d.sum (fun _ e => e) := hd
    rw [h1, h2, sub_zero]

private lemma prod_monomial_one {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → (σ →₀ ℕ)) :
    (∏ i ∈ s, (monomial (f i) (1 : R))) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, monomial_mul_monomial, mul_one]

private lemma prod_X_pow_eq_monomial {k : ℕ} {R : Type*} [CommSemiring R] (f : Fin k → ℕ) :
    (∏ i : Fin k, (X i : MvPolynomial (Fin k) R) ^ f i) =
      monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  have h1 : ∀ i : Fin k, (X i : MvPolynomial (Fin k) R) ^ f i =
      monomial (Finsupp.single i (f i)) (1 : R) := by
    intro i
    rw [X_pow_eq_monomial]
  simp_rw [h1]
  rw [prod_monomial_one]
  refine congrArg (fun d => monomial d (1 : R)) ?_
  ext j
  have hsymm : (Finsupp.equivFunOnFinite.symm f) j = f j :=
    congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply f) j
  rw [hsymm]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma totalDegree_vandermonde_X_le {k : ℕ} {R : Type*} [CommRing R] :
    ((Matrix.vandermonde (fun i : Fin k => (X i : MvPolynomial (Fin k) R))).det).totalDegree ≤
      ∑ i : Fin k, (i : ℕ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans ?_
  simp only [Finset.sup_le_iff, mem_univ, forall_true_left]
  intro σ
  have hprod :
      (∏ i : Fin k, (Matrix.vandermonde (fun i : Fin k =>
          (X i : MvPolynomial (Fin k) R))).transpose (σ i) i) =
        monomial (Finsupp.equivFunOnFinite.symm (fun i => (σ i : ℕ))) 1 := by
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
    exact prod_X_pow_eq_monomial (fun i => (σ i : ℕ))
  rw [hprod, Units.smul_def, zsmul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have hdeg0 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) R).totalDegree = 0 := by
    rw [← map_intCast (C : R →+* MvPolynomial (Fin k) R)]
    exact totalDegree_C _
  rw [hdeg0, zero_add]
  refine (totalDegree_monomial_le _ 1).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hsymm : ∀ i : Fin k,
      (Finsupp.equivFunOnFinite.symm (fun i : Fin k => (σ i : ℕ))) i = (σ i : ℕ) := fun i =>
    congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i : Fin k => (σ i : ℕ))) i
  simp_rw [hsymm]
  exact (Equiv.sum_comp σ (fun i : Fin k => (i : ℕ))).le

private lemma coeff_vandermonde_mul_sum_X_pow {p k d : ℕ} [Fact p.Prime]
    (t : Fin k →₀ ℕ) (ht : t.sum (fun _ e => e) = d + ∑ i : Fin k, (i : ℕ)) :
    (∏ i : Fin k, ((t i).factorial : ZMod p)) *
      ((Matrix.vandermonde (fun i : Fin k => (X i : MvPolynomial (Fin k) (ZMod p)))).det *
        (∑ i : Fin k, (X i : MvPolynomial (Fin k) (ZMod p))) ^ d).coeff t =
    ((d.factorial : ℕ) : ZMod p) *
      (Matrix.vandermonde (fun i : Fin k => (t i : ZMod p))).det := by
  set sX : MvPolynomial (Fin k) (ZMod p) := ∑ i : Fin k, X i
  -- Rewrite LHS determinant via transpose so powers match `X i ^ (σ i)`
  rw [← Matrix.det_transpose (Matrix.vandermonde (fun i : Fin k =>
      (X i : MvPolynomial (Fin k) (ZMod p)))),
    Matrix.det_apply, Finset.sum_mul, coeff_sum, Finset.mul_sum]
  -- Rewrite RHS Vandermonde via falling factorials `descPochhammer` and transpose
  have hdet_eq :
      (Matrix.vandermonde (fun i : Fin k => (t i : ZMod p))).det =
        (Matrix.of (fun i j : Fin k =>
          (descPochhammer (ZMod p) (j : ℕ)).eval (t i : ZMod p))).det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i => (t i : ZMod p))
      (fun j => descPochhammer (ZMod p) (j : ℕ))
      (fun j => descPochhammer_natDegree (ZMod p) (j : ℕ))
      (fun j => monic_descPochhammer (ZMod p) (j : ℕ))
  rw [hdet_eq, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set mσ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (σ i : ℕ))
  have hmσ_apply : ∀ i : Fin k, mσ i = (σ i : ℕ) := fun i =>
    congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i : Fin k => (σ i : ℕ))) i
  have hprod :
      (∏ i : Fin k, (Matrix.vandermonde (fun i : Fin k =>
          (X i : MvPolynomial (Fin k) (ZMod p)))).transpose (σ i) i) =
        monomial mσ 1 := by
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
    exact prod_X_pow_eq_monomial (fun i => (σ i : ℕ))
  rw [hprod, Units.smul_def, Units.smul_def, smul_mul_assoc]
  have hcoeff_zsmul :
      ((Equiv.Perm.sign σ : ℤ) • (monomial mσ (1 : ZMod p) * sX ^ d)).coeff t =
        (Equiv.Perm.sign σ : ℤ) • (monomial mσ (1 : ZMod p) * sX ^ d).coeff t :=
    map_zsmul (lcoeff (ZMod p) t) (Equiv.Perm.sign σ : ℤ) (monomial mσ 1 * sX ^ d)
  rw [hcoeff_zsmul, mul_smul_comm, mul_smul_comm]
  congr 1
  -- Extract coefficient of `monomial mσ 1 * sX ^ d`
  have hcoeff_mon :
      (monomial mσ (1 : ZMod p) * sX ^ d).coeff t =
        if mσ ≤ t then (sX ^ d).coeff (t - mσ) else 0 := by
    rw [coeff_mul]
    by_cases hle : mσ ≤ t
    · rw [ite_eq_left hle]
      rw [Finset.sum_eq_single (mσ, t - mσ)]
      · simp
      · intro x hx hne
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        by_cases h1 : x.1 = mσ
        · exfalso
          apply hne
          ext1
          · exact h1
          · rw [h1, add_comm] at hx
            exact eq_tsub_of_add_eq hx
        · rw [coeff_monomial, ite_eq_right (Ne.symm h1), zero_mul]
      · intro hnot
        exfalso
        apply hnot
        rw [HasAntidiagonal.mem_antidiagonal, add_tsub_cancel_of_le hle]
    · rw [ite_eq_right hle]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : x.1 = mσ
      · exfalso
        apply hle
        rw [← hx, h1]
        exact le_self_add
      · rw [coeff_monomial, ite_eq_right (Ne.symm h1), zero_mul]
  rw [hcoeff_mon]
  -- Evaluate the `descPochhammer` product on RHS
  have hdesc_prod :
      (∏ i : Fin k, (Matrix.of (fun i j : Fin k =>
          (descPochhammer (ZMod p) (j : ℕ)).eval (t i : ZMod p))).transpose (σ i) i) =
        ∏ i : Fin k, (((t i).descFactorial (σ i : ℕ) : ℕ) : ZMod p) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact descPochhammer_eval_eq_descFactorial (ZMod p) (t i) (σ i : ℕ)
  rw [hdesc_prod]
  by_cases hle : mσ ≤ t
  · rw [ite_eq_left hle, coeff_sum_X_pow_of_fintype]
    have hsum_sub : (t - mσ).sum (fun _ e => e) = d := by
      have htsum : t.sum (fun _ e => e) = ∑ i : Fin k, t i :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      have hmsum : mσ.sum (fun _ e => e) = ∑ i : Fin k, (i : ℕ) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp_rw [hmσ_apply]
        exact Equiv.sum_comp σ (fun i : Fin k => (i : ℕ))
      have hadd : (t - mσ).sum (fun _ e => e) + mσ.sum (fun _ e => e) =
          t.sum (fun _ e => e) := by
        rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          tsub_add_cancel_of_le hle]
      omega
    rw [ite_eq_left hsum_sub]
    -- Lift identity to `ℕ` and cast to `ZMod p`
    suffices hnat :
        (∏ i : Fin k, (t i).factorial) * (t - mσ).multinomial =
          d.factorial * ∏ i : Fin k, (t i).descFactorial (σ i : ℕ) by
      have hcast := congrArg (fun m : ℕ => (m : ZMod p)) hnat
      simpa [Nat.cast_mul, Nat.cast_prod] using hcast
    have hfac : ∀ i : Fin k, (t i).factorial =
        (t i).descFactorial (σ i : ℕ) * (t i - (σ i : ℕ)).factorial := fun i =>
      (Nat.factorial_mul_descFactorial (hmσ_apply i ▸ hle i)).symm.trans (Nat.mul_comm _ _)
    have hmult_spec :
        (∏ i : Fin k, (t i - (σ i : ℕ)).factorial) * (t - mσ).multinomial = d.factorial := by
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      have hspec := Nat.multinomial_spec Finset.univ (fun i : Fin k => (t - mσ) i)
      have hsub_val : ∀ i : Fin k, (t - mσ) i = t i - (σ i : ℕ) := fun i => by
        simp [hmσ_apply]
      simp_rw [hsub_val] at hspec
      have hsum_eq : ∑ i : Fin k, (t i - (σ i : ℕ)) = d := by
        have := hsum_sub
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        simpa [hmσ_apply] using this
      rw [hsum_eq] at hspec
      exact hspec
    calc
      (∏ i : Fin k, (t i).factorial) * (t - mσ).multinomial
        = (∏ i : Fin k, ((t i).descFactorial (σ i : ℕ) * (t i - (σ i : ℕ)).factorial)) *
            (t - mσ).multinomial := by
              congr 1
              exact Finset.prod_congr rfl fun i _ => hfac i
      _ = (∏ i : Fin k, (t i).descFactorial (σ i : ℕ)) *
            ((∏ i : Fin k, (t i - (σ i : ℕ)).factorial) * (t - mσ).multinomial) := by
              rw [Finset.prod_mul_distrib, mul_assoc]
      _ = (∏ i : Fin k, (t i).descFactorial (σ i : ℕ)) * d.factorial := by
              rw [hmult_spec]
      _ = d.factorial * ∏ i : Fin k, (t i).descFactorial (σ i : ℕ) := mul_comm _ _
  · rw [ite_eq_right hle, mul_zero]
    have hex : ∃ i : Fin k, t i < (σ i : ℕ) := by
      by_contra hall
      push Not at hall
      exact hle (fun i => hmσ_apply i ▸ hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∏ i : Fin k, (((t i).descFactorial (σ i : ℕ) : ℕ) : ZMod p) = 0 := by
      refine Finset.prod_eq_zero (mem_univ i₀) ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero]
    rw [hzero, mul_zero]

end Helpers

/-- Alon–Nathanson–Ruzsa / Dias da Silva–Hamidoune subset-sum coverage theorem in `ZMod p`:
any `A ⊆ ZMod p` with `4 * p - 3 ≤ A.card ^ 2` has `A.subsetSum = Finset.univ`. -/
theorem zmod_subsetSum_eq_univ_of_sq_card {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (hA : 4 * p - 3 ≤ A.card ^ 2) :
    A.subsetSum = Finset.univ := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Handle the trivial case `A.card = p`
  have hle_p : A.card ≤ p := by
    calc A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
      _ = p := ZMod.card p
  rcases hle_p.eq_or_lt with hfull | hn_lt_p
  · have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (hfull.trans (ZMod.card p).symm)
    ext x
    simp only [mem_univ, iff_true]
    exact Finset.subset_subsetSum (hAuniv ▸ mem_univ x)
  set n := A.card with hn_def
  set k := n / 2 with hk_def
  have hkn : p - 1 ≤ k * (n - k) := by
    have h4 : 4 * (k * (n - k)) + 1 ≥ n ^ 2 := by
      have hdiv : n = 2 * k + n % 2 := (Nat.div_add_mod n 2).symm
      have hsub : n - k = k + n % 2 := by omega
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hmod with h0 | h1 <;> nlinarith
    omega
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, zero_mul] at hkn
    omega
  -- Consider the `k`-fold restricted sumset `S ⊆ A.subsetSum`
  set S : Finset (ZMod p) := (A.powersetCard k).image (fun B => B.sum id)
  have hS_sub : S ⊆ A.subsetSum := by
    intro x hx
    rcases mem_image.mp hx with ⟨B, hB, rfl⟩
    exact Finset.mem_subsetSum_iff.mpr ⟨B, (mem_powersetCard.mp hB).1, rfl⟩
  suffices hS_univ : S = Finset.univ by
    exact Finset.eq_univ_iff_forall.mpr fun x => hS_sub (hS_univ ▸ mem_univ x)
  by_contra hS_ne
  have hS_lt_p : S.card < p := by
    have hlt : S.card < Fintype.card (ZMod p) :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS_ne)
    rwa [ZMod.card p] at hlt
  have hS_le : S.card ≤ p - 1 := by omega
  -- Construct strictly increasing multi-index `t : Fin k →₀ ℕ` with `∑ t i = (p - 1) + ∑ i`
  set q := (p - 1) / k
  set r := (p - 1) % k
  have hr_lt : r < k := Nat.mod_lt _ hk_pos
  have hqr : k * q + r = p - 1 := Nat.div_add_mod (p - 1) k
  set tFun : Fin k → ℕ := fun i => (i : ℕ) + q + if k - r ≤ (i : ℕ) then 1 else 0
  set t : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm tFun
  have ht_apply : ∀ i : Fin k, t i = tFun i := fun i =>
    congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply tFun) i
  have ht_lt_n : ∀ i : Fin k, t i < n := by
    intro i
    rw [ht_apply i]
    simp only [tFun]
    by_cases hr0 : r = 0
    · have hq_le : q ≤ n - k := by
        have : k * q ≤ k * (n - k) := by omega
        exact Nat.le_of_mul_le_mul_left this hk_pos
      have hnot : ¬ (k - r ≤ (i : ℕ)) := by omega
      rw [ite_eq_right hnot]
      omega
    · have hq_lt : q < n - k := by
        by_contra hge
        have : k * (n - k) ≤ k * q := Nat.mul_le_mul_left k (by omega)
        omega
      split_ifs <;> omega
  have ht_strict : StrictMono tFun := by
    intro i j hij
    simp only [tFun]
    have hlt : (i : ℕ) < (j : ℕ) := hij
    split_ifs <;> omega
  have ht_sum : t.sum (fun _ e => e) = (p - 1) + ∑ i : Fin k, (i : ℕ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp_rw [ht_apply]
    simp only [tFun]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_q : (∑ _i : Fin k, q) = k * q := by simp
    have hsum_ite : (∑ i : Fin k, if k - r ≤ (i : ℕ) then 1 else 0) = r := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin k => k - r ≤ (i : ℕ))).card = r := by
        have himg : (Finset.univ.filter (fun i : Fin k => k - r ≤ (i : ℕ))).image
            (fun i : Fin k => (i : ℕ)) = Finset.Ico (k - r) k := by
          ext m
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hi, i.isLt⟩
          · rintro ⟨hm1, hm2⟩
            exact ⟨⟨m, hm2⟩, hm1, rfl⟩
        have hinj : Set.InjOn (fun i : Fin k => (i : ℕ))
            (Finset.univ.filter (fun i : Fin k => k - r ≤ (i : ℕ)) : Set (Fin k)) :=
          fun _ _ _ _ h => Fin.ext h
        rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
        omega
      simpa using hcard
    rw [hsum_q, hsum_ite]
    omega
  -- Define the Nullstellensatz polynomial `P`
  set sX : MvPolynomial (Fin k) (ZMod p) := ∑ i : Fin k, X i
  set V : MvPolynomial (Fin k) (ZMod p) :=
    (Matrix.vandermonde (fun i : Fin k => (X i : MvPolynomial (Fin k) (ZMod p)))).det
  set P : MvPolynomial (Fin k) (ZMod p) :=
    V * sX ^ (p - 1 - S.card) * ∏ c ∈ S, (sX - C c)
  -- Step 1: `P.coeff t = (V * sX ^ (p - 1)).coeff t`
  have hcoeff_P : P.coeff t = (V * sX ^ (p - 1)).coeff t := by
    have hdiff :
        P - V * sX ^ (p - 1) =
          (V * sX ^ (p - 1 - S.card)) * ((∏ c ∈ S, (sX - C c)) - sX ^ S.card) := by
      have hpow : sX ^ (p - 1) = sX ^ (p - 1 - S.card) * sX ^ S.card := by
        rw [← pow_add, Nat.sub_add_cancel hS_le]
      rw [hpow]
      ring
    suffices h0 : (P - V * sX ^ (p - 1)).coeff t = 0 by
      rw [coeff_sub] at h0
      exact sub_eq_zero.mp h0
    rw [hdiff, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have hdeg_left :
        (V * sX ^ (p - 1 - S.card)).totalDegree ≤
          (∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) := by
      calc
        (V * sX ^ (p - 1 - S.card)).totalDegree
          ≤ V.totalDegree + (sX ^ (p - 1 - S.card)).totalDegree := totalDegree_mul _ _
        _ ≤ (∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) * sX.totalDegree :=
            add_le_add totalDegree_vandermonde_X_le (totalDegree_pow _ _)
        _ ≤ (∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) * 1 :=
            add_le_add le_rfl (Nat.mul_le_mul_left _ totalDegree_sum_X_le)
        _ = (∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) := by rw [mul_one]
    by_cases hx1 : (∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) < x.1.sum (fun _ e => e)
    · rw [coeff_eq_zero_of_totalDegree_lt (hdeg_left.trans_lt hx1), zero_mul]
    · have hx2 : S.card ≤ x.2.sum (fun _ e => e) := by
        have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) =
            t.sum (fun _ e => e) := by
          rw [← hx, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        omega
      rw [coeff_prod_sum_X_sub_C_eq_pow S x.2 hx2, mul_zero]
  -- Step 2: `P.coeff t ≠ 0`
  have hcoeff_ne : P.coeff t ≠ 0 := by
    rw [hcoeff_P]
    intro hzero
    have hmul := coeff_vandermonde_mul_sum_X_pow (p := p) (d := p - 1) t ht_sum
    rw [hzero, mul_zero] at hmul
    have hfac_ne : (((p - 1).factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
      omega
    have hvand_ne : (Matrix.vandermonde (fun i : Fin k => (t i : ZMod p))).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro i j hij
      have hne_val : tFun i = tFun j := by
        rw [← ht_apply i, ← ht_apply j]
        have hmod := (ZMod.natCast_eq_natCast_iff' (t i) (t j) p).mp hij
        have hti_lt : t i < p := (ht_lt_n i).trans hn_lt_p
        have htj_lt : t j < p := (ht_lt_n j).trans hn_lt_p
        rw [Nat.mod_eq_of_lt hti_lt, Nat.mod_eq_of_lt htj_lt] at hmod
        exact hmod
      exact ht_strict.injective hne_val
    exact mul_ne_zero hfac_ne hvand_ne hmul.symm
  -- Step 3: `P.totalDegree = t.degree`
  have hdeg_P_le : P.totalDegree ≤ t.sum (fun _ e => e) := by
    have hsX_le : sX.totalDegree ≤ 1 := totalDegree_sum_X_le
    calc
      P.totalDegree
        ≤ (V * sX ^ (p - 1 - S.card)).totalDegree +
            (∏ c ∈ S, (sX - C c)).totalDegree := totalDegree_mul _ _
      _ ≤ (V.totalDegree + (sX ^ (p - 1 - S.card)).totalDegree) + S.card :=
          add_le_add (totalDegree_mul _ _) (totalDegree_prod_sum_X_sub_C_le S)
      _ ≤ ((∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) * sX.totalDegree) + S.card :=
          add_le_add (add_le_add totalDegree_vandermonde_X_le (totalDegree_pow _ _)) le_rfl
      _ ≤ ((∑ i : Fin k, (i : ℕ)) + (p - 1 - S.card) * 1) + S.card :=
          add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ hsX_le)) le_rfl
      _ = t.sum (fun _ e => e) := by omega
  have hdeg_P_eq : P.totalDegree = t.degree := by
    refine le_antisymm ?_ ?_
    · exact hdeg_P_le
    · exact le_totalDegree (mem_support_iff.mpr hcoeff_ne)
  -- Step 4: Apply Combinatorial Nullstellensatz
  obtain ⟨s, hsA, hsP⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero P t hcoeff_ne hdeg_P_eq
      (fun _ => A) ht_lt_n
  -- `eval s P ≠ 0` implies `eval s V ≠ 0` and `eval s (∏ c ∈ S, (sX - C c)) ≠ 0`
  have hsP_mul :
      eval s V * eval s (sX ^ (p - 1 - S.card)) * eval s (∏ c ∈ S, (sX - C c)) ≠ 0 := by
    simpa [P, map_mul] using hsP
  have hsV_ne : eval s V ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hsP_mul)
  have hsS_ne : eval s (∏ c ∈ S, (sX - C c)) ≠ 0 := right_ne_zero_of_mul hsP_mul
  -- `eval s V ≠ 0` gives injectivity of `s`
  have hs_inj : Function.Injective s := by
    have hVeval : eval s V = (Matrix.vandermonde s).det := by
      simp only [V, RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [hVeval] at hsV_ne
    exact Matrix.det_vandermonde_ne_zero_iff.mp hsV_ne
  -- Hence `univ.image s ∈ A.powersetCard k`, so `∑ i, s i ∈ S`, contradicting `hsS_ne`
  have hmemS : (∑ i : Fin k, s i) ∈ S := by
    refine mem_image.mpr ⟨Finset.univ.image s, ?_, ?_⟩
    · refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases mem_image.mp hx with ⟨i, _, rfl⟩
        exact hsA i
      · rw [Finset.card_image_of_injective _ hs_inj, Finset.card_fin]
    · rw [Finset.sum_image (fun i _ j _ h => hs_inj h)]
      rfl
  apply hsS_ne
  rw [map_prod]
  refine Finset.prod_eq_zero hmemS ?_
  rw [map_sub, eval_C]
  simp only [sX, map_sum, eval_X, sub_self]

/-- Inverse-interval subset-sum coverage in `ZMod p` for all primes `p ≥ 3`:
for `1 ≤ a ≤ b < p` meeting the size threshold (including `p = 3, 5`), every residue
`r : ZMod p` is a sum of distinct inverses `m⁻¹ mod p` with `m ∈ Finset.Icc a b`. -/
theorem zmod_inv_Icc_subsetSum_eq_univ {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (a b : ℕ) (ha : 1 ≤ a) (hb : b < p)
    (hcard : (p = 3 ∧ 2 ≤ b + 1 - a) ∨ (p = 5 ∧ 4 ≤ b + 1 - a) ∨
             (7 ≤ p ∧ 4 * p - 3 ≤ (b + 1 - a) ^ 2)) :
    ∀ r : ZMod p, ∃ S ⊆ Finset.Icc a b, ∑ m ∈ S, ((m : ZMod p)⁻¹) = r := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hcard with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨hp7, hsq⟩
  · -- Case `p = 3`: `a = 1, b = 2`
    have ha1 : a = 1 := by omega
    have hb2 : b = 2 := by omega
    subst ha1 hb2
    intro r
    fin_cases r
    · exact ⟨∅, empty_subset _, by rfl⟩
    · refine ⟨{1}, by decide, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_one, inv_one]
      rfl
    · refine ⟨{2}, by decide, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_ofNat]
      exact inv_eq_of_mul_eq_one_right (by rfl)
  · -- Case `p = 5`: `a = 1, b = 4`
    have ha1 : a = 1 := by omega
    have hb4 : b = 4 := by omega
    subst ha1 hb4
    intro r
    fin_cases r
    · exact ⟨∅, empty_subset _, by rfl⟩
    · refine ⟨{1}, by decide, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_one, inv_one]
      rfl
    · refine ⟨{3}, by decide, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_ofNat]
      exact inv_eq_of_mul_eq_one_right (by rfl)
    · refine ⟨{2}, by decide, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_ofNat]
      exact inv_eq_of_mul_eq_one_right (by rfl)
    · refine ⟨{4}, by decide, ?_⟩
      simp only [Finset.sum_singleton, Nat.cast_ofNat]
      exact inv_eq_of_mul_eq_one_right (by rfl)
  · -- Case `p ≥ 7`: apply `zmod_subsetSum_eq_univ_of_sq_card`
    classical
    let f : ℕ → ZMod p := fun m => (m : ZMod p)⁻¹
    have hinj : Set.InjOn f (Finset.Icc a b : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
      have hcast : (x : ZMod p) = (y : ZMod p) := inv_injective hxy
      have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp hcast
      have hxlt : x < p := hx.2.trans_lt hb
      have hylt : y < p := hy.2.trans_lt hb
      rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod
      exact hmod
    set A : Finset (ZMod p) := (Finset.Icc a b).image f
    have hAcard : A.card = b + 1 - a := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    have hAuniv : A.subsetSum = Finset.univ :=
      zmod_subsetSum_eq_univ_of_sq_card A (hAcard.symm ▸ hsq)
    intro r
    have hr : r ∈ A.subsetSum := hAuniv ▸ mem_univ r
    obtain ⟨T, hTA, hTsum⟩ := Finset.mem_subsetSum_iff.mp hr
    obtain ⟨S, hSsub, rfl⟩ := Finset.subset_image_iff.mp hTA
    refine ⟨S, hSsub, ?_⟩
    rw [← hTsum, Finset.sum_image (hinj.mono (by exact_mod_cast hSsub))]

end Erdos308Ws53Olson
