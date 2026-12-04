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

/-!
# Hyperplane Roth's Lemma and Hyperplane Finiteness (Step 8 of Theorem 7.1)

This module proves:
1. `hyperplane_roth_lemma`: the product-of-rational-hyperplanes extension of Roth's lemma
   with zero dependence on affine-grid size, proved directly from `Erdos1062.roth_lemma` via
   minimum total degree extraction in the complementary coordinates `Z`.
2. `hyperplane_finiteness`: for any three-place linear-form system with negative exponent sum,
   all hyperplanes spanned by `(n - 1)` linearly independent integer solutions belong to a
   finite family of proper subspaces.
-/

@[expose] public section


open scoped BigOperators
open Erdos1062

namespace Erdos1062Hyperplane

section HyperplaneRoth

/-- Given a primitive integer vector `w : Fin n → ℤ` (`n ≥ 2`) whose maximum coordinate
magnitude `M = |w i₀| > 1`, there exists `j₀ ≠ i₀` such that the rational ratio
`β = -w j₀ / w i₀` satisfies `log M / (n - 1) ≤ ratLogHeight β`. -/
lemma exists_large_ratio_coord {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℤ)
    (hprim : Finset.univ.gcd (fun i => (w i).natAbs) = 1)
    (i₀ : Fin n) (hi₀_max : (w i₀).natAbs = Finset.univ.sup (fun i => (w i).natAbs))
    (hM1 : 1 < (w i₀).natAbs) :
    ∃ j₀ : Fin n, j₀ ≠ i₀ ∧
      Real.log ((w i₀).natAbs : ℝ) / ((n : ℝ) - 1) ≤
        ratLogHeight (-(w j₀ : ℚ) / (w i₀ : ℚ)) := by
  classical
  set M : ℕ := (w i₀).natAbs
  have hM_pos : 0 < M := by omega
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hS_card : S.card = n - 1 := by
    simp [S]
  have hS_pos : 0 < S.card := by omega
  let q : Fin n → ℕ := fun j => M / Nat.gcd M (w j).natAbs
  have hq_pos : ∀ j, 0 < q j := fun j =>
    Nat.div_pos (Nat.gcd_le_left (w j).natAbs hM_pos) (Nat.gcd_pos_of_pos_left _ hM_pos)
  have hM_dvd : M ∣ ∏ j ∈ S, q j := by
    have hprod_ne : (∏ j ∈ S, q j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (hq_pos j).ne'
    rw [← Nat.factorization_le_iff_dvd hM_pos.ne' hprod_ne]
    intro p
    by_cases hp : p.Prime
    · have hex : ∃ j : Fin n, ¬ p ∣ (w j).natAbs := by
        by_contra hall
        push Not at hall
        have hdvd_gcd : p ∣ Finset.univ.gcd (fun i => (w i).natAbs) :=
          Finset.dvd_gcd fun i _ => hall i
        rw [hprim] at hdvd_gcd
        exact hp.not_dvd_one hdvd_gcd
      rcases hex with ⟨j, hj⟩
      by_cases hji : j = i₀
      · subst hji
        have h0 : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hj
        rw [h0]
        exact Nat.zero_le _
      · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hgcd_ndvd : ¬ p ∣ Nat.gcd M (w j).natAbs := fun h =>
          hj (h.trans (Nat.gcd_dvd_right M (w j).natAbs))
        have hgcd_pos : 0 < Nat.gcd M (w j).natAbs := Nat.gcd_pos_of_pos_left _ hM_pos
        have hmul : q j * Nat.gcd M (w j).natAbs = M :=
          Nat.div_mul_cancel (Nat.gcd_dvd_left M (w j).natAbs)
        have hfq : (q j).factorization p = M.factorization p := by
          have h1 := congrArg (fun k => k.factorization p) hmul
          rw [Nat.factorization_mul (hq_pos j).ne' hgcd_pos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hgcd_ndvd, add_zero] at h1
          exact h1
        have hqj_dvd : q j ∣ ∏ k ∈ S, q k := Finset.dvd_prod_of_mem q hjS
        rw [← hfq]
        exact (Nat.factorization_le_iff_dvd (hq_pos j).ne' hprod_ne).mpr hqj_dvd p
    · rw [Nat.factorization_eq_zero_of_not_prime M hp]
      exact Nat.zero_le _
  have hM_le_prod : M ≤ ∏ j ∈ S, q j :=
    Nat.le_of_dvd (Finset.prod_pos fun j _ => hq_pos j) hM_dvd
  have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
  obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_max_image S q hS_ne
  have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀S).1
  have hM_le_pow : M ≤ (q j₀) ^ (n - 1) := by
    calc M ≤ ∏ j ∈ S, q j := hM_le_prod
      _ ≤ ∏ _j ∈ S, q j₀ := Finset.prod_le_prod fun j hj => hj₀_max j hj
      _ = (q j₀) ^ S.card := Finset.prod_const _
      _ = (q j₀) ^ (n - 1) := by rw [hS_card]
  have hden_eq : (-(w j₀ : ℚ) / (w i₀ : ℚ)).den = q j₀ := by
    have hwi0 : (w i₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hM_pos.ne')
    set g := Nat.gcd M (w j₀).natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hM_pos
    have hdiv_M : (q j₀ : ℤ) * (g : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left M (w j₀).natAbs)
    have hcop : ((w j₀).natAbs / g).Coprime (q j₀) :=
      (Nat.coprime_div_gcd_div_gcd (m := M) (n := (w j₀).natAbs) hg_pos).symm
    have hden_div : (-(w j₀ : ℚ) / (w i₀ : ℚ)) =
        ((-(w j₀) / (g : ℤ) : ℤ) : ℚ) / ((w i₀ / (g : ℤ) : ℤ) : ℚ) := by
      have hg_dvd_i : (g : ℤ) ∣ w i₀ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_left M (w j₀).natAbs
      have hg_dvd_j : (g : ℤ) ∣ -(w j₀) := by
        rw [dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_right M (w j₀).natAbs
      have hg0 : ((g : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have h1 : ((-(w j₀) / (g : ℤ) : ℤ) : ℚ) * ((g : ℤ) : ℚ) = -(w j₀ : ℚ) := by
        have := Int.ediv_mul_cancel hg_dvd_j
        exact_mod_cast this
      have h2 : ((w i₀ / (g : ℤ) : ℤ) : ℚ) * ((g : ℤ) : ℚ) = (w i₀ : ℚ) := by
        have := Int.ediv_mul_cancel hg_dvd_i
        exact_mod_cast this
      have hwdiv_ne : ((w i₀ / (g : ℤ) : ℤ) : ℚ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        exact hwi0 h2.symm
      field_simp [hwi0, hwdiv_ne]
      rw [← neg_mul, ← h2]
      rw [mul_assoc ((w i₀ / (g : ℤ) : ℤ) : ℚ) ((g : ℤ) : ℚ) _,
        mul_comm ((g : ℤ) : ℚ) _, ← mul_assoc,
        mul_assoc ((w i₀ / (g : ℤ) : ℤ) : ℚ) _ _, h1]
      ring
    have hnatAbs_div_i : (w i₀ / (g : ℤ)).natAbs = q j₀ := by
      have hg_dvd_i : (g : ℤ) ∣ w i₀ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_left M (w j₀).natAbs
      have hmul := Int.ediv_mul_cancel hg_dvd_i
      have hna := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
      have hna2 : q j₀ * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M (w j₀).natAbs)
      exact Nat.eq_of_mul_eq_mul_right hg_pos (hna.trans hna2.symm)
    have hnatAbs_div_j : (-(w j₀) / (g : ℤ)).natAbs = (w j₀).natAbs / g := by
      have hg_dvd_j : (g : ℤ) ∣ -(w j₀) := by
        rw [dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_right M (w j₀).natAbs
      have hmul := Int.ediv_mul_cancel hg_dvd_j
      have hna := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at hna
      have hna2 : ((w j₀).natAbs / g) * g = (w j₀).natAbs :=
        Nat.div_mul_cancel (Nat.gcd_dvd_right M (w j₀).natAbs)
      exact Nat.eq_of_mul_eq_mul_right hg_pos (hna.trans hna2.symm)
    have hden_cop : ∀ (a : ℤ) (b : ℕ),
        0 < b → a.natAbs.Coprime b → ((a : ℚ) / (b : ℚ)).den = b := by
      intro a b hb hcop_ab
      set r : ℚ := (a : ℚ) / (b : ℚ)
      have hmul : r.num * (b : ℤ) = a * (r.den : ℤ) := by
        have hq : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) := by
          have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
          calc (r.num : ℚ) * (b : ℚ)
              = (r * (r.den : ℚ)) * (b : ℚ) := by rw [Rat.mul_den_eq_num]
            _ = (r * (b : ℚ)) * (r.den : ℚ) := by ring
            _ = (a : ℚ) * (r.den : ℚ) := by rw [div_mul_cancel₀ _ hb0]
        exact_mod_cast hq
      have h1 : b ∣ r.den := by
        have hd : (b : ℤ) ∣ a * (r.den : ℤ) := ⟨r.num, by linarith⟩
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd
        exact hcop_ab.symm.dvd_of_dvd_mul_left hd
      have h2 : r.den ∣ b := by
        have hd : (r.den : ℤ) ∣ r.num * (b : ℤ) := ⟨a, by linarith⟩
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd
        exact r.reduced.symm.dvd_of_dvd_mul_left hd
      exact Nat.dvd_antisymm h2 h1
    rw [hden_div]
    rcases Int.natAbs_eq (w i₀ / (g : ℤ)) with hpos_i | hneg_i
    · rw [hpos_i, hnatAbs_div_i]
      have hcop' : (-(w j₀) / (g : ℤ)).natAbs.Coprime (q j₀) := by rwa [hnatAbs_div_j]
      rw [Int.cast_natCast]
      exact hden_cop _ _ (hq_pos j₀) hcop'
    · rw [hneg_i, hnatAbs_div_i]
      have hcop' : (-(-(w j₀) / (g : ℤ))).natAbs.Coprime (q j₀) := by
        rw [Int.natAbs_neg, hnatAbs_div_j]
        exact hcop
      have hneg_div : ((-(w j₀) / (g : ℤ) : ℤ) : ℚ) / ((-(q j₀ : ℤ) : ℤ) : ℚ) =
          ((-(-(w j₀) / (g : ℤ)) : ℤ) : ℚ) / ((q j₀ : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hneg_div]
      exact hden_cop _ _ (hq_pos j₀) hcop'
  refine ⟨j₀, hj₀_ne, ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hn1_pos]
  have hlog_le : Real.log (M : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * Real.log (q j₀ : ℝ) := by
    have h1 : (M : ℝ) ≤ (q j₀ : ℝ) ^ (n - 1) := by exact_mod_cast hM_le_pow
    have h2 := Real.log_le_log (by exact_mod_cast hM_pos) h1
    rwa [Real.log_pow] at h2
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_n1] at hlog_le
  have hrat_ge : Real.log (q j₀ : ℝ) ≤ ratLogHeight (-(w j₀ : ℚ) / (w i₀ : ℚ)) := by
    unfold ratLogHeight
    rw [hden_eq]
    exact Real.log_le_log (by exact_mod_cast hq_pos j₀) (by exact_mod_cast le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_left hrat_ge hn1_pos.le]

/-- Helper: a nonzero polynomial in `MvPolynomial σ ℚ` has a rational nonvanishing point
when `σ` is finite. -/
lemma exists_eval_ne_zero_rat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℚ) (hP : P ≠ 0) :
    ∃ z : σ → ℚ, MvPolynomial.eval z P ≠ 0 := by
  let D : σ → ℕ := fun s => P.degreeOf s
  let S : σ → Finset ℚ := fun s => (Finset.range (D s + 1)).image (Nat.cast : ℕ → ℚ)
  have hS : ∀ s, D s < (S s).card := by
    intro s
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self (D s)
  obtain ⟨z, _, hz⟩ := mvPolynomial_exists_eval_ne_zero_grid P hP D (fun _ => le_rfl) S hS
  exact ⟨z, hz⟩

/-- Pure `i₀`-coordinate Hasse derivative index on `Fin m × Fin n`. -/
def pureIndex {m n : ℕ} (i₀ : Fin m → Fin n) (j : Fin m → ℕ) : Fin m × Fin n → ℕ :=
  fun p => if p.2 = i₀ p.1 then j p.1 else 0

/-- **Product-of-Rational-Hyperplanes Roth's Lemma** (Step 6+8 bridge):
For a nonzero multihomogeneous integer polynomial `P` of multidegree `r`, and `m` rational
hyperplanes `H_h = {x : w_h · x = 0}` with large ratios `β_h = -w_{h, j₀ h} / w_{h, i₀ h}`,
there exists a pure `i₀`-coordinate Hasse derivative `j` of weighted order `≤ 2 m η` such
that `mvHasseDeriv (pureIndex i₀ j) P` does NOT vanish identically on `H_0 × ... × H_{m-1}`.
Crucially, there is NO `log B` term in `hH`. -/
theorem hyperplane_roth_lemma {m n : ℕ} (hm : 0 < m)
    (P : MvPolynomial (Fin m × Fin n) ℤ) (hP : P ≠ 0)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h) (hHom : IsMultiHomogeneous r P)
    (w : Fin m → Fin n → ℤ) (i₀ j₀ : Fin m → Fin n)
    (hij : ∀ h, j₀ h ≠ i₀ h) (hw_nz : ∀ h, w h (i₀ h) ≠ 0)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hr_dec : ∀ h : Fin (m - 1),
      (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ))
    (hH : ∀ h, Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm⟩ : ℝ) ≤
      η ^ (2 ^ (m - 1)) * (r h : ℝ) *
        ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ))) :
    ∃ j : Fin m → ℕ,
      (∑ h : Fin m, (j h : ℝ) / (r h : ℝ)) ≤ 2 * (m : ℝ) * η ∧
      ∃ x : Fin m → Fin n → ℚ,
        (∀ h : Fin m, ∑ i : Fin n, (w h i : ℚ) * x h i = 0) ∧
        MvPolynomial.aeval (fun p : Fin m × Fin n => x p.1 p.2)
          (mvHasseDeriv (pureIndex i₀ j) P) ≠ 0 := by
  classical
  let ZIdx := { p : Fin m × Fin n // p.2 ≠ i₀ p.1 ∧ p.2 ≠ j₀ p.1 }
  let β : Fin m → ℚ := fun h => -(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)
  -- Dehomogenize block h by setting X(h, j₀ h) = 1, X(h, i₀ h) = t_h, other X(h, k) = Z_{h, k}.
  let dehomVar : Fin m × Fin n → MvPolynomial (Fin m ⊕ ZIdx) ℤ := fun p =>
    if h1 : p.2 = i₀ p.1 then MvPolynomial.X (Sum.inl p.1)
    else if h2 : p.2 = j₀ p.1 then 1
    else MvPolynomial.X (Sum.inr ⟨p, h1, h2⟩)
  let dehom : MvPolynomial (Fin m × Fin n) ℤ →+* MvPolynomial (Fin m ⊕ ZIdx) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C dehomVar
  -- Exponent map on monomials induced by `dehom`.
  let expMap : (Fin m × Fin n →₀ ℕ) → (Fin m ⊕ ZIdx →₀ ℕ) := fun α =>
    Finsupp.equivFunOnFinite.symm (fun s => match s with
      | Sum.inl h => α (h, i₀ h)
      | Sum.inr z => α z.1)
  have hdehom_mon : ∀ α : Fin m × Fin n →₀ ℕ, ∀ c : ℤ,
      dehom (MvPolynomial.monomial α c) = MvPolynomial.monomial (expMap α) c := by
    intro α c
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp_rw [map_pow]
    simp only [dehom, MvPolynomial.eval₂Hom_X']
    rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
    -- Split Fin m × Fin n into three disjoint pieces: i₀, j₀, and ZIdx.
    have hsplit : (∏ p : Fin m × Fin n, dehomVar p ^ α p) =
        (∏ h : Fin m, MvPolynomial.X (Sum.inl h) ^ α (h, i₀ h)) *
        (∏ z : ZIdx, MvPolynomial.X (Sum.inr z) ^ α z.1) := by
      have hsub1 : (∏ p : Fin m × Fin n, dehomVar p ^ α p) =
          (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => p.2 = i₀ p.1),
            dehomVar p ^ α p) *
          (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => p.2 ≠ i₀ p.1),
            dehomVar p ^ α p) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
      rw [hsub1]
      congr 1
      · refine Finset.prod_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p1 hp1 p2 hp2 h12
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact Prod.ext h12 (by rw [hp1, hp2, h12])
        · intro h _
          exact ⟨(h, i₀ h), by simp, rfl⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp' : p = (p.1, i₀ p.1) := Prod.ext rfl hp
          rw [hp']
          simp [dehomVar]
      · have hsub2 :
            (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => p.2 ≠ i₀ p.1),
              dehomVar p ^ α p) =
            (∏ p ∈ (Finset.univ.filter (fun p : Fin m × Fin n => p.2 ≠ i₀ p.1)).filter
              (fun p => p.2 = j₀ p.1), dehomVar p ^ α p) *
            (∏ p ∈ (Finset.univ.filter (fun p : Fin m × Fin n => p.2 ≠ i₀ p.1)).filter
              (fun p => p.2 ≠ j₀ p.1), dehomVar p ^ α p) :=
          (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
        rw [hsub2]
        have hone :
            (∏ p ∈ (Finset.univ.filter (fun p : Fin m × Fin n => p.2 ≠ i₀ p.1)).filter
            (fun p => p.2 = j₀ p.1), dehomVar p ^ α p) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          dsimp only [dehomVar]
          rw [dite_eq_right hp.1, dite_eq_left hp.2, one_pow]
        rw [hone, one_mul]
        refine Finset.prod_bij
          (fun p hp => ⟨p, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p1 _ p2 _ h12
          exact congrArg Subtype.val h12
        · intro z _
          exact ⟨z.1, by simp [z.2.1, z.2.2], Subtype.ext rfl⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          dsimp only [dehomVar]
          rw [dite_eq_right hp.1, dite_eq_right hp.2]
    rw [hsplit]
    rfl
  -- On `P.support`, `expMap` is injective because `P` is multihomogeneous of degree `r`.
  have hexp_inj : Set.InjOn expMap (P.support : Set (Fin m × Fin n →₀ ℕ)) := by
    intro α₁ hα₁ α₂ hα₂ heq
    have h1 := hHom α₁ hα₁
    have h2 := hHom α₂ hα₂
    ext ⟨h, i⟩
    by_cases hi : i = i₀ h
    · subst hi
      have := congrFun (congrArg DFunLike.coe heq) (Sum.inl h)
      simpa [expMap] using this
    · by_cases hj : i = j₀ h
      · subst hj
        have hsum_eq : (∑ k : Fin n, α₁ (h, k)) = ∑ k : Fin n, α₂ (h, k) :=
          (h1 h).trans (h2 h).symm
        have hother : ∀ k ∈ Finset.univ.erase (j₀ h), α₁ (h, k) = α₂ (h, k) := by
          intro k hk
          have hkj : k ≠ j₀ h := (Finset.mem_erase.mp hk).1
          by_cases hki : k = i₀ h
          · subst hki
            have := congrFun (congrArg DFunLike.coe heq) (Sum.inl h)
            simpa [expMap] using this
          · have := congrFun (congrArg DFunLike.coe heq) (Sum.inr ⟨(h, k), hki, hkj⟩)
            simpa [expMap] using this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j₀ h)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (j₀ h))] at hsum_eq
        have hs : (∑ k ∈ Finset.univ.erase (j₀ h), α₁ (h, k)) =
            ∑ k ∈ Finset.univ.erase (j₀ h), α₂ (h, k) :=
          Finset.sum_congr rfl hother
        omega
      · have := congrFun (congrArg DFunLike.coe heq) (Sum.inr ⟨(h, i), hi, hj⟩)
        simpa [expMap] using this
  -- Exact coefficient formula for `dehom P`.
  have hdehom_coeff : ∀ γ : Fin m ⊕ ZIdx →₀ ℕ,
      (dehom P).coeff γ =
        if h : ∃ α ∈ P.support, expMap α = γ then P.coeff h.choose else 0 := by
    intro γ
    conv_lhs => rw [P.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    simp_rw [hdehom_mon, MvPolynomial.coeff_monomial]
    split_ifs with hex
    · set α₀ := hex.choose
      have hα₀_mem : α₀ ∈ P.support := hex.choose_spec.1
      have hα₀_eq : expMap α₀ = γ := hex.choose_spec.2
      rw [Finset.sum_eq_single α₀]
      · rw [ite_eq_left hα₀_eq]
      · intro α hα hne
        rw [ite_eq_right]
        intro heq
        exact hne (hexp_inj hα hα₀_mem (heq.trans hα₀_eq.symm))
      · intro habs; exact absurd hα₀_mem habs
    · refine Finset.sum_eq_zero fun α hα => ?_
      rw [ite_eq_right]
      intro heq
      exact hex ⟨α, hα, heq⟩
  -- For any Z-monomial `μ`, extract the `t`-slice `slice μ : MvPolynomial (Fin m) ℤ`.
  let combExp : (Fin m →₀ ℕ) → (ZIdx →₀ ℕ) → (Fin m ⊕ ZIdx →₀ ℕ) :=
    fun αt μ =>
    Finsupp.equivFunOnFinite.symm (fun s => match s with
      | Sum.inl h => αt h
      | Sum.inr z => μ z)
  let slice : (ZIdx →₀ ℕ) → MvPolynomial (Fin m) ℤ := fun μ =>
    ∑ γ ∈ (dehom P).support.filter (fun γ => ∀ z : ZIdx, γ (Sum.inr z) = μ z),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun h => γ (Sum.inl h))
        ((dehom P).coeff γ)
  have hslice_coeff : ∀ (μ : ZIdx →₀ ℕ) (αt : Fin m →₀ ℕ),
      (slice μ).coeff αt = (dehom P).coeff (combExp αt μ) := by
    intro μ αt
    simp only [slice, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : combExp αt μ ∈ (dehom P).support
    · have hfilt : combExp αt μ ∈ (dehom P).support.filter
          (fun γ => ∀ z : ZIdx, γ (Sum.inr z) = μ z) := by
        rw [Finset.mem_filter]
        exact ⟨hmem, fun z => rfl⟩
      rw [Finset.sum_eq_single (combExp αt μ)]
      · have heq : (Finsupp.equivFunOnFinite.symm fun h => combExp αt μ (Sum.inl h)) = αt := by
          ext h; rfl
        rw [ite_eq_left heq]
      · intro γ hγ hne
        rw [ite_eq_right]
        intro heq
        apply hne
        rw [Finset.mem_filter] at hγ
        ext s
        rcases s with h | z
        · have := congrFun (congrArg DFunLike.coe heq) h
          simpa [combExp] using this
        · exact hγ.2 z
      · intro habs; exact absurd hfilt habs
    · have h0 : (dehom P).coeff (combExp αt μ) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [ite_eq_right]
      intro heq
      apply hmem
      rw [Finset.mem_filter] at hγ
      have hγeq : γ = combExp αt μ := by
        ext s
        rcases s with h | z
        · have := congrFun (congrArg DFunLike.coe heq) h
          simpa [combExp] using this
        · exact hγ.2 z
      rw [← hγeq]
      exact hγ.1
  -- `slice μ` has degree ≤ r h and L1 norm ≤ polyL1Norm P!
  have hslice_deg : ∀ (μ : ZIdx →₀ ℕ) (h : Fin m), (slice μ).degreeOf h ≤ r h := by
    intro μ h
    rw [MvPolynomial.degreeOf_le_iff]
    intro αt hαt
    rw [MvPolynomial.mem_support_iff, hslice_coeff, hdehom_coeff] at hαt
    split_ifs at hαt with hex
    · set α := hex.choose
      have hα_mem : α ∈ P.support := hex.choose_spec.1
      have hα_eq : expMap α = combExp αt μ := hex.choose_spec.2
      have hval : αt h = α (h, i₀ h) := by
        have := congrFun (congrArg DFunLike.coe hα_eq) (Sum.inl h)
        simpa [expMap, combExp] using this.symm
      rw [hval, ← hHom α hα_mem h]
      exact Finset.single_le_sum (f := fun i => α (h, i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (i₀ h))
    · exact absurd rfl hαt
  have hslice_l1 : ∀ μ : ZIdx →₀ ℕ, polyL1Norm (slice μ) ≤ polyL1Norm P := by
    intro μ
    unfold polyL1Norm
    have hmap :
        ∀ αt ∈ (slice μ).support, ∃ α ∈ P.support, expMap α = combExp αt μ := by
      intro αt hαt
      rw [MvPolynomial.mem_support_iff, hslice_coeff, hdehom_coeff] at hαt
      split_ifs at hαt with hex
      · exact hex
      · exact absurd rfl hαt
    let f : (Fin m →₀ ℕ) → (Fin m × Fin n →₀ ℕ) := fun αt =>
      if h : ∃ α ∈ P.support, expMap α = combExp αt μ then h.choose else 0
    have hf_mem : ∀ αt ∈ (slice μ).support, f αt ∈ P.support := by
      intro αt hαt
      have hex := hmap αt hαt
      dsimp only [f]
      rw [dite_eq_left hex]
      exact hex.choose_spec.1
    have hf_inj : Set.InjOn f ((slice μ).support : Set (Fin m →₀ ℕ)) := by
      intro αt₁ h1 αt₂ h2 heq
      have hex1 := hmap αt₁ h1
      have hex2 := hmap αt₂ h2
      have hfeq : hex1.choose = hex2.choose := by
        dsimp only [f] at heq
        rwa [dite_eq_left hex1, dite_eq_left hex2] at heq
      have hce : combExp αt₁ μ = combExp αt₂ μ := by
        rw [← hex1.choose_spec.2, hfeq, hex2.choose_spec.2]
      ext h
      have := congrFun (congrArg DFunLike.coe hce) (Sum.inl h)
      simpa [combExp] using this
    have hf_val : ∀ αt ∈ (slice μ).support,
        ((slice μ).coeff αt).natAbs = (P.coeff (f αt)).natAbs := by
      intro αt hαt
      have hex := hmap αt hαt
      rw [hslice_coeff, hdehom_coeff, dite_eq_left hex]
      dsimp only [f]
      rw [dite_eq_left hex]
    have himg : ∑ α ∈ (slice μ).support.image f, (P.coeff α).natAbs =
        ∑ αt ∈ (slice μ).support, (P.coeff (f αt)).natAbs :=
      Finset.sum_image (f := fun α => (P.coeff α).natAbs) (fun x hx y hy hxy => hf_inj hx hy hxy)
    calc ∑ αt ∈ (slice μ).support, ((slice μ).coeff αt).natAbs
        = ∑ αt ∈ (slice μ).support, (P.coeff (f αt)).natAbs :=
          Finset.sum_congr rfl hf_val
      _ = ∑ α ∈ (slice μ).support.image f, (P.coeff α).natAbs := himg.symm
      _ ≤ ∑ α ∈ P.support, (P.coeff α).natAbs := by
          refine Finset.sum_le_sum_of_subset ?_
          intro α hα
          rcases Finset.mem_image.mp hα with ⟨αt, hαt, rfl⟩
          exact hf_mem αt hαt
  -- Now work over `R_Z := MvPolynomial ZIdx ℚ` and prove by contradiction.
  by_contra hcontra
  push Not at hcontra
  -- Lift `dehom P` to `P̃ : MvPolynomial (Fin m) (MvPolynomial ZIdx ℚ)`.
  let R_Z := MvPolynomial ZIdx ℚ
  let toNested : MvPolynomial (Fin m ⊕ ZIdx) ℚ ≃ₐ[ℚ] MvPolynomial (Fin m) R_Z :=
    MvPolynomial.sumAlgEquiv ℚ (Fin m) ZIdx
  let P_nest : MvPolynomial (Fin m) R_Z :=
    toNested (MvPolynomial.map (Int.castRingHom ℚ) (dehom P))
  -- Check `toNested` and `P_nest` coeff relation with `slice`.
  have htoNested_coeff : ∀ (q : MvPolynomial (Fin m ⊕ ZIdx) ℚ)
      (αt : Fin m →₀ ℕ) (μ : ZIdx →₀ ℕ),
      ((toNested q).coeff αt).coeff μ = q.coeff (combExp αt μ) := by
    intro q αt μ
    induction q using MvPolynomial.induction_on' with
    | monomial γ c =>
      have hmon : toNested (MvPolynomial.monomial γ c) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun h => γ (Sum.inl h))
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun z => γ (Sum.inr z)) c) := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          map_prod]
        simp_rw [map_pow]
        have hC : toNested (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) :=
          MvPolynomial.sumAlgEquiv_C_inl ℚ (Fin m) ZIdx c
        have hX_inl : ∀ h, toNested (MvPolynomial.X (Sum.inl h)) = MvPolynomial.X h :=
          MvPolynomial.sumAlgEquiv_X_inl ℚ (Fin m) ZIdx
        have hX_inr : ∀ z, toNested (MvPolynomial.X (Sum.inr z)) =
            MvPolynomial.C (MvPolynomial.X z) :=
          MvPolynomial.sumAlgEquiv_X_inr ℚ (Fin m) ZIdx
        rw [hC, Fintype.prod_sum_type]
        simp_rw [hX_inl, hX_inr]
        rw [MvPolynomial.monomial_eq (R := R_Z), MvPolynomial.monomial_eq (R := ℚ), map_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        simp_rw [map_pow]
        have heq1 : (∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R_Z) ^
            (Finsupp.equivFunOnFinite.symm fun h' => γ (Sum.inl h')) h) =
            ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R_Z) ^ γ (Sum.inl h) := by
          refine Finset.prod_congr rfl fun h _ => rfl
        have heq2 : (∏ z : ZIdx, (MvPolynomial.C (MvPolynomial.X z) : MvPolynomial (Fin m) R_Z) ^
            (Finsupp.equivFunOnFinite.symm fun z' => γ (Sum.inr z')) z) =
            ∏ z : ZIdx, MvPolynomial.C (MvPolynomial.X z) ^ γ (Sum.inr z) := by
          refine Finset.prod_congr rfl fun z _ => rfl
        rw [heq1, heq2]
        ring
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h1 : (Finsupp.equivFunOnFinite.symm fun h => γ (Sum.inl h)) = αt
      · rw [ite_eq_left h1, MvPolynomial.coeff_monomial]
        by_cases h2 : (Finsupp.equivFunOnFinite.symm fun z => γ (Sum.inr z)) = μ
        · rw [ite_eq_left h2]
          have hγ : γ = combExp αt μ := by
            ext s
            rcases s with h | z
            · exact congrFun (congrArg DFunLike.coe h1) h
            · exact congrFun (congrArg DFunLike.coe h2) z
          rw [ite_eq_left hγ]
        · rw [ite_eq_right h2, ite_eq_right]
          intro hγ
          apply h2
          ext z
          simpa [combExp] using congrFun (congrArg DFunLike.coe hγ) (Sum.inr z)
      · rw [ite_eq_right h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_eq_right]
        intro hγ
        apply h1
        ext h
        simpa [combExp] using congrFun (congrArg DFunLike.coe hγ) (Sum.inl h)
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hP_nest_coeff : ∀ (αt : Fin m →₀ ℕ) (μ : ZIdx →₀ ℕ),
      (P_nest.coeff αt).coeff μ = (((slice μ).coeff αt : ℤ) : ℚ) := by
    intro αt μ
    rw [htoNested_coeff, MvPolynomial.coeff_map, eq_intCast, ← hslice_coeff]
  have hP_nest_ne : P_nest ≠ 0 := by
    intro h0
    have hdehom_ne : dehom P ≠ 0 := by
      intro hd0
      have hex : ∃ α ∈ P.support, True := by
        obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hP
        exact ⟨α, hα, trivial⟩
      rcases hex with ⟨α, hα, _⟩
      have hc := hdehom_coeff (expMap α)
      rw [hd0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      have hex' : ∃ α' ∈ P.support, expMap α' = expMap α := ⟨α, hα, rfl⟩
      rw [dite_eq_left hex'] at hc
      have hchoose : hex'.choose = α := hexp_inj hex'.choose_spec.1 hα hex'.choose_spec.2
      rw [hchoose] at hc
      exact MvPolynomial.mem_support_iff.mp hα hc.symm
    obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hdehom_ne
    let αt : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun h => γ (Sum.inl h)
    let μ : ZIdx →₀ ℕ := Finsupp.equivFunOnFinite.symm fun z => γ (Sum.inr z)
    have hcomb : combExp αt μ = γ := by
      ext s
      rcases s with h | z <;> rfl
    have hc := hP_nest_coeff αt μ
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hslice_coeff, hcomb] at hc
    exact MvPolynomial.mem_support_iff.mp hγ (Int.cast_eq_zero.mp hc.symm)
  -- Define the hyperplane shift `a_h ∈ R_Z` and linear form `R_h ∈ R_Z`.
  let R_h : Fin m → R_Z := fun h =>
    ∑ z : ZIdx, if z.1.1 = h then MvPolynomial.C (w h z.1.2 : ℚ) * MvPolynomial.X z else 0
  let a_h : Fin m → R_Z := fun h =>
    MvPolynomial.C (-((w h (i₀ h) : ℚ)⁻¹)) * (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h)
  -- Forward/inverse R_Z-algebra maps: `u_h = w_{h,i₀} t_h + w_{h,j₀} + R_h`
  -- i.e. `t_h = a_h + (w_{h,i₀})⁻¹ * u_h`.
  let φ_fwd : MvPolynomial (Fin m) R_Z →ₐ[R_Z] MvPolynomial (Fin m) R_Z :=
    MvPolynomial.aeval fun h =>
      MvPolynomial.C (a_h h) +
        MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)⁻¹) * MvPolynomial.X h
  let φ_inv : MvPolynomial (Fin m) R_Z →ₐ[R_Z] MvPolynomial (Fin m) R_Z :=
    MvPolynomial.aeval fun h =>
      MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)) * MvPolynomial.X h +
      MvPolynomial.C (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h)
  have hwi_q : ∀ h : Fin m, (w h (i₀ h) : ℚ) ≠ 0 := fun h => Int.cast_ne_zero.mpr (hw_nz h)
  have hinv_fwd : ∀ q : MvPolynomial (Fin m) R_Z, φ_inv (φ_fwd q) = q := by
    intro q
    have hcomp : φ_inv.comp φ_fwd = AlgHom.id R_Z (MvPolynomial (Fin m) R_Z) := by
      apply MvPolynomial.algHom_ext
      intro h
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ_fwd, φ_inv, MvPolynomial.aeval_X,
        map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hwi := hwi_q h
      have hcancel : MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)⁻¹) *
          (MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)) * MvPolynomial.X h +
            (MvPolynomial.C (MvPolynomial.C (w h (j₀ h) : ℚ)) + MvPolynomial.C (R_h h))) =
          MvPolynomial.X h +
            MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)⁻¹ *
              (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h)) := by
        rw [← map_add (MvPolynomial.C : R_Z →+* MvPolynomial (Fin m) R_Z),
          mul_add, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hwi,
          map_one, map_one, one_mul, ← map_mul]
      rw [hcancel]
      have ha_eq : (MvPolynomial.C (a_h h) : MvPolynomial (Fin m) R_Z) =
          -(MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)⁻¹ *
            (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h))) := by
        simp [a_h, map_neg, neg_mul]
      rw [ha_eq]
      ring
    exact AlgHom.congr_fun hcomp q
  let Q_u : MvPolynomial (Fin m) R_Z := φ_fwd P_nest
  have hQ_u_ne : Q_u ≠ 0 := by
    intro h0
    apply hP_nest_ne
    rw [← hinv_fwd P_nest, show φ_fwd P_nest = 0 from h0, map_zero]
  -- Key Taylor formula: `Q_u.coeff j` equals
  -- `(∏ h, w_{h,i₀}^{-j h}) * eval a_h (mvHasseDeriv j P_nest)`.
  have hP_nest_deg : ∀ h : Fin m, P_nest.degreeOf h ≤ r h := by
    intro h
    rw [MvPolynomial.degreeOf_le_iff]
    intro αt hαt
    rw [MvPolynomial.mem_support_iff] at hαt
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hαt
    have hc := hP_nest_coeff αt μ
    have hsl : αt ∈ (slice μ).support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, Int.cast_zero] at hc
      exact MvPolynomial.mem_support_iff.mp hμ hc
    exact (MvPolynomial.degreeOf_le_iff.mp le_rfl αt hsl).trans (hslice_deg μ h)
  have hQu_coeff : ∀ j : Fin m → ℕ,
      Q_u.coeff (Finsupp.equivFunOnFinite.symm j) =
        (∏ h : Fin m, MvPolynomial.C ((w h (i₀ h) : ℚ)⁻¹ ^ j h)) *
          MvPolynomial.eval a_h (mvHasseDeriv j P_nest) := by
    intro j
    let S_ring := MvPolynomial (Fin m) R_Z
    let xS : Fin m → S_ring := fun h => MvPolynomial.C (a_h h)
    let yS : Fin m → S_ring := fun h =>
      MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)⁻¹) * MvPolynomial.X h
    have hP_lift : φ_fwd P_nest =
        MvPolynomial.eval (xS + yS)
          (MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) P_nest) := by
      rw [MvPolynomial.eval_map]
      rfl
    have hdeg_lift : ∀ h : Fin m,
        (MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) P_nest).degreeOf h ≤ r h := by
      intro h
      rw [MvPolynomial.degreeOf_le_iff]
      intro αt hαt
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hαt
      have hsupp : αt ∈ P_nest.support :=
        MvPolynomial.mem_support_iff.mpr (fun h0 => hαt (by simp [h0]))
      exact (MvPolynomial.degreeOf_le_iff.mp (hP_nest_deg h)) αt hsupp
    have htaylor := eval_add_eq_sum_mvHasseDeriv
      (MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) P_nest) xS yS r hdeg_lift
    change (φ_fwd P_nest).coeff (Finsupp.equivFunOnFinite.symm j) = _
    rw [hP_lift, htaylor, MvPolynomial.coeff_sum]
    have hterm_eq : ∀ k : Fin m → ℕ,
        MvPolynomial.eval xS
            (mvHasseDeriv k (MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) P_nest)) *
          ∏ h : Fin m, (yS h) ^ k h =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
          ((∏ h : Fin m, MvPolynomial.C ((w h (i₀ h) : ℚ)⁻¹ ^ k h)) *
            MvPolynomial.eval a_h (mvHasseDeriv k P_nest)) := by
      intro k
      have hev_k : MvPolynomial.eval xS
          (mvHasseDeriv k (MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) P_nest)) =
          MvPolynomial.C (MvPolynomial.eval a_h (mvHasseDeriv k P_nest)) := by
        have hmap_hd : mvHasseDeriv k
            (MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) P_nest) =
            MvPolynomial.map (MvPolynomial.C : R_Z →+* S_ring) (mvHasseDeriv k P_nest) := by
          ext γ
          rw [coeff_mvHasseDeriv, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
            coeff_mvHasseDeriv, map_mul, map_prod]
          congr 1
        rw [hmap_hd, MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq,
          map_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [map_mul, map_prod]
        congr 1
        rw [← Finset.prod_subset (Finset.subset_univ γ.support)
          (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [xS]
      have hprod_y : (∏ h : Fin m, (yS h) ^ k h) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
            (∏ h : Fin m, MvPolynomial.C ((w h (i₀ h) : ℚ)⁻¹ ^ k h)) := by
        simp only [yS, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        congr 1
      rw [hev_k, hprod_y, MvPolynomial.C_mul_monomial, mul_comm]
    simp_rw [hterm_eq, MvPolynomial.coeff_monomial]
    by_cases hjr : ∀ h, j h ≤ r h
    · have hjmem : j ∈ Fintype.piFinset (fun h => Finset.Iic (r h)) := by
        rw [Fintype.mem_piFinset]
        intro h
        exact Finset.mem_Iic.mpr (hjr h)
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (Finsupp.equivFunOnFinite.symm.injective heq)
      · intro habs; exact absurd hjmem habs
    · push Not at hjr
      rcases hjr with ⟨h₀, hh₀⟩
      have hhd0 : mvHasseDeriv j P_nest = 0 :=
        mvHasseDeriv_eq_zero_of_degreeOf_lt j P_nest (lt_of_le_of_lt (hP_nest_deg h₀) hh₀)
      rw [hhd0, map_zero, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [ite_eq_right]
      intro heq
      have hkj : k = j := Finsupp.equivFunOnFinite.symm.injective heq
      rw [hkj, Fintype.mem_piFinset] at hk
      exact absurd (Finset.mem_Iic.mp (hk h₀)) (not_le_of_gt hh₀)
  -- Show `Q_u.coeff j = 0` for every `j` with `∑ h, j h / r h ≤ 2 * m * η`.
  have hQu_zero_low : ∀ j : Fin m → ℕ,
      (∑ h : Fin m, (j h : ℝ) / (r h : ℝ)) ≤ 2 * (m : ℝ) * η →
      Q_u.coeff (Finsupp.equivFunOnFinite.symm j) = 0 := by
    intro j hj_le
    rw [hQu_coeff j]
    suffices hEv : MvPolynomial.eval a_h (mvHasseDeriv j P_nest) = 0 by
      rw [hEv, mul_zero]
    by_contra hnz
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_rat _ hnz
    -- Construct the hyperplane point `x : Fin m → Fin n → ℚ` from `z`.
    let x : Fin m → Fin n → ℚ := fun h i =>
      if h1 : i = i₀ h then MvPolynomial.eval z (a_h h)
      else if h2 : i = j₀ h then 1
      else z ⟨(h, i), h1, h2⟩
    have hx_mem : ∀ h : Fin m, ∑ i : Fin n, (w h i : ℚ) * x h i = 0 := by
      intro h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
      have hj0_mem : j₀ h ∈ Finset.univ.erase (i₀ h) :=
        Finset.mem_erase.mpr ⟨hij h, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hj0_mem]
      have hx_i0 : x h (i₀ h) =
          -(w h (i₀ h) : ℚ)⁻¹ * ((w h (j₀ h) : ℚ) + MvPolynomial.eval z (R_h h)) := by
        simp [x, a_h]
      have hx_j0 : x h (j₀ h) = 1 := by
        simp [x, hij h]
      have hrest : (∑ i ∈ (Finset.univ.erase (i₀ h)).erase (j₀ h), (w h i : ℚ) * x h i) =
          MvPolynomial.eval z (R_h h) := by
        simp only [R_h, map_sum, apply_ite (MvPolynomial.eval z), map_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij
          (fun i hi => ⟨(h, i), by
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨h2.1, h1.1⟩⟩)
          (fun _ _ => by simp) ?_ ?_ ?_
        · intro i1 _ i2 _ h12
          exact congrArg (fun u => u.1.2) h12
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨u.1.2, ?_, ?_⟩
          · rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨by rw [← hu]; exact u.2.2, by rw [← hu]; exact u.2.1, Finset.mem_univ _⟩
          · exact Subtype.ext (Prod.ext hu.symm rfl)
        · intro i hi
          have h1 := Finset.mem_erase.mp hi
          have h2 := Finset.mem_erase.mp h1.2
          simp [x, h2.1, h1.1]
      rw [hx_i0, hx_j0, mul_one, hrest]
      have hwi := hwi_q h
      field_simp [hwi]
      ring
    -- Relate `eval z (eval a_h (mvHasseDeriv j P_nest))` to
    -- `aeval x (mvHasseDeriv (pureIndex i₀ j) P)`.
    have hev_eq : MvPolynomial.eval z (MvPolynomial.eval a_h (mvHasseDeriv j P_nest)) =
        MvPolynomial.aeval (fun p : Fin m × Fin n => x p.1 p.2)
          (mvHasseDeriv (pureIndex i₀ j) P) := by
      have hcomp_eval : ∀ q : MvPolynomial (Fin m × Fin n) ℤ,
          MvPolynomial.eval z (MvPolynomial.eval a_h
            (toNested (MvPolynomial.map (Int.castRingHom ℚ) (dehom q)))) =
          MvPolynomial.aeval (fun p : Fin m × Fin n => x p.1 p.2) q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [toNested]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p u hp =>
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hp]
          congr 1
          simp only [dehom, MvPolynomial.eval₂Hom_X', dehomVar, MvPolynomial.aeval_X]
          split_ifs with h1 h2
          · rw [MvPolynomial.map_X]
            change MvPolynomial.eval z (MvPolynomial.eval a_h
              (MvPolynomial.sumAlgEquiv ℚ (Fin m) ZIdx (MvPolynomial.X (Sum.inl u.1)))) = _
            rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.eval_X]
            simp [x, h1]
          · simp only [map_one, x, h2, hij u.1, ↓reduceDIte]
          · rw [MvPolynomial.map_X]
            change MvPolynomial.eval z (MvPolynomial.eval a_h
              (MvPolynomial.sumAlgEquiv ℚ (Fin m) ZIdx (MvPolynomial.X (Sum.inr _)))) = _
            rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.eval_C, MvPolynomial.eval_X]
            simp [x, h1, h2]
      have hhd_comm : mvHasseDeriv j P_nest =
          toNested (MvPolynomial.map (Int.castRingHom ℚ)
            (dehom (mvHasseDeriv (pureIndex i₀ j) P))) := by
        ext αt μ
        have hC_prod : (∏ h : Fin m, ((αt h + j h).choose (j h) : R_Z)) =
            MvPolynomial.C (∏ h : Fin m, ((αt h + j h).choose (j h) : ℚ)) := by
          simp [map_prod]
        rw [coeff_mvHasseDeriv, mul_comm, hC_prod, MvPolynomial.coeff_C_mul, mul_comm]
        · have h1 : (P_nest.coeff (αt + Finsupp.equivFunOnFinite.symm j)).coeff μ *
              ∏ h : Fin m, ((αt h + j h).choose (j h) : ℚ) =
              (((dehom P).coeff (combExp (αt + Finsupp.equivFunOnFinite.symm j) μ) : ℤ) : ℚ) *
                ∏ h : Fin m, ((αt h + j h).choose (j h) : ℚ) := by
            rw [hP_nest_coeff, hslice_coeff]
          -- Wait: rewrite cleanly by checking `dehom (mvHasseDeriv (pureIndex i₀ j) P)`.
          have hdehom_hd : dehom (mvHasseDeriv (pureIndex i₀ j) P) =
              mvHasseDeriv (fun s => match s with | Sum.inl h => j h | Sum.inr _ => 0)
                (dehom P) := by
            rw [mvHasseDeriv, map_sum]
            -- Expand via P.as_sum on RHS.
            conv_rhs =>
              rw [show dehom P =
                  ∑ α ∈ P.support, MvPolynomial.monomial (expMap α) (P.coeff α) by
                conv_lhs => rw [P.as_sum, map_sum]
                exact Finset.sum_congr rfl fun α _ => hdehom_mon α (P.coeff α)]
            ext γ
            rw [MvPolynomial.coeff_sum]
            simp_rw [hdehom_mon, MvPolynomial.coeff_monomial]
            rw [coeff_mvHasseDeriv]
            -- Both sides match on `expMap α - j_sum = γ` iff `expMap α = γ + j_sum`.
            have hprod_pure : ∀ α : Fin m × Fin n →₀ ℕ,
                (∏ p : Fin m × Fin n, ((α p).choose (pureIndex i₀ j p) : ℤ)) =
                ∏ h : Fin m, ((α (h, i₀ h)).choose (j h) : ℤ) := by
              intro α
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun p : Fin m × Fin n => p.2 = i₀ p.1)]
              have hnot :
                  (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => p.2 ≠ i₀ p.1),
                  ((α p).choose (pureIndex i₀ j p) : ℤ)) = 1 := by
                refine Finset.prod_eq_one fun p hp => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                simp [pureIndex, hp]
              rw [hnot, mul_one]
              refine Finset.prod_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro p1 hp1 p2 hp2 h12
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
                exact Prod.ext h12 (by rw [hp1, hp2, h12])
              · intro h _; exact ⟨(h, i₀ h), by simp, rfl⟩
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                have hp' : p = (p.1, i₀ p.1) := Prod.ext rfl hp
                rw [hp']
                simp [pureIndex]
            have hprod_sum : ∀ γ' : Fin m ⊕ ZIdx →₀ ℕ,
                (∏ s : Fin m ⊕ ZIdx,
                  ((γ' s + (match s with | Sum.inl h => j h | Sum.inr _ => 0)).choose
                    (match s with | Sum.inl h => j h | Sum.inr _ => 0) : ℤ)) =
                ∏ h : Fin m, ((γ' (Sum.inl h) + j h).choose (j h) : ℤ) := by
              intro γ'
              rw [Fintype.prod_sum_type]
              simp
            rw [hprod_sum]
            set jSum : Fin m ⊕ ZIdx →₀ ℕ :=
              Finsupp.equivFunOnFinite.symm fun s =>
                match s with | Sum.inl h => j h | Sum.inr _ => 0
            have hsum_eq :
                (∑ α ∈ P.support, MvPolynomial.monomial (expMap α) (P.coeff α)) = dehom P := by
              conv_rhs => rw [P.as_sum, map_sum]
              exact (Finset.sum_congr rfl fun α _ => hdehom_mon α (P.coeff α)).symm
            have hsum_coeff :
                (∑ α ∈ P.support, MvPolynomial.monomial (expMap α) (P.coeff α)).coeff
                (γ + jSum) = (dehom P).coeff (γ + jSum) :=
              congrArg (fun p => p.coeff (γ + jSum)) hsum_eq
            rw [hsum_coeff, hdehom_coeff]
            split_ifs with hex
            · set α₀ := hex.choose
              have hα₀_mem : α₀ ∈ P.support := hex.choose_spec.1
              have hα₀_eq : expMap α₀ = γ + jSum := hex.choose_spec.2
              have hle_j : ∀ h, j h ≤ α₀ (h, i₀ h) := by
                intro h
                have := congrFun (congrArg DFunLike.coe hα₀_eq) (Sum.inl h)
                change α₀ (h, i₀ h) = γ (Sum.inl h) + j h at this
                omega
              have hexp_sub :
                  expMap (α₀ - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) = γ := by
                ext s
                have hs := congrFun (congrArg DFunLike.coe hα₀_eq) s
                have hexp_inl : ∀ α h, expMap α (Sum.inl h) = α (h, i₀ h) := fun _ _ => rfl
                have hexp_inr : ∀ α z, expMap α (Sum.inr z) = α z.1 := fun _ _ => rfl
                have hpure_eq : ∀ p,
                    (Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) p = pureIndex i₀ j p :=
                  fun _ => rfl
                rcases s with h | z
                · rw [hexp_inl, Finsupp.coe_tsub, Pi.sub_apply, hpure_eq]
                  simp only [pureIndex, ↓reduceIte]
                  rw [Finsupp.coe_add, Pi.add_apply, hexp_inl] at hs
                  have hj_eq : jSum (Sum.inl h) = j h := rfl
                  omega
                · rw [hexp_inr, Finsupp.coe_tsub, Pi.sub_apply, hpure_eq]
                  simp only [pureIndex, ite_eq_right z.2.1, tsub_zero]
                  rw [Finsupp.coe_add, Pi.add_apply, hexp_inr] at hs
                  have hj_eq : jSum (Sum.inr z) = 0 := rfl
                  omega
              rw [Finset.sum_eq_single α₀]
              · rw [ite_eq_left hexp_sub, hprod_pure]
                congr 1
                refine Finset.prod_congr rfl fun h _ => ?_
                have := congrFun (congrArg DFunLike.coe hα₀_eq) (Sum.inl h)
                change α₀ (h, i₀ h) = γ (Sum.inl h) + j h at this
                rw [this]
              · intro α hα hne
                split_ifs with hsub_eq
                · by_cases hle : ∀ h, j h ≤ α (h, i₀ h)
                  · exfalso
                    apply hne
                    have heq_sum : expMap α = γ + jSum := by
                      ext s
                      have hs := congrFun (congrArg DFunLike.coe hsub_eq) s
                      have hexp_inl : ∀ α h, expMap α (Sum.inl h) = α (h, i₀ h) :=
                        fun _ _ => rfl
                      have hexp_inr : ∀ α z, expMap α (Sum.inr z) = α z.1 := fun _ _ => rfl
                      have hpure_eq : ∀ p,
                          (Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) p =
                            pureIndex i₀ j p := fun _ => rfl
                      rcases s with h | z
                      · rw [Finsupp.coe_add, Pi.add_apply, hexp_inl]
                        rw [hexp_inl, Finsupp.coe_tsub, Pi.sub_apply, hpure_eq] at hs
                        simp only [pureIndex, ↓reduceIte] at hs
                        have hj_eq : jSum (Sum.inl h) = j h := rfl
                        have := hle h
                        omega
                      · rw [Finsupp.coe_add, Pi.add_apply, hexp_inr]
                        rw [hexp_inr, Finsupp.coe_tsub, Pi.sub_apply, hpure_eq] at hs
                        simp only [pureIndex, ite_eq_right z.2.1, tsub_zero] at hs
                        have hj_eq : jSum (Sum.inr z) = 0 := rfl
                        omega
                    exact hexp_inj hα hα₀_mem (heq_sum.trans hα₀_eq.symm)
                  · push Not at hle
                    rcases hle with ⟨h, hh⟩
                    rw [hprod_pure, Finset.prod_eq_zero (Finset.mem_univ h)
                      (by simp [Nat.choose_eq_zero_of_lt hh]), mul_zero]
                · rfl
              · intro habs; exact absurd hα₀_mem habs
            · rw [zero_mul]
              refine Finset.sum_eq_zero fun α hα => ?_
              split_ifs with hsub_eq
              · by_cases hle : ∀ h, j h ≤ α (h, i₀ h)
                · exfalso
                  apply hex
                  refine ⟨α, hα, ?_⟩
                  ext s
                  have hs := congrFun (congrArg DFunLike.coe hsub_eq) s
                  have hexp_inl : ∀ α h, expMap α (Sum.inl h) = α (h, i₀ h) := fun _ _ => rfl
                  have hexp_inr : ∀ α z, expMap α (Sum.inr z) = α z.1 := fun _ _ => rfl
                  have hpure_eq : ∀ p,
                      (Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) p =
                        pureIndex i₀ j p := fun _ => rfl
                  rcases s with h | z
                  · rw [Finsupp.coe_add, Pi.add_apply, hexp_inl]
                    rw [hexp_inl, Finsupp.coe_tsub, Pi.sub_apply, hpure_eq] at hs
                    simp only [pureIndex, ↓reduceIte] at hs
                    have hj_eq : jSum (Sum.inl h) = j h := rfl
                    have := hle h
                    omega
                  · rw [Finsupp.coe_add, Pi.add_apply, hexp_inr]
                    rw [hexp_inr, Finsupp.coe_tsub, Pi.sub_apply, hpure_eq] at hs
                    simp only [pureIndex, ite_eq_right z.2.1, tsub_zero] at hs
                    have hj_eq : jSum (Sum.inr z) = 0 := rfl
                    omega
                · push Not at hle
                  rcases hle with ⟨h, hh⟩
                  rw [hprod_pure, Finset.prod_eq_zero (Finset.mem_univ h)
                    (by simp [Nat.choose_eq_zero_of_lt hh]), mul_zero]
              · rfl
          rw [hP_nest_coeff, hslice_coeff, hdehom_hd, htoNested_coeff, MvPolynomial.coeff_map,
            eq_intCast, coeff_mvHasseDeriv]
          have hcomb_eq : combExp αt μ + Finsupp.equivFunOnFinite.symm
              (fun s => match s with | Sum.inl h => j h | Sum.inr _ => 0) =
              combExp (αt + Finsupp.equivFunOnFinite.symm j) μ := by
            ext s
            rcases s with h | z <;> simp [combExp]
          have hprod_eq : (∏ s : Fin m ⊕ ZIdx,
              ((combExp αt μ s + (match s with | Sum.inl h => j h | Sum.inr _ => 0)).choose
                (match s with | Sum.inl h => j h | Sum.inr _ => 0) : ℤ)) =
              ∏ h : Fin m, ((αt h + j h).choose (j h) : ℤ) := by
            rw [Fintype.prod_sum_type]
            simp [combExp]
          rw [hcomb_eq, hprod_eq]
          push_cast
          rfl
      rw [hhd_comm]
      exact hcomp_eval (mvHasseDeriv (pureIndex i₀ j) P)
    rw [hev_eq] at hz
    exact hz (hcontra j hj_le x hx_mem)
  -- Pick `μ₀` of minimum total degree appearing in any `Q_u.coeff k` (`k ∈ Q_u.support`).
  let ZSupp : Finset (ZIdx →₀ ℕ) := Q_u.support.biUnion fun k => (Q_u.coeff k).support
  have hZSupp_ne : ZSupp.Nonempty := by
    obtain ⟨k, hk⟩ := MvPolynomial.support_nonempty.mpr hQ_u_ne
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hk)
    exact ⟨μ, Finset.mem_biUnion.mpr ⟨k, hk, hμ⟩⟩
  let zDeg : (ZIdx →₀ ℕ) → ℕ := fun μ => μ.sum fun _ e => e
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ := Finset.exists_min_image ZSupp zDeg hZSupp_ne
  -- Compute the `Z^{μ₀}` coefficient of `P_nest = φ_inv Q_u`!
  -- Every term in `R_h` has `Z`-degree `1`, so in `φ_inv Q_u` only the `R_h = 0` part contributes
  -- at `Z`-degree `zDeg μ₀`!
  let L_lin : Fin m → MvPolynomial (Fin m) ℚ := fun h =>
    MvPolynomial.C (w h (i₀ h) : ℚ) * MvPolynomial.X h + MvPolynomial.C (w h (j₀ h) : ℚ)
  have hslice_eq_sum :
      MvPolynomial.map (Int.castRingHom ℚ) (slice μ₀) =
        ∑ k ∈ Q_u.support,
          MvPolynomial.C ((Q_u.coeff k).coeff μ₀) * ∏ h : Fin m, (L_lin h) ^ (k h) := by
    -- Helper: for any `c : R_Z` supported on Z-deg ≥ d₀ and `q : MvPolynomial (Fin m) R_Z`,
    -- compute Z^{μ₀} coeff of `φ_inv (monomial k c)`.
    have hinv_eq : P_nest = ∑ k ∈ Q_u.support,
        MvPolynomial.C (Q_u.coeff k) *
          ∏ h : Fin m, (MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)) * MvPolynomial.X h +
            MvPolynomial.C (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h)) ^ (k h) := by
      conv_lhs => rw [← hinv_fwd P_nest]
      change φ_inv Q_u = _
      conv_lhs => rw [Q_u.as_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      simp_rw [map_pow, φ_inv, MvPolynomial.aeval_X]
    -- Extract the Z^{μ₀} coefficient via an additive map
    -- `coeffZ μ₀ : MvPolynomial (Fin m) R_Z → MvPolynomial (Fin m) ℚ`.
    let coeffZ :
        (ZIdx →₀ ℕ) → MvPolynomial (Fin m) R_Z → MvPolynomial (Fin m) ℚ := fun μ f =>
      ∑ αt ∈ f.support, MvPolynomial.monomial αt ((f.coeff αt).coeff μ)
    have hcoeffZ_coeff : ∀ μ f αt, (coeffZ μ f).coeff αt = (f.coeff αt).coeff μ := by
      intro μ f αt
      simp only [coeffZ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hmem : αt ∈ f.support
      · rw [Finset.sum_eq_single αt]
        · simp
        · intro b _ hne; exact ite_eq_right hne
        · intro habs; exact absurd hmem habs
      · rw [MvPolynomial.notMem_support_iff.mp hmem, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [ite_eq_right]
        rintro rfl
        exact hmem hb
    have hcoeffZ_P :
        coeffZ μ₀ P_nest = MvPolynomial.map (Int.castRingHom ℚ) (slice μ₀) := by
      ext αt
      rw [hcoeffZ_coeff, hP_nest_coeff, MvPolynomial.coeff_map, eq_intCast]
    rw [← hcoeffZ_P]
    -- Show each summand `k ∈ Q_u.support` has `coeffZ μ₀` equal to
    -- `C ((Q_u.coeff k).coeff μ₀) * ∏ h, (L_lin h) ^ (k h)`.
    have hcoeffZ_sum :
        ∀ (s : Finset (Fin m →₀ ℕ)) (g : (Fin m →₀ ℕ) → MvPolynomial (Fin m) R_Z),
        coeffZ μ₀ (∑ x ∈ s, g x) = ∑ x ∈ s, coeffZ μ₀ (g x) := by
      intro s g
      ext αt
      rw [hcoeffZ_coeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun x _ => (hcoeffZ_coeff μ₀ (g x) αt).symm
    rw [hinv_eq]
    rw [hcoeffZ_sum (s := Q_u.support)]
    refine Finset.sum_congr rfl fun k hk => ?_
    -- Show every monomial in `R_h h` has Z-degree 1, so any factor with ≥ 1 power of `R_h`
    -- shifts Z-degree strictly above `zDeg μ₀` when multiplied by `Q_u.coeff k`!
    let liftQ : MvPolynomial (Fin m) ℚ →+* MvPolynomial (Fin m) R_Z :=
      MvPolynomial.map (MvPolynomial.C : ℚ →+* R_Z)
    have hR_deg :
        ∀ (h : Fin m) (ν : ZIdx →₀ ℕ), ν ∈ (R_h h).support → zDeg ν = 1 := by
      intro h ν hν
      have hmem := MvPolynomial.support_sum hν
      rcases Finset.mem_biUnion.mp hmem with ⟨z, _, hz⟩
      split_ifs at hz with hzh
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hz
        split_ifs at hz with hνz
        · subst hνz
          simp [zDeg, Finsupp.sum_single_index]
        · exact absurd (by simp) hz
      · simp at hz
    -- Define `HasZDegGe d f` meaning all Z-monomials appearing in all t-coeffs
    -- of `f` have zDeg ≥ d.
    let HasZDegGe (d : ℕ) (f : MvPolynomial (Fin m) R_Z) : Prop :=
      ∀ αt : Fin m →₀ ℕ, ∀ ν ∈ (f.coeff αt).support, d ≤ zDeg ν
    have hHasZDeg_add : ∀ d f g, HasZDegGe d f → HasZDegGe d g → HasZDegGe d (f + g) := by
      intro d f g hf hg αt ν hν
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hν
      rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
      · exact hf αt ν h1
      · exact hg αt ν h2
    have hHasZDeg_mul : ∀ d₁ d₂ f g, HasZDegGe d₁ f → HasZDegGe d₂ g →
        HasZDegGe (d₁ + d₂) (f * g) := by
      intro d₁ d₂ f g hf hg αt ν hν
      rw [MvPolynomial.coeff_mul] at hν
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hν) with ⟨⟨a, b⟩, _, hab⟩
      have hmem2 : ν ∈ (f.coeff a * g.coeff b).support := hab
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hmem2
      obtain ⟨⟨ν₁, ν₂⟩, h12, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem2
      have hν1 : ν₁ ∈ (f.coeff a).support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
      have hν2 : ν₂ ∈ (g.coeff b).support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
      have hsum_ν : ν₁ + ν₂ = ν := by simpa using h12
      have hdeg_add : zDeg ν = zDeg ν₁ + zDeg ν₂ := by
        rw [← hsum_ν]
        simp only [zDeg]
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hdeg_add]
      exact Nat.add_le_add (hf a ν₁ hν1) (hg b ν₂ hν2)
    have hHasZDeg_C : ∀ d (c : R_Z), (∀ ν ∈ c.support, d ≤ zDeg ν) →
        HasZDegGe d (MvPolynomial.C c) := by
      intro d c hc αt ν hν
      rw [MvPolynomial.coeff_C] at hν
      split_ifs at hν
      · exact hc ν hν
      · simp at hν
    have hHasZDeg_zero : ∀ f : MvPolynomial (Fin m) R_Z, HasZDegGe 0 f :=
      fun _ _ _ _ => Nat.zero_le _
    have hHasZDeg_one : ∀ h : Fin m, HasZDegGe 1 (MvPolynomial.C (R_h h)) :=
      fun h => hHasZDeg_C 1 (R_h h) fun ν hν => (hR_deg h ν hν).ge
    -- Key decomposition: `(liftQ (L_lin h) + C (R_h h)) ^ e = liftQ (L_lin h ^ e) + E`
    -- with `HasZDegGe 1 E`.
    have hpow_decomp : ∀ (h : Fin m) (e : ℕ),
        ∃ E : MvPolynomial (Fin m) R_Z, HasZDegGe 1 E ∧
          (MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)) * MvPolynomial.X h +
            MvPolynomial.C (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h)) ^ e =
            liftQ ((L_lin h) ^ e) + E := by
      intro h e
      have hbase_eq :
          MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)) * MvPolynomial.X h +
            MvPolynomial.C (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h) =
          liftQ (L_lin h) + MvPolynomial.C (R_h h) := by
        simp only [liftQ, L_lin, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
        ring
      rw [hbase_eq]
      induction e with
      | zero => exact ⟨0, fun _ _ hν => by simp at hν, by simp⟩
      | succ e ihe =>
        rcases ihe with ⟨E, hE, hEq⟩
        rw [pow_succ, hEq, pow_succ, map_mul]
        refine ⟨liftQ (L_lin h ^ e) * MvPolynomial.C (R_h h) +
          E * (liftQ (L_lin h) + MvPolynomial.C (R_h h)), ?_, by ring⟩
        refine hHasZDeg_add 1 _ _ ?_ ?_
        · simpa using hHasZDeg_mul 0 1 _ _ (hHasZDeg_zero _) (hHasZDeg_one h)
        · simpa using hHasZDeg_mul 1 0 _ _ hE (hHasZDeg_zero _)
    -- Product over `h : Fin m`:
    have hprod_decomp : ∀ s : Finset (Fin m),
        ∃ E : MvPolynomial (Fin m) R_Z, HasZDegGe 1 E ∧
          (∏ h ∈ s, (MvPolynomial.C (MvPolynomial.C (w h (i₀ h) : ℚ)) * MvPolynomial.X h +
            MvPolynomial.C (MvPolynomial.C (w h (j₀ h) : ℚ) + R_h h)) ^ (k h)) =
            liftQ (∏ h ∈ s, (L_lin h) ^ (k h)) + E := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun _ _ hν => by simp at hν, by simp⟩
      | @insert h s hhs ih =>
        rcases ih with ⟨Es, hEs, hEqs⟩
        rcases hpow_decomp h (k h) with ⟨Eh, hEh, hEqh⟩
        rw [Finset.prod_insert hhs, Finset.prod_insert hhs, hEqh, hEqs, map_mul]
        refine ⟨liftQ (L_lin h ^ k h) * Es + Eh * (liftQ (∏ a ∈ s, L_lin a ^ k a) + Es),
          ?_, by ring⟩
        refine hHasZDeg_add 1 _ _ ?_ ?_
        · simpa using hHasZDeg_mul 0 1 _ _ (hHasZDeg_zero _) hEs
        · simpa using hHasZDeg_mul 1 0 _ _ hEh (hHasZDeg_zero _)
    rcases hprod_decomp Finset.univ with ⟨E, hE, hEqProd⟩
    rw [hEqProd, mul_add]
    have hCk_ge : HasZDegGe (zDeg μ₀) (MvPolynomial.C (Q_u.coeff k)) := by
      refine hHasZDeg_C (zDeg μ₀) (Q_u.coeff k) fun ν hν => ?_
      exact hμ₀_min ν (Finset.mem_biUnion.mpr ⟨k, hk, hν⟩)
    have hErr_ge : HasZDegGe (zDeg μ₀ + 1) (MvPolynomial.C (Q_u.coeff k) * E) :=
      hHasZDeg_mul (zDeg μ₀) 1 _ _ hCk_ge hE
    ext αt
    rw [hcoeffZ_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hErr0 : ((MvPolynomial.C (Q_u.coeff k) * E).coeff αt).coeff μ₀ = 0 := by
      by_contra hnz
      have hge := hErr_ge αt μ₀ (MvPolynomial.mem_support_iff.mpr hnz)
      omega
    rw [hErr0, add_zero, MvPolynomial.coeff_C_mul]
    have hlift_coeff : ∀ (g : MvPolynomial (Fin m) ℚ) (αt : Fin m →₀ ℕ),
        (liftQ g).coeff αt = MvPolynomial.C (g.coeff αt) := by
      intro g αt
      simp only [liftQ, MvPolynomial.coeff_map]
    rw [hlift_coeff, mul_comm (Q_u.coeff k), MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, mul_comm]
  -- Deduce `slice μ₀ ≠ 0` and `2 * m * η < polyIndex (slice μ₀) β r`.
  have hslice_ne : slice μ₀ ≠ 0 := by
    intro h0
    have hmap0 : MvPolynomial.map (Int.castRingHom ℚ) (slice μ₀) = 0 := by simp [h0]
    rw [hslice_eq_sum] at hmap0
    -- Apply inverse linear substitution `X h ↦ (w_{h,i₀})⁻¹ * (X h - w_{h,j₀})`.
    let ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
      MvPolynomial.aeval fun h =>
        MvPolynomial.C (w h (i₀ h) : ℚ)⁻¹ *
          (MvPolynomial.X h - MvPolynomial.C (w h (j₀ h) : ℚ))
    have hψL : ∀ h : Fin m, ψ (L_lin h) = MvPolynomial.X h := by
      intro h
      simp only [ψ, L_lin, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      have hwi := hwi_q h
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hwi, map_one, one_mul]
      ring
    have hψ0 := congrArg ψ hmap0
    rw [map_zero, map_sum] at hψ0
    have hψ_mon :
        (∑ k ∈ Q_u.support, MvPolynomial.monomial k ((Q_u.coeff k).coeff μ₀)) = 0 := by
      rw [← hψ0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
      simp_rw [map_pow, hψL]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rcases Finset.mem_biUnion.mp hμ₀_mem with ⟨k₀, hk₀, hμ₀k₀⟩
    have hc0 := congrArg (fun f => f.coeff k₀) hψ_mon
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
    simp_rw [MvPolynomial.coeff_monomial] at hc0
    rw [Finset.sum_eq_single k₀ (fun k _ hne => ite_eq_right hne) (fun h => absurd hk₀ h),
      ite_eq_left rfl] at hc0
    exact MvPolynomial.mem_support_iff.mp hμ₀k₀ hc0
  -- Every nonzero term `k ∈ Q_u.support` has `2 * m * η < ∑ h, k h / r h`,
  -- hence `slice μ₀` has `polyIndex (slice μ₀) β r > 2 * m * η`!
  -- `polyIndex (slice μ₀) β r > 2 * m * η`!
  have hQ_gt : ∀ k ∈ Q_u.support,
      2 * (m : ℝ) * η < ∑ h : Fin m, (k h : ℝ) / (r h : ℝ) := by
    intro k hk
    by_contra hle
    push Not at hle
    have hk0 := hQu_zero_low (fun h => k h) hle
    have heq : Finsupp.equivFunOnFinite.symm (fun h => k h) = k := by ext h; rfl
    rw [heq] at hk0
    exact MvPolynomial.mem_support_iff.mp hk hk0
  -- Let `c_min` be the minimum of `∑ h, k h / r h` over `k ∈ Q_u.support`;
  -- then `2 * m * η < c_min`.
  have hQ_supp_ne : Q_u.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_u_ne
  obtain ⟨k_min, hk_min, hk_min_le⟩ :=
    Finset.exists_min_image Q_u.support
      (fun k => ∑ h : Fin m, (k h : ℝ) / (r h : ℝ)) hQ_supp_ne
  set c_min : ℝ := ∑ h : Fin m, (k_min h : ℝ) / (r h : ℝ)
  have hc_min_gt : 2 * (m : ℝ) * η < c_min := hQ_gt k_min hk_min
  have hidx_ge : c_min ≤ polyIndex (slice μ₀) β r := by
    unfold polyIndex
    rw [hslice_eq_sum]
    have hsum_ne : (∑ k ∈ Q_u.support,
        MvPolynomial.C ((Q_u.coeff k).coeff μ₀) * ∏ h : Fin m, (L_lin h) ^ (k h)) ≠ 0 := by
      rw [← hslice_eq_sum]
      simpa only [map_zero] using
        (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective).ne_iff.mpr hslice_ne
    refine polyIndexQ_sum_ge Q_u.support _ hsum_ne β r fun k hk hterm_ne => ?_
    have hc_ne : (Q_u.coeff k).coeff μ₀ ≠ 0 := by
      intro h0; apply hterm_ne; simp [h0]
    rw [← MvPolynomial.smul_eq_C_mul, polyIndexQ_smul hc_ne]
    have hL_ne : ∀ h : Fin m, (L_lin h) ^ (k h) ≠ 0 := by
      intro h
      refine pow_ne_zero _ ?_
      intro h0
      have hc := congrArg (fun f => f.coeff (Finsupp.single h 1)) h0
      simp only [L_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ↓reduceIte, mul_one] at hc
      have hne0 : (Finsupp.single h 1 : Fin m →₀ ℕ) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      rw [ite_eq_right hne0.symm, add_zero] at hc
      exact hwi_q h hc
    have hL_idx :
        ∀ h : Fin m, (k h : ℝ) / (r h : ℝ) ≤ polyIndexQ ((L_lin h) ^ (k h)) β r := by
      intro h
      have hfactor : L_lin h = MvPolynomial.C (w h (i₀ h) : ℚ) *
          (MvPolynomial.X h - MvPolynomial.C (β h)) := by
        simp only [L_lin, β]
        have hwi := hwi_q h
        have h_eq : -(↑(w h (i₀ h)) * (-↑(w h (j₀ h)) / ↑(w h (i₀ h)))) =
            (w h (j₀ h) : ℚ) := by
          field_simp [hwi]
        rw [mul_sub, ← map_mul, sub_eq_add_neg, ← map_neg, h_eq]
      rw [hfactor, mul_pow, ← map_pow, ← MvPolynomial.smul_eq_C_mul,
        polyIndexQ_smul (pow_ne_zero _ (hwi_q h))]
      apply le_polyIndexQ (pow_ne_zero _ (by
        intro h0
        have := congrArg (fun f => f.coeff (Finsupp.single h 1)) h0
        simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ↓reduceIte] at this
        have hne0 : (Finsupp.single h 1 : Fin m →₀ ℕ) ≠ 0 :=
          Finsupp.single_ne_zero.mpr one_ne_zero
        rw [ite_eq_right hne0.symm, sub_zero] at this
        exact one_ne_zero this))
      intro a ha
      -- If `a h < k h`, `(mvHasseDeriv a ((X h - C (β h))^(k h)))` vanishes at `β`!
      have hah_lt : a h < k h := by
        by_contra hge
        push Not at hge
        have h1 : (k h : ℝ) / (r h : ℝ) ≤ (a h : ℝ) / (r h : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hge) (Nat.cast_nonneg _)
        have h2 : (a h : ℝ) / (r h : ℝ) ≤ ∑ i : Fin m, (a i : ℝ) / (r i : ℝ) :=
          Finset.single_le_sum (f := fun i => (a i : ℝ) / (r i : ℝ))
            (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Finset.mem_univ h)
        linarith
      -- Direct induction on `k h`: `(X h - C (β h)) ^ e` has `mvHasseDeriv a`
      -- vanishing at `β` for `a h < e`.
      have hvan_pow : ∀ (e : ℕ) (a : Fin m → ℕ), a h < e →
          MvPolynomial.eval β
            (mvHasseDeriv a ((MvPolynomial.X h - MvPolynomial.C (β h)) ^ e)) = 0 := by
        intro e
        induction e with
        | zero => intro _ hlt; omega
        | succ e ihe =>
          intro a hlt
          rw [pow_succ, mvHasseDeriv_mul, map_sum]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [Fintype.mem_piFinset] at hb
          rw [map_mul]
          have hbh : b h ≤ a h := Finset.mem_Iic.mp (hb h)
          by_cases hbe : b h < e
          · rw [ihe b hbe, zero_mul]
          · have hab : (a - b) h = 0 := by simp; omega
            have hlin : MvPolynomial.eval β
                (mvHasseDeriv (a - b) (MvPolynomial.X h - MvPolynomial.C (β h))) = 0 := by
              by_cases hall0 : ∀ i, (a - b) i = 0
              · have h0 : a - b = 0 := funext hall0
                rw [h0, mvHasseDeriv_zero]
                simp
              · push Not at hall0
                rcases hall0 with ⟨i, hi⟩
                have hne_i : i ≠ h := fun hih => hi (hih ▸ hab)
                have hdeg0 : (MvPolynomial.X h - MvPolynomial.C (β h) :
                    MvPolynomial (Fin m) ℚ).degreeOf i = 0 := by
                  rw [← Nat.le_zero, MvPolynomial.degreeOf_le_iff]
                  intro γ hγ
                  rw [sub_eq_add_neg] at hγ
                  have hsub := MvPolynomial.support_add hγ
                  rcases Finset.mem_union.mp hsub with hX | hC
                  · have hγX : γ = Finsupp.single h 1 := by
                      rw [MvPolynomial.support_X] at hX
                      exact Finset.mem_singleton.mp hX
                    rw [hγX, Finsupp.single_eq_of_ne hne_i]
                  · have hγC : γ = 0 := by
                      rw [← map_neg, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hC
                      by_contra hne
                      rw [ite_eq_right (Ne.symm hne)] at hC
                      exact hC rfl
                    rw [hγC]; rfl
                rw [mvHasseDeriv_eq_zero_of_degreeOf_lt _ _ (by rw [hdeg0]; omega), map_zero]
            rw [hlin, mul_zero]
      exact hvan_pow (k h) a hah_lt
    calc c_min ≤ ∑ h : Fin m, (k h : ℝ) / (r h : ℝ) := hk_min_le k hk
      _ ≤ ∑ h : Fin m, polyIndexQ ((L_lin h) ^ (k h)) β r :=
          Finset.sum_le_sum fun h _ => hL_idx h
      _ ≤ polyIndexQ (∏ h : Fin m, (L_lin h) ^ (k h)) β r :=
          polyIndexQ_prod_ge _ hL_ne β r
  -- Apply `Erdos1062.roth_lemma` to `slice μ₀` for the contradiction!
  have hroth := roth_lemma m hm (slice μ₀) hslice_ne r hr_pos (hslice_deg μ₀) β η hη0 hη1
    hr_dec
    (fun h => by
      have hpos_sl : (0 : ℝ) < (polyL1Norm (slice μ₀) : ℝ) := by
        exact_mod_cast polyL1Norm_pos_of_ne_zero hslice_ne
      have hle_l1 : (polyL1Norm (slice μ₀) : ℝ) ≤ (polyL1Norm P : ℝ) := by
        exact_mod_cast hslice_l1 μ₀
      have hlog_le : Real.log (polyL1Norm (slice μ₀) : ℝ) ≤ Real.log (polyL1Norm P : ℝ) :=
        Real.log_le_log hpos_sl hle_l1
      linarith [hH h])
  linarith

end HyperplaneRoth

end Erdos1062Hyperplane
