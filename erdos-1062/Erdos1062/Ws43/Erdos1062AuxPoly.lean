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
import Erdos1062.Ws43.Erdos1062Compound

/-!
# Siegel's Lemma and Balanced Auxiliary Polynomial for Erdős 1062

This file formalizes Step (7) of Theorem 7.1 in Kruer–Kohlmeyer:
1. **Siegel's Lemma** (`siegel_lemma_int`, `siegel_lemma_l1`): existence of a nonzero integer
   solution `t : Fin N → ℤ` to an underdetermined integer linear system `A *ᵥ t = 0` (`M < N`)
   with controlled `ℓ_∞` and `ℓ_1` norms, via Mathlib's
   `Int.Matrix.exists_ne_zero_int_vec_norm_le`.
2. **Exact First/Second-Moment & Tail Count of Monomials** (`monoBlock`, `multiMono`,
   `sum_monoBlock_centered_eq_zero`, `sum_multiMono_sq_le`, `multiMono_tail_card_le`):
   concentration of weighted coordinate sums `∑ h, c h * (α h (i h) / r h - 1 / d)` over
   multihomogeneous monomials of multidegree `(r₁, ..., rₘ)` in `m` blocks of `d` variables.
3. **Balanced Auxiliary Polynomial Existence** (`exists_balanced_monomial_subset`,
   `exists_balanced_aux_poly`, `exists_three_place_balanced_aux_poly`): existence of a nonzero
   integer multihomogeneous polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` supported only on
   balanced monomials (including at the three places `{∞, 2, 3}`), vanishing on linear
   constraints, with controlled `ℓ_1`-norm.
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators

section SiegelsLemma

attribute [local instance] Matrix.seminormedAddCommGroup

/-- **Siegel's Lemma** for `M < N` integer linear equations in `N` unknowns:
there exists a nonzero integer vector `t : Fin N → ℤ` with `A.mulVec t = 0` and entrywise bound
`|(t j : ℝ)| ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M))`. -/
theorem siegel_lemma_int {M N : ℕ} (hMN : M < N) (A : Matrix (Fin M) (Fin N) ℤ) :
    ∃ t : Fin N → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j : Fin N,
        |(t j : ℝ)| ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨fun j => if j = ⟨0, hMN⟩ then 1 else 0, ?_, ?_, ?_⟩
    · intro h
      have h0 := congr_fun h ⟨0, hMN⟩
      simp at h0
    · ext i
      exact Fin.elim0 i
    · intro j
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
      split_ifs <;> norm_num
  · have hMpos : 0 < Fintype.card (Fin M) := by simpa using Nat.pos_of_ne_zero hM
    have hMNcard : Fintype.card (Fin M) < Fintype.card (Fin N) := by simpa using hMN
    obtain ⟨t, ht0, hAt, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hMNcard hMpos
    refine ⟨t, ht0, hAt, fun j => ?_⟩
    have hle : ‖t j‖ ≤ ‖t‖ := by
      have := Matrix.norm_entry_le_entrywise_sup_norm (Matrix.replicateCol Unit t)
        (i := j) (j := ())
      rw [Matrix.norm_replicateCol] at this
      exact this
    have htj : |(t j : ℝ)| = ‖t j‖ := by simp [Int.norm_eq_abs]
    rw [htj]
    exact le_trans hle (by simpa using hnorm)

/-- `ℓ₁`-norm version of Siegel's Lemma: the solution `t` satisfies
`∑ j, |(t j : ℝ)| ≤ N * ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M))`. -/
theorem siegel_lemma_l1 {M N : ℕ} (hMN : M < N) (A : Matrix (Fin M) (Fin N) ℤ) :
    ∃ t : Fin N → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      (∑ j : Fin N, |(t j : ℝ)|) ≤
        (N : ℝ) * ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := by
  obtain ⟨t, ht0, hAt, hbound⟩ := siegel_lemma_int hMN A
  refine ⟨t, ht0, hAt, ?_⟩
  calc
    (∑ j : Fin N, |(t j : ℝ)|)
      ≤ ∑ _j : Fin N, ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) :=
        Finset.sum_le_sum fun j _ => hbound j
    _ = (N : ℝ) * ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end SiegelsLemma

section MonomialMoments

/-- The `Finset` of exponent tuples `α : Fin d → ℕ` of total degree `r` in `d` variables. -/
def monoBlock (d r : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (r + 1)).filter
    fun α => ∑ i : Fin d, α i = r

lemma mem_monoBlock {d r : ℕ} {α : Fin d → ℕ} :
    α ∈ monoBlock d r ↔ ∑ i : Fin d, α i = r := by
  simp only [monoBlock, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hle : α i ≤ ∑ j : Fin d, α j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

lemma monoBlock_nonempty {d r : ℕ} (hd : 0 < d) : (monoBlock d r).Nonempty := by
  refine ⟨fun i => if i = ⟨0, hd⟩ then r else 0, ?_⟩
  rw [mem_monoBlock]
  simp [Finset.sum_ite_eq']

lemma monoBlock_card_pos {d r : ℕ} (hd : 0 < d) : 0 < (monoBlock d r).card :=
  Finset.Nonempty.card_pos (monoBlock_nonempty hd)

lemma sum_monoBlock_coord_eq {d r : ℕ} (i j : Fin d) :
    (∑ α ∈ monoBlock d r, α i) = ∑ α ∈ monoBlock d r, α j := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap i j
  let e : (Fin d → ℕ) ≃ (Fin d → ℕ) :=
    { toFun := fun α => α ∘ σ
      invFun := fun α => α ∘ σ
      left_inv := fun α => by ext k; simp [σ]
      right_inv := fun α => by ext k; simp [σ] }
  refine Finset.sum_bij (fun α _ => e α) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_monoBlock] at hα ⊢
    calc
      ∑ k : Fin d, α (σ k) = ∑ k : Fin d, α k :=
        Equiv.sum_comp σ α
      _ = r := hα
  · intro α₁ _ α₂ _ h
    exact e.injective h
  · intro β hβ
    refine ⟨e.symm β, ?_, e.apply_symm_apply β⟩
    rw [mem_monoBlock] at hβ ⊢
    change ∑ k : Fin d, β (σ k) = r
    calc
      ∑ k : Fin d, β (σ k) = ∑ k : Fin d, β k := Equiv.sum_comp σ β
      _ = r := hβ
  · intro α _
    simp [e, σ]

lemma mul_sum_monoBlock_coord {d r : ℕ} (i : Fin d) :
    d * (∑ α ∈ monoBlock d r, α i) = r * (monoBlock d r).card := by
  calc
    d * (∑ α ∈ monoBlock d r, α i)
      = ∑ _j : Fin d, ∑ α ∈ monoBlock d r, α i := by simp [Finset.sum_const]
    _ = ∑ j : Fin d, ∑ α ∈ monoBlock d r, α j :=
        Finset.sum_congr rfl fun j _ => sum_monoBlock_coord_eq i j
    _ = ∑ α ∈ monoBlock d r, ∑ j : Fin d, α j := Finset.sum_comm
    _ = ∑ _α ∈ monoBlock d r, r :=
        Finset.sum_congr rfl fun α hα => (mem_monoBlock.mp hα)
    _ = r * (monoBlock d r).card := by simp [Finset.sum_const, mul_comm]

/-- Exact first moment on a single block:
`∑ α ∈ monoBlock d r, ((α i : ℝ) / r - 1 / d) = 0`. -/
theorem sum_monoBlock_centered_eq_zero {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (i : Fin d) :
    (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ) - 1 / (d : ℝ))) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hmul : (d : ℝ) * (∑ α ∈ monoBlock d r, (α i : ℝ)) =
      (r : ℝ) * ((monoBlock d r).card : ℝ) := by
    exact_mod_cast mul_sum_monoBlock_coord i
  have havg : (∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ)) =
      ((monoBlock d r).card : ℝ) / (d : ℝ) := by
    rw [← Finset.sum_div, div_eq_div_iff hr0 hd0]
    linarith [hmul]
  rw [Finset.sum_sub_distrib, havg, Finset.sum_const, nsmul_eq_mul, mul_one_div, sub_self]

/-- Second moment bound on a single block:
`∑ α ∈ monoBlock d r, ((α i : ℝ) / r - 1 / d) ^ 2 ≤
  ((d - 1 : ℝ) / d ^ 2) * (monoBlock d r).card`. -/
theorem sum_monoBlock_sq_le {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (i : Fin d) :
    (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ) - 1 / (d : ℝ)) ^ 2) ≤
      ((d - 1 : ℝ) / (d : ℝ) ^ 2) * ((monoBlock d r).card : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hle_sum : (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ)) ^ 2) ≤
      ∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ) := by
    refine Finset.sum_le_sum fun α hα => ?_
    have hmem : ∑ j : Fin d, α j = r := mem_monoBlock.mp hα
    have hle : α i ≤ r :=
      hmem ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h01 : 0 ≤ (α i : ℝ) / (r : ℝ) ∧ (α i : ℝ) / (r : ℝ) ≤ 1 := by
      constructor
      · positivity
      · rw [div_le_one hrpos]
        exact_mod_cast hle
    nlinarith [h01.1, h01.2]
  have hfirst : (∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ)) =
      ((monoBlock d r).card : ℝ) / (d : ℝ) := by
    have h0 := sum_monoBlock_centered_eq_zero hd hr i
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at h0
    linarith
  have hexp : ∀ α : Fin d → ℕ, ((α i : ℝ) / (r : ℝ) - 1 / (d : ℝ)) ^ 2 =
      ((α i : ℝ) / (r : ℝ)) ^ 2 - (2 / (d : ℝ)) * ((α i : ℝ) / (r : ℝ)) +
        1 / (d : ℝ) ^ 2 := by
    intro α; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ)) ^ 2) -
        2 / (d : ℝ) * (∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ)) +
        ((monoBlock d r).card : ℝ) * (1 / (d : ℝ) ^ 2)
      ≤ ((monoBlock d r).card : ℝ) / (d : ℝ) -
          2 / (d : ℝ) * (((monoBlock d r).card : ℝ) / (d : ℝ)) +
          ((monoBlock d r).card : ℝ) * (1 / (d : ℝ) ^ 2) := by rw [hfirst]; linarith [hle_sum]
    _ = ((d - 1 : ℝ) / (d : ℝ) ^ 2) * ((monoBlock d r).card : ℝ) := by
        field_simp [hd0]
        ring

/-- Multihomogeneous exponent tuples of multidegree `r : Fin m → ℕ` in `m` blocks of `d` vars.
-/
def multiMono (m d : ℕ) (r : Fin m → ℕ) : Finset (Fin m → Fin d → ℕ) :=
  Fintype.piFinset fun h => monoBlock d (r h)

lemma mem_multiMono {m d : ℕ} {r : Fin m → ℕ} {α : Fin m → Fin d → ℕ} :
    α ∈ multiMono m d r ↔ ∀ h : Fin m, ∑ i : Fin d, α h i = r h := by
  simp only [multiMono, Fintype.mem_piFinset, mem_monoBlock]

lemma card_multiMono {m d : ℕ} (r : Fin m → ℕ) :
    (multiMono m d r).card = ∏ h : Fin m, (monoBlock d (r h)).card := by
  simp [multiMono]

lemma multiMono_nonempty {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) :
    (multiMono m d r).Nonempty := by
  rw [multiMono, Fintype.piFinset_nonempty]
  exact fun _ => monoBlock_nonempty hd

lemma sum_piFinset_prod {m : ℕ} {α : Type*} [DecidableEq α]
    (s : Fin m → Finset α) (g : Fin m → α → ℝ) :
    (∑ f ∈ Fintype.piFinset s, ∏ h : Fin m, g h (f h)) =
      ∏ h : Fin m, ∑ a ∈ s h, g h a := by
  have h1 : (∏ h : Fin m, ∑ a ∈ s h, g h a) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).pi s,
        ∏ x ∈ (Finset.univ : Finset (Fin m)).attach, g x.1 (p x.1 x.2) :=
    Finset.prod_sum Finset.univ s g
  rw [h1]
  refine Finset.sum_bij (fun f _ h _ => f h) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_pi]
    exact fun h _ => hf h
  · intro f₁ _ f₂ _ h
    ext k
    exact congr_fun (congr_fun h k) (Finset.mem_univ k)
  · intro p hp
    rw [Finset.mem_pi] at hp
    refine ⟨fun h => p h (Finset.mem_univ h), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact fun h => hp h (Finset.mem_univ h)
    · ext h hh
      rfl
  · intro f _
    symm
    exact Finset.prod_attach (Finset.univ : Finset (Fin m)) fun h => g h (f h)

lemma sum_multiMono_pair_eq_zero {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (h₁ h₂ : Fin m) (hne : h₁ ≠ h₂) (i₁ i₂ : Fin d) :
    (∑ α ∈ multiMono m d r,
      ((α h₁ i₁ : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
        ((α h₂ i₂ : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ))) = 0 := by
  let g : Fin m → (Fin d → ℕ) → ℝ := fun h a =>
    if h = h₁ then (a i₁ : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)
    else if h = h₂ then (a i₂ : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)
    else 1
  have hprod : ∀ α : Fin m → Fin d → ℕ,
      (∏ h : Fin m, g h (α h)) =
        ((α h₁ i₁ : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
          ((α h₂ i₂ : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)) := by
    intro α
    rw [← Finset.mul_prod_erase Finset.univ (fun h => g h (α h)) (Finset.mem_univ h₁)]
    have hh₂ : h₂ ∈ Finset.univ.erase h₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ h₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase h₁) (fun h => g h (α h)) hh₂]
    have hrest : (∏ h ∈ (Finset.univ.erase h₁).erase h₂, g h (α h)) = 1 := by
      refine Finset.prod_eq_one fun h hh => ?_
      have hn1 : h ≠ h₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
      have hn2 : h ≠ h₂ := (Finset.mem_erase.mp hh).1
      simp [g, hn1, hn2]
    rw [hrest, mul_one]
    simp [g, hne.symm]
  simp_rw [← hprod, multiMono, sum_piFinset_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ h₁) ?_
  simp only [g, ↓reduceIte]
  exact sum_monoBlock_centered_eq_zero hd (hr h₁) i₁

lemma sum_multiMono_diag_le {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (h₀ : Fin m) (i : Fin d) :
    (∑ α ∈ multiMono m d r, ((α h₀ i : ℝ) / (r h₀ : ℝ) - 1 / (d : ℝ)) ^ 2) ≤
      (1 / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
  let g : Fin m → (Fin d → ℕ) → ℝ := fun h a =>
    if h = h₀ then ((a i : ℝ) / (r h₀ : ℝ) - 1 / (d : ℝ)) ^ 2 else 1
  have hprod : ∀ α : Fin m → Fin d → ℕ,
      (∏ h : Fin m, g h (α h)) = ((α h₀ i : ℝ) / (r h₀ : ℝ) - 1 / (d : ℝ)) ^ 2 := by
    intro α
    rw [← Finset.mul_prod_erase Finset.univ (fun h => g h (α h)) (Finset.mem_univ h₀)]
    have hrest : (∏ h ∈ Finset.univ.erase h₀, g h (α h)) = 1 := by
      refine Finset.prod_eq_one fun h hh => ?_
      simp [g, (Finset.mem_erase.mp hh).1]
    rw [hrest, mul_one]
    simp [g]
  simp_rw [← hprod, multiMono, sum_piFinset_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₀)]
  have hfirst : (∑ a ∈ monoBlock d (r h₀), g h₀ a) ≤
      (1 / (d : ℝ)) * ((monoBlock d (r h₀)).card : ℝ) := by
    simp only [g, ↓reduceIte]
    have hsq := sum_monoBlock_sq_le hd (hr h₀) i
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hcoeff : (d - 1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hdpos 2) hdpos]
      nlinarith
    have hcard_nonneg : (0 : ℝ) ≤ (monoBlock d (r h₀)).card := Nat.cast_nonneg _
    exact le_trans hsq (mul_le_mul_of_nonneg_right hcoeff hcard_nonneg)
  have hrest_eq :
      (∏ h ∈ Finset.univ.erase h₀, ∑ _a ∈ monoBlock d (r h), g h _a) =
        ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ) := by
    refine Finset.prod_congr rfl fun h hh => ?_
    simp [g, (Finset.mem_erase.mp hh).1]
  rw [hrest_eq]
  have hrest_nonneg : 0 ≤ ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    (∑ a ∈ monoBlock d (r h₀), g h₀ a) *
        ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ)
      ≤ ((1 / (d : ℝ)) * ((monoBlock d (r h₀)).card : ℝ)) *
          ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ) :=
        mul_le_mul_of_nonneg_right hfirst hrest_nonneg
    _ = (1 / (d : ℝ)) *
          (((monoBlock d (r h₀)).card : ℝ) *
            ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ)) := by ring
    _ = (1 / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
        rw [card_multiMono, Nat.cast_prod,
          ← Finset.mul_prod_erase Finset.univ (fun h => ((monoBlock d (r h)).card : ℝ))
            (Finset.mem_univ h₀)]

/-- Exact second-moment upper bound for weighted sums over multihomogeneous monomials:
`∑ α ∈ multiMono m d r, (∑ h, c h * (α h (i h) / r h - 1 / d)) ^ 2 ≤
  ((∑ h, (c h) ^ 2) / d) * (multiMono m d r).card`. -/
theorem sum_multiMono_sq_le {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (c : Fin m → ℝ) (i : Fin m → Fin d) :
    (∑ α ∈ multiMono m d r,
      (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2) ≤
      ((∑ h : Fin m, (c h) ^ 2) / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
  let X : (Fin m → Fin d → ℕ) → Fin m → ℝ :=
    fun α h => (α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ)
  have hexp : ∀ α : Fin m → Fin d → ℕ,
      (∑ h : Fin m, c h * X α h) ^ 2 =
        ∑ h₁ : Fin m, ∑ h₂ : Fin m, (c h₁ * c h₂) * (X α h₁ * X α h₂) := by
    intro α
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => by ring
  simp_rw [X] at hexp
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : (∑ h₁ : Fin m, ∑ α ∈ multiMono m d r, ∑ h₂ : Fin m,
      (c h₁ * c h₂) * (((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
        ((α h₂ (i h₂) : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)))) =
      ∑ h₁ : Fin m, ∑ h₂ : Fin m, (c h₁ * c h₂) *
        (∑ α ∈ multiMono m d r,
          ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
            ((α h₂ (i h₂) : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ))) := by
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hdiag : ∀ h₁ : Fin m,
      (∑ h₂ : Fin m, (c h₁ * c h₂) *
        (∑ α ∈ multiMono m d r,
          ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
            ((α h₂ (i h₂) : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)))) =
      (c h₁) ^ 2 * (∑ α ∈ multiMono m d r,
        ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) ^ 2) := by
    intro h₁
    rw [Finset.sum_eq_single h₁]
    · simp only [← sq]
    · intro h₂ _ hne
      rw [sum_multiMono_pair_eq_zero hd r hr h₁ h₂ hne.symm (i h₁) (i h₂), mul_zero]
    · intro habs
      exact absurd (Finset.mem_univ h₁) habs
  simp_rw [hdiag]
  calc
    (∑ h₁ : Fin m, (c h₁) ^ 2 *
        (∑ α ∈ multiMono m d r,
          ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) ^ 2))
      ≤ ∑ h₁ : Fin m, (c h₁) ^ 2 * ((1 / (d : ℝ)) * ((multiMono m d r).card : ℝ)) :=
        Finset.sum_le_sum fun h₁ _ =>
          mul_le_mul_of_nonneg_left (sum_multiMono_diag_le hd r hr h₁ (i h₁)) (sq_nonneg _)
    _ = ((∑ h : Fin m, (c h) ^ 2) / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
        rw [← Finset.sum_mul]
        ring

/-- **Chebyshev tail bound for multihomogeneous monomials**:
for any `δ > 0`, the number of monomials `α ∈ multiMono m d r` with
`|∑ h, c h * (α h (i h) / r h - 1 / d)| ≥ δ` is at most
`((∑ h, (c h) ^ 2) / (d * δ ^ 2)) * (multiMono m d r).card`. -/
theorem multiMono_tail_card_le {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (c : Fin m → ℝ) (i : Fin m → Fin d) {δ : ℝ} (hδ : 0 < δ) :
    (((multiMono m d r).filter fun α =>
        δ ≤ |∑ h : Fin m,
          c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))|).card : ℝ) ≤
      ((∑ h : Fin m, (c h) ^ 2) / ((d : ℝ) * δ ^ 2)) * ((multiMono m d r).card : ℝ) := by
  let S := (multiMono m d r).filter fun α =>
    δ ≤ |∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))|
  have h1 : (S.card : ℝ) * δ ^ 2 ≤
      ∑ α ∈ S,
        (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2 := by
    calc
      (S.card : ℝ) * δ ^ 2 = ∑ _α ∈ S, δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ α ∈ S,
          (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hmem : δ ≤ |∑ h : Fin m,
              c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))| :=
            (Finset.mem_filter.mp hα).2
          rw [← sq_abs (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ)))]
          exact pow_le_pow_left₀ hδ.le hmem 2
  have h2 : (∑ α ∈ S,
      (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2) ≤
      ∑ α ∈ multiMono m d r,
        (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h3 := sum_multiMono_sq_le hd r hr c i
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [← le_div_iff₀ hδ2] at h1
  calc
    (S.card : ℝ)
      ≤ (∑ α ∈ multiMono m d r,
          (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2) / δ ^ 2 :=
        le_trans h1 (div_le_div_of_nonneg_right h2 hδ2.le)
    _ ≤ (((∑ h : Fin m, (c h) ^ 2) / (d : ℝ)) * ((multiMono m d r).card : ℝ)) / δ ^ 2 :=
        div_le_div_of_nonneg_right h3 hδ2.le
    _ = ((∑ h : Fin m, (c h) ^ 2) / ((d : ℝ) * δ ^ 2)) * ((multiMono m d r).card : ℝ) := by
        ring

end MonomialMoments

section BalancedAuxiliaryPolynomial

/-- The subset of multihomogeneous monomials `α ∈ multiMono m d r` satisfying `k` balancedness
conditions `|∑ h, weights j h * (α h (coords j) / r h - 1 / d)| < δ`. -/
noncomputable def balancedMono {k : ℕ} (m d : ℕ) (r : Fin m → ℕ)
    (weights : Fin k → Fin m → ℝ) (coords : Fin k → Fin d) (δ : ℝ) :
    Finset (Fin m → Fin d → ℕ) :=
  (multiMono m d r).filter fun α =>
    ∀ j : Fin k,
      |∑ h : Fin m, weights j h * ((α h (coords j) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))| < δ

/-- Lower bound on the number of balanced monomials via Chebyshev union bound:
if `ε := ∑ j, (∑ h, (weights j h) ^ 2) / (d * δ ^ 2)`, then
`(1 - ε) * (multiMono m d r).card ≤ (balancedMono m d r weights coords δ).card`. -/
theorem balancedMono_card_ge {m d k : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (weights : Fin k → Fin m → ℝ) (coords : Fin k → Fin d) {δ : ℝ} (hδ : 0 < δ) :
    (1 - ∑ j : Fin k, (∑ h : Fin m, (weights j h) ^ 2) / ((d : ℝ) * δ ^ 2)) *
        ((multiMono m d r).card : ℝ) ≤
      ((balancedMono m d r weights coords δ).card : ℝ) := by
  let B := balancedMono m d r weights coords δ
  let bad : Fin k → Finset (Fin m → Fin d → ℕ) := fun j =>
    (multiMono m d r).filter fun α =>
      δ ≤ |∑ h : Fin m, weights j h * ((α h (coords j) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))|
  have hcover : multiMono m d r ⊆ B ∪ Finset.univ.biUnion bad := by
    intro α hα
    by_cases hbal : α ∈ B
    · exact Finset.mem_union_left _ hbal
    · refine Finset.mem_union_right _ ?_
      simp only [B, balancedMono, Finset.mem_filter, hα, true_and, not_forall, not_lt] at hbal
      obtain ⟨j, hj⟩ := hbal
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hα, hj⟩⟩
  have hcard_le : ((multiMono m d r).card : ℝ) ≤
      (B.card : ℝ) + ∑ j : Fin k, ((bad j).card : ℝ) := by
    have hnat : (multiMono m d r).card ≤ B.card + (Finset.univ.biUnion bad).card :=
      le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    have hnat2 : (Finset.univ.biUnion bad).card ≤ ∑ j : Fin k, (bad j).card :=
      Finset.card_biUnion_le
    exact_mod_cast le_trans hnat (Nat.add_le_add_left hnat2 B.card)
  have hbad_le : (∑ j : Fin k, ((bad j).card : ℝ)) ≤
      (∑ j : Fin k, (∑ h : Fin m, (weights j h) ^ 2) / ((d : ℝ) * δ ^ 2)) *
        ((multiMono m d r).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact multiMono_tail_card_le hd r hr (weights j) (fun _ => coords j) hδ
  linarith

/-- When the total Chebyshev error is `< 1 / 2`, strictly more than half of the monomials in
`multiMono m d r` are balanced (and in particular `0 < B.card`). -/
theorem exists_balanced_monomial_subset {m d k : ℕ} (hd : 0 < d) (r : Fin m → ℕ)
    (hr : ∀ h, 0 < r h) (weights : Fin k → Fin m → ℝ) (coords : Fin k → Fin d)
    {δ : ℝ} (hδ : 0 < δ)
    (hfrac : ∑ j : Fin k, (∑ h : Fin m, (weights j h) ^ 2) / ((d : ℝ) * δ ^ 2) < 1 / 2) :
    (multiMono m d r).card / 2 < (balancedMono m d r weights coords δ).card ∧
      0 < (balancedMono m d r weights coords δ).card := by
  have hge := balancedMono_card_ge hd r hr weights coords hδ
  have hpos_card : 0 < (multiMono m d r).card :=
    Finset.Nonempty.card_pos (multiMono_nonempty hd r)
  have hpos_real : (0 : ℝ) < (multiMono m d r).card := Nat.cast_pos.mpr hpos_card
  have hhalf : ((multiMono m d r).card : ℝ) / 2 <
      ((balancedMono m d r weights coords δ).card : ℝ) := by
    nlinarith
  have hlt1 : (multiMono m d r).card / 2 < (balancedMono m d r weights coords δ).card := by
    have hdiv : (((multiMono m d r).card / 2 : ℕ) : ℝ) ≤
        ((multiMono m d r).card : ℝ) / 2 := by
      have h2 : (2 : ℕ) * ((multiMono m d r).card / 2) ≤ (multiMono m d r).card :=
        Nat.mul_div_le _ 2
      have h2r : (2 : ℝ) * ((multiMono m d r).card / 2 : ℕ) ≤ (multiMono m d r).card := by
        exact_mod_cast h2
      linarith
    exact Nat.cast_lt.mp (lt_of_le_of_lt hdiv hhalf)
  have hlt2 : 0 < (balancedMono m d r weights coords δ).card := by
    exact_mod_cast lt_trans (by positivity : (0 : ℝ) < ((multiMono m d r).card : ℝ) / 2) hhalf
  exact ⟨hlt1, hlt2⟩

/-- Convert an exponent tuple `α : Fin m → Fin d → ℕ` to an `MvPolynomial` monomial
exponent `Fin m × Fin d →₀ ℕ`. -/
noncomputable def toMvMonomial {m d : ℕ} (α : Fin m → Fin d → ℕ) :
    Fin m × Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Function.uncurry α)

lemma toMvMonomial_injective {m d : ℕ} : Function.Injective (toMvMonomial (m := m) (d := d)) := by
  intro α β h
  have h1 := Finsupp.equivFunOnFinite.symm.injective h
  ext a b
  exact congr_fun h1 (a, b)

lemma toMvMonomial_apply {m d : ℕ} (α : Fin m → Fin d → ℕ) (h : Fin m) (i : Fin d) :
    toMvMonomial α (h, i) = α h i := by
  simp [toMvMonomial]

/-- A polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` is multihomogeneous of multidegree `r`
if every monomial in its support has degree `r h` in block `h`. -/
def IsMultiHomogeneous {m d : ℕ} (r : Fin m → ℕ)
    (P : MvPolynomial (Fin m × Fin d) ℤ) : Prop :=
  ∀ e ∈ P.support, ∀ h : Fin m, (∑ i : Fin d, e (h, i)) = r h

attribute [local instance] Matrix.seminormedAddCommGroup

/-- **Balanced Auxiliary Polynomial Existence** over any balanced monomial subset `B ⊆ multiMono`:
given `M < B.card` and an integer linear system `L : Matrix (Fin M) B ℤ`, there exists a
nonzero integer multihomogeneous polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` of multidegree
`r` supported only on `B`, satisfying all `M` linear vanishing equations, with `ℓ₁`-norm
`∑ e ∈ P.support, |(P.coeff e : ℝ)| ≤`
`B.card * (B.card * max 1 ‖L‖) ^ (M / (B.card - M))`. -/
theorem exists_balanced_aux_poly {m d M : ℕ} {r : Fin m → ℕ}
    (B : Finset (Fin m → Fin d → ℕ)) (hB : B ⊆ multiMono m d r)
    (hMB : M < B.card) (L : Matrix (Fin M) B ℤ) :
    ∃ P : MvPolynomial (Fin m × Fin d) ℤ,
      P ≠ 0 ∧
      IsMultiHomogeneous r P ∧
      (∀ e ∈ P.support, ∃ α ∈ B, e = toMvMonomial α) ∧
      (∀ i : Fin M, (∑ α : B, L i α * P.coeff (toMvMonomial α.1)) = 0) ∧
      (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|) ≤
        (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L‖) ^ ((M : ℝ) / ((B.card : ℝ) - M)) := by
  let eEquiv : B ≃ Fin B.card := B.equivFin
  let L' : Matrix (Fin M) (Fin B.card) ℤ := fun i j => L i (eEquiv.symm j)
  obtain ⟨t, ht0, hLt, hl1⟩ := siegel_lemma_l1 hMB L'
  let tB : B → ℤ := fun α => t (eEquiv α)
  let P : MvPolynomial (Fin m × Fin d) ℤ :=
    ∑ α : B, MvPolynomial.monomial (toMvMonomial α.1) (tB α)
  have hcoeff : ∀ α : B, P.coeff (toMvMonomial α.1) = tB α := by
    intro α
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne
      have hneq : toMvMonomial β.1 ≠ toMvMonomial α.1 :=
        fun h => hne (Subtype.ext (toMvMonomial_injective h))
      simp [hneq]
    · intro habs
      exact absurd (Finset.mem_univ α) habs
  have hsupp : ∀ e ∈ P.support, ∃ α ∈ B, e = toMvMonomial α := by
    intro e he
    have hmem : e ∈ Finset.univ.biUnion
        (fun α : B => (MvPolynomial.monomial (toMvMonomial α.1) (tB α)).support) :=
      MvPolynomial.support_sum he
    obtain ⟨α, _, hα⟩ := Finset.mem_biUnion.mp hmem
    have h0 := MvPolynomial.mem_support_iff.mp hα
    simp [MvPolynomial.coeff_monomial] at h0
    exact ⟨α.1, α.2, h0.1.symm⟩
  have hP0 : P ≠ 0 := by
    intro hP
    apply ht0
    ext j
    have hj := hcoeff (eEquiv.symm j)
    simp [hP] at hj
    simpa [tB] using hj.symm
  have hhom : IsMultiHomogeneous r P := by
    intro e he h
    obtain ⟨α, hαB, rfl⟩ := hsupp e he
    have hαm := mem_multiMono.mp (hB hαB) h
    simp_rw [toMvMonomial_apply]
    exact hαm
  have hvan : ∀ i : Fin M, (∑ α : B, L i α * P.coeff (toMvMonomial α.1)) = 0 := by
    intro i
    have hi := congr_fun hLt i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    calc
      (∑ α : B, L i α * P.coeff (toMvMonomial α.1))
        = ∑ α : B, L i α * tB α := Finset.sum_congr rfl fun α _ => by rw [hcoeff α]
      _ = ∑ j : Fin B.card, L' i j * t j := by
          refine Fintype.sum_equiv eEquiv _ _ fun α => ?_
          simp [L', tB]
      _ = 0 := hi
  have hnorm_eq : ‖L'‖ = ‖L‖ := by
    apply le_antisymm
    · rw [Matrix.norm_le_iff (norm_nonneg L)]
      intro i j
      exact Matrix.norm_entry_le_entrywise_sup_norm L
    · rw [Matrix.norm_le_iff (norm_nonneg L')]
      intro i α
      have hL := Matrix.norm_entry_le_entrywise_sup_norm L' (i := i) (j := eEquiv α)
      simpa [L'] using hL
  have hl1_poly : (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|) ≤
      (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L‖) ^ ((M : ℝ) / ((B.card : ℝ) - M)) := by
    have hsub : P.support ⊆ Finset.univ.image (fun α : B => toMvMonomial α.1) := by
      intro e he
      obtain ⟨α, hαB, rfl⟩ := hsupp e he
      exact Finset.mem_image.mpr ⟨⟨α, hαB⟩, Finset.mem_univ _, rfl⟩
    have hinj : Set.InjOn (fun α : B => toMvMonomial α.1) (Finset.univ : Finset B) :=
      fun _ _ _ _ h => Subtype.ext (toMvMonomial_injective h)
    calc
      (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|)
        ≤ ∑ e ∈ Finset.univ.image (fun α : B => toMvMonomial α.1),
            |((P.coeff e : ℤ) : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      _ = ∑ α : B, |((P.coeff (toMvMonomial α.1) : ℤ) : ℝ)| := Finset.sum_image hinj
      _ = ∑ α : B, |(tB α : ℝ)| :=
          Finset.sum_congr rfl fun α _ => by rw [hcoeff α]
      _ = ∑ j : Fin B.card, |(t j : ℝ)| := by
          refine Fintype.sum_equiv eEquiv _ _ fun α => by simp [tB]
      _ ≤ (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L'‖) ^
            ((M : ℝ) / ((B.card : ℝ) - M)) := hl1
      _ = (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L‖) ^
            ((M : ℝ) / ((B.card : ℝ) - M)) := by
          rw [hnorm_eq]
  exact ⟨P, hP0, hhom, hsupp, hvan, hl1_poly⟩

/-- **Three-Place Balanced Auxiliary Polynomial Existence** (Step 7 of Theorem 7.1):
Given `m ≥ 1`, `d ≥ 2`, multidegree `r : Fin m → ℕ` with `∀ h, 0 < r h`, place-coordinate
weights `w : Fin 3 × Fin d → Fin m → ℝ` (for places `{∞, 2, 3}` and coordinates `Fin d`),
and tolerance `δ > 0` satisfying the Chebyshev threshold
`∑ p : Fin 3 × Fin d, (∑ h : Fin m, (w p h) ^ 2) / (d * δ ^ 2) < 1 / 2`,
let `B` be the `Finset` of three-place balanced monomials. Then `B` contains more than half of all
monomials in `multiMono m d r`, and for any `M < B.card` integer linear constraints
`L : Matrix (Fin M) B ℤ` (e.g. vanishing of weighted derivatives along the hyperplanes), there
exists a nonzero integer multihomogeneous polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` of
multidegree `r`, supported only on `B`, satisfying `L`, and with controlled `ℓ₁`-norm. -/
theorem exists_three_place_balanced_aux_poly {m d M : ℕ} (hd : 2 ≤ d)
    (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (w : Fin 3 × Fin d → Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hfrac : ∑ p : Fin 3 × Fin d, (∑ h : Fin m, (w p h) ^ 2) / ((d : ℝ) * δ ^ 2) < 1 / 2)
    (eIdx : Fin (3 * d) ≃ Fin 3 × Fin d) :
    let B := balancedMono m d r (fun j => w (eIdx j)) (fun j => (eIdx j).2) δ
    ∀ (_hMB : M < B.card) (_L : Matrix (Fin M) B ℤ),
      (multiMono m d r).card / 2 < B.card ∧
        ∃ P : MvPolynomial (Fin m × Fin d) ℤ,
          P ≠ 0 ∧
          IsMultiHomogeneous r P ∧
          (∀ e ∈ P.support, ∃ α ∈ B, e = toMvMonomial α) ∧
          (∀ i : Fin M, (∑ α : B, _L i α * P.coeff (toMvMonomial α.1)) = 0) ∧
          (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|) ≤
            (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖_L‖) ^
              ((M : ℝ) / ((B.card : ℝ) - M)) := by
  intro B hMB L
  have hdpos : 0 < d := lt_of_lt_of_le (by omega) hd
  have hfrac' : ∑ j : Fin (3 * d),
      (∑ h : Fin m, (w (eIdx j) h) ^ 2) / ((d : ℝ) * δ ^ 2) < 1 / 2 := by
    rw [Fintype.sum_equiv eIdx _ (fun p => (∑ h : Fin m, (w p h) ^ 2) / ((d : ℝ) * δ ^ 2))
      fun _ => rfl]
    exact hfrac
  obtain ⟨hhalf, _⟩ := exists_balanced_monomial_subset hdpos r hr
    (fun j => w (eIdx j)) (fun j => (eIdx j).2) hδ hfrac'
  have hBsub : B ⊆ multiMono m d r := Finset.filter_subset _ _
  exact ⟨hhalf, exists_balanced_aux_poly B hBsub hMB L⟩

end BalancedAuxiliaryPolynomial

end Erdos1062
