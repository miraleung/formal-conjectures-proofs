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
public import Erdos1062.Ws43.Erdos1062Lattice

/-!
# Davenport's Rounding Lemma in `ℝ^N` and LLL Successive-Minima Bounds

This module proves:
1. `davenport_pivot_perm` & `davenport_rounding`: Davenport's lemma in `ℝ^N` (`N ≥ 1`),
   producing a coordinate permutation `π` and an integral triangular basis change
   `w_b = v_b - ∑_{a < b} c_{a,b} w_a` (`c_{a,b} ∈ ℤ`) with `|w_b (π i)| ≤ C_N * min (R b) (R i)`.
2. `euclidNorm_zRowBasis_le_pow_succMin`, `succMin_BqMat_zero_ge`, and `prod_succMin_BqMat_le`:
   upper and lower bounds on LLL-reduced bases and successive minima of `BqMat A cInf c2 c3 q`.
-/

@[expose] public section


open scoped BigOperators Matrix
open Erdos1062

namespace Erdos1062Davenport

section DavenportLemma

def leadSubmatrix {N : ℕ} (v : Fin N → (Fin N → ℝ)) (π : Equiv.Perm (Fin N))
    (k : ℕ) (hk : k ≤ N) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a i => v ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩)

/-- Backward Laplace-expansion step: if `M = leadSubmatrix v π (m + 1)` has
`|M.det| ≥ L * (m + 1) * R m`, then swapping `Fin.last m` with some `j : Fin (m + 1)` in `π`
gives `|leadSubmatrix v π' m| ≥ L`. -/
private lemma davenport_pivot_step {N m : ℕ} (hm : m + 1 ≤ N)
    (v : Fin N → (Fin N → ℝ)) (R : Fin N → ℝ) (hR : 0 < R ⟨m, by omega⟩)
    (hv : ∀ i : Fin N, |v ⟨m, by omega⟩ i| ≤ R ⟨m, by omega⟩)
    (π : Equiv.Perm (Fin N)) {L : ℝ} (_hL : 0 ≤ L)
    (hdet : L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ ≤
      |(leadSubmatrix v π (m + 1) hm).det|) :
    ∃ π' : Equiv.Perm (Fin N),
      (∀ x : Fin N, m + 1 ≤ x.1 → π' x = π x) ∧
      (∀ (k : ℕ) (_hk1 : m + 1 ≤ k) (hk2 : k ≤ N),
        |(leadSubmatrix v π' k hk2).det| = |(leadSubmatrix v π k hk2).det|) ∧
      L ≤ |(leadSubmatrix v π' m (by omega)).det| := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := leadSubmatrix v π (m + 1) hm
  let i₀ : Fin (m + 1) := Fin.last m
  have hexp : M.det = ∑ j : Fin (m + 1),
      (-1 : ℝ) ^ ((i₀ : ℕ) + (j : ℕ)) * M i₀ j * (M.submatrix i₀.succAbove j.succAbove).det := by
    rw [Matrix.det_succ_row M i₀]
  have htri : |M.det| ≤ ∑ j : Fin (m + 1),
      R ⟨m, by omega⟩ * |(M.submatrix i₀.succAbove j.succAbove).det| := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have h1 : |(-1 : ℝ) ^ ((i₀ : ℕ) + (j : ℕ))| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hM : |M i₀ j| ≤ R ⟨m, by omega⟩ := by
      simpa [M, leadSubmatrix, i₀] using hv (π ⟨j.1, by omega⟩)
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  have hex : ∃ j : Fin (m + 1),
      L ≤ |(M.submatrix i₀.succAbove j.succAbove).det| := by
    by_contra hlt
    push Not at hlt
    have hsum_eq : (∑ _j : Fin (m + 1), R ⟨m, by omega⟩ * L) =
        L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_strict : ∑ j : Fin (m + 1),
        R ⟨m, by omega⟩ * |(M.submatrix i₀.succAbove j.succAbove).det| <
        ∑ _j : Fin (m + 1), R ⟨m, by omega⟩ * L :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le hR.le)
        ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt _) hR⟩
    linarith
  rcases hex with ⟨j, hj⟩
  let a_last : Fin N := ⟨m, by omega⟩
  let a_j : Fin N := ⟨j.1, by omega⟩
  let π' : Equiv.Perm (Fin N) := π * Equiv.swap a_last a_j
  refine ⟨π', fun x hx => ?_, ?_, ?_⟩
  · have hne1 : x ≠ a_last := fun h => by
      have := congrArg Fin.val h; dsimp [a_last] at this; omega
    have hne2 : x ≠ a_j := fun h => by
      have := congrArg Fin.val h; dsimp [a_j] at this; have := j.isLt; omega
    simp [π', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · intro k hk1 hk2
    let sw : Equiv.Perm (Fin k) := Equiv.swap ⟨m, by omega⟩ ⟨j.1, by omega⟩
    have hmat_k : leadSubmatrix v π' k hk2 = (leadSubmatrix v π k hk2).submatrix id sw := by
      ext a i
      simp only [leadSubmatrix, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      congr 1
      change π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) = π ⟨(sw i).1, by omega⟩
      congr 1
      apply Fin.ext
      dsimp [sw, a_last, a_j]
      by_cases hi1 : i.1 = m
      · have hi1'' : i = ⟨m, by omega⟩ := Fin.ext hi1
        simp [hi1'', Equiv.swap_apply_left]
      · by_cases hi2 : i.1 = j.1
        · have hi2'' : i = ⟨j.1, by omega⟩ := Fin.ext hi2
          simp [hi2'', Equiv.swap_apply_right]
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨m, by omega⟩ := fun h =>
            hi1 (congrArg Fin.val h)
          have hne2 : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨j.1, by omega⟩ := fun h =>
            hi2 (congrArg Fin.val h)
          have hne1' : i ≠ ⟨m, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
          have hne2' : i ≠ ⟨j.1, by omega⟩ := fun h => hi2 (congrArg Fin.val h)
          simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
    rw [hmat_k, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, abs_mul]
    have hsign : |(Equiv.Perm.sign sw : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign sw) with h | h <;> simp [h]
    rw [hsign, one_mul]
  · -- Relate `leadSubmatrix v π' m` to `M.submatrix i₀.succAbove j.succAbove` via column perm!
    let f : Fin m → Fin m := fun i =>
      if h : i.1 < j.1 then ⟨i.1, by omega⟩
      else if h2 : i.1 = j.1 then ⟨m - 1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    -- Actually even simpler: `(M.submatrix i₀.succAbove j.succAbove)` has columns `j.succAbove`,
    -- and `π' ⟨i.1, _⟩` for `i : Fin m` is a bijection onto `{j.succAbove r | r : Fin m}`!
    let colMap : Fin m → Fin m := fun i =>
      if h : i.1 = j.1 then ⟨m - 1, by omega⟩
      else if hlt : i.1 < j.1 then ⟨i.1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    have hcol_succ : ∀ i : Fin m,
        π' ⟨i.1, by omega⟩ = π ⟨(j.succAbove (colMap i)).1, by omega⟩ := by
      intro i
      by_cases hij : i.1 = j.1
      · have hij' : (⟨i.1, by omega⟩ : Fin N) = a_j := Fin.ext hij
        rw [show π' ⟨i.1, by omega⟩ = π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) from rfl,
          hij', Equiv.swap_apply_right]
        congr 1
        ext
        simp only [colMap, hij, ↓reduceDIte]
        have hm1 : j.1 < m := by omega
        have hj_last : (⟨m - 1, by omega⟩ : Fin m).1 ≥ j.1 := by dsimp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          change j.1 ≤ (⟨m - 1, by omega⟩ : Fin m).1; omega)]
        rw [Fin.val_succ]
        dsimp [a_last]
        omega
      · by_cases hlt : i.1 < j.1
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ a_last := by
            intro h; have := congrArg Fin.val h; dsimp [a_last] at this; omega
          have hne2 : (⟨i.1, by omega⟩ : Fin N) ≠ a_j := by
            intro h; have := congrArg Fin.val h; exact hij this
          rw [show π' ⟨i.1, by omega⟩ = π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) from rfl,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          congr 1; ext
          simp only [colMap, hij, hlt, ↓reduceDIte]
          rw [Fin.succAbove_of_castSucc_lt _ _ (by
            change (⟨i.1, by omega⟩ : Fin m).1 < j.1; exact hlt)]
          rfl
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ a_last := by
            intro h; have := congrArg Fin.val h; dsimp [a_last] at this; omega
          have hne2 : (⟨i.1, by omega⟩ : Fin N) ≠ a_j := by
            intro h; have := congrArg Fin.val h; exact hij this
          rw [show π' ⟨i.1, by omega⟩ = π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) from rfl,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          congr 1; ext
          simp only [colMap, hij, hlt, ↓reduceDIte]
          have hge : j.1 ≤ (⟨i.1 - 1, by omega⟩ : Fin m).1 := by dsimp; omega
          rw [Fin.succAbove_of_le_castSucc _ _ (by
            change j.1 ≤ (⟨i.1 - 1, by omega⟩ : Fin m).1; exact hge)]
          dsimp; omega
    have hcol_inj : Function.Injective colMap := by
      intro a b hab
      ext
      dsimp only [colMap] at hab
      split_ifs at hab <;> have h1 := congrArg (Fin.val : Fin m → ℕ) hab <;> dsimp at h1 <;> omega
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective colMap (Finite.injective_iff_bijective.mp hcol_inj)
    have hmat_eq : leadSubmatrix v π' m (by omega) =
        (M.submatrix i₀.succAbove j.succAbove).submatrix id σ := by
      ext a i
      simp only [leadSubmatrix, Matrix.submatrix_apply, id_eq, M, i₀, Fin.succAbove_last,
        Matrix.of_apply]
      exact congrArg (v _) (hcol_succ i)
    rw [hmat_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    exact hj

/-- **Davenport Pivot Permutation**: given `v : Fin N → (Fin N → ℝ)` and `R : Fin N → ℝ` with
`|v b i| ≤ R b` and `c₀ * ∏ b, R b ≤ |(Matrix.of v).det|`, there is `π : Equiv.Perm (Fin N)` such
that every `k × k` leading submatrix (`1 ≤ k ≤ N`) has
`(c₀ / N!) * ∏_{a < k} R a ≤ |(leadSubmatrix v π k).det|`. -/
theorem davenport_pivot_perm {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N → (Fin N → ℝ)) (R : Fin N → ℝ)
    (hR_pos : ∀ b, 0 < R b) (hv : ∀ b i, |v b i| ≤ R b)
    {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hdet : c₀ * (∏ b : Fin N, R b) ≤ |(Matrix.of v).det|) :
    ∃ π : Equiv.Perm (Fin N),
      ∀ (k : ℕ) (hk : k ≤ N),
        (c₀ / (Nat.factorial N : ℝ)) * (∏ a : Fin k, R ⟨a.1, by omega⟩) ≤
          |(leadSubmatrix v π k hk).det| := by
  have hback : ∀ t : ℕ, t ≤ N →
      ∃ π : Equiv.Perm (Fin N),
        (c₀ * ((Nat.factorial (N - t) : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
          (∏ a : Fin (N - t), R ⟨a.1, by omega⟩) ≤
            |(leadSubmatrix v π (N - t) (by omega)).det| ∧
        ∀ (k : ℕ) (hk1 : N - t ≤ k) (hk2 : k ≤ N),
          (c₀ * ((Nat.factorial k : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
            (∏ a : Fin k, R ⟨a.1, by omega⟩) ≤
              |(leadSubmatrix v π k hk2).det| := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Equiv.refl _, ?_, ?_⟩
      · simp only [Nat.sub_zero]
        have hfac0 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        rw [mul_div_cancel_right₀ _ hfac0]
        simpa [leadSubmatrix] using hdet
      · intro k hk1 hk2
        have hkN : k = N := by omega
        subst hkN
        have hfac0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [mul_div_cancel_right₀ _ hfac0]
        simpa [leadSubmatrix] using hdet
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ_cur, hπ_all⟩ := ih (by omega)
      set m := N - (t + 1)
      have hm_eq : N - t = m + 1 := by omega
      have hfac_eq : ((Nat.factorial (m + 1) : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hprod_eq : (∏ a : Fin (N - t), R ⟨a.1, by omega⟩) =
          (∏ a : Fin m, R ⟨a.1, by omega⟩) * R ⟨m, by omega⟩ := by
        have : ∀ (k : ℕ) (hk : k ≤ N) (hkm : k = m + 1),
            (∏ a : Fin k, R ⟨a.1, by omega⟩) =
              (∏ a : Fin m, R ⟨a.1, by omega⟩) * R ⟨m, by omega⟩ := by
          intro k hk hkm; subst hkm
          rw [Fin.prod_univ_castSucc]; rfl
        exact this (N - t) (by omega) hm_eq
      let L : ℝ := (c₀ * ((Nat.factorial m : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
        (∏ a : Fin m, R ⟨a.1, by omega⟩)
      have hL_nn : 0 ≤ L := mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Finset.prod_nonneg fun a _ => (hR_pos _).le)
      have hdet_step : L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ ≤
          |(leadSubmatrix v π (m + 1) (by omega)).det| := by
        have h1 : L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ =
            (c₀ * ((Nat.factorial (N - t) : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
              (∏ a : Fin (N - t), R ⟨a.1, by omega⟩) := by
          dsimp only [L]
          rw [show (Nat.factorial (N - t) : ℝ) = (Nat.factorial (m + 1) : ℝ) by rw [hm_eq],
            hfac_eq, hprod_eq]
          ring
        rw [h1]
        have hdet_eq : (leadSubmatrix v π (m + 1) (by omega)).det =
            (leadSubmatrix v π (N - t) (by omega)).det := by
          have : ∀ (k : ℕ) (hk : k ≤ N) (hkm : k = m + 1),
              (leadSubmatrix v π (m + 1) (by omega)).det = (leadSubmatrix v π k hk).det := by
            intro k hk hkm; subst hkm; rfl
          exact this (N - t) (by omega) hm_eq
        rw [hdet_eq]
        exact hπ_cur
      obtain ⟨π', hπ'_fix, hπ'_keep, hπ'_det⟩ :=
        davenport_pivot_step (by omega) v R (hR_pos _) (hv _) π hL_nn hdet_step
      refine ⟨π', hπ'_det, fun k hk1 hk2 => ?_⟩
      by_cases hkm : k = m
      · subst hkm; exact hπ'_det
      · have hk_ge : N - t ≤ k := by omega
        rw [hπ'_keep k (by omega) hk2]
        exact hπ_all k hk_ge hk2
  obtain ⟨π, _, hπ_all⟩ := hback N le_rfl
  refine ⟨π, fun k hk => ?_⟩
  have h1 := hπ_all k (by omega) hk
  have hfac_ge : (1 : ℝ) ≤ ((Nat.factorial k : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hdiv_le : c₀ / (Nat.factorial N : ℝ) ≤
      c₀ * ((Nat.factorial k : ℕ) : ℝ) / (Nat.factorial N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right hc0 hfac_ge
  exact le_trans (mul_le_mul_of_nonneg_right hdiv_le
    (Finset.prod_nonneg fun _ _ => (hR_pos _).le)) h1

noncomputable def davenportRecConst (N : ℕ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | b + 1 =>
    let prev := davenportRecConst N c₀ b
    let K₀ := (Nat.factorial N : ℝ) / c₀
    max prev (1 + ((b + 1 : ℕ) : ℝ) *
      (K₀ * ((Nat.factorial (b + 1) : ℕ) : ℝ) * prev ^ b + 1 / 2) * prev)

lemma one_le_davenportRecConst (N : ℕ) {c₀ : ℝ} (_hc0 : 0 < c₀) (b : ℕ) :
    1 ≤ davenportRecConst N c₀ b := by
  induction b with
  | zero => simp [davenportRecConst]
  | succ b ih => exact ih.trans (le_max_left _ _)

lemma davenportRecConst_mono (N : ℕ) (c₀ : ℝ) : Monotone (davenportRecConst N c₀) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

/-- **Davenport Rounding Lemma in `ℝ^N`**: given `v : Fin N → (Fin N → ℝ)`, `R : Fin N → ℝ`
positive and monotone, `|v b i| ≤ R b`, and `c₀ * ∏ b, R b ≤ |(Matrix.of v).det|` (`0 < c₀`),
there exist `π : Equiv.Perm (Fin N)`, `w : Fin N → (Fin N → ℝ)`, and `c : Fin N → Fin N → ℤ`
such that `w b = v b - ∑ a : Fin N, if a < b then (c a b : ℝ) • w a else 0` and
`|w b (π i)| ≤ davenportRecConst N c₀ N * min (R b) (R i)` for all `b, i : Fin N`. -/
theorem davenport_rounding {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N → (Fin N → ℝ)) (R : Fin N → ℝ)
    (hR_pos : ∀ b, 0 < R b) (hR_mono : Monotone R)
    (hv : ∀ b i, |v b i| ≤ R b)
    {c₀ : ℝ} (hc0 : 0 < c₀) (hdet : c₀ * (∏ b : Fin N, R b) ≤ |(Matrix.of v).det|) :
    ∃ (π : Equiv.Perm (Fin N)) (w : Fin N → (Fin N → ℝ)) (c : Fin N → Fin N → ℤ),
      (∀ b : Fin N, w b = v b - ∑ a : Fin N, if a < b then (c a b : ℝ) • w a else 0) ∧
      (∀ b i : Fin N, |w b (π i)| ≤ davenportRecConst N c₀ N * min (R b) (R i)) := by
  obtain ⟨π, hπ⟩ := davenport_pivot_perm hN v R hR_pos hv hc0.le hdet
  let K₀ : ℝ := (Nat.factorial N : ℝ) / c₀
  have hK₀_pos : 0 < K₀ := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) hc0
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (w : Fin N → (Fin N → ℝ)) (c : Fin N → Fin N → ℤ),
        (∀ b : Fin N, b.1 < k →
          w b = v b - ∑ a : Fin N, if a < b then (c a b : ℝ) • w a else 0) ∧
        (∀ b : Fin N, b.1 < k → ∀ i : Fin N,
          |w b (π i)| ≤ davenportRecConst N c₀ k * min (R b) (R i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨v, fun _ _ => 0, fun _ hb => (Nat.not_lt_zero _ hb).elim,
        fun _ hb => (Nat.not_lt_zero _ hb).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨w_p, c_p, hw_p, hwb_p⟩ := ih (by omega)
      set prev := davenportRecConst N c₀ k
      have hprev1 : 1 ≤ prev := one_le_davenportRecConst N hc0 k
      by_cases hk0 : k = 0
      · subst hk0
        let b₀ : Fin N := ⟨0, by omega⟩
        refine ⟨fun b => if b = b₀ then v b₀ else w_p b, fun _ _ => 0, ?_, ?_⟩
        · intro b hb
          have hbb : b = b₀ := Fin.ext (by dsimp [b₀]; omega)
          subst hbb
          simp only [↓reduceIte]
          have hsum0 : (∑ a : Fin N, if a < b₀ then ((0 : ℤ) : ℝ) •
              (if a = b₀ then v b₀ else w_p a) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by split_ifs <;> simp
          rw [hsum0, sub_zero]
        · intro b hb i
          have hbb : b = b₀ := Fin.ext (by dsimp [b₀]; omega)
          subst hbb
          simp only [↓reduceIte]
          have hR_min : min (R b₀) (R i) = R b₀ :=
            min_eq_left (hR_mono (Fin.le_def.mpr (Nat.zero_le _)))
          rw [hR_min]
          have h1 : (1 : ℝ) ≤ davenportRecConst N c₀ 1 := one_le_davenportRecConst N hc0 1
          calc |v b₀ (π i)| ≤ R b₀ := hv b₀ (π i)
            _ = 1 * R b₀ := (one_mul _).symm
            _ ≤ davenportRecConst N c₀ 1 * R b₀ :=
                mul_le_mul_of_nonneg_right h1 (hR_pos b₀).le
      · -- `1 ≤ k`, solve `k × k` system for `b_k := ⟨k, hk⟩`.
        let b_k : Fin N := ⟨k, hk⟩
        let W_k : Matrix (Fin k) (Fin k) ℝ := leadSubmatrix w_p π k (by omega)
        let M_k : Matrix (Fin k) (Fin k) ℝ := leadSubmatrix v π k (by omega)
        let U_k : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a a' =>
          if a' = a then 1
          else if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ)
          else 0
        have hMW : M_k = U_k * W_k := by
          ext a i
          simp only [M_k, W_k, leadSubmatrix, Matrix.mul_apply, U_k, Matrix.of_apply]
          have ha_eq := hw_p ⟨a.1, by omega⟩ a.isLt
          have hval := congrFun ha_eq (π ⟨i.1, by omega⟩)
          simp only [Pi.sub_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
            Pi.smul_apply, smul_eq_mul] at hval
          have hv_eq : v ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) =
              w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) +
                ∑ x : Fin N, if x < ⟨a.1, by omega⟩ then
                  (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0 := by
            linarith [hval]
          rw [hv_eq]
          -- Collapse `∑ x : Fin N, if x < a` to `∑ a' : Fin k, if a' < a`.
          have hsum_N : (∑ x : Fin N, if x < ⟨a.1, by omega⟩ then
              (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0) =
              ∑ a' : Fin k, if a' < a then
                (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) *
                  w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0 := by
            have hsub : (∑ x : Fin N, if x < ⟨a.1, by omega⟩ then
                (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin N => x.1 < k),
                  if x < ⟨a.1, by omega⟩ then
                    (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0 := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N => x.1 < k)]
              have h0 : (∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ x.1 < k),
                  if x < ⟨a.1, by omega⟩ then
                    (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0) = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have hnx := (Finset.mem_filter.mp hx).2
                  rw [ite_eq_right]; intro hlt; exact hnx (lt_trans hlt a.isLt)
              rw [h0, add_zero]
            rw [hsub]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
              (fun a' _ => ⟨⟨a'.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a'.isLt⟩,
                Fin.ext rfl⟩)
              (fun x _ => by simp [Fin.lt_def])
          rw [hsum_N]
          have hsum_U : (∑ a' : Fin k, (if a' = a then (1 : ℝ) else
              if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) else 0) *
                w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩)) =
              w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) +
                ∑ a' : Fin k, if a' < a then
                  (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) *
                    w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0 := by
            have hsplit : ∀ a' : Fin k,
                (if a' = a then (1 : ℝ) else
                  if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) else 0) *
                    w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) =
                (if a' = a then w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0) +
                  (if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) *
                    w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0) := by
              intro a'
              by_cases ha' : a' = a
              · subst ha'; simp
              · have hnl : ¬ (a' < a' ∧ False) := by simp
                by_cases hlt : a' < a <;> simp [ha', hlt]
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp
          rw [hsum_U]
        have hU_det : U_k.det = 1 := by
          have hUt_tri : U_kᵀ.BlockTriangular id := by
            intro a a' hlt
            have hlt' : a' < a := hlt
            simp [U_k, hlt'.ne', not_lt.mpr hlt'.le]
          rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hUt_tri]
          refine Finset.prod_eq_one fun a _ => ?_
          simp [U_k]
        have hW_det : W_k.det = M_k.det := by
          rw [hMW, Matrix.det_mul, hU_det, one_mul]
        have hW_det_ge : (1 / K₀) * (∏ a : Fin k, R ⟨a.1, by omega⟩) ≤ |W_k.det| := by
          rw [hW_det, show (1 / K₀) = c₀ / (Nat.factorial N : ℝ) by
            dsimp [K₀]; rw [one_div_div]]
          exact hπ k (by omega)
        have hW_det_pos : 0 < |W_k.det| := lt_of_lt_of_le (mul_pos (div_pos one_pos hK₀_pos)
          (Finset.prod_pos fun a _ => hR_pos _)) hW_det_ge
        have hW_det_ne : W_kᵀ.det ≠ 0 := by
          rw [Matrix.det_transpose]; exact abs_pos.mp hW_det_pos
        let rhs : Fin k → ℝ := fun i => v b_k (π ⟨i.1, by omega⟩)
        let t : Fin k → ℝ := (W_kᵀ.det)⁻¹ • (W_kᵀ.cramer rhs)
        have ht_sol : ∀ i : Fin k, ∑ a : Fin k,
            w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) * t a = v b_k (π ⟨i.1, by omega⟩) := by
          intro i
          have h1 : W_kᵀ *ᵥ t = rhs := by
            dsimp only [t]
            rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hW_det_ne,
              one_smul]
          have h2 := congrFun h1 i
          simpa [Matrix.mulVec, dotProduct, W_k, leadSubmatrix, rhs, mul_comm] using h2
        have ht_bnd : ∀ a : Fin k, |t a| ≤
            K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
              (R b_k / R ⟨a.1, by omega⟩) := by
          intro a
          have hca : t a = (W_kᵀ.det)⁻¹ * (W_kᵀ.updateCol a rhs).det := by
            dsimp only [t]
            rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
          rw [hca, abs_mul, abs_inv, Matrix.det_transpose]
          have hup_le : |(W_kᵀ.updateCol a rhs).det| ≤
              ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩) := by
            rw [Matrix.det_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ σ : Equiv.Perm (Fin k),
                |Equiv.Perm.sign σ • ∏ i : Fin k, (W_kᵀ.updateCol a rhs) (σ i) i| ≤
                  prev ^ (k - 1) * (∏ a' : Fin k, R ⟨a'.1, by omega⟩) *
                    (R b_k / R ⟨a.1, by omega⟩) := by
              intro σ
              rw [Units.smul_def, zsmul_eq_mul, abs_mul]
              have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
              rw [hsign, one_mul, Finset.abs_prod]
              have hfac : ∀ i : Fin k, |(W_kᵀ.updateCol a rhs) (σ i) i| ≤
                  if i = a then R b_k else prev * R ⟨i.1, by omega⟩ := by
                intro i
                by_cases hia : i = a
                · subst hia
                  simp only [Matrix.updateCol_self, ↓reduceIte]
                  exact hv b_k (π ⟨(σ i).1, by omega⟩)
                · simp only [Matrix.updateCol_ne hia, Matrix.transpose_apply,
                    W_k, leadSubmatrix, Matrix.of_apply]
                  rw [ite_eq_right hia]
                  have h2 : |w_p ⟨i.1, by omega⟩ (π ⟨(σ i).1, by omega⟩)| ≤
                      prev * min (R ⟨i.1, by omega⟩) (R ⟨(σ i).1, by omega⟩) :=
                    hwb_p ⟨i.1, by omega⟩ i.isLt ⟨(σ i).1, by omega⟩
                  exact h2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
                    (zero_le_one.trans hprev1))
              calc ∏ i : Fin k, |(W_kᵀ.updateCol a rhs) (σ i) i|
                  ≤ ∏ i : Fin k, (if i = a then R b_k else prev * R ⟨i.1, by omega⟩) :=
                    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hfac i
                _ = R b_k * ∏ i ∈ Finset.univ.erase a, (prev * R ⟨i.1, by omega⟩) := by
                    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ite_eq_left rfl]
                    congr 1
                    refine Finset.prod_congr rfl fun i hi => ?_
                    rw [ite_eq_right (Finset.mem_erase.mp hi).1]
                _ = R b_k * (prev ^ (k - 1) *
                      ∏ i ∈ Finset.univ.erase a, R ⟨i.1, by omega⟩) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const,
                      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
                      Fintype.card_fin]
                _ = prev ^ (k - 1) * (R ⟨a.1, by omega⟩ *
                      ∏ i ∈ Finset.univ.erase a, R ⟨i.1, by omega⟩) *
                      (R b_k / R ⟨a.1, by omega⟩) := by
                    have hRa : R ⟨a.1, by omega⟩ ≠ 0 := (hR_pos _).ne'
                    field_simp
                _ = prev ^ (k - 1) * (∏ a' : Fin k, R ⟨a'.1, by omega⟩) *
                      (R b_k / R ⟨a.1, by omega⟩) := by
                    have hprod_eq := Finset.mul_prod_erase Finset.univ
                      (fun a' : Fin k => R ⟨a'.1, by omega⟩) (Finset.mem_univ a)
                    rw [hprod_eq]
            calc ∑ σ : Equiv.Perm (Fin k),
                  |Equiv.Perm.sign σ • ∏ i : Fin k, (W_kᵀ.updateCol a rhs) (σ i) i|
                ≤ ∑ _σ : Equiv.Perm (Fin k), prev ^ (k - 1) *
                    (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩) :=
                  Finset.sum_le_sum fun σ _ => hterm σ
              _ = ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                    (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                    nsmul_eq_mul]; ring
          have hinv_le : |W_k.det|⁻¹ ≤ K₀ / (∏ a' : Fin k, R ⟨a'.1, by omega⟩) := by
            have hprod_pos : 0 < ∏ a' : Fin k, R ⟨a'.1, by omega⟩ :=
              Finset.prod_pos fun _ _ => hR_pos _
            rw [inv_le_iff_one_le_mul₀ hW_det_pos]
            have h1 := mul_le_mul_of_nonneg_left hW_det_ge (div_nonneg hK₀_pos.le hprod_pos.le)
            have hK₀_ne : K₀ ≠ 0 := hK₀_pos.ne'
            have hprod_ne : (∏ a' : Fin k, R ⟨a'.1, by omega⟩) ≠ 0 := hprod_pos.ne'
            have heq : K₀ / (∏ a' : Fin k, R ⟨a'.1, by omega⟩) *
                (1 / K₀ * (∏ a' : Fin k, R ⟨a'.1, by omega⟩)) = 1 := by field_simp
            linarith
          calc |W_k.det|⁻¹ * |(W_kᵀ.updateCol a rhs).det|
              ≤ (K₀ / (∏ a' : Fin k, R ⟨a'.1, by omega⟩)) *
                  (((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                    (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩)) :=
                mul_le_mul hinv_le hup_le (abs_nonneg _)
                  (div_nonneg hK₀_pos.le (Finset.prod_nonneg fun _ _ => (hR_pos _).le))
            _ = K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                  (R b_k / R ⟨a.1, by omega⟩) := by
                have hprod_ne : (∏ a' : Fin k, R ⟨a'.1, by omega⟩) ≠ 0 :=
                  (Finset.prod_pos fun _ _ => hR_pos _).ne'
                field_simp
        let c_vec : Fin k → ℤ := fun a => Int.floor (t a + 1 / 2)
        have hc_diff : ∀ a : Fin k, |t a - (c_vec a : ℝ)| ≤ 1 / 2 := by
          intro a
          have h1 : (c_vec a : ℝ) ≤ t a + 1 / 2 := Int.floor_le _
          have h2 : t a + 1 / 2 < (c_vec a : ℝ) + 1 := Int.lt_floor_add_one _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hc_abs : ∀ a : Fin k, |(c_vec a : ℝ)| ≤
            (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
              (R b_k / R ⟨a.1, by omega⟩) := by
          intro a
          have h1 : |(c_vec a : ℝ)| ≤ |t a| + 1 / 2 := by
            calc |(c_vec a : ℝ)| = |t a - (t a - (c_vec a : ℝ))| := by ring_nf
              _ ≤ |t a| + |t a - (c_vec a : ℝ)| := abs_sub _ _
              _ ≤ |t a| + 1 / 2 := add_le_add le_rfl (hc_diff a)
          have hR_le : 1 ≤ R b_k / R ⟨a.1, by omega⟩ := by
            rw [one_le_div (hR_pos _)]
            exact hR_mono (Fin.le_def.mpr (by dsimp [b_k]; omega))
          calc |(c_vec a : ℝ)| ≤ |t a| + 1 / 2 := h1
            _ ≤ K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                  (R b_k / R ⟨a.1, by omega⟩) + (1 / 2) * (R b_k / R ⟨a.1, by omega⟩) := by
                linarith [ht_bnd a]
            _ = (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                  (R b_k / R ⟨a.1, by omega⟩) := by ring
        let c_new : Fin N → Fin N → ℤ := fun a b =>
          if b = b_k then (if ha : a.1 < k then c_vec ⟨a.1, ha⟩ else 0) else c_p a b
        let w_k : Fin N → ℝ := v b_k - ∑ a : Fin N, if a < b_k then (c_new a b_k : ℝ) • w_p a
          else 0
        let w_new : Fin N → (Fin N → ℝ) := fun b => if b = b_k then w_k else w_p b
        refine ⟨w_new, c_new, ?_, ?_⟩
        · intro b hb
          by_cases hbb : b = b_k
          · subst hbb
            dsimp only [w_new, w_k]
            rw [ite_eq_left rfl]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a < b_k
            · have hne : a ≠ b_k := ha.ne
              rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hne]
            · rw [ite_eq_right ha, ite_eq_right ha]
          · have hlt : b.1 < k := by
              have : b.1 ≠ k := fun h => hbb (Fin.ext h)
              omega
            dsimp only [w_new]
            rw [ite_eq_right hbb, hw_p b hlt]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a < b
            · have ha_ne : a ≠ b_k := fun h => by
                have hval := congrArg Fin.val h; dsimp [b_k] at hval
                have hlt_a : a.1 < b.1 := Fin.lt_def.mp ha
                omega
              dsimp only [w_new, c_new]
              rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right ha_ne, ite_eq_right hbb]
            · rw [ite_eq_right ha, ite_eq_right ha]
        · intro b hb i
          by_cases hbb : b = b_k
          · subst hbb
            simp only [w_new, ↓reduceIte]
            have hw_sum : w_k (π i) = v b_k (π i) - ∑ a : Fin k,
                (c_vec a : ℝ) * w_p ⟨a.1, by omega⟩ (π i) := by
              dsimp only [w_k]
              simp only [Pi.sub_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
                Pi.smul_apply, smul_eq_mul]
              congr 1
              have hsub : (∑ a : Fin N, if a < b_k then (c_new a b_k : ℝ) * w_p a (π i) else 0) =
                  ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 < k),
                    (c_new a b_k : ℝ) * w_p a (π i) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N => a.1 < k)]
                have h1 : (∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 < k),
                    if a < b_k then (c_new a b_k : ℝ) * w_p a (π i) else 0) =
                    ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 < k),
                      (c_new a b_k : ℝ) * w_p a (π i) :=
                  Finset.sum_congr rfl fun a ha => by
                    rw [ite_eq_left (Fin.lt_def.mpr (Finset.mem_filter.mp ha).2)]
                have h2 : (∑ a ∈ Finset.univ.filter (fun a : Fin N => ¬ a.1 < k),
                    if a < b_k then (c_new a b_k : ℝ) * w_p a (π i) else 0) = 0 :=
                  Finset.sum_eq_zero fun a ha => by
                    rw [ite_eq_right]; exact (Finset.mem_filter.mp ha).2
                rw [h1, h2, add_zero]
              rw [hsub]
              refine Finset.sum_bij (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
                (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
                  Fin.ext rfl⟩)
                (fun a ha => by
                  have ha' : a.1 < k := (Finset.mem_filter.mp ha).2
                  simp [c_new, ha'])
            rw [hw_sum]
            have hC_ge : 1 + ((k : ℝ)) *
                (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) * prev ≤
                davenportRecConst N c₀ (k + 1) := by
              -- Note `davenportRecConst N c₀ (k + 1)` has `k + 1` and `prev^k`, which is `≥`!
              have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              have hfac1 : ((Nat.factorial k : ℕ) : ℝ) ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega)
              have hpow1 : prev ^ (k - 1) ≤ prev ^ k :=
                pow_le_pow_right₀ hprev1 (Nat.sub_le k 1)
              have h1 : 1 + (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                  prev ≤ 1 + ((k + 1 : ℕ) : ℝ) *
                    (K₀ * ((Nat.factorial (k + 1) : ℕ) : ℝ) * prev ^ k + 1 / 2) * prev := by
                gcongr
              exact h1.trans (le_max_right _ _)
            by_cases hik : i.1 < k
            · have hi_min : min (R b_k) (R i) = R i :=
                min_eq_right (hR_mono (Fin.le_def.mpr (by dsimp [b_k]; omega)))
              rw [hi_min]
              have hsol := ht_sol ⟨i.1, hik⟩
              have hdiff_eq : v b_k (π i) - ∑ a : Fin k,
                  (c_vec a : ℝ) * w_p ⟨a.1, by omega⟩ (π i) =
                  ∑ a : Fin k, (t a - (c_vec a : ℝ)) * w_p ⟨a.1, by omega⟩ (π i) := by
                rw [← hsol, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hdiff_eq]
              calc |∑ a : Fin k, (t a - (c_vec a : ℝ)) * w_p ⟨a.1, by omega⟩ (π i)|
                  ≤ ∑ a : Fin k, |t a - (c_vec a : ℝ)| * |w_p ⟨a.1, by omega⟩ (π i)| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                    rw [abs_mul]
                _ ≤ ∑ _a : Fin k, (1 / 2) * (prev * R i) := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    refine mul_le_mul (hc_diff a) ?_ (abs_nonneg _) (by norm_num)
                    exact (hwb_p ⟨a.1, by omega⟩ a.isLt i).trans
                      (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hprev1))
                _ = ((k : ℝ) * (1 / 2) * prev) * R i := by
                    simp [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ (1 + (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                      prev) * R i := by
                    refine mul_le_mul_of_nonneg_right ?_ (hR_pos i).le
                    have hnn : 0 ≤ K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) := by
                      positivity
                    have hprev_nn : 0 ≤ prev := zero_le_one.trans hprev1
                    have hmul_le : (k : ℝ) * (1 / 2) * prev ≤
                        (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                          prev :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hprev_nn
                    linarith
                _ ≤ davenportRecConst N c₀ (k + 1) * R i :=
                    mul_le_mul_of_nonneg_right hC_ge (hR_pos i).le
            · have hi_min : min (R b_k) (R i) = R b_k :=
                min_eq_left (hR_mono (Fin.le_def.mpr (by dsimp [b_k]; omega)))
              rw [hi_min]
              calc |v b_k (π i) - ∑ a : Fin k, (c_vec a : ℝ) * w_p ⟨a.1, by omega⟩ (π i)|
                  ≤ |v b_k (π i)| + ∑ a : Fin k, |(c_vec a : ℝ)| *
                      |w_p ⟨a.1, by omega⟩ (π i)| := by
                    refine (abs_sub_le _ 0 _).trans ?_
                    rw [sub_zero, zero_sub, abs_neg]
                    refine add_le_add le_rfl ?_
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                    rw [abs_mul]
                _ ≤ R b_k + ∑ _a : Fin k,
                      ((K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) * prev) *
                        R b_k := by
                    refine add_le_add (hv b_k (π i)) (Finset.sum_le_sum fun a _ => ?_)
                    have hwa : |w_p ⟨a.1, by omega⟩ (π i)| ≤ prev * R ⟨a.1, by omega⟩ :=
                      (hwb_p ⟨a.1, by omega⟩ a.isLt i).trans
                        (mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hprev1))
                    have hmul := mul_le_mul (hc_abs a) hwa (abs_nonneg _)
                      (mul_nonneg (by positivity) (div_nonneg (hR_pos _).le (hR_pos _).le))
                    have hRa : R ⟨a.1, by omega⟩ ≠ 0 := (hR_pos _).ne'
                    have heq : (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                        (R b_k / R ⟨a.1, by omega⟩) * (prev * R ⟨a.1, by omega⟩) =
                        (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) * prev *
                          R b_k := by field_simp
                    linarith
                _ = (1 + (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                      prev) * R b_k := by
                    simp [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ davenportRecConst N c₀ (k + 1) * R b_k :=
                    mul_le_mul_of_nonneg_right hC_ge (hR_pos b_k).le
          · have hlt : b.1 < k := by
              have : b.1 ≠ k := fun h => hbb (Fin.ext h)
              omega
            simp only [w_new, hbb, ↓reduceIte]
            exact (hwb_p b hlt i).trans (mul_le_mul_of_nonneg_right
              (davenportRecConst_mono N c₀ (Nat.le_succ k)) (le_min (hR_pos b).le (hR_pos i).le))
  obtain ⟨w, c, hw, hwb⟩ := hind N le_rfl
  exact ⟨π, w, c, fun b => hw b b.isLt, fun b i => hwb b b.isLt i⟩

end DavenportLemma

section LLLBounds

/-- For any LLL-reduced basis `b = zRowBasis B Z`, `‖gsVec b j‖ ≤ (√2)^(n-1) * λ_j`. -/
lemma euclidNorm_gsVec_le_pow_succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) (j : Fin n) :
    euclidNorm (gsVec (zRowBasis B Z) j) ≤ (Real.sqrt 2) ^ (n - 1) * succMin B j := by
  let b := zRowBasis B Z
  have hpow_pos : (0 : ℝ) < (Real.sqrt 2) ^ (n - 1) :=
    pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  rw [← div_le_iff₀' hpow_pos]
  apply le_csInf (succMin_set_nonempty B hB j)
  rintro R ⟨v, hv_lat, hv_li, hv_norm⟩
  rw [div_le_iff₀' hpow_pos]
  let w : Fin j.val → (Fin n → ℝ) := fun i => b ⟨i.val, lt_trans i.isLt j.isLt⟩
  have hex : ∃ t : Fin (j.val + 1),
      ¬ (v t ∈ Submodule.span ℝ (Set.range w)) := by
    by_contra hall
    push Not at hall
    have hspan_le : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range w) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hall t
    have hrank1 := finrank_span_eq_card hv_li
    have hrank2 : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤ j.val := by
      have hcard := finrank_span_le_card (R := ℝ) (M := Fin n → ℝ) (Set.range w)
      refine hcard.trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hrank_le : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range w)) := Submodule.finrank_mono hspan_le
    rw [hrank1] at hrank_le
    simp only [Fintype.card_fin] at hrank_le
    omega
  rcases hex with ⟨t, ht_not⟩
  have hvt_lat := hv_lat t
  have hvt_norm := hv_norm t
  obtain ⟨z, hz_eq⟩ := hvt_lat
  let y : Fin n → ℤ := Zᵀ.adjugate *ᵥ z
  let u : Fin n → ℤ := Z.det • y
  have hu_eq : Zᵀ *ᵥ u = z := by
    have h1 : Zᵀ * Zᵀ.adjugate = Z.det • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose]
    calc Zᵀ *ᵥ u
        = Z.det • (Zᵀ *ᵥ (Zᵀ.adjugate *ᵥ z)) := by
            dsimp only [u, y]; rw [Matrix.mulVec_smul]
      _ = Z.det • ((Zᵀ * Zᵀ.adjugate) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = (Z.det * Z.det) • z := by
          rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      _ = z := by rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
  have hvt_sum : v t = ∑ i : Fin n, (u i : ℝ) • b i := by
    rw [hz_eq]
    have hz_sum : z = ∑ i : Fin n, u i • Z i := by
      ext r
      have := congrFun hu_eq r
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this.symm
    ext r
    have hz_x : ∀ x : Fin n, z x = ∑ i : Fin n, u i * Z i x := fun x => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz_sum x
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [b]
    simp_rw [hz_x, Int.cast_sum, Finset.mul_sum, Int.cast_mul, zRowBasis, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hex_ge : ∃ i : Fin n, j ≤ i ∧ u i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht_not
    rw [hvt_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i.val, hij⟩, rfl⟩
    · have hu0 : u i = 0 := hall i (not_lt.mp hij)
      simp [hu0]
  have hi_ne : ∃ i : Fin n, j ≤ i ∧ u i ≠ 0 ∧ ∀ i' : Fin n, i < i' → u i' = 0 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun i => j ≤ i ∧ u i ≠ 0)
    have hS_ne : S.Nonempty := by
      rcases hex_ge with ⟨i, hij, hui⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hui⟩⟩
    let i := S.max' hS_ne
    have hi_mem := S.max'_mem hS_ne
    rw [Finset.mem_filter] at hi_mem
    refine ⟨i, hi_mem.2.1, hi_mem.2.2, fun i' hii' => ?_⟩
    by_contra hu0
    have hi'_mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans hi_mem.2.1 hii'.le, hu0⟩
    have := Finset.le_max' S i' hi'_mem
    exact absurd (lt_of_lt_of_le hii' this) (lt_irrefl _)
  rcases hi_ne with ⟨i, hij, hui_ne, hi_top⟩
  have hvt_trunc : v t = ∑ l : Fin n, if l ≤ i then (u l : ℝ) • b l else 0 := by
    rw [hvt_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hli : l ≤ i
    · rw [ite_eq_left hli]
    · rw [ite_eq_right hli, hi_top l (not_le.mp hli), Int.cast_zero, zero_smul]
  have hdot : v t ⬝ᵥ gsVec b i = (u i : ℝ) * euclidNormSq (gsVec b i) := by
    rw [hvt_trunc, sum_dotProduct]
    have hterm : ∀ l : Fin n,
        (if l ≤ i then (u l : ℝ) • b l else 0) ⬝ᵥ gsVec b i =
        if l = i then (u i : ℝ) * euclidNormSq (gsVec b i) else 0 := by
      intro l
      by_cases hli : l = i
      · subst hli
        rw [ite_eq_left (le_refl _), ite_eq_left rfl, smul_dotProduct, smul_eq_mul]
        congr 1
        conv_lhs => rw [b_eq_gsVec_add b l]
        rw [add_dotProduct, sum_dotProduct]
        have h0 : (∑ r : Fin n, (if r < l then gsCoeff b l r • gsVec b r else 0) ⬝ᵥ
            gsVec b l) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hrl : r < l
          · rw [ite_eq_left hrl, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hrl), smul_zero]
          · rw [ite_eq_right hrl, zero_dotProduct]
        rw [h0, add_zero]; rfl
      · rw [ite_eq_right hli]
        by_cases hle : l ≤ i
        · rw [ite_eq_left hle, smul_dotProduct]
          have hlt : l < i := lt_of_le_of_ne hle hli
          have hbl : b l ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin n | r ≤ l }) :=
            gsVec_mem_span_gsVec_le b l.val l (le_refl _)
          have hdot0 : b l ⬝ᵥ gsVec b i = 0 := by
            generalize b l = z_v at hbl ⊢
            induction hbl using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨r, hrl, rfl⟩
              exact gsVec_dot_gsVec_ne b (ne_of_lt (lt_of_le_of_lt hrl hlt))
            | zero => exact zero_dotProduct _
            | add a c _ _ ha hc => rw [add_dotProduct, ha, hc, add_zero]
            | smul a c _ hc => rw [smul_dotProduct, hc, smul_zero]
          rw [hdot0, smul_zero]
        · rw [ite_eq_right hle, zero_dotProduct]
    simp_rw [hterm]
    simp
  have hcs := abs_dotProduct_le_euclidNorm (v t) (gsVec b i)
  rw [hdot, abs_mul, abs_of_nonneg (euclidNormSq_nonneg _), ← euclidNorm_sq] at hcs
  have hgs_pos : 0 < euclidNorm (gsVec b i) :=
    lt_of_le_of_ne (euclidNorm_nonneg _)
      (Ne.symm (mt euclidNorm_eq_zero.mp
        (gsVec_ne_zero_of_linearIndependent (zRowBasis_linearIndependent B hB Z hZ) i)))
  have hui_ge1 : (1 : ℝ) ≤ |(u i : ℝ)| := by exact_mod_cast Int.one_le_abs hui_ne
  have hnorm_le : euclidNorm (gsVec b i) ≤ R := by
    have h1 : euclidNorm (gsVec b i) ^ 2 ≤ |(u i : ℝ)| * euclidNorm (gsVec b i) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hui_ge1
    have h2 : euclidNorm (gsVec b i) * euclidNorm (gsVec b i) ≤ R * euclidNorm (gsVec b i) := by
      have hsq : euclidNorm (gsVec b i) * euclidNorm (gsVec b i) = euclidNorm (gsVec b i) ^ 2 :=
        (sq _).symm
      rw [hsq]
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hvt_norm hgs_pos.le))
    nlinarith
  have hchain :
      euclidNorm (gsVec b j) ≤ (Real.sqrt 2) ^ (i.val - j.val) * euclidNorm (gsVec b i) := by
    have hsq := euclidNormSq_gsVec_le_pow_mul B Z hred hlov (i.val - j.val) j i (by omega)
    rw [euclidNorm, euclidNorm,
      ← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2) ^ (i.val - j.val)),
      ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, mul_comm (i.val - j.val) 2,
      pow_mul, Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_le_sqrt hsq
  have hpow_le : (Real.sqrt 2) ^ (i.val - j.val) ≤ (Real.sqrt 2) ^ (n - 1) := by
    refine pow_le_pow_right₀ ?_ (by omega)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc euclidNorm (gsVec b j)
      ≤ (Real.sqrt 2) ^ (i.val - j.val) * euclidNorm (gsVec b i) := hchain
    _ ≤ (Real.sqrt 2) ^ (n - 1) * R :=
        mul_le_mul hpow_le hnorm_le (euclidNorm_nonneg _) (by positivity)

/-- For any LLL-reduced basis `b = zRowBasis B Z`, `‖b j‖ ≤ n * (sqrt 2)^(n-1) * λ_j`. -/
lemma euclidNorm_zRowBasis_le_pow_succMin {n : ℕ} (_hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) (j : Fin n) :
    euclidNorm (zRowBasis B Z j) ≤ (n : ℝ) * (Real.sqrt 2) ^ (n - 1) * succMin B j := by
  let b := zRowBasis B Z
  have hgs_le : ∀ r : Fin n, r ≤ j →
      euclidNorm (gsVec b r) ≤ (Real.sqrt 2) ^ (n - 1) * succMin B j := by
    intro r hrj
    have h1 := euclidNorm_gsVec_le_pow_succMin B hB Z hZ hred hlov r
    have h2 : succMin B r ≤ succMin B j := succMin_mono B hB hrj
    have hpow_nn : 0 ≤ (Real.sqrt 2) ^ (n - 1) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hpow_nn)
  have htri : euclidNorm (b j) ≤
      euclidNorm (gsVec b j) + ∑ r : Fin n, if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r)
        else 0 := by
    conv_lhs => rw [b_eq_gsVec_add b j]
    have hsum : ∀ s : Finset (Fin n),
        euclidNorm (∑ r ∈ s, if r < j then gsCoeff b j r • gsVec b r else 0) ≤
          ∑ r ∈ s, if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [euclidNorm, euclidNormSq]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        refine (euclidNorm_add_le _ _).trans (add_le_add ?_ ih)
        by_cases haj : a < j
        · rw [ite_eq_left haj, ite_eq_left haj, euclidNorm_smul]
          exact mul_le_mul_of_nonneg_right (hred j a haj) (euclidNorm_nonneg _)
        · simp [haj, euclidNorm, euclidNormSq]
    refine (euclidNorm_add_le _ _).trans (add_le_add le_rfl (hsum Finset.univ))
  have hsum_le : euclidNorm (gsVec b j) +
      ∑ r : Fin n, (if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0) ≤
      ((1 : ℝ) + ((j.val : ℝ) / 2)) * ((Real.sqrt 2) ^ (n - 1) * succMin B j) := by
    have h1 : (∑ r : Fin n, if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0) ≤
        ∑ r : Fin n, if r < j then (1 / 2 : ℝ) * ((Real.sqrt 2) ^ (n - 1) * succMin B j)
          else 0 := by
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with hrj
      · exact mul_le_mul_of_nonneg_left (hgs_le r hrj.le) (by norm_num)
      · exact le_rfl
    have h2 : (∑ r : Fin n, if r < j then (1 / 2 : ℝ) * ((Real.sqrt 2) ^ (n - 1) * succMin B j)
          else 0) = ((j.val : ℝ) / 2) * ((Real.sqrt 2) ^ (n - 1) * succMin B j) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun r : Fin n => r < j)).card = j.val := by
        have hset : Finset.univ.filter (fun r : Fin n => r < j) = Finset.Iio j := by
          ext r; simp
        rw [hset, Fin.card_Iio]
      rw [hcard]; ring
    linarith [hgs_le j le_rfl, h1, h2]
  have hfac_le : (1 + (j.val : ℝ) / 2) * (Real.sqrt 2) ^ (n - 1) ≤
      (n : ℝ) * (Real.sqrt 2) ^ (n - 1) := by
    have hj1 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have h1 : 1 + (j.val : ℝ) / 2 ≤ (n : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsm_nn : 0 ≤ succMin B j := succMin_nonneg B j
  calc euclidNorm (b j)
      ≤ euclidNorm (gsVec b j) +
          ∑ r : Fin n, (if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0) := htri
    _ ≤ (1 + (j.val : ℝ) / 2) * ((Real.sqrt 2) ^ (n - 1) * succMin B j) := hsum_le
    _ = ((1 + (j.val : ℝ) / 2) * (Real.sqrt 2) ^ (n - 1)) * succMin B j := by ring
    _ ≤ ((n : ℝ) * (Real.sqrt 2) ^ (n - 1)) * succMin B j :=
        mul_le_mul_of_nonneg_right hfac_le hsm_nn
    _ = (n : ℝ) * (Real.sqrt 2) ^ (n - 1) * succMin B j := by ring

end LLLBounds

section LatticeMinBounds

open Erdos1062

lemma succMin_BqMat_zero_ge {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : IsUnit A.det) (cInf c2 c3 : Fin d → ℝ) :
    ∃ cLow : ℝ, 0 < cLow ∧ ∀ q : ℝ, 0 ≤ q →
      cLow * Real.exp (-(∑ i : Fin d, |cInf i|) * q) ≤
        succMin (BqMat A cInf c2 c3 q) ⟨0, hd⟩ := by
  let Ainv : Matrix (Fin d) (Fin d) ℚ := A⁻¹
  let M : ℝ := (∑ r : Fin d, ∑ i : Fin d, |(Ainv r i : ℝ)|) + 1
  let cLow : ℝ := 1 / (M * (d : ℝ) * (Real.sqrt 2) ^ (d - 1))
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ r : Fin d, ∑ i : Fin d, |(Ainv r i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow_pos : 0 < (Real.sqrt 2) ^ (d - 1) := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  have hcLow_pos : 0 < cLow := by positivity
  refine ⟨cLow, hcLow_pos, fun q hq => ?_⟩
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced Bq hBq
  let h0 : Fin d → ℤ := DqInt c2 c3 q *ᵥ Z ⟨0, hd⟩
  have hZ0_ne : Z ⟨0, hd⟩ ≠ 0 := by
    intro h0z
    have hdet0 : Z.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨0, hd⟩ (fun j => congrFun h0z j)
    exact (IsUnit.ne_zero hZ) hdet0
  have hDq_ne : ∀ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i ≠ 0 := fun i =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hh0_ne : h0 ≠ 0 := by
    intro hh0
    apply hZ0_ne
    ext i
    have hi := congrFun hh0 i
    simp only [h0, DqInt, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hDq_ne i)
  obtain ⟨r, hr_ne⟩ := Function.ne_iff.mp hh0_ne
  have hr_ge1 : (1 : ℝ) ≤ |(h0 r : ℝ)| := by exact_mod_cast Int.one_le_abs hr_ne
  let b0 : Fin d → ℝ := zRowBasis Bq Z ⟨0, hd⟩
  have hb0_eq : b0 = TqMat A cInf q *ᵥ (fun j => (h0 j : ℝ)) := by
    dsimp [b0, zRowBasis, Bq, BqMat, h0]
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [DqInt, Matrix.mulVec_diagonal]
  have hAr_inv : (A.map (Rat.cast : ℚ → ℝ))⁻¹ = Ainv.map (Rat.cast : ℚ → ℝ) := by
    have hA_unit : IsUnit (A.map (Rat.cast : ℚ → ℝ)).det := by
      have hdet : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
        simpa using ((Rat.castHom ℝ).map_det A).symm
      rw [hdet]
      exact Ne.isUnit (Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA))
    have hmul : A.map (Rat.castHom ℝ) * Ainv.map (Rat.castHom ℝ) = 1 := by
      rw [← Matrix.map_mul]
      have hAA : A * Ainv = 1 := Matrix.mul_nonsing_inv A hA
      rw [hAA]
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]
      dsimp [Rat.castHom]
      split_ifs <;> norm_num
    change (A.map (Rat.castHom ℝ))⁻¹ = Ainv.map (Rat.castHom ℝ)
    exact Matrix.inv_eq_right_inv hmul
  have hh0_eq : (fun j => (h0 j : ℝ)) =
      Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ
        (Matrix.diagonal (fun i => Real.exp (cInf i * q)) *ᵥ b0) := by
    have hdiag_inv : Matrix.diagonal (fun i => Real.exp (cInf i * q)) * TqMat A cInf q =
        A.map (Rat.cast : ℚ → ℝ) := by
      rw [TqMat, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun i => Real.exp (cInf i * q) * Real.exp (-cInf i * q)) =
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [← Real.exp_add]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [h1, Matrix.one_mul]
    calc (fun j => (h0 j : ℝ))
        = (Ainv.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ)) *ᵥ (fun j => (h0 j : ℝ)) := by
          rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hA]
          ext j; simp
      _ = Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ (A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j => (h0 j : ℝ))) := by
          rw [Matrix.mulVec_mulVec]
          rfl
      _ = Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ
            ((Matrix.diagonal (fun i => Real.exp (cInf i * q)) * TqMat A cInf q) *ᵥ
              (fun j => (h0 j : ℝ))) := by
          rw [hdiag_inv]
      _ = Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ
            (Matrix.diagonal (fun i => Real.exp (cInf i * q)) *ᵥ b0) := by
          rw [← Matrix.mulVec_mulVec, ← hb0_eq]
  have hr_le : |(h0 r : ℝ)| ≤ M * Real.exp ((∑ i : Fin d, |cInf i|) * q) * euclidNorm b0 := by
    have hcomp := congrFun hh0_eq r
    rw [hcomp, Matrix.mulVec_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_diagonal]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin d,
        |MulOpposite.op (Real.exp (cInf i * q) * b0 i) •
          (Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r| ≤
        |(Ainv r i : ℝ)| * (Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0) := by
      intro i
      rw [op_smul_eq_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hT : (Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r = (Ainv r i : ℝ) := rfl
      rw [hT]
      have hexp : Real.exp (cInf i * q) ≤ Real.exp ((∑ j : Fin d, |cInf j|) * q) := by
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_right ?_ hq
        exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (cInf j))
          (Finset.mem_univ i))
      have hbi : |b0 i| ≤ euclidNorm b0 := by
        rw [← Real.sqrt_sq (abs_nonneg (b0 i)), sq_abs]
        unfold euclidNorm euclidNormSq
        simpa [dotProduct, sq] using
          Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (b0 j))
            (Finset.mem_univ i))
      have h1 : Real.exp (cInf i * q) * |b0 i| ≤
          Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0 :=
        mul_le_mul hexp hbi (abs_nonneg _) (Real.exp_pos _).le
      calc Real.exp (cInf i * q) * |b0 i| * |(Ainv r i : ℝ)|
          = |(Ainv r i : ℝ)| * (Real.exp (cInf i * q) * |b0 i|) := by ring
        _ ≤ |(Ainv r i : ℝ)| * (Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [← Finset.sum_mul]
    have hsum_le : ∑ i : Fin d, |(Ainv r i : ℝ)| ≤ M := by
      have hle : ∑ i : Fin d, |(Ainv r i : ℝ)| ≤ ∑ s : Fin d, ∑ i : Fin d, |(Ainv s i : ℝ)| :=
        Finset.single_le_sum (f := fun s : Fin d => ∑ i : Fin d, |(Ainv s i : ℝ)|)
          (fun s _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      linarith
    have hmul_le := mul_le_mul_of_nonneg_right hsum_le
      (mul_nonneg (Real.exp_pos ((∑ j : Fin d, |cInf j|) * q)).le (euclidNorm_nonneg b0))
    linarith [show M * (Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0) =
      M * Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0 by ring]
  have hb0_le := euclidNorm_zRowBasis_le_pow_succMin hd Bq hBq Z hZ hred hlov ⟨0, hd⟩
  have h1_le : 1 ≤ M * Real.exp ((∑ i : Fin d, |cInf i|) * q) *
      ((d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq ⟨0, hd⟩) := by
    refine hr_ge1.trans (hr_le.trans ?_)
    exact mul_le_mul_of_nonneg_left hb0_le (mul_nonneg hM_pos.le (Real.exp_pos _).le)
  have h_rearr : 1 ≤ (M * (d : ℝ) * (Real.sqrt 2) ^ (d - 1)) *
      (Real.exp ((∑ i : Fin d, |cInf i|) * q) * succMin Bq ⟨0, hd⟩) := by linarith
  have hden_pos : 0 < M * (d : ℝ) * (Real.sqrt 2) ^ (d - 1) := by positivity
  have hinv_le : cLow ≤ Real.exp ((∑ i : Fin d, |cInf i|) * q) * succMin Bq ⟨0, hd⟩ := by
    dsimp [cLow]
    rw [div_le_iff₀ hden_pos]
    linarith
  have hexp_mul :=
    mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos (-(∑ i : Fin d, |cInf i|) * q)).le
  calc cLow * Real.exp (-(∑ i : Fin d, |cInf i|) * q)
      = Real.exp (-(∑ i : Fin d, |cInf i|) * q) * cLow := by ring
    _ ≤ Real.exp (-(∑ i : Fin d, |cInf i|) * q) *
          (Real.exp ((∑ i : Fin d, |cInf i|) * q) * succMin Bq ⟨0, hd⟩) := hexp_mul
    _ = (Real.exp (-(∑ i : Fin d, |cInf i|) * q) * Real.exp ((∑ i : Fin d, |cInf i|) * q)) *
          succMin Bq ⟨0, hd⟩ := by ring
    _ = succMin Bq ⟨0, hd⟩ := by
        rw [← Real.exp_add, show -(∑ i : Fin d, |cInf i|) * q + (∑ i : Fin d, |cInf i|) * q = 0
          by ring, Real.exp_zero, one_mul]

lemma covol_BqMat_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) {q : ℝ} (hq : 0 ≤ q) :
    latticeCovol (BqMat A cInf c2 c3 q) ≤ (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by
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
  have h2_le : ∀ i : Fin d, (2 : ℝ) ^ uExp c2 q i ≤ 2 * Real.exp (-c2 i * q) := by
    intro i
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg_nn : 0 ≤ -c2 i * q / Real.log 2 :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr (hc2 i)) hq) hlog2.le
    have hceil : (uExp c2 q i : ℝ) < -c2 i * q / Real.log 2 + 1 := Nat.ceil_lt_add_one harg_nn
    have hmul : (uExp c2 q i : ℝ) * Real.log 2 ≤ -c2 i * q + Real.log 2 := by
      have := (lt_div_iff₀ hlog2).mp (by linarith : (uExp c2 q i : ℝ) - 1 < -c2 i * q / Real.log 2)
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num)]
      at hexp
    linarith
  have h3_le : ∀ i : Fin d, (3 : ℝ) ^ vExp c3 q i ≤ 3 * Real.exp (-c3 i * q) := by
    intro i
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have harg_nn : 0 ≤ -c3 i * q / Real.log 3 :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr (hc3 i)) hq) hlog3.le
    have hceil : (vExp c3 q i : ℝ) < -c3 i * q / Real.log 3 + 1 := Nat.ceil_lt_add_one harg_nn
    have hmul : (vExp c3 q i : ℝ) * Real.log 3 ≤ -c3 i * q + Real.log 3 := by
      have := (lt_div_iff₀ hlog3).mp (by linarith : (vExp c3 q i : ℝ) - 1 < -c3 i * q / Real.log 3)
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num)]
      at hexp
    linarith
  have hprod_le : (∏ i : Fin d, Real.exp (-cInf i * q)) *
      ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ) ≤
      (6 : ℝ) ^ d * Real.exp (ρ * q) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ i : Fin d,
        Real.exp (-cInf i * q) * ((2 : ℝ) ^ uExp c2 q i * (3 : ℝ) ^ vExp c3 q i) ≤
        6 * Real.exp (-(cInf i + c2 i + c3 i) * q) := by
      intro i
      have h23 : (2 : ℝ) ^ uExp c2 q i * (3 : ℝ) ^ vExp c3 q i ≤
          (2 * Real.exp (-c2 i * q)) * (3 * Real.exp (-c3 i * q)) :=
        mul_le_mul (h2_le i) (h3_le i) (pow_nonneg (by norm_num) _) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left h23 (Real.exp_pos (-cInf i * q)).le
      have hexp_eq : Real.exp (-cInf i * q) *
          (2 * Real.exp (-c2 i * q) * (3 * Real.exp (-c3 i * q))) =
          6 * Real.exp (-(cInf i + c2 i + c3 i) * q) := by
        have : Real.exp (-cInf i * q) * Real.exp (-c2 i * q) * Real.exp (-c3 i * q) =
            Real.exp (-(cInf i + c2 i + c3 i) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith
      linarith
    refine (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hterm i).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.exp_sum]
    have hsum_eq : ∑ i : Fin d, -(cInf i + c2 i + c3 i) * q = ρ * q := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum]; ring
    rw [hsum_eq]
  have hAabs : 0 ≤ |(A.det : ℝ)| := abs_nonneg _
  calc (∏ i : Fin d, Real.exp (-cInf i * q)) * |(A.det : ℝ)| *
        ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ)
      = |(A.det : ℝ)| * ((∏ i : Fin d, Real.exp (-cInf i * q)) *
          ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ)) := by ring
    _ ≤ |(A.det : ℝ)| * ((6 : ℝ) ^ d * Real.exp (ρ * q)) :=
        mul_le_mul_of_nonneg_left hprod_le hAabs
    _ = (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by ring

lemma prod_succMin_BqMat_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) {q : ℝ} (hq : 0 ≤ q) :
    ∏ k : Fin d, succMin (BqMat A cInf c2 c3 q) k ≤
      (Real.sqrt 2) ^ (d * (d - 1) / 2) * (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  have h1 := prod_succMin_le_lll_covol Bq hBq
  have h2 := covol_BqMat_le A cInf c2 c3 hc2 hc3 ρ hsum hq
  calc ∏ k : Fin d, succMin Bq k
      ≤ (Real.sqrt 2) ^ (d * (d - 1) / 2) * latticeCovol Bq := h1
    _ ≤ (Real.sqrt 2) ^ (d * (d - 1) / 2) * ((6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.sqrt 2) ^ (d * (d - 1) / 2) * (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by
        ring

end LatticeMinBounds

end Erdos1062Davenport

