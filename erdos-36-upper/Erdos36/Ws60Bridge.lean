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

public import Erdos36.Defs

/-!
# Bridge Lemmas for Erdős Problem 36 Upper Bound

This file proves the deterministic bridge lemmas connecting a block-piecewise probabilistic
coloring on `Fin (m * L)` to balanced partitions of `{1, …, 2N}` for Erdős Problem 36, together
with the `limsup` wrapper lemma.
-/

@[expose] public section

open Filter

namespace Erdos36.Ws60Bridge

/-- The number of pairs `(a, b) ∈ A × B` with `a - b = k`. Definitionally equal to
`Erdos36.Overlap`. -/
def wsOverlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A.product B).filter <| fun (a, b) => a - b = k).card

/-- Ordered index pairs in `Fin M × Fin M` whose integer difference equals `s`. -/
def shiftPairs (M : ℕ) (s : ℤ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun e => (e.1.val : ℤ) - (e.2.val : ℤ) = s)

/-- Blockwise constant probability assignment on `Fin (m * L)` determined by `h : Fin m → ℝ`. -/
def blockProb {m : ℕ} (h : Fin m → ℝ) (L : ℕ) (x : Fin (m * L)) : ℝ :=
  h ⟨x.val / L, by
    have hL : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0
      exact Nat.not_lt_zero _ x.isLt
    exact (Nat.div_lt_iff_lt_mul hL).mpr x.isLt⟩

/-- Discrete grid convolution $\sum_i h_i (1 - h_{i+r})$ summed over indices `i : Fin m` with
`0 ≤ i + r < m`. -/
def gridConv {m : ℕ} (h : Fin m → ℝ) (r : ℤ) : ℝ :=
  ∑ i : Fin m,
    if hr : 0 ≤ (i : ℤ) + r ∧ (i : ℤ) + r < m then
      h i * (1 - h ⟨((i : ℤ) + r).toNat, by omega⟩)
    else 0

/-- Shifted-first-argument discrete grid convolution $\sum_j h_{j+k} (1 - h_j)$. -/
def gridConvShift {m : ℕ} (h : Fin m → ℝ) (k : ℤ) : ℝ :=
  ∑ j : Fin m,
    if hjk : 0 ≤ (j : ℤ) + k ∧ (j : ℤ) + k < m then
      h ⟨((j : ℤ) + k).toNat, by omega⟩ * (1 - h j)
    else 0

/-- Equivalence between `Fin m × Fin L` and `Fin (m * L)` sending `(i, r)` to `i * L + r`. -/
private def blockEquiv (m L : ℕ) : Fin m × Fin L ≃ Fin (m * L) where
  toFun p := ⟨p.1.val * L + p.2.val, by
    calc
      p.1.val * L + p.2.val < p.1.val * L + L := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * L := by ring
      _ ≤ m * L := Nat.mul_le_mul_right L p.1.isLt⟩
  invFun x :=
    have hL : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0
      exact Nat.not_lt_zero _ x.isLt
    (⟨x.val / L, (Nat.div_lt_iff_lt_mul hL).mpr x.isLt⟩, ⟨x.val % L, Nat.mod_lt _ hL⟩)
  left_inv p := by
    have hL : 0 < L := Nat.pos_of_ne_zero (by
      rintro rfl
      exact Nat.not_lt_zero _ p.2.isLt)
    ext
    · dsimp
      rw [mul_comm p.1.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp
      rw [mul_comm p.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv x := by
    ext
    dsimp
    rw [mul_comm, Nat.div_add_mod]

private lemma blockProb_blockEquiv {m L : ℕ} (h : Fin m → ℝ) (p : Fin m × Fin L) :
    blockProb h L (blockEquiv m L p) = h p.1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by
    rintro rfl
    exact Nat.not_lt_zero _ p.2.isLt)
  unfold blockProb
  congr 1
  ext
  change (p.1.val * L + p.2.val) / L = p.1.val
  rw [mul_comm p.1.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt p.2.isLt, add_zero]

lemma blockProb_mem_Icc {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (L : ℕ) (x : Fin (m * L)) :
    0 ≤ blockProb h L x ∧ blockProb h L x ≤ 1 :=
  hh _

/-- Lemma 1: The sum of `blockProb h L` over `Fin (m * L)` equals `L * ∑ i, h i`. -/
theorem sum_blockProb {m : ℕ} (h : Fin m → ℝ) (L : ℕ) :
    ∑ x : Fin (m * L), blockProb h L x = (L : ℝ) * ∑ i : Fin m, h i := by
  rw [← Equiv.sum_comp (blockEquiv m L)]
  simp_rw [blockProb_blockEquiv]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- When `∑ i, h i = m / 2`, the sum of `blockProb h L` over `Fin (m * L)` is `(m * L) / 2`. -/
theorem sum_blockProb_half {m : ℕ} {h : Fin m → ℝ} (L : ℕ)
    (hsum : ∑ i : Fin m, h i = (m : ℝ) / 2) :
    ∑ x : Fin (m * L), blockProb h L x = ((m * L : ℕ) : ℝ) / 2 := by
  rw [sum_blockProb, hsum, Nat.cast_mul]
  ring

/-- Index swap relating `gridConvShift h k` and `gridConv h (-k)`. -/
theorem gridConvShift_eq_gridConv_neg {m : ℕ} (h : Fin m → ℝ) (k : ℤ) :
    gridConvShift h k = gridConv h (-k) := by
  unfold gridConvShift gridConv
  rw [← Finset.sum_subset (Finset.filter_subset
        (fun j : Fin m => 0 ≤ (j : ℤ) + k ∧ (j : ℤ) + k < m) Finset.univ)
        (fun j _ hj => dite_eq_right (by simpa [Finset.mem_filter] using hj))]
  rw [← Finset.sum_subset (Finset.filter_subset
        (fun i : Fin m => 0 ≤ (i : ℤ) + -k ∧ (i : ℤ) + -k < m) Finset.univ)
        (fun i _ hi => dite_eq_right (by simpa [Finset.mem_filter] using hi))]
  refine Finset.sum_bij (fun j hj => ⟨((j : ℤ) + k).toNat, by
      have := (Finset.mem_filter.mp hj).2
      omega⟩)
    (fun j hj => ?_)
    (fun j₁ hj₁ j₂ hj₂ heq => ?_)
    (fun i hi => ?_)
    (fun j hj => ?_)
  · have hmem := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hval : ((j₁ : ℤ) + k).toNat = ((j₂ : ℤ) + k).toNat := congrArg Fin.val heq
    ext
    omega
  · have hmem := (Finset.mem_filter.mp hi).2
    refine ⟨⟨((i : ℤ) + -k).toNat, by omega⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp
      omega
    · ext
      dsimp
      omega
  · have hmem := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left hmem]
    have hmem' : 0 ≤ (((⟨((j : ℤ) + k).toNat, by omega⟩ : Fin m) : ℤ) + -k) ∧
        (((⟨((j : ℤ) + k).toNat, by omega⟩ : Fin m) : ℤ) + -k) < m := by
      dsimp
      omega
    rw [dite_eq_left hmem']
    congr 2
    congr 1
    ext
    dsimp
    omega

/-- Alternative double-sum characterization of `gridConv h (-k)`. -/
theorem gridConv_neg_eq_double_sum {m : ℕ} (h : Fin m → ℝ) (k : ℤ) :
    gridConv h (-k) =
      ∑ i : Fin m, ∑ j : Fin m, if (i : ℤ) - (j : ℤ) = k then h i * (1 - h j) else 0 := by
  unfold gridConv
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hr : 0 ≤ (i : ℤ) + -k ∧ (i : ℤ) + -k < m
  · rw [dite_eq_left hr]
    symm
    rw [Finset.sum_eq_single (⟨((i : ℤ) + -k).toNat, by omega⟩ : Fin m)]
    · rw [ite_eq_left]
      dsimp
      omega
    · intro j _ hj
      rw [ite_eq_right]
      intro hsub
      apply hj
      ext
      dsimp
      omega
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · rw [dite_eq_right hr]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    intro hsub
    apply hr
    omega

/-- Nonnegativity of `gridConv` whenever `0 ≤ h i ≤ 1`. -/
lemma gridConv_nonneg {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (r : ℤ) :
    0 ≤ gridConv h r := by
  unfold gridConv
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with hr
  · exact mul_nonneg (hh i).1 (sub_nonneg.mpr (hh _).2)
  · exact le_rfl

/-- Rewrite the sum over `shiftPairs M s` as a single sum over the second coordinate `b : Fin M`. -/
private lemma sum_shiftPairs_eq_sum_snd {M : ℕ} (f : Fin M → Fin M → ℝ) (s : ℤ) :
    ∑ e ∈ shiftPairs M s, f e.1 e.2 =
      ∑ b : Fin M,
        if hb : 0 ≤ (b : ℤ) + s ∧ (b : ℤ) + s < M then
          f ⟨((b : ℤ) + s).toNat, by omega⟩ b
        else 0 := by
  rw [← Finset.sum_subset (Finset.filter_subset
        (fun b : Fin M => 0 ≤ (b : ℤ) + s ∧ (b : ℤ) + s < M) Finset.univ)
        (fun b _ hb => dite_eq_right (by simpa [Finset.mem_filter] using hb))]
  refine Finset.sum_bij (fun e _ => e.2)
    (fun e he => ?_)
    (fun e₁ he₁ e₂ he₂ heq => ?_)
    (fun b hb => ?_)
    (fun e he => ?_)
  · have hsub : (e.1.val : ℤ) - (e.2.val : ℤ) = s := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := e.1.isLt
    omega
  · have h1 : (e₁.1.val : ℤ) - (e₁.2.val : ℤ) = s := (Finset.mem_filter.mp he₁).2
    have h2 : (e₂.1.val : ℤ) - (e₂.2.val : ℤ) = s := (Finset.mem_filter.mp he₂).2
    ext
    · have : e₁.2.val = e₂.2.val := congrArg Fin.val heq
      omega
    · exact congrArg Fin.val heq
  · have hmem := (Finset.mem_filter.mp hb).2
    refine ⟨(⟨((b : ℤ) + s).toNat, by omega⟩, b), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · have hsub : (e.1.val : ℤ) - (e.2.val : ℤ) = s := (Finset.mem_filter.mp he).2
    have h1 := e.1.isLt
    have hmem : 0 ≤ (e.2 : ℤ) + s ∧ (e.2 : ℤ) + s < M := by omega
    rw [dite_eq_left hmem]
    congr 1
    ext
    dsimp
    omega

/-- Lemma 2 (exact piecewise-linear identity): for `L > 0`, writing `s = k * L + t` with
`0 ≤ t < L`, the expected shift overlap equals the linear interpolation
`(L - t) * gridConv h (-k) + t * gridConv h (-(k + 1))`. -/
theorem sum_shiftPairs_blockProb {m : ℕ} (h : Fin m → ℝ) {L : ℕ} (hL : 0 < L) (s : ℤ) :
    ∑ e ∈ shiftPairs (m * L) s, blockProb h L e.1 * (1 - blockProb h L e.2) =
      ((L - (s % (L : ℤ)).toNat : ℕ) : ℝ) * gridConv h (-(s / (L : ℤ))) +
      (((s % (L : ℤ)).toNat : ℕ) : ℝ) * gridConv h (-((s / (L : ℤ)) + 1)) := by
  set k : ℤ := s / (L : ℤ)
  set t : ℕ := (s % (L : ℤ)).toNat
  have hL_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hmod_nonneg : 0 ≤ s % (L : ℤ) := Int.emod_nonneg s (ne_of_gt hL_pos)
  have hmod_lt : s % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos s hL_pos
  have ht_cast : (t : ℤ) = s % (L : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have ht_lt : t < L := by omega
  have hs_eq : s = k * (L : ℤ) + (t : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod s (L : ℤ)
    rw [← ht_cast] at hdiv
    linarith
  rw [sum_shiftPairs_eq_sum_snd (f := fun a b => blockProb h L a * (1 - blockProb h L b))]
  rw [← Equiv.sum_comp (blockEquiv m L)]
  rw [Fintype.sum_prod_type_right]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin L => r.val + t < L)]
  have hcard1 : (Finset.univ.filter (fun r : Fin L => r.val + t < L)).card = L - t := by
    have hbij :
        (Finset.univ.filter (fun r : Fin L => r.val + t < L)).card =
          (Finset.range (L - t)).card := by
      refine Finset.card_bij (fun r _ => r.val)
        (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
        (fun r₁ _ r₂ _ heq => Fin.ext heq)
        (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := Finset.mem_range.mp ha
            dsimp
            omega⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hcard2 : (Finset.univ.filter (fun r : Fin L => ¬ r.val + t < L)).card = t := by
    have hsum_card :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
        (p := fun r : Fin L => r.val + t < L)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at hsum_card
    omega
  have hsum1 :
      ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val + t < L),
        ∑ j : Fin m,
          (if hb : 0 ≤ ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s ∧
              ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s < (m * L : ℕ) then
            blockProb h L ⟨(((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s).toNat, by omega⟩ *
              (1 - blockProb h L (blockEquiv m L (j, r)))
          else 0) =
      ((L - t : ℕ) : ℝ) * gridConv h (-k) := by
    rw [← gridConvShift_eq_gridConv_neg]
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin L => r.val + t < L),
        ∑ j : Fin m,
          (if hb : 0 ≤ ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s ∧
              ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s < (m * L : ℕ) then
            blockProb h L ⟨(((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s).toNat, by omega⟩ *
              (1 - blockProb h L (blockEquiv m L (j, r)))
          else 0) = gridConvShift h k := by
      intro r hr
      have hrt : r.val + t < L := (Finset.mem_filter.mp hr).2
      unfold gridConvShift
      refine Finset.sum_congr rfl fun j _ => ?_
      have hval : ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s =
          ((j : ℤ) + k) * (L : ℤ) + ((r.val + t : ℕ) : ℤ) := by
        change ((j.val * L + r.val : ℕ) : ℤ) + s = _
        push_cast
        rw [hs_eq]
        ring
      have hiff :
          (0 ≤ ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s ∧
            ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s < (m * L : ℕ)) ↔
          (0 ≤ (j : ℤ) + k ∧ (j : ℤ) + k < m) := by
        rw [hval]
        constructor
        · rintro ⟨h1, h2⟩
          constructor
          · by_contra hlt
            push Not at hlt
            have : ((j : ℤ) + k) * (L : ℤ) ≤ -1 * (L : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          · by_contra hge
            push Not at hge
            have : (m : ℤ) * (L : ℤ) ≤ ((j : ℤ) + k) * (L : ℤ) :=
              mul_le_mul_of_nonneg_right hge (by omega)
            push_cast at h2
            omega
        · rintro ⟨h1, h2⟩
          constructor
          · have : (0 : ℤ) ≤ ((j : ℤ) + k) * (L : ℤ) := mul_nonneg h1 (by omega)
            omega
          · have : ((j : ℤ) + k) * (L : ℤ) ≤ ((m : ℤ) - 1) * (L : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            push_cast
            nlinarith
      by_cases hjk : 0 ≤ (j : ℤ) + k ∧ (j : ℤ) + k < m
      · have hb := hiff.mpr hjk
        rw [dite_eq_left hb, dite_eq_left hjk, blockProb_blockEquiv]
        congr 2
        unfold blockProb
        congr 1
        ext
        dsimp
        have htoNat :
            ((((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s).toNat) =
              ((j : ℤ) + k).toNat * L + (r.val + t) := by
          zify
          rw [Int.toNat_of_nonneg hb.1, hval, Int.toNat_of_nonneg hjk.1]
          push_cast
          ring
        rw [htoNat, mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt hrt, add_zero]
      · rw [dite_eq_right (fun hb => hjk (hiff.mp hb)), dite_eq_right hjk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard1, nsmul_eq_mul]
  have hsum2 :
      ∑ r ∈ Finset.univ.filter (fun r : Fin L => ¬ r.val + t < L),
        ∑ j : Fin m,
          (if hb : 0 ≤ ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s ∧
              ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s < (m * L : ℕ) then
            blockProb h L ⟨(((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s).toNat, by omega⟩ *
              (1 - blockProb h L (blockEquiv m L (j, r)))
          else 0) =
      (t : ℝ) * gridConv h (-(k + 1)) := by
    rw [← gridConvShift_eq_gridConv_neg]
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin L => ¬ r.val + t < L),
        ∑ j : Fin m,
          (if hb : 0 ≤ ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s ∧
              ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s < (m * L : ℕ) then
            blockProb h L ⟨(((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s).toNat, by omega⟩ *
              (1 - blockProb h L (blockEquiv m L (j, r)))
          else 0) = gridConvShift h (k + 1) := by
      intro r hr
      have hrt_ge : L ≤ r.val + t := by
        have := (Finset.mem_filter.mp hr).2
        omega
      have hrt_sub_lt : r.val + t - L < L := by
        have := r.isLt
        omega
      unfold gridConvShift
      refine Finset.sum_congr rfl fun j _ => ?_
      have hval : ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s =
          ((j : ℤ) + (k + 1)) * (L : ℤ) + ((r.val + t - L : ℕ) : ℤ) := by
        change ((j.val * L + r.val : ℕ) : ℤ) + s = _
        have hsub_cast : ((r.val + t - L : ℕ) : ℤ) = (r.val : ℤ) + (t : ℤ) - (L : ℤ) := by
          omega
        rw [hsub_cast, hs_eq]
        push_cast
        ring
      have hiff :
          (0 ≤ ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s ∧
            ((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s < (m * L : ℕ)) ↔
          (0 ≤ (j : ℤ) + (k + 1) ∧ (j : ℤ) + (k + 1) < m) := by
        rw [hval]
        constructor
        · rintro ⟨h1, h2⟩
          constructor
          · by_contra hlt
            push Not at hlt
            have : ((j : ℤ) + (k + 1)) * (L : ℤ) ≤ -1 * (L : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          · by_contra hge
            push Not at hge
            have : (m : ℤ) * (L : ℤ) ≤ ((j : ℤ) + (k + 1)) * (L : ℤ) :=
              mul_le_mul_of_nonneg_right hge (by omega)
            push_cast at h2
            omega
        · rintro ⟨h1, h2⟩
          constructor
          · have : (0 : ℤ) ≤ ((j : ℤ) + (k + 1)) * (L : ℤ) := mul_nonneg h1 (by omega)
            omega
          · have : ((j : ℤ) + (k + 1)) * (L : ℤ) ≤ ((m : ℤ) - 1) * (L : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            push_cast
            nlinarith
      by_cases hjk : 0 ≤ (j : ℤ) + (k + 1) ∧ (j : ℤ) + (k + 1) < m
      · have hb := hiff.mpr hjk
        rw [dite_eq_left hb, dite_eq_left hjk, blockProb_blockEquiv]
        congr 2
        unfold blockProb
        congr 1
        ext
        dsimp
        have htoNat :
            ((((blockEquiv m L (j, r) : Fin (m * L)) : ℤ) + s).toNat) =
              ((j : ℤ) + (k + 1)).toNat * L + (r.val + t - L) := by
          zify
          rw [Int.toNat_of_nonneg hb.1, hval, Int.toNat_of_nonneg hjk.1]
        rw [htoNat, mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt hrt_sub_lt, add_zero]
      · rw [dite_eq_right (fun hb => hjk (hiff.mp hb)), dite_eq_right hjk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard2, nsmul_eq_mul]
  rw [hsum1, hsum2]

/-- Lemma 2 (upper bound): every shift expectation is at most `((m * L) / 2) * C`. -/
theorem sum_shiftPairs_blockProb_le {m : ℕ} {h : Fin m → ℝ} {C : ℝ}
    (hm : 1 ≤ m)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (hconv : ∀ r : ℤ, (2 / (m : ℝ)) * gridConv h r ≤ C)
    (L : ℕ) (s : ℤ) :
    ∑ e ∈ shiftPairs (m * L) s, blockProb h L e.1 * (1 - blockProb h L e.2) ≤
      (((m * L : ℕ) : ℝ) / 2) * C := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_nonneg : 0 ≤ C := by
    have h0 := hconv 0
    have hg0 : 0 ≤ gridConv h 0 := gridConv_nonneg hh 0
    have h2m : 0 ≤ (2 : ℝ) / (m : ℝ) := by positivity
    exact le_trans (mul_nonneg h2m hg0) h0
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hemp : shiftPairs (m * 0) s = ∅ := by
      rw [mul_zero]
      exact Finset.eq_empty_of_isEmpty _
    rw [hemp]
    simp
  · rw [sum_shiftPairs_blockProb h hL s]
    have hbound : ∀ r : ℤ, gridConv h r ≤ ((m : ℝ) / 2) * C := by
      intro r
      have hr := hconv r
      have hmul := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
      have hcancel : (m : ℝ) / 2 * (2 / (m : ℝ) * gridConv h r) = gridConv h r := by
        field_simp [ne_of_gt hm_pos]
      linarith
    have hL_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
    have ht_lt : (s % (L : ℤ)).toNat < L := by
      have h1 := Int.emod_nonneg s (ne_of_gt hL_pos)
      have h2 := Int.emod_lt_of_pos s hL_pos
      omega
    have h1 := mul_le_mul_of_nonneg_left (hbound (-(s / (L : ℤ))))
      (Nat.cast_nonneg (α := ℝ) (L - (s % (L : ℤ)).toNat))
    have h2 := mul_le_mul_of_nonneg_left (hbound (-((s / (L : ℤ)) + 1)))
      (Nat.cast_nonneg (α := ℝ) (s % (L : ℤ)).toNat)
    have hadd :
        ((L - (s % (L : ℤ)).toNat : ℕ) : ℝ) + ((s % (L : ℤ)).toNat : ℝ) = (L : ℝ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt ht_lt)]
    calc
      ((L - (s % (L : ℤ)).toNat : ℕ) : ℝ) * gridConv h (-(s / (L : ℤ))) +
          ((s % (L : ℤ)).toNat : ℝ) * gridConv h (-((s / (L : ℤ)) + 1))
        ≤ ((L - (s % (L : ℤ)).toNat : ℕ) : ℝ) * (((m : ℝ) / 2) * C) +
            ((s % (L : ℤ)).toNat : ℝ) * (((m : ℝ) / 2) * C) := add_le_add h1 h2
      _ = (((L - (s % (L : ℤ)).toNat : ℕ) : ℝ) + ((s % (L : ℤ)).toNat : ℝ)) *
            (((m : ℝ) / 2) * C) := by ring
      _ = (L : ℝ) * (((m : ℝ) / 2) * C) := by rw [hadd]
      _ = (((m * L : ℕ) : ℝ) / 2) * C := by rw [Nat.cast_mul]; ring

/-- Corollary of Lemma 2: when `m * L ≤ 2 * N`, the expected shift overlap is at most `C * N`. -/
theorem sum_shiftPairs_blockProb_le_mul {m N : ℕ} {h : Fin m → ℝ} {C : ℝ}
    (hm : 1 ≤ m)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (hconv : ∀ r : ℤ, (2 / (m : ℝ)) * gridConv h r ≤ C)
    {L : ℕ} (hML : m * L ≤ 2 * N) (s : ℤ) :
    ∑ e ∈ shiftPairs (m * L) s, blockProb h L e.1 * (1 - blockProb h L e.2) ≤
      C * (N : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_nonneg : 0 ≤ C := by
    have h0 := hconv 0
    have hg0 : 0 ≤ gridConv h 0 := gridConv_nonneg hh 0
    have h2m : 0 ≤ (2 : ℝ) / (m : ℝ) := by positivity
    exact le_trans (mul_nonneg h2m hg0) h0
  calc
    ∑ e ∈ shiftPairs (m * L) s, blockProb h L e.1 * (1 - blockProb h L e.2)
      ≤ (((m * L : ℕ) : ℝ) / 2) * C := sum_shiftPairs_blockProb_le hm hh hconv L s
    _ ≤ (N : ℝ) * C := by
      have hle : ((m * L : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr hML
      have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
      have hdiv : ((m * L : ℕ) : ℝ) / 2 ≤ (N : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right hdiv hC_nonneg
    _ = C * (N : ℝ) := mul_comm _ _

/-- Disjoint sets have zero overlap at shift `0`. -/
lemma wsOverlap_zero_of_disjoint {A B : Finset ℤ} (hd : Disjoint A B) :
    wsOverlap A B 0 = 0 := by
  unfold wsOverlap
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ hab hsub
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have heq : a = b := by omega
  subst heq
  exact Finset.disjoint_left.mp hd ha hb

/-- Moving one element into `A` increases `wsOverlap A (U \ A) s` by at most `1`. -/
lemma wsOverlap_insert_sdiff_le (U A : Finset ℤ) (x s : ℤ) :
    wsOverlap (insert x A) (U \ insert x A) s ≤ wsOverlap A (U \ A) s + 1 := by
  unfold wsOverlap
  calc
    (((insert x A).product (U \ insert x A)).filter (fun p => p.1 - p.2 = s)).card
      ≤ (insert (x, x - s)
          ((A.product (U \ A)).filter (fun p => p.1 - p.2 = s))).card := by
        refine Finset.card_le_card ?_
        rintro ⟨a, b⟩ hp
        obtain ⟨hab, hsub⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨hbU, hbnot⟩ := Finset.mem_sdiff.mp hb
        rcases Finset.mem_insert.mp ha with rfl | haA
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (by omega)))
        · refine Finset.mem_insert_of_mem ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, ?_⟩, hsub⟩
          exact Finset.mem_sdiff.mpr ⟨hbU, fun h => hbnot (Finset.mem_insert_of_mem h)⟩
    _ ≤ ((A.product (U \ A)).filter (fun p => p.1 - p.2 = s)).card + 1 :=
        Finset.card_insert_le _ _

/-- Removing one element from `A` increases `wsOverlap A (U \ A) s` by at most `1`. -/
lemma wsOverlap_erase_sdiff_le (U A : Finset ℤ) (x s : ℤ) :
    wsOverlap (A.erase x) (U \ A.erase x) s ≤ wsOverlap A (U \ A) s + 1 := by
  unfold wsOverlap
  calc
    (((A.erase x).product (U \ A.erase x)).filter (fun p => p.1 - p.2 = s)).card
      ≤ (insert (x + s, x)
          ((A.product (U \ A)).filter (fun p => p.1 - p.2 = s))).card := by
        refine Finset.card_le_card ?_
        rintro ⟨a, b⟩ hp
        obtain ⟨hab, hsub⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨hbU, hbnot⟩ := Finset.mem_sdiff.mp hb
        have haA : a ∈ A := Finset.mem_of_mem_erase ha
        by_cases hbx : b = x
        · subst hbx
          exact Finset.mem_insert.mpr (Or.inl (Prod.ext (by omega) rfl))
        · refine Finset.mem_insert_of_mem ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, ?_⟩, hsub⟩
          exact Finset.mem_sdiff.mpr ⟨hbU, fun h => hbnot (Finset.mem_erase.mpr ⟨hbx, h⟩)⟩
    _ ≤ ((A.product (U \ A)).filter (fun p => p.1 - p.2 = s)).card + 1 :=
        Finset.card_insert_le _ _

/-- Lemma 3 (cardinality adjustment): any subset `A₀ ⊆ Icc 1 (2N)` can be adjusted to a subset
`A ⊆ Icc 1 (2N)` of exact cardinality `N` while increasing every shift overlap by at most
`|A₀.card - N|`. -/
theorem exists_balanced_overlap_le (N : ℕ) {A₀ : Finset ℤ}
    (hA₀ : A₀ ⊆ Finset.Icc (1 : ℤ) (2 * N)) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Icc (1 : ℤ) (2 * N) ∧
      A.card = N ∧
      ∀ s : ℤ,
        wsOverlap A (Finset.Icc (1 : ℤ) (2 * N) \ A) s ≤
          wsOverlap A₀ (Finset.Icc (1 : ℤ) (2 * N) \ A₀) s +
            ((A₀.card : ℤ) - (N : ℤ)).natAbs := by
  set U := Finset.Icc (1 : ℤ) (2 * N)
  have hU_card : U.card = 2 * N := by
    change (Finset.Icc (1 : ℤ) (2 * N)).card = 2 * N
    rw [Int.card_Icc]
    omega
  suffices h : ∀ d : ℕ, ∀ A₀ : Finset ℤ, A₀ ⊆ U → ((A₀.card : ℤ) - (N : ℤ)).natAbs = d →
      ∃ A : Finset ℤ, A ⊆ U ∧ A.card = N ∧
        ∀ s : ℤ, wsOverlap A (U \ A) s ≤ wsOverlap A₀ (U \ A₀) s + d by
    exact h _ A₀ hA₀ rfl
  intro d
  induction d with
  | zero =>
    intro A₀ hsub hd
    refine ⟨A₀, hsub, by omega, fun s => by simp⟩
  | succ d ih =>
    intro A₀ hsub hd
    rcases lt_or_gt_of_ne (show A₀.card ≠ N by omega) with hlt | hgt
    · have hnonempty : (U \ A₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle : U.card ≤ A₀.card := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      obtain ⟨x, hx⟩ := hnonempty
      obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hsub1 : insert x A₀ ⊆ U := Finset.insert_subset hxU hsub
      have hcard1 : (insert x A₀).card = A₀.card + 1 := Finset.card_insert_of_notMem hxnot
      have hd1 : (((insert x A₀).card : ℤ) - (N : ℤ)).natAbs = d := by omega
      obtain ⟨A, hAU, hAN, hAov⟩ := ih (insert x A₀) hsub1 hd1
      refine ⟨A, hAU, hAN, fun s => ?_⟩
      calc
        wsOverlap A (U \ A) s
          ≤ wsOverlap (insert x A₀) (U \ insert x A₀) s + d := hAov s
        _ ≤ (wsOverlap A₀ (U \ A₀) s + 1) + d :=
            Nat.add_le_add_right (wsOverlap_insert_sdiff_le U A₀ x s) d
        _ = wsOverlap A₀ (U \ A₀) s + (d + 1) := by omega
    · have hnonempty : A₀.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hnonempty
      have hsub1 : A₀.erase x ⊆ U := (Finset.erase_subset x A₀).trans hsub
      have hcard1 : (A₀.erase x).card = A₀.card - 1 := Finset.card_erase_of_mem hx
      have hd1 : (((A₀.erase x).card : ℤ) - (N : ℤ)).natAbs = d := by omega
      obtain ⟨A, hAU, hAN, hAov⟩ := ih (A₀.erase x) hsub1 hd1
      refine ⟨A, hAU, hAN, fun s => ?_⟩
      calc
        wsOverlap A (U \ A) s
          ≤ wsOverlap (A₀.erase x) (U \ A₀.erase x) s + d := hAov s
        _ ≤ (wsOverlap A₀ (U \ A₀) s + 1) + d :=
            Nat.add_le_add_right (wsOverlap_erase_sdiff_le U A₀ x s) d
        _ = wsOverlap A₀ (U \ A₀) s + (d + 1) := by omega

/-- Lemma 3 (overlap lift): lifting a coloring `ω : Fin M₀ → Bool` (with `M₀ ≤ 2N`) to
`A₀ ⊆ Icc 1 (2N)` via `x ↦ x + 1` controls every shift overlap by the `shiftPairs` count plus the
tail size `2N - M₀`. -/
theorem coloring_overlap_lift {N M₀ : ℕ} (hM₀ : M₀ ≤ 2 * N) (ω : Fin M₀ → Bool) :
    let A₀ : Finset ℤ :=
      (Finset.univ.filter (fun x : Fin M₀ => ω x = true)).image (fun x => (x.val : ℤ) + 1)
    A₀ ⊆ Finset.Icc (1 : ℤ) (2 * N) ∧
    A₀.card = (Finset.univ.filter (fun x : Fin M₀ => ω x = true)).card ∧
    ∀ s : ℤ,
      wsOverlap A₀ (Finset.Icc (1 : ℤ) (2 * N) \ A₀) s ≤
        ((shiftPairs M₀ s).filter (fun e => ω e.1 = true ∧ ω e.2 = false)).card + (2 * N - M₀) := by
  intro A₀
  have hinj : Function.Injective (fun x : Fin M₀ => (x.val : ℤ) + 1) := by
    intro x y hxy
    dsimp at hxy
    ext
    omega
  have hA₀_sub : A₀ ⊆ Finset.Icc (1 : ℤ) (2 * N) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have := x.isLt
    omega
  have hA₀_card : A₀.card = (Finset.univ.filter (fun x : Fin M₀ => ω x = true)).card :=
    Finset.card_image_of_injective _ hinj
  refine ⟨hA₀_sub, hA₀_card, fun s => ?_⟩
  set U := Finset.Icc (1 : ℤ) (2 * N)
  set S := (A₀.product (U \ A₀)).filter (fun p => p.1 - p.2 = s)
  have hsplit :
      S.card =
        (S.filter (fun p => p.2 ≤ (M₀ : ℤ))).card +
        (S.filter (fun p => ¬ p.2 ≤ (M₀ : ℤ))).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2 ≤ (M₀ : ℤ))).symm
  change S.card ≤ _
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · let f : Fin M₀ × Fin M₀ → ℤ × ℤ := fun e => ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1)
    calc
      (S.filter (fun p => p.2 ≤ (M₀ : ℤ))).card
        ≤ (((shiftPairs M₀ s).filter (fun e => ω e.1 = true ∧ ω e.2 = false)).image f).card := by
          refine Finset.card_le_card ?_
          rintro ⟨a, b⟩ hp
          obtain ⟨hpS, hbM⟩ := Finset.mem_filter.mp hp
          obtain ⟨hab, hsub⟩ := Finset.mem_filter.mp hpS
          obtain ⟨haA, hbU⟩ := Finset.mem_product.mp hab
          obtain ⟨hbIcc, hbnotA⟩ := Finset.mem_sdiff.mp hbU
          obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hbIcc
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp haA
          have hxtrue : ω x = true := (Finset.mem_filter.mp hx).2
          let y : Fin M₀ := ⟨(b - 1).toNat, by omega⟩
          have hyval : (y.val : ℤ) + 1 = b := by
            dsimp [y]
            omega
          have hyfalse : ω y = false := by
            cases hyb : ω y with
            | false => rfl
            | true =>
              exfalso
              apply hbnotA
              refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩, hyval⟩
          refine Finset.mem_image.mpr ⟨(x, y), ?_, Prod.ext rfl hyval⟩
          refine Finset.mem_filter.mpr ⟨?_, hxtrue, hyfalse⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp
          omega
      _ ≤ ((shiftPairs M₀ s).filter (fun e => ω e.1 = true ∧ ω e.2 = false)).card :=
          Finset.card_image_le
  · have htail_card : (Finset.Icc ((M₀ : ℤ) + 1) (2 * N)).card = 2 * N - M₀ := by
      rw [Int.card_Icc]
      omega
    rw [← htail_card]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨hpS, hbgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hab, _⟩ := Finset.mem_filter.mp hpS
      obtain ⟨_, hbU⟩ := Finset.mem_product.mp hab
      obtain ⟨hbIcc, _⟩ := Finset.mem_sdiff.mp hbU
      obtain ⟨_, hb2N⟩ := Finset.mem_Icc.mp hbIcc
      exact Finset.mem_Icc.mpr ⟨by omega, hb2N⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have h1 : a₁ - b₁ = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have h2 : a₂ - b₂ = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      dsimp at heq
      exact Prod.ext (by omega) heq

/-- General form of the bridge theorem for any `L` with `m * L ≤ 2 * N` and `2 * N - m * L ≤ m`. -/
theorem exists_partition_of_good_coloring_aux
    {m N L : ℕ} {h : Fin m → ℝ} {C ε : ℝ}
    (hm : 1 ≤ m)
    (hML : m * L ≤ 2 * N)
    (hrem : 2 * N - m * L ≤ m)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (hsum : ∑ i : Fin m, h i = (m : ℝ) / 2)
    (hconv : ∀ r : ℤ, (2 / (m : ℝ)) * gridConv h r ≤ C)
    (ω : Fin (m * L) → Bool)
    (hcard : |((Finset.univ.filter (fun x => ω x = true)).card : ℝ) -
        ∑ x : Fin (m * L), blockProb h L x| ≤ ε * N)
    (hshift : ∀ s : ℤ, s ≠ 0 →
        (((shiftPairs (m * L) s).filter
          (fun e => ω e.1 = true ∧ ω e.2 = false)).card : ℝ) ≤
        (∑ e ∈ shiftPairs (m * L) s,
          blockProb h L e.1 * (1 - blockProb h L e.2)) + 2 * ε * N) :
    ∃ A B : Finset ℤ,
      Disjoint A B ∧
      A ∪ B = Finset.Icc (1 : ℤ) (2 * N) ∧
      A.card = B.card ∧
      ∀ s : ℤ, (wsOverlap A B s : ℝ) ≤ (C + 4 * ε) * N + 3 * m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_nonneg : 0 ≤ C := by
    have h0 := hconv 0
    have hg0 : 0 ≤ gridConv h 0 := gridConv_nonneg hh 0
    have h2m : 0 ≤ (2 : ℝ) / (m : ℝ) := by positivity
    exact le_trans (mul_nonneg h2m hg0) h0
  have hεN_nonneg : 0 ≤ ε * N := le_trans (abs_nonneg _) hcard
  let A₀ : Finset ℤ :=
    (Finset.univ.filter (fun x : Fin (m * L) => ω x = true)).image (fun x => (x.val : ℤ) + 1)
  obtain ⟨hA₀_sub, hA₀_card, hA₀_lift⟩ := coloring_overlap_lift hML ω
  obtain ⟨A, hA_sub, hA_card, hA_ov⟩ := exists_balanced_overlap_le N hA₀_sub
  set U := Finset.Icc (1 : ℤ) (2 * N)
  refine ⟨A, U \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub, ?_, ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub]
    have hU_card : U.card = 2 * N := by
      change (Finset.Icc (1 : ℤ) (2 * N)).card = 2 * N
      rw [Int.card_Icc]
      omega
    omega
  · intro s
    by_cases hs : s = 0
    · subst hs
      rw [wsOverlap_zero_of_disjoint Finset.disjoint_sdiff, Nat.cast_zero]
      have hCN : 0 ≤ C * (N : ℝ) := mul_nonneg hC_nonneg (Nat.cast_nonneg N)
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · have hsum_prob :
          ∑ x : Fin (m * L), blockProb h L x = ((m * L : ℕ) : ℝ) / 2 :=
        sum_blockProb_half L hsum
      have hcard' : |(A₀.card : ℝ) - ((m * L : ℕ) : ℝ) / 2| ≤ ε * N := by
        rwa [hA₀_card, ← hsum_prob]
      have hdiff_nat :
          ((((A₀.card : ℤ) - (N : ℤ)).natAbs : ℕ) : ℝ) = |(A₀.card : ℝ) - (N : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        push_cast
        rfl
      have htail_real :
          ((2 * N - m * L : ℕ) : ℝ) = 2 * (N : ℝ) - ((m * L : ℕ) : ℝ) := by
        rw [Nat.cast_sub hML]
        push_cast
        rfl
      have htail_le_m : ((2 * N - m * L : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrem
      have hdiff_bound :
          |(A₀.card : ℝ) - (N : ℝ)| ≤ ε * N + ((2 * N - m * L : ℕ) : ℝ) / 2 := by
        have htri := abs_add_le
          ((A₀.card : ℝ) - ((m * L : ℕ) : ℝ) / 2)
          (((m * L : ℕ) : ℝ) / 2 - (N : ℝ))
        have heq :
            ((A₀.card : ℝ) - ((m * L : ℕ) : ℝ) / 2) + (((m * L : ℕ) : ℝ) / 2 - (N : ℝ)) =
              (A₀.card : ℝ) - (N : ℝ) := by ring
        rw [heq] at htri
        have hrem_abs :
            |((m * L : ℕ) : ℝ) / 2 - (N : ℝ)| = ((2 * N - m * L : ℕ) : ℝ) / 2 := by
          have hnonpos : ((m * L : ℕ) : ℝ) / 2 - (N : ℝ) ≤ 0 := by
            linarith [Nat.cast_nonneg (α := ℝ) (2 * N - m * L), htail_real]
          rw [abs_of_nonpos hnonpos]
          linarith
        linarith
      have hstep1 :
          (wsOverlap A (U \ A) s : ℝ) ≤
            (wsOverlap A₀ (U \ A₀) s : ℝ) + ((((A₀.card : ℤ) - (N : ℤ)).natAbs : ℕ) : ℝ) := by
        exact_mod_cast hA_ov s
      have hstep2 :
          (wsOverlap A₀ (U \ A₀) s : ℝ) ≤
            (((shiftPairs (m * L) s).filter
              (fun e => ω e.1 = true ∧ ω e.2 = false)).card : ℝ) +
              ((2 * N - m * L : ℕ) : ℝ) := by
        exact_mod_cast hA₀_lift s
      have hstep3 := hshift s hs
      have hstep4 := sum_shiftPairs_blockProb_le_mul hm hh hconv hML s
      have htail_nonneg : (0 : ℝ) ≤ ((2 * N - m * L : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Main bridge theorem specialized to `L = 2 * N / m`: given a good coloring `ω` on
`Fin (m * (2 * N / m))`, produces a balanced partition `(A, B)` of `Icc 1 (2N)` whose overlap
at every shift `s : ℤ` is at most `(C + 4 * ε) * N + 3 * m`. -/
theorem exists_partition_of_good_coloring
    {m N : ℕ} {h : Fin m → ℝ} {C ε : ℝ}
    (hm : 1 ≤ m)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (hsum : ∑ i : Fin m, h i = (m : ℝ) / 2)
    (hconv : ∀ r : ℤ, (2 / (m : ℝ)) * gridConv h r ≤ C)
    (ω : Fin (m * (2 * N / m)) → Bool)
    (hcard : |((Finset.univ.filter (fun x => ω x = true)).card : ℝ) -
        ∑ x : Fin (m * (2 * N / m)), blockProb h (2 * N / m) x| ≤ ε * N)
    (hshift : ∀ s : ℤ, s ≠ 0 →
        (((shiftPairs (m * (2 * N / m)) s).filter
          (fun e => ω e.1 = true ∧ ω e.2 = false)).card : ℝ) ≤
        (∑ e ∈ shiftPairs (m * (2 * N / m)) s,
          blockProb h (2 * N / m) e.1 * (1 - blockProb h (2 * N / m) e.2)) + 2 * ε * N) :
    ∃ A B : Finset ℤ,
      Disjoint A B ∧
      A ∪ B = Finset.Icc (1 : ℤ) (2 * N) ∧
      A.card = B.card ∧
      ∀ s : ℤ, (wsOverlap A B s : ℝ) ≤ (C + 4 * ε) * N + 3 * m := by
  have hML : m * (2 * N / m) ≤ 2 * N := Nat.mul_div_le (2 * N) m
  have hrem : 2 * N - m * (2 * N / m) ≤ m := by
    have hmod_lt : (2 * N) % m < m := Nat.mod_lt (2 * N) (by omega)
    have hdiv := Nat.div_add_mod (2 * N) m
    omega
  exact exists_partition_of_good_coloring_aux hm hML hrem hh hsum hconv ω hcard hshift

/-- Helper to convert a pointwise real upper bound on a `ℕ`-valued family into a bound on its
`iSup`. -/
theorem nat_iSup_le_real {ι : Sort*} [Nonempty ι] {g : ι → ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hg : ∀ i, (g i : ℝ) ≤ R) :
    ((⨆ i, g i : ℕ) : ℝ) ≤ R := by
  have hle : (⨆ i, g i : ℕ) ≤ Nat.floor R := ciSup_le fun i => Nat.le_floor (hg i)
  exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hR)

/-- Lemma 4: If `f : ℕ → ℝ` is nonnegative and eventually `≤ C + ε` for every `ε > 0`, then
`atTop.limsup f ≤ C`. -/
theorem limsup_le_of_eventually_le_add_eps {f : ℕ → ℝ} {C : ℝ}
    (hf_nonneg : ∀ N, 0 ≤ f N)
    (hf_bound : ∀ ε > 0, ∀ᶠ N in atTop, f N ≤ C + ε) :
    atTop.limsup f ≤ C := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le atTop hf_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact limsup_le_of_le hcob (hf_bound ε hε)

/-- Convenience corollary of Lemma 4 when the upper bound has an additional `O(1/N)` error term. -/
theorem limsup_le_of_eventually_le_add_eps_add_div {f : ℕ → ℝ} {C : ℝ}
    (hf_nonneg : ∀ N, 0 ≤ f N)
    (hf_bound : ∀ ε > 0, ∃ K : ℝ, ∀ᶠ N in atTop, f N ≤ C + ε + K / (N : ℝ)) :
    atTop.limsup f ≤ C := by
  refine limsup_le_of_eventually_le_add_eps hf_nonneg fun ε hε => ?_
  obtain ⟨K, hK⟩ := hf_bound (ε / 2) (half_pos hε)
  have hdiv : ∀ᶠ N : ℕ in atTop, K / (N : ℝ) ≤ ε / 2 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max K 0 / (ε / 2))
    refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
    have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)
    rw [div_le_iff₀ hN_pos]
    have h1 : max K 0 / (ε / 2) * (ε / 2) < (N : ℝ) * (ε / 2) :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le hN₀ hN₀_le) (half_pos hε)
    rw [div_mul_cancel₀ _ (ne_of_gt (half_pos hε))] at h1
    have h2 : K ≤ max K 0 := le_max_left K 0
    linarith
  filter_upwards [hK, hdiv] with N h1 h2
  linarith

end Erdos36.Ws60Bridge
