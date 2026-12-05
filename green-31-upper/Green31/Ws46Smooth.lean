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

public import Green31.Defs

/-!
# Generalized Vector-Valued Smoothing Upper Bound for Finite Sidon Sets

This file proves a general discrete vector-valued smoothing upper bound for the maximum cardinality
of a Sidon subset of $\{1, \dots, N\}$ in the framework of Ben Green's Open Problem 31.

Given $R$ piecewise-constant smoothing kernels represented by vectors $p^{(r)} \in \mathbb{R}^m$
with nonnegative weights $\lambda_r \ge 0$ normalized by $\sum_r \lambda_r (\sum_i p^{(r)}_i)^2 = 1$,
and left/right boundary weight profiles $w_L^{(r)}, w_R^{(r)} \in \mathbb{R}^{L m}$ satisfying
discrete autocorrelation nonnegativity and pointwise covering lower bounds, we prove that
there exists a constant $C$ such that for all sufficiently large $N$,
$$F(N) \le N^{1/2} + c N^{1/4} + C$$
whenever $a b \le c^2$, where $a$ is the kernel energy and $b$ is the boundary cost.
-/

@[expose] public section

namespace Green31.Ws46Smooth

open Finset

/-- Total mass of the `r`-th kernel vector `p r`. -/
def kernelMass {R m : ℕ} (p : Fin R → Fin m → ℝ) (r : Fin R) : ℝ :=
  ∑ i : Fin m, p r i

/-- Kernel energy parameter `a = m * ∑_r lam_r * ‖p^(r)‖_2^2`. -/
def kernelEnergy {R m : ℕ} (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) : ℝ :=
  (m : ℝ) * ∑ r : Fin R, lam r * ∑ i : Fin m, (p r i) ^ 2

/-- Boundary cost parameter `b` for left/right boundary vectors `wL, wR : Fin R → Fin (L * m) → ℝ`. -/
noncomputable def boundaryCost {R m L : ℕ} (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (wL wR : Fin R → Fin (L * m) → ℝ) : ℝ :=
  1 + (1 / (m : ℝ)) * ∑ r : Fin R, lam r *
    (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
     ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2))

/-- Boundary weight extended by `kernelMass p r` for indices `j ≥ L * m`. -/
def wExt {R m L : ℕ} (p : Fin R → Fin m → ℝ) (w : Fin R → Fin (L * m) → ℝ)
    (r : Fin R) (j : ℕ) : ℝ :=
  if hj : j < L * m then w r ⟨j, hj⟩ else kernelMass p r

/-- Combined discrete autocorrelation at lag `q : ℕ`. -/
def discAutocorr {R m : ℕ} (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (q : ℕ) : ℝ :=
  ∑ r : Fin R, lam r *
    ∑ i : Fin m, if hq : i.val + q < m then p r i * p r ⟨i.val + q, hq⟩ else 0

/-- Left covering sum at shift `q : ℕ`. -/
def leftCover {R m L : ℕ} (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (wL : Fin R → Fin (L * m) → ℝ) (q : ℕ) : ℝ :=
  ∑ r : Fin R, lam r * ∑ i : Fin m, p r i * wExt p wL r (q + i.val)

/-- Right covering sum at shift `q : ℕ` (with reversed kernel `p r (m - 1 - i)`). -/
def rightCover {R m L : ℕ} (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (wR : Fin R → Fin (L * m) → ℝ) (q : ℕ) : ℝ :=
  ∑ r : Fin R, lam r *
    ∑ i : Fin m, p r ⟨m - 1 - i.val, by omega⟩ * wExt p wR r (q + i.val)

/- Basic properties of the discrete smoothing parameters. -/

private lemma one_le_kernelEnergy {R m : ℕ}
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1) :
    1 ≤ kernelEnergy lam p := by
  unfold kernelEnergy
  rw [Finset.mul_sum, ← hnorm]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hcs : (kernelMass p r) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (p r i) ^ 2 := by
    simpa [kernelMass, Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := p r)
  calc
    lam r * (kernelMass p r) ^ 2 ≤ lam r * ((m : ℝ) * ∑ i : Fin m, (p r i) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (hlam r)
    _ = (m : ℝ) * (lam r * ∑ i : Fin m, (p r i) ^ 2) := by ring

private lemma discAutocorr_zero {R m : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) :
    discAutocorr lam p 0 = kernelEnergy lam p / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold discAutocorr kernelEnergy
  rw [mul_div_cancel_left₀ _ hm_ne]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private lemma discAutocorr_nonneg {R m : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hauto : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ discAutocorr lam p q)
    (q : ℕ) :
    0 ≤ discAutocorr lam p q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [discAutocorr_zero hm]
    refine div_nonneg ?_ (Nat.cast_nonneg m)
    unfold kernelEnergy
    exact mul_nonneg (Nat.cast_nonneg m)
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  · by_cases hqm : q < m
    · exact hauto q (by omega) hqm
    · unfold discAutocorr
      have hzero : ∀ r : Fin R,
          ∑ i : Fin m, (if hq : i.val + q < m then p r i * p r ⟨i.val + q, hq⟩ else 0) = 0 := by
        intro r
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ (i.val + q < m) := by omega
        simp [hnot]
      simp [hzero]

private lemma sum_rev_fin {m : ℕ} (f : Fin m → ℝ) :
    ∑ i : Fin m, f ⟨m - 1 - i.val, by omega⟩ = ∑ i : Fin m, f i := by
  refine Finset.sum_nbij (fun i : Fin m ↦ ⟨m - 1 - i.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _ b _ hab
    have hval : m - 1 - a.val = m - 1 - b.val := congrArg Fin.val hab
    ext
    omega
  · intro b _
    refine ⟨⟨m - 1 - b.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext
    dsimp
    omega

private lemma one_le_leftCover {R m L : ℕ}
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (wL : Fin R → Fin (L * m) → ℝ)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hcovL : ∀ q : ℕ, q < L * m → 1 ≤ leftCover lam p wL q)
    (q : ℕ) :
    1 ≤ leftCover lam p wL q := by
  by_cases hq : q < L * m
  · exact hcovL q hq
  · have heq : leftCover lam p wL q = 1 := by
      unfold leftCover
      rw [← hnorm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hinner : ∑ i : Fin m, p r i * wExt p wL r (q + i.val) = (kernelMass p r) ^ 2 := by
        have hw : ∀ i : Fin m, wExt p wL r (q + i.val) = kernelMass p r := by
          intro i
          unfold wExt
          have hnot : ¬ (q + i.val < L * m) := by omega
          simp [hnot]
        simp_rw [hw, ← Finset.sum_mul, kernelMass, sq]
      rw [hinner]
    linarith

private lemma one_le_rightCover {R m L : ℕ}
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (wR : Fin R → Fin (L * m) → ℝ)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hcovR : ∀ q : ℕ, q < L * m → 1 ≤ rightCover lam p wR q)
    (q : ℕ) :
    1 ≤ rightCover lam p wR q := by
  by_cases hq : q < L * m
  · exact hcovR q hq
  · have heq : rightCover lam p wR q = 1 := by
      unfold rightCover
      rw [← hnorm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hinner :
          ∑ i : Fin m, p r ⟨m - 1 - i.val, by omega⟩ * wExt p wR r (q + i.val) =
            (kernelMass p r) ^ 2 := by
        have hw : ∀ i : Fin m, wExt p wR r (q + i.val) = kernelMass p r := by
          intro i
          unfold wExt
          have hnot : ¬ (q + i.val < L * m) := by omega
          simp [hnot]
        simp_rw [hw, ← Finset.sum_mul]
        rw [sum_rev_fin (p r), kernelMass, sq]
      rw [hinner]
    linarith

/- Euclidean division summation and linear interpolation for piecewise-constant kernels. -/

private lemma sum_range_mul {k h : ℕ} (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (k * h), f t =
      ∑ i : Fin k, ∑ v ∈ Finset.range h, f (i.val * h + v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Fin.sum_univ_castSucc]
    rfl

private lemma sum_step_shift {m h : ℕ} (hh : 1 ≤ h)
    (g : Fin m → ℝ) (F : ℕ → ℝ) (y : ℕ) :
    ∑ t ∈ Finset.range (m * h),
      (if ht : t < m * h then
        g ⟨t / h, (Nat.div_lt_iff_lt_mul (by omega)).mpr ht⟩ / (h : ℝ)
      else 0) * F ((y + t) / h) =
    (((h - y % h : ℕ) : ℝ) / (h : ℝ)) * (∑ i : Fin m, g i * F (y / h + i.val)) +
    (((y % h : ℕ) : ℝ) / (h : ℝ)) * (∑ i : Fin m, g i * F (y / h + 1 + i.val)) := by
  have hh_pos : 0 < h := by omega
  set q := y / h
  set u := y % h
  have hu_lt : u < h := Nat.mod_lt y hh_pos
  have hy_eq : y = q * h + u := by
    simpa [q, u, mul_comm] using (Nat.div_add_mod y h).symm
  rw [sum_range_mul]
  have hinner : ∀ i : Fin m,
      ∑ v ∈ Finset.range h,
        (if ht : i.val * h + v < m * h then
          g ⟨(i.val * h + v) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
        else 0) * F ((y + (i.val * h + v)) / h) =
      (((h - u : ℕ) : ℝ) / (h : ℝ)) * (g i * F (q + i.val)) +
      (((u : ℕ) : ℝ) / (h : ℝ)) * (g i * F (q + 1 + i.val)) := by
    intro i
    have hsplit : h = (h - u) + u := by omega
    have hrange_split :
        ∑ v ∈ Finset.range h,
          (if ht : i.val * h + v < m * h then
            g ⟨(i.val * h + v) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + v)) / h) =
        (∑ v ∈ Finset.range (h - u),
          (if ht : i.val * h + v < m * h then
            g ⟨(i.val * h + v) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + v)) / h)) +
        (∑ w ∈ Finset.range u,
          (if ht : i.val * h + (h - u + w) < m * h then
            g ⟨(i.val * h + (h - u + w)) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + (h - u + w))) / h)) := by
      rw [← Finset.sum_range_add]
      congr 1
      exact congrArg Finset.range hsplit
    rw [hrange_split]
    have h1 :
        ∑ v ∈ Finset.range (h - u),
          (if ht : i.val * h + v < m * h then
            g ⟨(i.val * h + v) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + v)) / h) =
        (((h - u : ℕ) : ℝ) / (h : ℝ)) * (g i * F (q + i.val)) := by
      have hterm : ∀ v ∈ Finset.range (h - u),
          (if ht : i.val * h + v < m * h then
            g ⟨(i.val * h + v) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + v)) / h) =
          (g i / (h : ℝ)) * F (q + i.val) := by
        intro v hv
        rw [Finset.mem_range] at hv
        have hv_lt : v < h := by omega
        have ht : i.val * h + v < m * h := by
          have : (i.val + 1) * h ≤ m * h := Nat.mul_le_mul_right h i.isLt
          nlinarith
        have hdiv1 : (i.val * h + v) / h = i.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh_pos,
            Nat.div_eq_of_lt hv_lt, zero_add]
        have hdiv2 : (y + (i.val * h + v)) / h = q + i.val := by
          have hsum : y + (i.val * h + v) = (u + v) + h * (q + i.val) := by
            rw [hy_eq]; ring
          rw [hsum, Nat.add_mul_div_left _ _ hh_pos, Nat.div_eq_of_lt (by omega), zero_add]
        simp only [dite_eq_left ht, hdiv2]
        have hfin : (⟨(i.val * h + v) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ : Fin m) = i :=
          Fin.ext hdiv1
        rw [hfin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h2 :
        ∑ w ∈ Finset.range u,
          (if ht : i.val * h + (h - u + w) < m * h then
            g ⟨(i.val * h + (h - u + w)) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + (h - u + w))) / h) =
        (((u : ℕ) : ℝ) / (h : ℝ)) * (g i * F (q + 1 + i.val)) := by
      have hterm : ∀ w ∈ Finset.range u,
          (if ht : i.val * h + (h - u + w) < m * h then
            g ⟨(i.val * h + (h - u + w)) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((y + (i.val * h + (h - u + w))) / h) =
          (g i / (h : ℝ)) * F (q + 1 + i.val) := by
        intro w hw
        rw [Finset.mem_range] at hw
        have hv_lt : h - u + w < h := by omega
        have ht : i.val * h + (h - u + w) < m * h := by
          have : (i.val + 1) * h ≤ m * h := Nat.mul_le_mul_right h i.isLt
          nlinarith
        have hdiv1 : (i.val * h + (h - u + w)) / h = i.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh_pos,
            Nat.div_eq_of_lt hv_lt, zero_add]
        have hdiv2 : (y + (i.val * h + (h - u + w))) / h = q + 1 + i.val := by
          have hsum : y + (i.val * h + (h - u + w)) = w + h * (q + 1 + i.val) := by
            have hu_add : u + (h - u) = h := by omega
            calc
              y + (i.val * h + (h - u + w))
                  = (q * h + u) + (i.val * h + (h - u + w)) := by rw [hy_eq]
              _ = q * h + (u + (h - u)) + i.val * h + w := by ring
              _ = q * h + h + i.val * h + w := by rw [hu_add]
              _ = w + h * (q + 1 + i.val) := by ring
          rw [hsum, Nat.add_mul_div_left _ _ hh_pos, Nat.div_eq_of_lt (by omega), zero_add]
        simp only [dite_eq_left ht, hdiv2]
        have hfin :
            (⟨(i.val * h + (h - u + w)) / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ : Fin m) = i :=
          Fin.ext hdiv1
        rw [hfin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [h1, h2]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]

/- Piecewise-constant step kernel and its autocorrelation properties. -/

/-- Piecewise-constant kernel of width `m * h` built from `p r`. -/
private noncomputable def stepKernel {R m : ℕ} (p : Fin R → Fin m → ℝ) (h : ℕ)
    (r : Fin R) (t : ℕ) : ℝ :=
  if ht : t < m * h then
    if hh : 0 < h then
      p r ⟨t / h, (Nat.div_lt_iff_lt_mul hh).mpr ht⟩ / (h : ℝ)
    else 0
  else 0

/-- Combined autocorrelation of `stepKernel` at discrete lag `d : ℕ`. -/
private noncomputable def stepAutocorr {R m : ℕ} (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (h d : ℕ) : ℝ :=
  ∑ r : Fin R, lam r *
    ∑ t ∈ Finset.range (m * h), stepKernel p h r t * stepKernel p h r (t + d)

private lemma stepKernel_eq_of_pos {R m : ℕ} (p : Fin R → Fin m → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (r : Fin R) (t : ℕ) :
    stepKernel p h r t =
      if ht : t < m * h then
        p r ⟨t / h, (Nat.div_lt_iff_lt_mul (by omega)).mpr ht⟩ / (h : ℝ)
      else 0 := by
  unfold stepKernel
  have hh_pos : 0 < h := by omega
  by_cases ht : t < m * h <;> simp [ht, hh_pos]

private lemma stepKernel_eq_zero_of_ge {R m : ℕ} (p : Fin R → Fin m → ℝ) (h : ℕ)
    (r : Fin R) {t : ℕ} (ht : m * h ≤ t) :
    stepKernel p h r t = 0 := by
  unfold stepKernel
  have hnot : ¬ (t < m * h) := by omega
  simp [hnot]

private lemma sum_stepKernel {R m : ℕ} (p : Fin R → Fin m → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (r : Fin R) :
    ∑ t ∈ Finset.range (m * h), stepKernel p h r t = kernelMass p r := by
  have hspec := sum_step_shift hh (p r) (fun _ ↦ (1 : ℝ)) 0
  have hsimp :
      ∑ t ∈ Finset.range (m * h), stepKernel p h r t =
      ∑ t ∈ Finset.range (m * h),
        (if ht : t < m * h then
          p r ⟨t / h, (Nat.div_lt_iff_lt_mul (by omega)).mpr ht⟩ / (h : ℝ)
        else 0) * (1 : ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stepKernel_eq_of_pos p hh, mul_one]
  rw [hsimp, hspec]
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [kernelMass, hh_ne]

private lemma stepAutocorr_eq {R m : ℕ}
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) {h : ℕ} (hh : 1 ≤ h) (d : ℕ) :
    stepAutocorr lam p h d =
      (((h - d % h : ℕ) : ℝ) / (h : ℝ) ^ 2) * discAutocorr lam p (d / h) +
      (((d % h : ℕ) : ℝ) / (h : ℝ) ^ 2) * discAutocorr lam p (d / h + 1) := by
  have hh_pos : 0 < h := by omega
  unfold stepAutocorr
  have hper_r : ∀ r : Fin R,
      ∑ t ∈ Finset.range (m * h), stepKernel p h r t * stepKernel p h r (t + d) =
      (((h - d % h : ℕ) : ℝ) / (h : ℝ) ^ 2) *
        (∑ i : Fin m, if hq : i.val + d / h < m then
          p r i * p r ⟨i.val + d / h, hq⟩ else 0) +
      (((d % h : ℕ) : ℝ) / (h : ℝ) ^ 2) *
        (∑ i : Fin m, if hq : i.val + (d / h + 1) < m then
          p r i * p r ⟨i.val + (d / h + 1), hq⟩ else 0) := by
    intro r
    let F : ℕ → ℝ := fun j ↦ if hj : j < m then p r ⟨j, hj⟩ / (h : ℝ) else 0
    have hF : ∀ t : ℕ, stepKernel p h r (t + d) = F ((d + t) / h) := by
      intro t
      rw [stepKernel_eq_of_pos p hh]
      dsimp [F]
      have hiff : t + d < m * h ↔ (d + t) / h < m := by
        rw [Nat.div_lt_iff_lt_mul hh_pos, add_comm]
      by_cases ht : t + d < m * h
      · have hj : (d + t) / h < m := hiff.mp ht
        simp only [dite_eq_left ht, dite_eq_left hj]
        congr 2
        exact Fin.ext (by dsimp; rw [add_comm])
      · have hj : ¬ ((d + t) / h < m) := fun h' ↦ ht (hiff.mpr h')
        simp [ht, hj]
    have hrewrite :
        ∑ t ∈ Finset.range (m * h), stepKernel p h r t * stepKernel p h r (t + d) =
        ∑ t ∈ Finset.range (m * h),
          (if ht : t < m * h then
            p r ⟨t / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
          else 0) * F ((d + t) / h) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [stepKernel_eq_of_pos p hh, hF]
    rw [hrewrite, sum_step_shift hh (p r) F d]
    have hsum1 :
        ∑ i : Fin m, p r i * F (d / h + i.val) =
        (∑ i : Fin m, if hq : i.val + d / h < m then
          p r i * p r ⟨i.val + d / h, hq⟩ else 0) / (h : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [F]
      by_cases hq : i.val + d / h < m
      · have hq' : d / h + i.val < m := by omega
        simp only [dite_eq_left hq, dite_eq_left hq']
        have hfin : (⟨d / h + i.val, hq'⟩ : Fin m) = ⟨i.val + d / h, hq⟩ :=
          Fin.ext (Nat.add_comm _ _)
        rw [hfin, mul_div_assoc]
      · have hq' : ¬ (d / h + i.val < m) := by omega
        simp [hq, hq']
    have hsum2 :
        ∑ i : Fin m, p r i * F (d / h + 1 + i.val) =
        (∑ i : Fin m, if hq : i.val + (d / h + 1) < m then
          p r i * p r ⟨i.val + (d / h + 1), hq⟩ else 0) / (h : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [F]
      by_cases hq : i.val + (d / h + 1) < m
      · have hq' : d / h + 1 + i.val < m := by omega
        simp only [dite_eq_left hq, dite_eq_left hq']
        have hfin : (⟨d / h + 1 + i.val, hq'⟩ : Fin m) = ⟨i.val + (d / h + 1), hq⟩ :=
          Fin.ext (Nat.add_comm _ _)
        rw [hfin, mul_div_assoc]
      · have hq' : ¬ (d / h + 1 + i.val < m) := by omega
        simp [hq, hq']
    rw [hsum1, hsum2]
    ring
  simp_rw [hper_r, mul_add, Finset.sum_add_distrib]
  unfold discAutocorr
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma stepAutocorr_nonneg {R m : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hauto : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ discAutocorr lam p q)
    {h : ℕ} (hh : 1 ≤ h) (d : ℕ) :
    0 ≤ stepAutocorr lam p h d := by
  rw [stepAutocorr_eq lam p hh d]
  have h1 := discAutocorr_nonneg hm lam p hlam hauto (d / h)
  have h2 := discAutocorr_nonneg hm lam p hlam hauto (d / h + 1)
  positivity

private lemma stepAutocorr_zero {R m : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) {h : ℕ} (hh : 1 ≤ h) :
    stepAutocorr lam p h 0 = kernelEnergy lam p / ((m * h : ℕ) : ℝ) := by
  rw [stepAutocorr_eq lam p hh 0]
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Nat.zero_mod, Nat.sub_zero, Nat.zero_div, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [discAutocorr_zero hm, Nat.cast_mul]
  field_simp [hh_ne]

private lemma stepAutocorr_of_ge {R m : ℕ}
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (h : ℕ) {d : ℕ} (hd : m * h ≤ d) :
    stepAutocorr lam p h d = 0 := by
  unfold stepAutocorr
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hzero : ∑ t ∈ Finset.range (m * h), stepKernel p h r t * stepKernel p h r (t + d) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [stepKernel_eq_zero_of_ge p h r (t := t + d) (by omega), mul_zero]
  rw [hzero, mul_zero]

private lemma sq_sum_range_eq {H : ℕ} (f : ℕ → ℝ) (hf : ∀ t, H ≤ t → f t = 0) :
    (∑ t ∈ Finset.range H, f t) ^ 2 =
      (∑ t ∈ Finset.range H, f t * f t) +
      2 * ∑ d ∈ Finset.Icc 1 (H - 1), ∑ t ∈ Finset.range H, f t * f (t + d) := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  set S := Finset.range H ×ˢ Finset.range H
  set S_eq := S.filter (fun p ↦ p.1 = p.2)
  set S_lt := S.filter (fun p ↦ p.1 < p.2)
  set S_gt := S.filter (fun p ↦ p.2 < p.1)
  have hpart :
      ∑ p ∈ S, f p.1 * f p.2 =
        (∑ p ∈ S_eq, f p.1 * f p.2) +
        (∑ p ∈ S_lt, f p.1 * f p.2) +
        (∑ p ∈ S_gt, f p.1 * f p.2) := by
    have hd1 : Disjoint S_eq S_lt := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hd2 : Disjoint (S_eq ∪ S_lt) S_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, S_eq, S_lt, S_gt] at hp1 hp2
      omega
    have hunion : S = (S_eq ∪ S_lt) ∪ S_gt := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, S_eq, S_lt, S_gt]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inr ⟨hp, h⟩)
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inr ⟨hp, h⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
  have hdiag : ∑ p ∈ S_eq, f p.1 * f p.2 = ∑ t ∈ Finset.range H, f t * f t := by
    refine Finset.sum_nbij (fun p ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_eq, S, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, S_eq, Finset.mem_filter] at hp hq
      dsimp only at hpq
      exact Prod.ext hpq (by omega)
    · intro t ht
      simp only [Finset.mem_coe] at ht
      exact ⟨(t, t), Finset.mem_coe.mpr (by simp [S_eq, S, ht]), rfl⟩
    · intro p hp
      simp only [S_eq, Finset.mem_filter] at hp
      rw [hp.2]
  have hsymm : ∑ p ∈ S_gt, f p.1 * f p.2 = ∑ p ∈ S_lt, f p.1 * f p.2 := by
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ hpq
      exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
    · intro q hq
      simp only [Finset.mem_coe, S_lt, S, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_coe.mpr (by simp [S_gt, S, hq.1.1, hq.1.2, hq.2]), rfl⟩
    · intro p _
      exact mul_comm _ _
  have hlt :
      ∑ p ∈ S_lt, f p.1 * f p.2 =
        ∑ d ∈ Finset.Icc 1 (H - 1), ∑ t ∈ Finset.range H, f t * f (t + d) := by
    rw [← Finset.sum_product']
    set T := Finset.Icc 1 (H - 1) ×ˢ Finset.range H
    set T_in := T.filter (fun q ↦ q.2 + q.1 < H)
    have hsub : ∑ q ∈ T_in, f q.2 * f (q.2 + q.1) = ∑ q ∈ T, f q.2 * f (q.2 + q.1) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
      simp only [T_in, Finset.mem_filter] at hnot
      have hge : H ≤ q.2 + q.1 := by
        have : ¬ (q.2 + q.1 < H) := fun hlt' ↦ hnot ⟨hq, hlt'⟩
        omega
      rw [hf _ hge, mul_zero]
    rw [← hsub]
    refine Finset.sum_nbij (fun p ↦ (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S, T_in, T, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨by omega, by omega⟩, hp.1.1⟩, by omega⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, S_lt, Finset.mem_filter] at hp hq
      have h1 : p.1 = q.1 := congrArg Prod.snd hpq
      have h2 : p.2 - p.1 = q.2 - q.1 := congrArg Prod.fst hpq
      exact Prod.ext h1 (by omega)
    · intro q hq
      simp only [Finset.mem_coe, T_in, T, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at hq
      refine ⟨(q.2, q.2 + q.1), Finset.mem_coe.mpr ?_, ?_⟩
      · simp only [S_lt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hq.1.2, hq.2⟩, by omega⟩
      · exact Prod.ext (by dsimp only; omega) rfl
    · intro p hp
      simp only [S_lt, Finset.mem_filter] at hp
      have hadd : p.1 + (p.2 - p.1) = p.2 := by omega
      rw [hadd]
  rw [hpart, hdiag, hsymm, hlt]
  ring

private lemma stepAutocorr_sum {R m : ℕ}
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    {h : ℕ} (hh : 1 ≤ h) :
    stepAutocorr lam p h 0 +
      2 * ∑ d ∈ Finset.Icc 1 (m * h - 1), stepAutocorr lam p h d = 1 := by
  rw [← hnorm]
  unfold stepAutocorr
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← sum_stepKernel p hh r, sq_sum_range_eq (stepKernel p h r)
    (fun t ht ↦ stepKernel_eq_zero_of_ge p h r ht)]
  simp only [add_zero, ← Finset.mul_sum]
  ring

/- Sidon set energy bound. -/

private lemma sum_stepKernel_shift_mul {R m : ℕ} (p : Fin R → Fin m → ℝ)
    {h N : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (r : Fin R) {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ n ∈ Finset.range (N + m * h - 1),
      (if x ≤ n then stepKernel p h r (n - x) else 0) *
      (if y ≤ n then stepKernel p h r (n - y) else 0) =
    ∑ t ∈ Finset.range (m * h),
      stepKernel p h r t * stepKernel p h r (t + (if y ≤ x then x - y else y - x)) := by
  have hH : 1 ≤ m * h := Nat.mul_pos hm hh
  have hmain : ∀ {a b : ℕ}, a < N → b < N → b ≤ a →
      ∑ n ∈ Finset.range (N + m * h - 1),
        (if a ≤ n then stepKernel p h r (n - a) else 0) *
        (if b ≤ n then stepKernel p h r (n - b) else 0) =
      ∑ t ∈ Finset.range (m * h),
        stepKernel p h r t * stepKernel p h r (t + (a - b)) := by
    intro a b ha hb hba
    set I := (Finset.range (N + m * h - 1)).filter (fun n ↦ a ≤ n ∧ n - a < m * h)
    have hsub :
        ∑ n ∈ I,
          (if a ≤ n then stepKernel p h r (n - a) else 0) *
          (if b ≤ n then stepKernel p h r (n - b) else 0) =
        ∑ n ∈ Finset.range (N + m * h - 1),
          (if a ≤ n then stepKernel p h r (n - a) else 0) *
          (if b ≤ n then stepKernel p h r (n - b) else 0) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
      simp only [I, Finset.mem_filter] at hnot
      by_cases han : a ≤ n
      · have hge : m * h ≤ n - a := by
          have : ¬ (n - a < m * h) := fun hlt ↦ hnot ⟨hn, han, hlt⟩
          omega
        simp [han, stepKernel_eq_zero_of_ge p h r hge]
      · simp [han]
    rw [← hsub]
    refine Finset.sum_nbij (fun n ↦ n - a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [I, Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact hn.2.2
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, I, Finset.mem_filter] at hn₁ hn₂
      dsimp only at heq
      omega
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_range] at ht
      refine ⟨a + t, Finset.mem_coe.mpr ?_, by dsimp only; omega⟩
      simp only [I, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · intro n hn
      simp only [I, Finset.mem_filter] at hn
      have han : a ≤ n := hn.2.1
      have hbn : b ≤ n := by omega
      have hsub_eq : n - b = (n - a) + (a - b) := by omega
      simp [han, hbn, hsub_eq]
  by_cases hyx : y ≤ x
  · simp only [ite_eq_left hyx]
    exact hmain hx hy hyx
  · simp only [ite_eq_right hyx]
    have hxy : x ≤ y := by omega
    have hcomm :
        ∑ n ∈ Finset.range (N + m * h - 1),
          (if x ≤ n then stepKernel p h r (n - x) else 0) *
          (if y ≤ n then stepKernel p h r (n - y) else 0) =
        ∑ n ∈ Finset.range (N + m * h - 1),
          (if y ≤ n then stepKernel p h r (n - y) else 0) *
          (if x ≤ n then stepKernel p h r (n - x) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    exact hmain hy hx hxy

private lemma sidon_energy_le {R m : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hauto : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ discAutocorr lam p q)
    {h N : ℕ} (hh : 1 ≤ h)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.range N) (hA_sidon : IsSidon (A : Set ℕ)) :
    ∑ r : Fin R, lam r *
      ∑ n ∈ Finset.range (N + m * h - 1),
        (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) ^ 2 ≤
    1 + ((A.card : ℝ) - 1) * (kernelEnergy lam p / ((m * h : ℕ) : ℝ)) := by
  have hexpand :
      ∑ r : Fin R, lam r *
        ∑ n ∈ Finset.range (N + m * h - 1),
          (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) ^ 2 =
      ∑ xy ∈ A ×ˢ A,
        stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) := by
    have hstep1 : ∀ r : Fin R,
        ∑ n ∈ Finset.range (N + m * h - 1),
          (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) ^ 2 =
        ∑ xy ∈ A ×ˢ A,
          ∑ t ∈ Finset.range (m * h),
            stepKernel p h r t *
              stepKernel p h r (t + (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1)) := by
      intro r
      have hsq_term : ∀ n ∈ Finset.range (N + m * h - 1),
          (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) ^ 2 =
          ∑ xy ∈ A ×ˢ A,
            (if xy.1 ≤ n then stepKernel p h r (n - xy.1) else 0) *
            (if xy.2 ≤ n then stepKernel p h r (n - xy.2) else 0) := by
        intro n _
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      rw [Finset.sum_congr rfl hsq_term, Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      rw [Finset.mem_product] at hxy
      have hx : xy.1 < N := Finset.mem_range.mp (hA_sub hxy.1)
      have hy : xy.2 < N := Finset.mem_range.mp (hA_sub hxy.2)
      exact sum_stepKernel_shift_mul p hh hm r hx hy
    have hstep2 : ∀ r : Fin R,
        lam r * ∑ n ∈ Finset.range (N + m * h - 1),
          (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) ^ 2 =
        ∑ xy ∈ A ×ˢ A, lam r *
          ∑ t ∈ Finset.range (m * h),
            stepKernel p h r t *
              stepKernel p h r (t + (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1)) := by
      intro r
      rw [hstep1 r, Finset.mul_sum]
    simp_rw [hstep2]
    rw [Finset.sum_comm]
    rfl
  rw [hexpand]
  set S := A ×ˢ A
  set S_eq := S.filter (fun xy ↦ xy.1 = xy.2)
  set S_gt := S.filter (fun xy ↦ xy.2 < xy.1)
  set S_lt := S.filter (fun xy ↦ xy.1 < xy.2)
  have hpart :
      ∑ xy ∈ S, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) =
        (∑ xy ∈ S_eq, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1)) +
        (∑ xy ∈ S_gt, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1)) +
        (∑ xy ∈ S_lt, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1)) := by
    have hd1 : Disjoint S_eq S_gt := by
      rw [Finset.disjoint_filter]; intro xy _ h1 h2; omega
    have hd2 : Disjoint (S_eq ∪ S_gt) S_lt := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, S_eq, S_gt, S_lt] at h1 h2
      omega
    have hunion : S = (S_eq ∪ S_gt) ∪ S_lt := by
      ext xy
      simp only [Finset.mem_union, Finset.mem_filter, S_eq, S_gt, S_lt]
      constructor
      · intro hxy
        rcases lt_trichotomy xy.1 xy.2 with h | h | h
        · exact Or.inr ⟨hxy, h⟩
        · exact Or.inl (Or.inl ⟨hxy, h⟩)
        · exact Or.inl (Or.inr ⟨hxy, h⟩)
      · rintro ((⟨hxy, _⟩ | ⟨hxy, _⟩) | ⟨hxy, _⟩) <;> exact hxy
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
  have hdiag :
      ∑ xy ∈ S_eq, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) =
      (A.card : ℝ) * stepAutocorr lam p h 0 := by
    have hbij :
        ∑ xy ∈ S_eq, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) =
        ∑ _x ∈ A, stepAutocorr lam p h 0 := by
      refine Finset.sum_nbij (fun xy ↦ xy.1) ?_ ?_ ?_ ?_
      · intro xy hxy
        simp only [S_eq, S, Finset.mem_filter, Finset.mem_product] at hxy
        exact hxy.1.1
      · intro xy hxy zw hzw heq
        simp only [Finset.mem_coe, S_eq, Finset.mem_filter] at hxy hzw
        dsimp only at heq
        exact Prod.ext heq (by omega)
      · intro x hx
        simp only [Finset.mem_coe] at hx
        exact ⟨(x, x), Finset.mem_coe.mpr (by simp [S_eq, S, hx]), rfl⟩
      · intro xy hxy
        simp only [S_eq, Finset.mem_filter] at hxy
        simp [hxy.2]
    rw [hbij, Finset.sum_const, nsmul_eq_mul]
  have hsymm :
      ∑ xy ∈ S_lt, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) =
      ∑ xy ∈ S_gt, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) := by
    refine Finset.sum_nbij (fun xy ↦ (xy.2, xy.1)) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [S_lt, S_gt, S, Finset.mem_filter, Finset.mem_product] at hxy ⊢
      exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2⟩
    · intro xy _ zw _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro zw hzw
      simp only [Finset.mem_coe, S_gt, S, Finset.mem_filter, Finset.mem_product] at hzw
      exact ⟨(zw.2, zw.1), Finset.mem_coe.mpr (by simp [S_lt, S, hzw.1.1, hzw.1.2, hzw.2]), rfl⟩
    · intro xy hxy
      simp only [S_lt, Finset.mem_filter] at hxy
      have h1 : ¬ (xy.2 ≤ xy.1) := by omega
      have h2 : xy.1 ≤ xy.2 := by omega
      simp [h1, h2]
  have hgt_eq :
      ∑ xy ∈ S_gt, stepAutocorr lam p h (if xy.2 ≤ xy.1 then xy.1 - xy.2 else xy.2 - xy.1) =
      ∑ xy ∈ S_gt, stepAutocorr lam p h (xy.1 - xy.2) := by
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    simp only [S_gt, Finset.mem_filter] at hxy
    have hle : xy.2 ≤ xy.1 := by omega
    simp [hle]
  have hgt_le :
      ∑ xy ∈ S_gt, stepAutocorr lam p h (xy.1 - xy.2) ≤
      ∑ d ∈ Finset.Icc 1 (m * h - 1), stepAutocorr lam p h d := by
    set D := S_gt.image (fun xy : ℕ × ℕ ↦ xy.1 - xy.2)
    have hinj : Set.InjOn (fun xy : ℕ × ℕ ↦ xy.1 - xy.2) (S_gt : Set (ℕ × ℕ)) := by
      intro xy hxy zw hzw heq
      simp only [Finset.mem_coe, S_gt, S, Finset.mem_filter, Finset.mem_product] at hxy hzw
      have ⟨h1, h2⟩ := Finset.IsSidon.eq_of_tsub hA_sidon hxy.1.1 hxy.1.2 hzw.1.1 hzw.1.2
        hxy.2 hzw.2 heq
      exact Prod.ext h1 h2
    rw [← Finset.sum_image (f := stepAutocorr lam p h) hinj]
    have hfilter :
        ∑ d ∈ D, stepAutocorr lam p h d =
        ∑ d ∈ D.filter (· < m * h), stepAutocorr lam p h d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
      simp only [Finset.mem_filter] at hnot
      have hge : m * h ≤ d := by
        have : ¬ (d < m * h) := fun hlt ↦ hnot ⟨hd, hlt⟩
        omega
      exact stepAutocorr_of_ge lam p h hge
    rw [hfilter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦
      stepAutocorr_nonneg hm lam p hlam hauto hh d)
    intro d hd
    simp only [Finset.mem_filter, D, Finset.mem_image, S_gt, Finset.mem_Icc] at hd ⊢
    rcases hd with ⟨⟨xy, hxy, rfl⟩, hlt⟩
    omega
  rw [hpart, hdiag, hsymm, hgt_eq]
  have htot := stepAutocorr_sum lam p hnorm hh
  have h0 := stepAutocorr_zero hm lam p hh
  rw [h0] at htot ⊢
  linarith

/- Boundary weight profile, pointwise covering, and L^2 norm. -/

/-- Boundary weight function `Q r n` on `0 ≤ n < N + m * h - 1`. -/
private def bdryWeight {R m L : ℕ} (p : Fin R → Fin m → ℝ)
    (wL wR : Fin R → Fin (L * m) → ℝ) (h N : ℕ) (r : Fin R) (n : ℕ) : ℝ :=
  if hL_lt : n < L * (m * h) then
    if hh : 0 < h then
      wL r ⟨n / h, (Nat.div_lt_iff_lt_mul hh).mpr (by simpa [mul_assoc] using hL_lt)⟩
    else 0
  else if hR_in : N + m * h - 1 - L * (m * h) ≤ n ∧ n < N + m * h - 1 then
    if hh : 0 < h then
      wR r ⟨(N + m * h - 2 - n) / h,
        (Nat.div_lt_iff_lt_mul hh).mpr (by
          have : N + m * h - 2 - n < L * (m * h) := by omega
          simpa [mul_assoc] using this)⟩
    else 0
  else
    kernelMass p r

private lemma bdryWeight_left_eq {R m L : ℕ} (p : Fin R → Fin m → ℝ)
    (wL wR : Fin R → Fin (L * m) → ℝ) {h N : ℕ} (hh : 1 ≤ h)
    (r : Fin R) {n : ℕ} (hn : n < N + m * h - 1 - L * (m * h)) :
    bdryWeight p wL wR h N r n = wExt p wL r (n / h) := by
  have hh_pos : 0 < h := by omega
  unfold bdryWeight wExt
  have hiff : n < L * (m * h) ↔ n / h < L * m := by
    rw [Nat.div_lt_iff_lt_mul hh_pos, mul_assoc]
  by_cases hlt : n < L * (m * h)
  · have hj : n / h < L * m := hiff.mp hlt
    simp only [dite_eq_left hlt, dite_eq_left hh_pos, dite_eq_left hj]
  · have hj : ¬ (n / h < L * m) := fun h' ↦ hlt (hiff.mpr h')
    have hnotR : ¬ (N + m * h - 1 - L * (m * h) ≤ n ∧ n < N + m * h - 1) := by omega
    simp only [dite_eq_right hlt, dite_eq_right hnotR, dite_eq_right hj]

private lemma bdryWeight_right_eq {R m L : ℕ} (p : Fin R → Fin m → ℝ)
    (wL wR : Fin R → Fin (L * m) → ℝ) {h N : ℕ} (hh : 1 ≤ h)
    (r : Fin R) {n : ℕ} (hn_lo : L * (m * h) ≤ n) (hn_hi : n < N + m * h - 1) :
    bdryWeight p wL wR h N r n = wExt p wR r ((N + m * h - 2 - n) / h) := by
  have hh_pos : 0 < h := by omega
  unfold bdryWeight wExt
  have hnotL : ¬ (n < L * (m * h)) := by omega
  have hiff : N + m * h - 1 - L * (m * h) ≤ n ↔ (N + m * h - 2 - n) / h < L * m := by
    rw [Nat.div_lt_iff_lt_mul hh_pos, mul_assoc]
    omega
  by_cases hge : N + m * h - 1 - L * (m * h) ≤ n
  · have hj : (N + m * h - 2 - n) / h < L * m := hiff.mp hge
    have hR : N + m * h - 1 - L * (m * h) ≤ n ∧ n < N + m * h - 1 := ⟨hge, hn_hi⟩
    simp only [dite_eq_right hnotL, dite_eq_left hR, dite_eq_left hh_pos, dite_eq_left hj]
  · have hj : ¬ ((N + m * h - 2 - n) / h < L * m) := fun h' ↦ hge (hiff.mpr h')
    have hnotR : ¬ (N + m * h - 1 - L * (m * h) ≤ n ∧ n < N + m * h - 1) := by omega
    simp only [dite_eq_right hnotL, dite_eq_right hnotR, dite_eq_right hj]

private lemma bdryWeight_mid_eq {R m L : ℕ} (p : Fin R → Fin m → ℝ)
    (wL wR : Fin R → Fin (L * m) → ℝ) (h N : ℕ)
    (r : Fin R) {n : ℕ} (hn_lo : L * (m * h) ≤ n)
    (hn_hi : n < N + m * h - 1 - L * (m * h)) :
    bdryWeight p wL wR h N r n = kernelMass p r := by
  unfold bdryWeight
  have hnotL : ¬ (n < L * (m * h)) := by omega
  have hnotR : ¬ (N + m * h - 1 - L * (m * h) ≤ n ∧ n < N + m * h - 1) := by omega
  simp only [dite_eq_right hnotL, dite_eq_right hnotR]

private lemma bdryWeight_cover {R m L : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (wL wR : Fin R → Fin (L * m) → ℝ)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hcovL : ∀ q : ℕ, q < L * m → 1 ≤ leftCover lam p wL q)
    (hcovR : ∀ q : ℕ, q < L * m → 1 ≤ rightCover lam p wR q)
    {h N : ℕ} (hh : 1 ≤ h) (hN_large : 2 * L * (m * h) ≤ N)
    {x : ℕ} (hx : x < N) :
    1 ≤ ∑ r : Fin R, lam r *
      ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) := by
  have hh_pos : 0 < h := by omega
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH : 1 ≤ m * h := Nat.mul_pos hm hh
  have hLH : L * (m * h) ≤ N - L * (m * h) := by
    have : 2 * (L * (m * h)) ≤ N := by nlinarith
    omega
  by_cases hxL : x < L * (m * h)
  · have hper_r : ∀ r : Fin R,
        ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) =
        (((h - x % h : ℕ) : ℝ) / (h : ℝ)) *
          (∑ i : Fin m, p r i * wExt p wL r (x / h + i.val)) +
        (((x % h : ℕ) : ℝ) / (h : ℝ)) *
          (∑ i : Fin m, p r i * wExt p wL r (x / h + 1 + i.val)) := by
      intro r
      have hrew :
          ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) =
          ∑ t ∈ Finset.range (m * h),
            (if ht : t < m * h then
              p r ⟨t / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr ht⟩ / (h : ℝ)
            else 0) * wExt p wL r ((x + t) / h) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [stepKernel_eq_of_pos p hh, bdryWeight_left_eq p wL wR hh r (by omega)]
      rw [hrew]
      exact sum_step_shift hh (p r) (wExt p wL r) x
    simp_rw [hper_r, mul_add, Finset.sum_add_distrib]
    have hlin :
        (∑ r : Fin R, lam r * ((((h - x % h : ℕ) : ℝ) / (h : ℝ)) *
          ∑ i : Fin m, p r i * wExt p wL r (x / h + i.val))) +
        (∑ r : Fin R, lam r * ((((x % h : ℕ) : ℝ) / (h : ℝ)) *
          ∑ i : Fin m, p r i * wExt p wL r (x / h + 1 + i.val))) =
        (((h - x % h : ℕ) : ℝ) / (h : ℝ)) * leftCover lam p wL (x / h) +
        (((x % h : ℕ) : ℝ) / (h : ℝ)) * leftCover lam p wL (x / h + 1) := by
      unfold leftCover
      congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring)
    rw [hlin]
    have hc1 := one_le_leftCover lam p wL hnorm hcovL (x / h)
    have hc2 := one_le_leftCover lam p wL hnorm hcovL (x / h + 1)
    have hu_le : x % h ≤ h := le_of_lt (Nat.mod_lt x hh_pos)
    have hcoeff1 : 0 ≤ ((h - x % h : ℕ) : ℝ) / (h : ℝ) := by positivity
    have hcoeff2 : 0 ≤ ((x % h : ℕ) : ℝ) / (h : ℝ) := by positivity
    have hsum_coeff :
        (((h - x % h : ℕ) : ℝ) / (h : ℝ)) + (((x % h : ℕ) : ℝ) / (h : ℝ)) = 1 := by
      rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hu_le, div_self hh_ne]
    nlinarith
  · by_cases hxR : N - L * (m * h) ≤ x
    · set y := N - 1 - x
      have hper_r : ∀ r : Fin R,
          ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) =
          (((h - y % h : ℕ) : ℝ) / (h : ℝ)) *
            (∑ i : Fin m, p r ⟨m - 1 - i.val, by omega⟩ * wExt p wR r (y / h + i.val)) +
          (((y % h : ℕ) : ℝ) / (h : ℝ)) *
            (∑ i : Fin m, p r ⟨m - 1 - i.val, by omega⟩ * wExt p wR r (y / h + 1 + i.val)) := by
        intro r
        have hrev :
            ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) =
            ∑ s ∈ Finset.range (m * h),
              stepKernel p h r (m * h - 1 - s) *
                bdryWeight p wL wR h N r (x + (m * h - 1 - s)) := by
          refine Finset.sum_nbij (fun t ↦ m * h - 1 - t) ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_range] at ht ⊢
            omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            dsimp only at hab
            omega
          · intro s hs
            simp only [Finset.mem_coe, Finset.mem_range] at hs
            exact ⟨m * h - 1 - s, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by dsimp only; omega⟩
          · intro t ht
            rw [Finset.mem_range] at ht
            have hinv : m * h - 1 - (m * h - 1 - t) = t := by omega
            rw [hinv]
        rw [hrev]
        have hrew :
            ∑ s ∈ Finset.range (m * h),
              stepKernel p h r (m * h - 1 - s) *
                bdryWeight p wL wR h N r (x + (m * h - 1 - s)) =
            ∑ s ∈ Finset.range (m * h),
              (if hs : s < m * h then
                p r ⟨m - 1 - (s / h), Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ / (h : ℝ)
              else 0) * wExt p wR r ((y + s) / h) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_range] at hs
          have ht_lt : m * h - 1 - s < m * h := by omega
          have hdiv_rev : (m * h - 1 - s) / h = m - 1 - s / h := by
            have hs_lt : s / h < m := (Nat.div_lt_iff_lt_mul hh_pos).mpr hs
            have hrem_lt : s % h < h := Nat.mod_lt s hh_pos
            have hs_eq : s = s / h * h + s % h := by
              simpa [mul_comm] using (Nat.div_add_mod s h).symm
            have hnum : m * h - 1 - s = (h - 1 - s % h) + h * (m - 1 - s / h) := by
              zify [show 1 ≤ m * h by omega, show s ≤ m * h - 1 by omega,
                show 1 ≤ h by omega, show s % h ≤ h - 1 by omega,
                show 1 ≤ m by omega, show s / h ≤ m - 1 by omega]
              have hs_z : (s : ℤ) = (s / h : ℕ) * (h : ℤ) + (s % h : ℕ) := by exact_mod_cast hs_eq
              linarith
            rw [hnum, Nat.add_mul_div_left _ _ hh_pos, Nat.div_eq_of_lt (by omega), zero_add]
          have hK :
              stepKernel p h r (m * h - 1 - s) =
              p r ⟨m - 1 - s / h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ / (h : ℝ) := by
            rw [stepKernel_eq_of_pos p hh, dite_eq_left ht_lt]
            congr 2
            exact Fin.ext hdiv_rev
          have hQ :
              bdryWeight p wL wR h N r (x + (m * h - 1 - s)) = wExt p wR r ((y + s) / h) := by
            rw [bdryWeight_right_eq p wL wR hh r (by omega) (by omega)]
            have hidx : N + m * h - 2 - (x + (m * h - 1 - s)) = y + s := by omega
            rw [hidx]
          rw [hK, hQ, dite_eq_left hs]
        rw [hrew]
        exact sum_step_shift hh (fun i : Fin m ↦ p r ⟨m - 1 - i.val, by omega⟩) (wExt p wR r) y
      simp_rw [hper_r, mul_add, Finset.sum_add_distrib]
      have hlin :
          (∑ r : Fin R, lam r * ((((h - y % h : ℕ) : ℝ) / (h : ℝ)) *
            ∑ i : Fin m, p r ⟨m - 1 - i.val, by omega⟩ * wExt p wR r (y / h + i.val))) +
          (∑ r : Fin R, lam r * ((((y % h : ℕ) : ℝ) / (h : ℝ)) *
            ∑ i : Fin m, p r ⟨m - 1 - i.val, by omega⟩ * wExt p wR r (y / h + 1 + i.val))) =
          (((h - y % h : ℕ) : ℝ) / (h : ℝ)) * rightCover lam p wR (y / h) +
          (((y % h : ℕ) : ℝ) / (h : ℝ)) * rightCover lam p wR (y / h + 1) := by
        unfold rightCover
        congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring)
      rw [hlin]
      have hc1 := one_le_rightCover lam p wR hnorm hcovR (y / h)
      have hc2 := one_le_rightCover lam p wR hnorm hcovR (y / h + 1)
      have hu_le : y % h ≤ h := le_of_lt (Nat.mod_lt y hh_pos)
      have hcoeff1 : 0 ≤ ((h - y % h : ℕ) : ℝ) / (h : ℝ) := by positivity
      have hcoeff2 : 0 ≤ ((y % h : ℕ) : ℝ) / (h : ℝ) := by positivity
      have hsum_coeff :
          (((h - y % h : ℕ) : ℝ) / (h : ℝ)) + (((y % h : ℕ) : ℝ) / (h : ℝ)) = 1 := by
        rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hu_le, div_self hh_ne]
      nlinarith
    · have heq :
          ∑ r : Fin R, lam r *
            ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) =
          1 := by
        rw [← hnorm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hinner :
            ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t) =
            (kernelMass p r) ^ 2 := by
          have hmid : ∀ t ∈ Finset.range (m * h),
              bdryWeight p wL wR h N r (x + t) = kernelMass p r := by
            intro t ht
            rw [Finset.mem_range] at ht
            exact bdryWeight_mid_eq p wL wR h N r (by omega) (by omega)
          calc
            ∑ t ∈ Finset.range (m * h), stepKernel p h r t * bdryWeight p wL wR h N r (x + t)
                = ∑ t ∈ Finset.range (m * h), stepKernel p h r t * kernelMass p r :=
                  Finset.sum_congr rfl fun t ht ↦ by rw [hmid t ht]
            _ = (∑ t ∈ Finset.range (m * h), stepKernel p h r t) * kernelMass p r := by
                  rw [← Finset.sum_mul]
            _ = (kernelMass p r) ^ 2 := by rw [sum_stepKernel p hh r, sq]
        rw [hinner]
      linarith

private lemma bdryWeight_sq_sum {R m L : ℕ} (hm : 1 ≤ m)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (wL wR : Fin R → Fin (L * m) → ℝ)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    {h N : ℕ} (hh : 1 ≤ h) (hN_large : 2 * L * (m * h) ≤ N) :
    ∑ r : Fin R, lam r *
      ∑ n ∈ Finset.range (N + m * h - 1), (bdryWeight p wL wR h N r n) ^ 2 =
    (N : ℝ) + boundaryCost lam p wL wR * ((m * h : ℕ) : ℝ) - 1 := by
  have hh_pos : 0 < h := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH : 1 ≤ m * h := Nat.mul_pos hm hh
  have h2LH : 2 * (L * (m * h)) ≤ N := by nlinarith
  set mid := N + m * h - 1 - 2 * (L * (m * h))
  have hlen : N + m * h - 1 = (L * (m * h) + mid) + L * (m * h) := by omega
  have hper_r : ∀ r : Fin R,
      ∑ n ∈ Finset.range (N + m * h - 1), (bdryWeight p wL wR h N r n) ^ 2 =
      ((N + m * h - 1 : ℕ) : ℝ) * (kernelMass p r) ^ 2 +
      (h : ℝ) * (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
                 ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2)) := by
    intro r
    conv_lhs => rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
    have hleft :
        ∑ n ∈ Finset.range (L * (m * h)), (bdryWeight p wL wR h N r n) ^ 2 =
        (h : ℝ) * ∑ j : Fin (L * m), (wL r j) ^ 2 := by
      have hmul_eq : L * (m * h) = (L * m) * h := by ring
      rw [hmul_eq, sum_range_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst : ∀ v ∈ Finset.range h,
          (bdryWeight p wL wR h N r (j.val * h + v)) ^ 2 = (wL r j) ^ 2 := by
        intro v hv
        rw [Finset.mem_range] at hv
        have hn_lt : j.val * h + v < L * (m * h) := by
          have : (j.val + 1) * h ≤ (L * m) * h := Nat.mul_le_mul_right h j.isLt
          nlinarith
        have hdiv : (j.val * h + v) / h = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh_pos,
            Nat.div_eq_of_lt hv, zero_add]
        unfold bdryWeight
        simp only [dite_eq_left hn_lt, dite_eq_left hh_pos]
        congr 2
        exact Fin.ext hdiv
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmid :
        ∑ k ∈ Finset.range mid, (bdryWeight p wL wR h N r (L * (m * h) + k)) ^ 2 =
        (mid : ℝ) * (kernelMass p r) ^ 2 := by
      have hconst : ∀ k ∈ Finset.range mid,
          (bdryWeight p wL wR h N r (L * (m * h) + k)) ^ 2 = (kernelMass p r) ^ 2 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [bdryWeight_mid_eq p wL wR h N r (by omega) (by omega)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hright :
        ∑ k ∈ Finset.range (L * (m * h)),
          (bdryWeight p wL wR h N r ((L * (m * h) + mid) + k)) ^ 2 =
        (h : ℝ) * ∑ j : Fin (L * m), (wR r j) ^ 2 := by
      have hrev2 :
          ∑ k ∈ Finset.range (L * (m * h)),
            (bdryWeight p wL wR h N r ((L * (m * h) + mid) + k)) ^ 2 =
          ∑ k ∈ Finset.range (L * (m * h)), (wExt p wR r (k / h)) ^ 2 := by
        refine Finset.sum_nbij (fun k ↦ L * (m * h) - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk ⊢
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨L * (m * h) - 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [bdryWeight_right_eq p wL wR hh r (by omega) (by omega)]
          have hidx : N + m * h - 2 - (L * (m * h) + mid + k) = L * (m * h) - 1 - k := by omega
          rw [hidx]
      rw [hrev2]
      have hmul_eq : L * (m * h) = (L * m) * h := by ring
      rw [hmul_eq, sum_range_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst : ∀ v ∈ Finset.range h,
          (wExt p wR r ((j.val * h + v) / h)) ^ 2 = (wR r j) ^ 2 := by
        intro v hv
        rw [Finset.mem_range] at hv
        have hdiv : (j.val * h + v) / h = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh_pos,
            Nat.div_eq_of_lt hv, zero_add]
        unfold wExt
        simp only [hdiv, dite_eq_left j.isLt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hleft, hmid, hright]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmid_cast :
        (mid : ℝ) = ((N + m * h - 1 : ℕ) : ℝ) - 2 * ((L * m : ℕ) : ℝ) * (h : ℝ) := by
      have hnat : mid + 2 * (L * m) * h = N + m * h - 1 := by
        have : 2 * (L * m) * h = 2 * (L * (m * h)) := by ring
        omega
      have hcast : (mid : ℝ) + ((2 * (L * m) * h : ℕ) : ℝ) = ((N + m * h - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
    rw [hmid_cast]
    ring
  have hsplit_r : ∀ r : Fin R,
      lam r * ∑ n ∈ Finset.range (N + m * h - 1), (bdryWeight p wL wR h N r n) ^ 2 =
      lam r * (((N + m * h - 1 : ℕ) : ℝ) * (kernelMass p r) ^ 2) +
      lam r * ((h : ℝ) * (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
                          ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2))) := by
    intro r
    rw [hper_r r, mul_add]
  simp_rw [hsplit_r]
  rw [Finset.sum_add_distrib]
  have hfirst :
      ∑ r : Fin R, lam r * (((N + m * h - 1 : ℕ) : ℝ) * (kernelMass p r) ^ 2) =
      (N : ℝ) + ((m * h : ℕ) : ℝ) - 1 := by
    have hpull :
        ∑ r : Fin R, lam r * (((N + m * h - 1 : ℕ) : ℝ) * (kernelMass p r) ^ 2) =
        ((N + m * h - 1 : ℕ) : ℝ) * ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hpull, hnorm, mul_one]
    have hle1 : 1 ≤ N + m * h := by omega
    rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
  rw [hfirst]
  unfold boundaryCost
  have hsecond :
      ∑ r : Fin R, lam r * ((h : ℝ) *
        (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
         ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2))) =
      (1 / (m : ℝ)) * (∑ r : Fin R, lam r *
        (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
         ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2))) * ((m * h : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have : (1 / (m : ℝ)) * (∑ r : Fin R, lam r *
        (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
         ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2))) * ((m : ℝ) * (h : ℝ)) =
      (h : ℝ) * ∑ r : Fin R, lam r *
        (∑ j : Fin (L * m), ((wL r j) ^ 2 - (kernelMass p r) ^ 2) +
         ∑ j : Fin (L * m), ((wR r j) ^ 2 - (kernelMass p r) ^ 2)) := by
      field_simp [hm_ne]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsecond]
  ring

/- Cauchy-Schwarz quadratic inequality for Sidon subsets of `{0, ..., N - 1}`. -/

private lemma sidon_card_sq_le {R m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ) (wL wR : Fin R → Fin (L * m) → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hauto : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ discAutocorr lam p q)
    (hcovL : ∀ q : ℕ, q < L * m → 1 ≤ leftCover lam p wL q)
    (hcovR : ∀ q : ℕ, q < L * m → 1 ≤ rightCover lam p wR q)
    (hb : 0 < boundaryCost lam p wL wR)
    {h N : ℕ} (hh : 1 ≤ h) (hN_large : 2 * L * (m * h) ≤ N)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.range N) (hA_sidon : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ^ 2 ≤
      ((N : ℝ) + boundaryCost lam p wL wR * ((m * h : ℕ) : ℝ)) *
        (1 + kernelEnergy lam p * (A.card : ℝ) / ((m * h : ℕ) : ℝ)) := by
  have hH : 1 ≤ m * h := Nat.mul_pos hm hh
  have hN : 1 ≤ N := by nlinarith
  let u : Fin R → ℕ → ℝ :=
    fun r n ↦ ∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0
  let Q : Fin R → ℕ → ℝ := bdryWeight p wL wR h N
  set S_cov := ∑ r : Fin R, lam r * ∑ n ∈ Finset.range (N + m * h - 1), u r n * Q r n
  have hcov_ge : (A.card : ℝ) ≤ S_cov := by
    have hswap :
        S_cov =
        ∑ x ∈ A, ∑ r : Fin R, lam r *
          ∑ t ∈ Finset.range (m * h), stepKernel p h r t * Q r (x + t) := by
      dsimp [S_cov, u]
      have hinner : ∀ r : Fin R,
          ∑ n ∈ Finset.range (N + m * h - 1),
            (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) * Q r n =
          ∑ x ∈ A, ∑ t ∈ Finset.range (m * h), stepKernel p h r t * Q r (x + t) := by
        intro r
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxN : x < N := Finset.mem_range.mp (hA_sub hx)
        set I := (Finset.range (N + m * h - 1)).filter (fun n ↦ x ≤ n ∧ n - x < m * h)
        have hsub :
            ∑ n ∈ I, (if x ≤ n then stepKernel p h r (n - x) else 0) * Q r n =
            ∑ n ∈ Finset.range (N + m * h - 1),
              (if x ≤ n then stepKernel p h r (n - x) else 0) * Q r n := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
          simp only [I, Finset.mem_filter] at hnot
          by_cases hxn : x ≤ n
          · have hge : m * h ≤ n - x := by
              have : ¬ (n - x < m * h) := fun hlt ↦ hnot ⟨hn, hxn, hlt⟩
              omega
            simp [hxn, stepKernel_eq_zero_of_ge p h r hge]
          · simp [hxn]
        rw [← hsub]
        refine Finset.sum_nbij (fun n ↦ n - x) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [I, Finset.mem_filter, Finset.mem_range] at hn ⊢
          exact hn.2.2
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_coe, I, Finset.mem_filter] at hn₁ hn₂
          dsimp only at heq
          omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_range] at ht
          refine ⟨x + t, Finset.mem_coe.mpr ?_, by dsimp only; omega⟩
          simp only [I, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, by omega⟩
        · intro n hn
          simp only [I, Finset.mem_filter] at hn
          have hadd : x + (n - x) = n := by omega
          simp [hn.2.1, hadd]
      have hmul_r : ∀ r : Fin R,
          lam r * ∑ n ∈ Finset.range (N + m * h - 1),
            (∑ x ∈ A, if x ≤ n then stepKernel p h r (n - x) else 0) * Q r n =
          ∑ x ∈ A, lam r * ∑ t ∈ Finset.range (m * h), stepKernel p h r t * Q r (x + t) := by
        intro r
        rw [hinner r, Finset.mul_sum]
      simp_rw [hmul_r]
      rw [Finset.sum_comm]
    rw [hswap]
    have hsum1 : (A.card : ℝ) = ∑ _x ∈ A, (1 : ℝ) := by simp
    rw [hsum1]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    exact bdryWeight_cover hm lam p wL wR hnorm hcovL hcovR hh hN_large
      (Finset.mem_range.mp (hA_sub hx))
  set E := ∑ r : Fin R, lam r * ∑ n ∈ Finset.range (N + m * h - 1), (u r n) ^ 2
  set W := ∑ r : Fin R, lam r * ∑ n ∈ Finset.range (N + m * h - 1), (Q r n) ^ 2
  have hcs : S_cov ^ 2 ≤ E * W := by
    set idx := (Finset.univ : Finset (Fin R)) ×ˢ Finset.range (N + m * h - 1)
    have hS :
        S_cov = ∑ p ∈ idx, (Real.sqrt (lam p.1) * u p.1 p.2) * (Real.sqrt (lam p.1) * Q p.1 p.2) := by
      dsimp [S_cov, idx]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsq : Real.sqrt (lam r) * Real.sqrt (lam r) = lam r := Real.mul_self_sqrt (hlam r)
      calc
        lam r * (u r n * Q r n) = (Real.sqrt (lam r) * Real.sqrt (lam r)) * (u r n * Q r n) := by
          rw [hsq]
        _ = (Real.sqrt (lam r) * u r n) * (Real.sqrt (lam r) * Q r n) := by ring
    have hE : E = ∑ p ∈ idx, (Real.sqrt (lam p.1) * u p.1 p.2) ^ 2 := by
      dsimp [E, idx]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hlam r)]
    have hW : W = ∑ p ∈ idx, (Real.sqrt (lam p.1) * Q p.1 p.2) ^ 2 := by
      dsimp [W, idx]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hlam r)]
    rw [hS, hE, hW]
    exact Finset.sum_mul_sq_le_sq_mul_sq idx _ _
  have hE_le : E ≤ 1 + ((A.card : ℝ) - 1) * (kernelEnergy lam p / ((m * h : ℕ) : ℝ)) :=
    sidon_energy_le hm lam p hlam hnorm hauto hh hA_sub hA_sidon
  have hW_eq : W = (N : ℝ) + boundaryCost lam p wL wR * ((m * h : ℕ) : ℝ) - 1 :=
    bdryWeight_sq_sum hm lam p wL wR hnorm hh hN_large
  have hW_nonneg : 0 ≤ W := by
    rw [hW_eq]
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hH_pos : (0 : ℝ) < ((m * h : ℕ) : ℝ) := by exact_mod_cast hH
    nlinarith
  have ha_ge : 1 ≤ kernelEnergy lam p := one_le_kernelEnergy lam p hlam hnorm
  have hH_pos : (0 : ℝ) < ((m * h : ℕ) : ℝ) := by exact_mod_cast hH
  have hE_le2 : E ≤ 1 + kernelEnergy lam p * (A.card : ℝ) / ((m * h : ℕ) : ℝ) := by
    have hdiv_pos : 0 < kernelEnergy lam p / ((m * h : ℕ) : ℝ) := by positivity
    calc
      E ≤ 1 + ((A.card : ℝ) - 1) * (kernelEnergy lam p / ((m * h : ℕ) : ℝ)) := hE_le
      _ ≤ 1 + (A.card : ℝ) * (kernelEnergy lam p / ((m * h : ℕ) : ℝ)) := by nlinarith
      _ = 1 + kernelEnergy lam p * (A.card : ℝ) / ((m * h : ℕ) : ℝ) := by ring
  have hW_le2 : W ≤ (N : ℝ) + boundaryCost lam p wL wR * ((m * h : ℕ) : ℝ) := by
    rw [hW_eq]; linarith
  have hcard_sq : (A.card : ℝ) ^ 2 ≤ S_cov ^ 2 := by
    have hcard_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc
    (A.card : ℝ) ^ 2 ≤ S_cov ^ 2 := hcard_sq
    _ ≤ E * W := hcs
    _ ≤ (1 + kernelEnergy lam p * (A.card : ℝ) / ((m * h : ℕ) : ℝ)) *
        ((N : ℝ) + boundaryCost lam p wL wR * ((m * h : ℕ) : ℝ)) :=
      mul_le_mul hE_le2 hW_le2 hW_nonneg (by positivity)
    _ = ((N : ℝ) + boundaryCost lam p wL wR * ((m * h : ℕ) : ℝ)) *
        (1 + kernelEnergy lam p * (A.card : ℝ) / ((m * h : ℕ) : ℝ)) := mul_comm _ _

/- Algebraic quadratic closer and shifting from `{1, ..., N}` to `{0, ..., N - 1}`. -/

private lemma sqrt_add_le_linear {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + y / (2 * Real.sqrt x) := by
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hrhs_nn : 0 ≤ Real.sqrt x + y / (2 * Real.sqrt x) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hexp :
      (Real.sqrt x + y / (2 * Real.sqrt x)) ^ 2 =
        x + y + (y / (2 * Real.sqrt x)) ^ 2 := by
    have hne : Real.sqrt x ≠ 0 := hsqx.ne'
    calc
      (Real.sqrt x + y / (2 * Real.sqrt x)) ^ 2
          = (Real.sqrt x) ^ 2 + 2 * Real.sqrt x * (y / (2 * Real.sqrt x)) +
            (y / (2 * Real.sqrt x)) ^ 2 := by ring
      _ = x + y + (y / (2 * Real.sqrt x)) ^ 2 := by
          rw [hsq]
          field_simp [hne]
  rw [hexp]
  nlinarith [sq_nonneg (y / (2 * Real.sqrt x))]

private lemma rpow_quarter_props {N : ℕ} (hN : 1 ≤ N) :
    0 < (N : ℝ) ^ (4⁻¹ : ℝ) ∧
    ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 2 = Real.sqrt (N : ℝ) ∧
    ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 = (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr_pos : 0 < (N : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hr_sq : ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hr_four : ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  exact ⟨hr_pos, hr_sq, hr_four⟩

private lemma sidon_card_upper_of_quadratic
    {a b c m H k : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 ≤ m)
    (hcab : a * b ≤ c ^ 2) (hN : 1 ≤ N)
    (hH_lo : Real.sqrt (a / b) * ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 3 ≤ H)
    (hH_hi : H ≤ Real.sqrt (a / b) * ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 3 + m)
    (hquad : k ^ 2 ≤ ((N : ℝ) + b * H) * (1 + a * k / H)) :
    k ≤ Real.sqrt (N : ℝ) + c * (N : ℝ) ^ (4⁻¹ : ℝ) + (a * b + b * m + (a * b) ^ 2) := by
  set r := (N : ℝ) ^ (4⁻¹ : ℝ)
  have ⟨hr_pos, hr_sq, hr_four⟩ := rpow_quarter_props hN
  change 0 < r at hr_pos
  change r ^ 2 = Real.sqrt (N : ℝ) at hr_sq
  change r ^ 4 = (N : ℝ) at hr_four
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simpa using Real.sqrt_le_sqrt this
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  have hsab_pos : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha hb)
  have ht0_pos : 0 < Real.sqrt (a / b) * r ^ 3 := by positivity
  have hH_pos : 0 < H := lt_of_lt_of_le ht0_pos hH_lo
  set β := a * ((N : ℝ) + b * H) / (2 * H)
  have hβ_eq : β = a * (N : ℝ) / (2 * H) + a * b / 2 := by
    dsimp [β]
    field_simp [hH_pos.ne']
  have hβ_nn : 0 ≤ β := by positivity
  have hsq_le : (k - β) ^ 2 ≤ (N : ℝ) + b * H + β ^ 2 := by
    have hmul : 2 * β * k = ((N : ℝ) + b * H) * (a * k / H) := by
      dsimp [β]
      field_simp [hH_pos.ne']
    nlinarith
  have hk_sub : k - β ≤ Real.sqrt ((N : ℝ) + b * H + β ^ 2) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsqrt_le :
      Real.sqrt ((N : ℝ) + (b * H + β ^ 2)) ≤
        Real.sqrt (N : ℝ) + (b * H + β ^ 2) / (2 * Real.sqrt (N : ℝ)) :=
    sqrt_add_le_linear hN_pos (by positivity)
  have hk_le1 : k ≤ Real.sqrt (N : ℝ) + β + (b * H + β ^ 2) / (2 * Real.sqrt (N : ℝ)) := by
    have : (N : ℝ) + b * H + β ^ 2 = (N : ℝ) + (b * H + β ^ 2) := by ring
    rw [this] at hk_sub
    linarith
  have hsqrt_ab_eq : a / Real.sqrt (a / b) = Real.sqrt (a * b) := by
    rw [Real.sqrt_div ha.le, div_div_eq_mul_div, Real.sqrt_mul ha.le]
    have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    calc
      a * Real.sqrt b / Real.sqrt a
          = (Real.sqrt a * Real.sqrt a) * Real.sqrt b / Real.sqrt a := by rw [hsqa]
      _ = Real.sqrt a * Real.sqrt b := by field_simp [hne]
  have hb_sqrt_eq : b * Real.sqrt (a / b) = Real.sqrt (a * b) := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    have hne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    calc
      b * (Real.sqrt a / Real.sqrt b)
          = (Real.sqrt b * Real.sqrt b) * (Real.sqrt a / Real.sqrt b) := by rw [hsqb]
      _ = Real.sqrt a * Real.sqrt b := by field_simp [hne]
  have hterm1 : a * (N : ℝ) / (2 * H) ≤ Real.sqrt (a * b) / 2 * r := by
    calc
      a * (N : ℝ) / (2 * H) ≤ a * (N : ℝ) / (2 * (Real.sqrt (a / b) * r ^ 3)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (a / Real.sqrt (a / b)) / 2 * (r ^ 4 / r ^ 3) := by
        rw [hr_four]; ring
      _ = Real.sqrt (a * b) / 2 * r := by
        rw [hsqrt_ab_eq]
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp [hr_ne]
  have hterm2 : b * H / (2 * Real.sqrt (N : ℝ)) ≤ Real.sqrt (a * b) / 2 * r + b * m / 2 := by
    have h1 : b * H / (2 * Real.sqrt (N : ℝ)) ≤
        b * (Real.sqrt (a / b) * r ^ 3 + m) / (2 * Real.sqrt (N : ℝ)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_hi hb.le) (by positivity)
    have h2 :
        b * (Real.sqrt (a / b) * r ^ 3 + m) / (2 * Real.sqrt (N : ℝ)) =
        Real.sqrt (a * b) / 2 * r + b * m / (2 * Real.sqrt (N : ℝ)) := by
      rw [← hr_sq, mul_add, add_div]
      congr 1
      have hr_ne : r ≠ 0 := hr_pos.ne'
      calc
        b * (Real.sqrt (a / b) * r ^ 3) / (2 * r ^ 2)
            = (b * Real.sqrt (a / b)) / 2 * (r ^ 3 / r ^ 2) := by ring
        _ = Real.sqrt (a * b) / 2 * r := by rw [hb_sqrt_eq]; field_simp [hr_ne]
    have h3 : b * m / (2 * Real.sqrt (N : ℝ)) ≤ b * m / 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have hβ_le : β ≤ Real.sqrt (a * b) / 2 * r + a * b / 2 := by
    rw [hβ_eq]; linarith
  have hβ_sq_le : β ^ 2 ≤ a * b / 2 * Real.sqrt (N : ℝ) + (a * b) ^ 2 / 2 := by
    let u := Real.sqrt (a * b) / 2 * r
    let v := a * b / 2
    have hβ_le' : β ≤ u + v := hβ_le
    have hβ_sq1 : β ^ 2 ≤ (u + v) ^ 2 := by
      have : 0 ≤ u + v := by positivity
      nlinarith
    have huv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have hu_sq : 2 * u ^ 2 = a * b / 2 * Real.sqrt (N : ℝ) := by
      dsimp [u]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), hr_sq]
      ring
    have hv_sq : 2 * v ^ 2 = (a * b) ^ 2 / 2 := by
      dsimp [v]; ring
    linarith
  have hterm3 : β ^ 2 / (2 * Real.sqrt (N : ℝ)) ≤ a * b / 4 + (a * b) ^ 2 / 4 := by
    have h1 : β ^ 2 / (2 * Real.sqrt (N : ℝ)) ≤
        (a * b / 2 * Real.sqrt (N : ℝ) + (a * b) ^ 2 / 2) / (2 * Real.sqrt (N : ℝ)) :=
      div_le_div_of_nonneg_right hβ_sq_le (by positivity)
    have h2 :
        (a * b / 2 * Real.sqrt (N : ℝ) + (a * b) ^ 2 / 2) / (2 * Real.sqrt (N : ℝ)) =
        a * b / 4 + (a * b) ^ 2 / (4 * Real.sqrt (N : ℝ)) := by
      have hne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
      field_simp [hne]
      ring
    have h3 : (a * b) ^ 2 / (4 * Real.sqrt (N : ℝ)) ≤ (a * b) ^ 2 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have hsqrt_le_c : Real.sqrt (a * b) ≤ c := by
    rw [← Real.sqrt_sq hc.le]
    exact Real.sqrt_le_sqrt hcab
  have hsplit : (b * H + β ^ 2) / (2 * Real.sqrt (N : ℝ)) =
      b * H / (2 * Real.sqrt (N : ℝ)) + β ^ 2 / (2 * Real.sqrt (N : ℝ)) := add_div _ _ _
  have hab_nn : 0 ≤ a * b := by positivity
  have hbm_nn : 0 ≤ b * m := by positivity
  have hab2_nn : 0 ≤ (a * b) ^ 2 := by positivity
  have hcr : Real.sqrt (a * b) * r ≤ c * r := mul_le_mul_of_nonneg_right hsqrt_le_c hr_pos.le
  linarith

private lemma shift_sidon_Icc {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_sidon : IsSidon (A : Set ℕ)) :
    let A' := A.image (· - 1)
    A' ⊆ Finset.range N ∧ A'.card = A.card ∧ IsSidon (A' : Set ℕ) := by
  intro A'
  have hpos : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := by
    intro a ha
    exact Finset.mem_Icc.mp (hA_sub ha)
  have hsub : A' ⊆ Finset.range N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have ⟨h1, h2⟩ := hpos a ha
    exact Finset.mem_range.mpr (by omega)
  have hcard : A'.card = A.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have ⟨ha1, _⟩ := hpos a ha
    have ⟨hb1, _⟩ := hpos b hb
    dsimp at hab
    omega
  have hsidon : IsSidon (A' : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hi₁) with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hj₁) with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hi₂) with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hj₂) with ⟨b₂, hb₂, rfl⟩
    have ⟨ha₁1, _⟩ := hpos a₁ ha₁
    have ⟨hb₁1, _⟩ := hpos b₁ hb₁
    have ⟨ha₂1, _⟩ := hpos a₂ ha₂
    have ⟨hb₂1, _⟩ := hpos b₂ hb₂
    have hsum' : a₁ + a₂ = b₁ + b₂ := by omega
    rcases hA_sidon a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  exact ⟨hsub, hcard, hsidon⟩

/- Master theorem and symmetric specialization. -/

/-- Generalized discrete vector-valued smoothing upper bound for the maximum cardinality of a
Sidon subset of $\{1, \dots, N\}$. -/
theorem maxSidonSubsetCard_upper_eventually
    {R m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (wL wR : Fin R → Fin (L * m) → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hauto : ∀ q : ℕ, 1 ≤ q → q < m → 0 ≤ discAutocorr lam p q)
    (hcovL : ∀ q : ℕ, q < L * m → 1 ≤ leftCover lam p wL q)
    (hcovR : ∀ q : ℕ, q < L * m → 1 ≤ rightCover lam p wR q)
    (hb : 0 < boundaryCost lam p wL wR)
    {c : ℝ} (hc_pos : 0 < c)
    (hcab : kernelEnergy lam p * boundaryCost lam p wL wR ≤ c ^ 2) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
        Real.sqrt (N : ℝ) + c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  set a := kernelEnergy lam p
  set b := boundaryCost lam p wL wR
  have ha_ge1 : 1 ≤ a := one_le_kernelEnergy lam p hlam hnorm
  have ha_pos : 0 < a := by linarith
  have hsab_pos : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha_pos hb)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set R₀ := max (1 : ℝ) (max ((m : ℝ) / Real.sqrt (a / b)) (4 * (L : ℝ) * Real.sqrt (a / b)))
  have hR0_ge1 : 1 ≤ R₀ := le_max_left _ _
  set c0 : ℕ := Nat.ceil (R₀ ^ 4)
  set N₀ := max 1 c0
  refine ⟨a * b + b * (m : ℝ) + (a * b) ^ 2, Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  set r := (N : ℝ) ^ (4⁻¹ : ℝ)
  have ⟨hr_pos, _, hr_four⟩ := rpow_quarter_props hN1
  change 0 < r at hr_pos
  change r ^ 4 = (N : ℝ) at hr_four
  have hr_ge : R₀ ≤ r := by
    have hceil : R₀ ^ 4 ≤ (N : ℝ) := by
      have hc0_le : c0 ≤ N := le_trans (le_max_right 1 c0) hN
      calc
        R₀ ^ 4 ≤ (c0 : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast hc0_le
    by_contra hlt
    push Not at hlt
    have hpow : r ^ 4 < R₀ ^ 4 := pow_lt_pow_left₀ hlt hr_pos.le (by norm_num)
    linarith
  have hr_ge1 : 1 ≤ r := le_trans hR0_ge1 hr_ge
  have hr_cube : r ≤ r ^ 3 := by
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  set t₀ := Real.sqrt (a / b) * r ^ 3
  have ht0_ge_m : (m : ℝ) ≤ t₀ := by
    have h1 : (m : ℝ) / Real.sqrt (a / b) ≤ R₀ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : (m : ℝ) / Real.sqrt (a / b) ≤ r ^ 3 := le_trans h1 (le_trans hr_ge hr_cube)
    have h3 : (m : ℝ) ≤ r ^ 3 * Real.sqrt (a / b) := (div_le_iff₀ hsab_pos).mp h2
    dsimp [t₀]
    linarith
  have h4Lt0 : 4 * (L : ℝ) * t₀ ≤ (N : ℝ) := by
    have h1 : 4 * (L : ℝ) * Real.sqrt (a / b) ≤ R₀ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 4 * (L : ℝ) * Real.sqrt (a / b) ≤ r := le_trans h1 hr_ge
    calc
      4 * (L : ℝ) * t₀ = (4 * (L : ℝ) * Real.sqrt (a / b)) * r ^ 3 := by dsimp [t₀]; ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = r ^ 4 := by ring
      _ = (N : ℝ) := hr_four
  set h := Nat.ceil (t₀ / (m : ℝ))
  have ht0_div_ge1 : 1 ≤ t₀ / (m : ℝ) := (one_le_div hm_pos).mpr ht0_ge_m
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := le_trans ht0_div_ge1 (Nat.le_ceil _)
    exact_mod_cast this
  have hH_lo : t₀ ≤ ((m * h : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have := (div_le_iff₀ hm_pos).mp (Nat.le_ceil (t₀ / (m : ℝ)))
    linarith
  have hH_hi : ((m * h : ℕ) : ℝ) ≤ t₀ + (m : ℝ) := by
    rw [Nat.cast_mul]
    have hceil_lt : (h : ℝ) < t₀ / (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : (m : ℝ) * (h : ℝ) < (m : ℝ) * (t₀ / (m : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hceil_lt hm_pos
    have hrhs : (m : ℝ) * (t₀ / (m : ℝ) + 1) = t₀ + (m : ℝ) := by
      field_simp [hm_pos.ne']
    linarith
  have hN_large : 2 * L * (m * h) ≤ N := by
    have hreal : ((2 * L * (m * h) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hH_le2t0 : ((m * h : ℕ) : ℝ) ≤ 2 * t₀ := by linarith
      calc
        ((2 * L * (m * h) : ℕ) : ℝ) = 2 * (L : ℝ) * ((m * h : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * (L : ℝ) * (2 * t₀) :=
          mul_le_mul_of_nonneg_left hH_le2t0 (by positivity)
        _ = 4 * (L : ℝ) * t₀ := by ring
        _ ≤ (N : ℝ) := h4Lt0
    exact_mod_cast hreal
  unfold Finset.maxSidonSubsetCard
  set S_sidon := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)
  rcases S_sidon.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [hS_empty, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
    positivity
  · obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_mem_eq_sup S_sidon hS_ne Finset.card
    rw [hA_max]
    have ⟨hA_pow, hA_sidon⟩ := Finset.mem_filter.mp hA_mem
    have hA_sub : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA_pow
    have ⟨hA'_sub, hA'_card, hA'_sidon⟩ := shift_sidon_Icc hA_sub hA_sidon
    have hquad := sidon_card_sq_le hm hL lam p wL wR hlam hnorm hauto hcovL hcovR hb hh hN_large
      hA'_sub hA'_sidon
    rw [hA'_card] at hquad
    exact sidon_card_upper_of_quadratic ha_pos hb hc_pos (Nat.cast_nonneg m) hcab hN1
      hH_lo hH_hi hquad

/-- Symmetric specialization of `maxSidonSubsetCard_upper_eventually` for nonnegative symmetric
kernels `p` and symmetric boundary weights `wL = wR`. -/
theorem maxSidonSubsetCard_upper_eventually_symm
    {R m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (lam : Fin R → ℝ) (p : Fin R → Fin m → ℝ)
    (w : Fin R → Fin (L * m) → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hp_nonneg : ∀ r i, 0 ≤ p r i)
    (hp_symm : ∀ r (i : Fin m), p r ⟨m - 1 - i.val, by omega⟩ = p r i)
    (hnorm : ∑ r : Fin R, lam r * (kernelMass p r) ^ 2 = 1)
    (hcov : ∀ q : ℕ, q < L * m → 1 ≤ leftCover lam p w q)
    (hb : 0 < boundaryCost lam p w w)
    {c : ℝ} (hc_pos : 0 < c)
    (hcab : kernelEnergy lam p * boundaryCost lam p w w ≤ c ^ 2) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
        Real.sqrt (N : ℝ) + c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine maxSidonSubsetCard_upper_eventually hm hL lam p w w hlam hnorm ?_ hcov ?_ hb hc_pos hcab
  · intro q _ _
    unfold discAutocorr
    refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) (Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs with hq
    · exact mul_nonneg (hp_nonneg r i) (hp_nonneg r ⟨i.val + q, hq⟩)
    · exact le_rfl
  · intro q hq
    have heq : rightCover lam p w q = leftCover lam p w q := by
      unfold rightCover leftCover
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hp_symm r i]
    rw [heq]
    exact hcov q hq

end Green31.Ws46Smooth
