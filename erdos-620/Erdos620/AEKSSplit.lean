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

public import Erdos620.Defs
public import Erdos620.AEKSBase
public import Erdos620.AEKSInfo
public import Erdos620.AEKSWalks

/-!
# Vertex Splitting, Neighborhood Reduction, and Triangle Mass Bound (AEKS Section 5)

This module formalizes Section 5 (Lemmas 5.2, 5.3, Proposition 5.4, Theorem 3.1, and
Corollary (5.10)) of the AEKS-style proof for Erdős Problem 620:

1. Explicit splitting constants `a_const`, `X_thresh`, and `C_tri`.
2. **Lemma 5.2** (`inadmissible_prob_le`): upper bound on the average inadmissibility
   probability of reversed local-walk transitions.
3. **Lemma 5.3** (`exists_split_step`): vertex-splitting step reducing neighborhood weights
   from $e^x$ to $e^{\sqrt{x}}$ while preserving almost all triangle mass, proved via
   finite-support shared rejection sampling (`AEKSInfo.exists_shared_rejection_law`) without
   measure theory.
4. **Proposition 5.4** (`exists_reduction_step`): combined peeling and vertex-splitting
   reduction step re-indexed on `Fin m`.
5. **Theorem 3.1** (`triMass_le_of_crossMassBound`): global triangle-mass bound
   $T_G(w) \le C_{\triangle}(C) M_G(w)$ under the cross-mass condition, and
   **Corollary (5.10)** (`triMass_le_of_isMaxPotF`) for maximizers of `potF` on $K_r$-free
   graphs.
-/

@[expose] public section

namespace Erdos620.AEKS

/-! ### Part 1: Constants and Elementary Analytic Bounds -/

/-- Splitting triangle-loss constant $a_C = 6(B_C + A_C + 2)$. -/
noncomputable def a_const (C : ℝ) : ℝ := 6 * (B_const C + A_const C + 2)

/-- Threshold parameter $X(C) = \max(32, (16 a_C)^4)$. -/
noncomputable def X_thresh (C : ℝ) : ℝ := max 32 ((16 * a_const C) ^ (4 : ℕ))

/-- Global triangle-to-edge mass constant $C_{\triangle}(C) = 2(1 + e^{X(C)} / 3)$. -/
noncomputable def C_tri (C : ℝ) : ℝ := 2 * (1 + Real.exp (X_thresh C) / 3)

lemma C_tri_nonneg {C : ℝ} : 0 ≤ C_tri C := by
  unfold C_tri
  have h : 0 ≤ Real.exp (X_thresh C) := (Real.exp_pos _).le
  linarith

private lemma A_const_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ A_const C := by
  unfold A_const E_const
  nlinarith

private lemma B_const_nonneg {C : ℝ} : 0 ≤ B_const C := by
  unfold B_const
  positivity

private lemma a_const_pos {C : ℝ} (hC : 1 ≤ C) : 0 < a_const C := by
  unfold a_const
  have hA := A_const_nonneg hC
  have hB := B_const_nonneg (C := C)
  linarith

private lemma one_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hxge : Real.exp 1 ≤ x := by linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hxge

private lemma sqrt_log_div_le_log_div_sqrt {x : ℝ} (hx : 32 ≤ x) :
    Real.sqrt (Real.log x / x) ≤ Real.log x / Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
    refine Real.sqrt_le_iff.mpr ⟨hlog0, ?_⟩
    nlinarith
  rw [Real.sqrt_div hlog0]
  exact div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg x)

private lemma two_mul_a_const_log_div_sqrt_le_half {C t : ℝ} (hC : 1 ≤ C)
    (ht : X_thresh C ≤ t) :
    2 * a_const C * (Real.log t / Real.sqrt t) ≤ 1 / 2 := by
  have ha_pos : 0 < a_const C := a_const_pos hC
  have ht32 : 32 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := by linarith
  have hpow_le : (16 * a_const C) ^ (4 : ℕ) ≤ t := le_trans (le_max_right _ _) ht
  set u : ℝ := t ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
  have hu4 : u ^ (4 : ℕ) = t := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hu2 : Real.sqrt t = u ^ (2 : ℕ) := by
    rw [← hu4, show u ^ (4 : ℕ) = (u ^ (2 : ℕ)) ^ (2 : ℕ) by ring, Real.sqrt_sq (sq_nonneg u)]
  have hlog_t : Real.log t = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hu_ge : 16 * a_const C ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hu_pos.le ?_
    rw [hu4]
    exact hpow_le
  have hdiv : Real.log t / Real.sqrt t ≤ 4 / u := by
    rw [hlog_t, hu2]
    have h1 : 4 * Real.log u / u ^ (2 : ℕ) ≤ 4 * u / u ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
    have h2 : 4 * u / u ^ (2 : ℕ) = 4 / u := by
      have hune : u ≠ 0 := hu_pos.ne'
      field_simp
    linarith
  calc 2 * a_const C * (Real.log t / Real.sqrt t)
      ≤ 2 * a_const C * (4 / u) := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = (8 * a_const C) / u := by ring
    _ ≤ (8 * a_const C) / (16 * a_const C) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hu_ge
    _ = 1 / 2 := by
        have hne : a_const C ≠ 0 := ha_pos.ne'
        field_simp
        norm_num

private lemma log_div_sqrt_sq_le_half {t : ℝ} (ht : 32 ≤ t) :
    Real.log (t ^ (2 : ℕ)) / Real.sqrt (t ^ (2 : ℕ)) ≤ (1 / 2 : ℝ) * (Real.log t / Real.sqrt t) := by
  have ht_pos : 0 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlog_nn : 0 ≤ Real.log t := by linarith [one_le_log_of_ge_32 ht]
  have hsqrt_ge4 : 4 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht_pos.le]
    linarith
  have hlog_sq : Real.log (t ^ (2 : ℕ)) = 2 * Real.log t := by
    rw [Real.log_pow]
    norm_num
  have hsqrt_sq : Real.sqrt (t ^ (2 : ℕ)) = Real.sqrt t * Real.sqrt t := by
    rw [Real.sqrt_sq ht_pos.le, Real.mul_self_sqrt ht_pos.le]
  rw [hlog_sq, hsqrt_sq]
  have heq : 2 * Real.log t / (Real.sqrt t * Real.sqrt t) =
      (2 / Real.sqrt t) * (Real.log t / Real.sqrt t) := by
    ring
  rw [heq]
  have h2div : 2 / Real.sqrt t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right h2div (div_nonneg hlog_nn hsqrt_pos.le)

/-! ### Part 2: Basic Nonnegativity Helpers -/

private lemma commonWeight_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u v : V) :
    0 ≤ commonWeight G w u v := by
  unfold commonWeight
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact hw z
  · exact le_rfl

private lemma edgeMass_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ edgeMass G w := by
  unfold edgeMass
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl

private lemma triMass_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ triMass G w := by
  unfold triMass
  refine mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
  split_ifs
  · exact mul_nonneg (mul_nonneg (hw u) (hw v)) (hw z)
  · exact le_rfl

private lemma K_walk_eq_zero_of_not_adj_left' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {u v : V} (h : ¬ G.Adj u v) (j : ℕ) (y : V) : K_walk G w u j v y = 0 := by
  rcases (K_walk_nonneg G w hw u j v y).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exact (h (K_walk_support G w hpos).1).elim

/-! ### Part 3: Lemma 5.2 (Average Inadmissibility Probability) -/

/-- **Lemma 5.2**: under the walk smoothing assumptions and $H_j \le A_C \log x$, the average
inadmissibility probability of the reversed local-walk transition $K_u^j(y, v) < w_v e^{-\sqrt{x}}$
is at most $(A_C + 1) \log x / (\sqrt{x} + \log x)$. -/
theorem inadmissible_prob_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hx : 32 ≤ x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {j : ℕ} (hHj : avgWalkEntropy G w j ≤ A_const C * Real.log x) :
    (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) ≤
    (A_const C + 1) * Real.log x / (Real.sqrt x + Real.log x) := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hdenom_pos : 0 < Real.sqrt x + Real.log x := by
    have := Real.sqrt_pos.mpr hxpos
    linarith
  -- Step 1: Use reversibility of `K_walk` to swap `v ↔ y` inside each `u`.
  have hswap : ∀ u : V,
      (∑ v : V, if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) =
      (∑ v : V, if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) := fun u => by
    have hL :
        (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              K_walk G w u j v y else 0)
        else 0) =
        ∑ v : V, ∑ y : V,
          if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            w u * (w v * commonWeight G w u v * K_walk G w u j v y)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [K_walk_eq_zero_of_not_adj_left' G w hw huv j y]
        split_ifs <;> ring
    have hR :
        (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
              K_walk G w u j v y else 0)
        else 0) =
        ∑ v : V, ∑ y : V,
          if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
            w u * (w v * commonWeight G w u v * K_walk G w u j v y)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [K_walk_eq_zero_of_not_adj_left' G w hw huv j y]
        split_ifs <;> ring
    rw [hL, hR]
    calc ∑ v : V, ∑ y : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w v * commonWeight G w u v * K_walk G w u j v y)
            else 0)
        = ∑ v : V, ∑ y : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w y * commonWeight G w u y * K_walk G w u j y v)
            else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by
              rw [K_walk_reversible G w hxpos hComm u j v y]
      _ = ∑ y : V, ∑ v : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w y * commonWeight G w u y * K_walk G w u j y v)
            else 0) := Finset.sum_comm
  -- Step 2: Row-wise Markov bound via weighted entropy.
  have hrow : ∀ u v : V, G.Adj u v →
      (Real.sqrt x + Real.log x) *
        (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
          K_walk G w u j v y else 0) ≤
      weightedEntropy w (K_walk G w u j v) + Real.log x := by
    intro u v huv
    have hp := K_walk_isProbVec G w hw hxpos hComm huv j
    have hdens := K_walk_le_mul_weight G w hw hxpos hComm u j v
    have hRHS_eq :
        weightedEntropy w (K_walk G w u j v) + Real.log x =
          ∑ y : V, K_walk G w u j v y * (Real.log (w y / K_walk G w u j v y) + Real.log x) := by
      unfold weightedEntropy
      calc (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) + Real.log x
          = (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) +
              (∑ y : V, K_walk G w u j v y) * Real.log x := by rw [hp.2, one_mul]
        _ = (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) +
              ∑ y : V, K_walk G w u j v y * Real.log x := by rw [Finset.sum_mul]
        _ = ∑ y : V, K_walk G w u j v y * (Real.log (w y / K_walk G w u j v y) + Real.log x) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.mul_sum, hRHS_eq]
    refine Finset.sum_le_sum fun y _ => ?_
    set q := K_walk G w u j v y
    have hq_nn : 0 ≤ q := hp.1 y
    rcases hq_nn.eq_or_lt with hq0 | hqpos
    · rw [← hq0]
      simp
    · have hinv : x⁻¹ ≤ w y / q := by
        rw [inv_eq_one_div, div_le_div_iff₀ hxpos hqpos]
        linarith [hdens y]
      have hlog_ge : -Real.log x ≤ Real.log (w y / q) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hxpos) hinv
      by_cases hbad : q < w y * Real.exp (-Real.sqrt x)
      · rw [ite_eq_left hbad]
        have hexp_lt : Real.exp (Real.sqrt x) < w y / q := by
          rw [lt_div_iff₀ hqpos]
          have h1 := mul_lt_mul_of_pos_right hbad (Real.exp_pos (Real.sqrt x))
          have h2 : w y * Real.exp (-Real.sqrt x) * Real.exp (Real.sqrt x) = w y := by
            rw [mul_assoc, ← Real.exp_add]
            simp
          linarith
        have hlog_gt : Real.sqrt x < Real.log (w y / q) := by
          calc Real.sqrt x = Real.log (Real.exp (Real.sqrt x)) := (Real.log_exp _).symm
            _ < Real.log (w y / q) := Real.log_lt_log (Real.exp_pos _) hexp_lt
        have hmul := mul_le_mul_of_nonneg_left (show Real.sqrt x + Real.log x ≤
          Real.log (w y / q) + Real.log x by linarith) hqpos.le
        linarith
      · rw [ite_eq_right hbad, mul_zero]
        exact mul_nonneg hqpos.le (by linarith)
  -- Step 3: Average the row-wise bound over directed edges `(u, v)`.
  have h6T_eq :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
    have := sum_edge_commonWeight_eq G w
    linarith
  have hmul_le :
      (Real.sqrt x + Real.log x) *
        ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) ≤
      avgWalkEntropy G w j + Real.log x := by
    simp_rw [hswap]
    have hsum_le :
        (Real.sqrt x + Real.log x) *
          (∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) ≤
        (∑ u : V, ∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v) else 0) +
        (6 * triMass G w) * Real.log x := by
      rw [h6T_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv]
        have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
          mul_nonneg (mul_nonneg (hw u).le (hw v).le)
            (commonWeight_nonneg' G (fun z => (hw z).le) u v)
        have h1 := mul_le_mul_of_nonneg_left (hrow u v huv) hwt_nn
        linarith
      · simp [huv]
    unfold avgWalkEntropy
    have hscale := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (6 * triMass G w) by positivity)
    have hcancel : (1 / (6 * triMass G w)) * ((6 * triMass G w) * Real.log x) = Real.log x := by
      have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
      field_simp
    have hLHS_eq :
        (1 / (6 * triMass G w)) * ((Real.sqrt x + Real.log x) *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) =
        (Real.sqrt x + Real.log x) * ((1 / (6 * triMass G w)) *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) := by ring
    rw [hLHS_eq, mul_add, hcancel] at hscale
    exact hscale
  rw [le_div_iff₀ hdenom_pos]
  linarith

/-! ### Part 4: Product Probability Laws and Vertex Splitting (Lemma 5.3) -/

/-- Independent product probability law over vertices `u : V`. -/
private def prodLaw {V : Type*} [Fintype V]
    (ν : V → (V → V) → ℝ) (Y : V → V → V) : ℝ :=
  ∏ u : V, ν u (Y u)

private lemma prodLaw_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → (V → V) → ℝ} (hν : ∀ u, IsProbVec (ν u)) :
    IsProbVec (prodLaw ν) := by
  refine ⟨fun Y => Finset.prod_nonneg fun u _ => (hν u).1 (Y u), ?_⟩
  change ∑ Y : V → V → V, ∏ u : V, ν u (Y u) = 1
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun u _ => (hν u).2

private lemma sum_prodLaw_single {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → (V → V) → ℝ} (hν : ∀ u, IsProbVec (ν u))
    (u₀ : V) (g : (V → V) → ℝ) :
    ∑ Y : V → V → V, prodLaw ν Y * g (Y u₀) = ∑ f : V → V, ν u₀ f * g f := by
  have hpt : ∀ Y : V → V → V,
      prodLaw ν Y * g (Y u₀) =
        ∏ u : V, if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u) := fun Y => by
    unfold prodLaw
    rw [← Finset.mul_prod_erase Finset.univ (fun u => ν u (Y u)) (Finset.mem_univ u₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun u => if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) (Finset.mem_univ u₀)]
    simp only [↓reduceIte]
    have herase :
        ∏ u ∈ Finset.univ.erase u₀, (if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) =
          ∏ u ∈ Finset.univ.erase u₀, ν u (Y u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hu).1]
    rw [herase]
    ring
  calc ∑ Y : V → V → V, prodLaw ν Y * g (Y u₀)
      = ∑ Y : V → V → V, ∏ u : V, (if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) :=
          Finset.sum_congr rfl fun Y _ => hpt Y
    _ = ∏ u : V, ∑ f : V → V, (if u = u₀ then ν u f * g f else ν u f) :=
          (Fintype.prod_sum (fun u f => if u = u₀ then ν u f * g f else ν u f)).symm
    _ = ∏ u : V, (if u = u₀ then ∑ f : V → V, ν u₀ f * g f else 1) := by
          refine Finset.prod_congr rfl fun u _ => ?_
          by_cases hu : u = u₀
          · subst hu; simp
          · simp [hu, (hν u).2]
    _ = ∑ f : V → V, ν u₀ f * g f := by simp

private lemma sum_marginal_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {ν : (I → J) → ℝ} {p : I → J → ℝ}
    (hmarg : ∀ i y, (∑ f : I → J, if f i = y then ν f else 0) = p i y)
    (i : I) (h : J → ℝ) :
    ∑ f : I → J, ν f * h (f i) = ∑ y : J, p i y * h y := by
  symm
  calc ∑ y : J, p i y * h y
      = ∑ y : J, (∑ f : I → J, if f i = y then ν f else 0) * h y :=
          Finset.sum_congr rfl fun y _ => by rw [hmarg i y]
    _ = ∑ y : J, ∑ f : I → J, (if f i = y then ν f * h y else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    _ = ∑ f : I → J, ∑ y : J, (if f i = y then ν f * h y else 0) := Finset.sum_comm
    _ = ∑ f : I → J, ν f * h (f i) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp

private lemma exists_le_of_expectation_le {α : Type*} [Fintype α]
    {ν : α → ℝ} (hν : IsProbVec ν) {φ : α → ℝ} {B : ℝ}
    (havg : ∑ a : α, ν a * φ a ≤ B) : ∃ a : α, φ a ≤ B := by
  by_contra h
  push Not at h
  have hex_pos : ∃ a₁ : α, 0 < ν a₁ := by
    by_contra h0
    push Not at h0
    have hzero : ∑ a : α, ν a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (h0 a) (hν.1 a)
    linarith [hν.2]
  obtain ⟨a₁, ha₁⟩ := hex_pos
  have hdiff_nn : ∀ a : α, 0 ≤ ν a * (φ a - B) := fun a =>
    mul_nonneg (hν.1 a) (sub_nonneg.mpr (h a).le)
  have hdiff_pos : 0 < ν a₁ * (φ a₁ - B) := mul_pos ha₁ (sub_pos.mpr (h a₁))
  have hsum_pos : 0 < ∑ a : α, ν a * (φ a - B) :=
    lt_of_lt_of_le hdiff_pos (Finset.single_le_sum (fun a _ => hdiff_nn a) (Finset.mem_univ a₁))
  have hsum_eq : ∑ a : α, ν a * (φ a - B) = (∑ a : α, ν a * φ a) - B := by
    calc ∑ a : α, ν a * (φ a - B)
        = ∑ a : α, (ν a * φ a - ν a * B) := Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : α, ν a * φ a) - ∑ a : α, ν a * B := by rw [Finset.sum_sub_distrib]
      _ = (∑ a : α, ν a * φ a) - (∑ a : α, ν a) * B := by rw [Finset.sum_mul]
      _ = (∑ a : α, ν a * φ a) - B := by rw [hν.2, one_mul]
  linarith

/-- The split graph $H'(Y)$ on $V \times V$ induced by a family of labels $Y : V \to V \to V$
and admissibility threshold $K_u^j(y, v) \ge w_v e^{-\sqrt{x}}$. -/
private def splitGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (x : ℝ) (j : ℕ) (Y : V → V → V) : SimpleGraph (V × V) where
  Adj a b :=
    G.Adj a.1 b.1 ∧
    a.2 = Y a.1 b.1 ∧
    b.2 = Y b.1 a.1 ∧
    w b.1 * Real.exp (-Real.sqrt x) ≤ K_walk G w a.1 j a.2 b.1 ∧
    w a.1 * Real.exp (-Real.sqrt x) ≤ K_walk G w b.1 j b.2 a.1
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h3, h2, h5, h4⟩⟩
  loopless := ⟨fun a ⟨h1, _⟩ => G.loopless.irrefl a.1 h1⟩

private lemma splitGraph_nbhdWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) (Y : V → V → V) [DecidableRel (splitGraph G w x j Y).Adj]
    (a : V × V) :
    nbhdWeight (splitGraph G w x j Y) (fun p => w p.1) a ≤ Real.exp (Real.sqrt x) := by
  rcases a with ⟨u, y⟩
  unfold nbhdWeight
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : V,
      (∑ y' : V, if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0) ≤
        Real.exp (Real.sqrt x) * K_walk G w u j y v := fun v => by
    have hsingle :
        (∑ y' : V, if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0) =
          if (splitGraph G w x j Y).Adj (u, y) (v, Y v u) then w v else 0 := by
      refine Finset.sum_eq_single (Y v u) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro y' _ hne
      rw [ite_eq_right]
      intro hadj
      exact hne hadj.2.2.1
    rw [hsingle]
    split_ifs with hadj
    · have hadm : w v * Real.exp (-Real.sqrt x) ≤ K_walk G w u j y v := hadj.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hadm (Real.exp_pos (Real.sqrt x)).le
      have hcancel : Real.exp (Real.sqrt x) * (w v * Real.exp (-Real.sqrt x)) = w v := by
        calc Real.exp (Real.sqrt x) * (w v * Real.exp (-Real.sqrt x))
            = w v * (Real.exp (Real.sqrt x) * Real.exp (-Real.sqrt x)) := by ring
          _ = w v * 1 := by rw [← Real.exp_add]; simp
          _ = w v := mul_one _
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (K_walk_nonneg G w hw u j y v)
  have hrow_sum : ∑ v : V, K_walk G w u j y v ≤ 1 := by
    by_cases huy : G.Adj u y
    · exact le_of_eq (K_walk_isProbVec G w hw hx hComm huy j).2
    · have h0 : ∑ v : V, K_walk G w u j y v = 0 :=
        Finset.sum_eq_zero fun v _ => K_walk_eq_zero_of_not_adj_left' G w hw huy j v
      linarith
  calc ∑ v : V, ∑ y' : V, (if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0)
      ≤ ∑ v : V, Real.exp (Real.sqrt x) * K_walk G w u j y v :=
          Finset.sum_le_sum fun v _ => hinner v
    _ = Real.exp (Real.sqrt x) * ∑ v : V, K_walk G w u j y v := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (Real.sqrt x) * 1 :=
          mul_le_mul_of_nonneg_left hrow_sum (Real.exp_pos _).le
    _ = Real.exp (Real.sqrt x) := mul_one _

/-- Deterministic triangle survival loss bound for any fixed label choice `Y`. -/
private lemma splitGraph_triMass_loss_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (x : ℝ) (j : ℕ) (Y : V → V → V) [DecidableRel (splitGraph G w x j Y).Adj] :
    6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1)) ≤
      ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z *
            ((if Y u v ≠ Y u z then (1 : ℝ) else 0) +
             (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
             (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
             (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0))
        else 0 := by
  classical
  let H' := splitGraph G w x j Y
  let Good : V × V × V → Prop := fun t =>
    let u := t.1; let v := t.2.1; let z := t.2.2
    G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧
    Y u v = Y u z ∧ Y v u = Y v z ∧ Y z u = Y z v ∧
    w v * Real.exp (-Real.sqrt x) ≤ K_walk G w u j (Y u v) v ∧
    w u * Real.exp (-Real.sqrt x) ≤ K_walk G w v j (Y v u) u ∧
    w z * Real.exp (-Real.sqrt x) ≤ K_walk G w v j (Y v z) z ∧
    w v * Real.exp (-Real.sqrt x) ≤ K_walk G w z j (Y z v) v ∧
    w z * Real.exp (-Real.sqrt x) ≤ K_walk G w u j (Y u z) z ∧
    w u * Real.exp (-Real.sqrt x) ≤ K_walk G w z j (Y z u) u
  let Sgood : Finset (V × V × V) := Finset.univ.filter Good
  let TH' : Finset ((V × V) × (V × V) × (V × V)) :=
    Finset.univ.filter (fun q => H'.Adj q.1 q.2.1 ∧ H'.Adj q.2.1 q.2.2 ∧ H'.Adj q.1 q.2.2)
  let φ : V × V × V → (V × V) × (V × V) × (V × V) := fun t =>
    ((t.1, Y t.1 t.2.1), (t.2.1, Y t.2.1 t.1), (t.2.2, Y t.2.2 t.1))
  have hφ_inj : Set.InjOn φ (Sgood : Set (V × V × V)) := by
    intro t₁ _ t₂ _ heq
    have h1 : t₁.1 = t₂.1 := congrArg (fun q => q.1.1) heq
    have h2 : t₁.2.1 = t₂.2.1 := congrArg (fun q => q.2.1.1) heq
    have h3 : t₁.2.2 = t₂.2.2 := congrArg (fun q => q.2.2.1) heq
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hφ_sub : Sgood.image φ ⊆ TH' := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨u, v, z⟩, ht, rfl⟩
    have hg := (Finset.mem_filter.mp ht).2
    dsimp only [Good] at hg
    rcases hg with ⟨huv, hvz, huz, heq1, heq2, heq3, ha1, ha2, ha3, ha4, ha5, ha6⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact ⟨huv, rfl, rfl, ha1, ha2⟩
    · refine ⟨hvz, heq2, heq3, ?_, ?_⟩
      · simpa only [φ, heq2] using ha3
      · simpa only [φ, heq3] using ha4
    · refine ⟨huz, heq1, rfl, ?_, ha6⟩
      simpa only [φ, heq1] using ha5
  have hsurv :
      (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) ≤
        6 * triMass H' (fun p => w p.1) := by
    have hLHS :
        (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) =
          ∑ t ∈ Sgood, w t.1 * w t.2.1 * w t.2.2 := by
      simp only [Sgood, Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS :
        6 * triMass H' (fun p => w p.1) =
          ∑ q ∈ TH', w q.1.1 * w q.2.1.1 * w q.2.2.1 := by
      have h6 : 6 * triMass H' (fun p => w p.1) =
          ∑ a : V × V, ∑ b : V × V, ∑ c : V × V,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0 := by
        unfold triMass; ring
      rw [h6]
      simp only [TH', Finset.sum_filter, Fintype.sum_prod_type]
    rw [hLHS, hRHS]
    calc ∑ t ∈ Sgood, w t.1 * w t.2.1 * w t.2.2
        = ∑ q ∈ Sgood.image φ, w q.1.1 * w q.2.1.1 * w q.2.2.1 := by
            rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ q ∈ TH', w q.1.1 * w q.2.1.1 * w q.2.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun q _ _ =>
              mul_nonneg (mul_nonneg (hw q.1.1).le (hw q.2.1.1).le) (hw q.2.2.1).le
  have h6TG :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    unfold triMass; ring
  have hdiff_le :
      6 * (triMass G w - triMass H' (fun p => w p.1)) ≤
        ∑ u : V, ∑ v : V, ∑ z : V,
          ((if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
            (if Good (u, v, z) then w u * w v * w z else 0)) := by
    have hsub :
        (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) =
        ∑ u : V, ∑ v : V, ∑ z : V,
          ((if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
            (if Good (u, v, z) then w u * w v * w z else 0)) := by
      simp only [← Finset.sum_sub_distrib]
    linarith
  refine hdiff_le.trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun z _ => ?_)
  by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left htri, ite_eq_left htri]
    have hwt_nn : 0 ≤ w u * w v * w z :=
      mul_nonneg (mul_nonneg (hw u).le (hw v).le) (hw z).le
    have hnn1 : (0 : ℝ) ≤ if Y u v ≠ Y u z then 1 else 0 := by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ if Y v u ≠ Y v z then 1 else 0 := by split_ifs <;> norm_num
    have hnn3 : (0 : ℝ) ≤ if Y z u ≠ Y z v then 1 else 0 := by split_ifs <;> norm_num
    have hnn4 : (0 : ℝ) ≤ if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn5 : (0 : ℝ) ≤ if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn6 : (0 : ℝ) ≤ if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn7 : (0 : ℝ) ≤ if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn8 : (0 : ℝ) ≤ if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn9 : (0 : ℝ) ≤ if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hg : Good (u, v, z)
    · rw [ite_eq_left hg, sub_self]
      exact mul_nonneg hwt_nn (by linarith)
    · rw [ite_eq_right hg, sub_zero]
      have hge1 : (1 : ℝ) ≤
          (if Y u v ≠ Y u z then (1 : ℝ) else 0) +
          (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
          (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
          (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) := by
        by_cases c1 : Y u v ≠ Y u z
        · rw [ite_eq_left c1]; linarith
        by_cases c2 : Y v u ≠ Y v z
        · rw [ite_eq_left c2]; linarith
        by_cases c3 : Y z u ≠ Y z v
        · rw [ite_eq_left c3]; linarith
        by_cases c4 : K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c4]; linarith
        by_cases c5 : K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c5]; linarith
        by_cases c6 : K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c6]; linarith
        by_cases c7 : K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c7]; linarith
        by_cases c8 : K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c8]; linarith
        by_cases c9 : K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c9]; linarith
        exfalso
        push Not at c1 c2 c3 c4 c5 c6 c7 c8 c9
        exact hg ⟨htri.1, htri.2.1, htri.2.2, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
      calc w u * w v * w z = w u * w v * w z * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hwt_nn
  · have hng : ¬ Good (u, v, z) := fun hg => htri ⟨hg.1, hg.2.1, hg.2.2.1⟩
    simp [htri, hng]

private lemma triSum_edge_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v else 0) =
    ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * F u v else 0 := by
  unfold commonWeight
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hvz : G.Adj v z <;> by_cases huz : G.Adj u z <;> simp [huv, hvz, huz]
  · rw [ite_eq_right huv]
    exact Finset.sum_eq_zero fun z _ => by simp [huv]

private lemma triSum_swap_uv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F v u z else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have hiff : (G.Adj v u ∧ G.Adj u z ∧ G.Adj v z) ↔ (G.Adj u v ∧ G.Adj v z ∧ G.Adj u z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private lemma triSum_swap_vz {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u z v else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
  have hiff : (G.Adj u z ∧ G.Adj z v ∧ G.Adj u v) ↔ (G.Adj u v ∧ G.Adj v z ∧ G.Adj u z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩⟩
  by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private lemma triSum_cycle_zuv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F z u v else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  exact (triSum_swap_vz G w (fun a b c => F b a c)).trans (triSum_swap_uv G w F)

/-- **Lemma 5.3**: given a weighted graph with positive weights, cross-mass bound $C \ge 1$,
neighborhood weights at most $e^x$, and common-neighbor weights at least $x^{-1}$ for $x \ge 32$,
there exists a split graph $H'$ on $V \times V$ whose first projection preserves weights, is
injective on directed edges, reduces all neighborhood weights to at most $e^{\sqrt{x}}$, and
retains at least $(1 - a_C \log x / \sqrt{x}) T_G(w)$ triangle mass. -/
theorem exists_split_step
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    ∃ (H' : SimpleGraph (V × V)) (_ : DecidableRel H'.Adj),
      (∀ a b, H'.Adj a b → G.Adj a.1 b.1) ∧
      (∀ a₁ b₁ a₂ b₂, H'.Adj a₁ b₁ → H'.Adj a₂ b₂ →
        a₁.1 = a₂.1 → b₁.1 = b₂.1 → a₁ = a₂ ∧ b₁ = b₂) ∧
      (∀ a : V × V, nbhdWeight H' (fun p => w p.1) a ≤ Real.exp (Real.sqrt x)) ∧
      (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w ≤
        triMass H' (fun p => w p.1) := by
  classical
  have hxpos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have : Nonempty V := by
    obtain ⟨u₀, _, _⟩ := hEdge
    exact ⟨u₀⟩
  -- Step 1: Obtain smooth walk index `j` from Lemma 4.1.
  obtain ⟨j, _, hHj, hTV⟩ := exists_smooth_walk_index G w hw hC hx hCM hEdge hNbhd hComm
  -- Step 2: Build shared rejection laws independently for each `u : V`.
  let p : V → V → V → ℝ := fun u v =>
    if G.Adj u v then K_walk G w u j v else fun y => if y = u then (1 : ℝ) else 0
  have hp : ∀ u v, IsProbVec (p u v) := fun u v => by
    dsimp only [p]
    split_ifs with huv
    · exact K_walk_isProbVec G w hw hxpos hComm huv j
    · refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp
  let ε : ℝ := Real.log x / (6 * Real.sqrt x)
  have hε : 0 < ε := by positivity
  have hex_ν : ∀ u : V, ∃ νu : (V → V) → ℝ, IsProbVec νu ∧
      (∀ v y, (∑ f : V → V, if f v = y then νu f else 0) = p u v y) ∧
      (∀ v z, (∑ f : V → V, if f v ≠ f z then νu f else 0) ≤ 2 * tvDist (p u v) (p u z) + ε) :=
    fun u => exists_shared_rejection_law (p u) (hp u) ε hε
  choose ν_fam hν_prob hν_marg hν_dis using hex_ν
  let ν : (V → V → V) → ℝ := prodLaw ν_fam
  have hν : IsProbVec ν := prodLaw_isProbVec hν_prob
  -- Step 3: Expectation of each single-coordinate bad indicator under `ν`.
  have hE_dis : ∀ u v z : V, G.Adj u v → G.Adj u z →
      (∑ Y : V → V → V, ν Y * (if Y u v ≠ Y u z then (1 : ℝ) else 0)) ≤
        2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε := by
    intro u v z huv huz
    rw [sum_prodLaw_single hν_prob u (fun f => if f v ≠ f z then (1 : ℝ) else 0)]
    have hrew :
        (∑ f : V → V, ν_fam u f * (if f v ≠ f z then (1 : ℝ) else 0)) =
          ∑ f : V → V, if f v ≠ f z then ν_fam u f else 0 :=
      Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hrew]
    have h := hν_dis u v z
    simpa [p, huv, huz] using h
  let inadmRow : V → V → ℝ := fun u v =>
    ∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
      K_walk G w u j v y else 0
  have hE_inadm : ∀ u v : V, G.Adj u v →
      (∑ Y : V → V → V, ν Y *
        (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) =
      inadmRow u v := by
    intro u v huv
    rw [sum_prodLaw_single hν_prob u
      (fun f => if K_walk G w u j (f v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)]
    rw [sum_marginal_apply (hν_marg u) v
      (fun y => if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)]
    dsimp only [inadmRow, p]
    rw [ite_eq_left huv]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  -- Step 4: Average the deterministic triangle-loss bound over `Y ~ ν`.
  have h6T_eq :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    unfold triMass; ring
  have hcorner_sum :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z * (2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε)
        else 0) =
      (6 * triMass G w) * (2 * avgTriTV G w j + ε) := by
    have hsplit :
        (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * (2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε)
          else 0) =
        2 * (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
          else 0) +
        ε * (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hsplit, ← h6T_eq]
    unfold avgTriTV
    have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
    field_simp
  let I_avg : ℝ :=
    (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
      if G.Adj u v then w u * w v * commonWeight G w u v * inadmRow u v else 0
  have hI_le : I_avg ≤ (A_const C + 1) * Real.log x / Real.sqrt x := by
    have h52 : I_avg ≤ (A_const C + 1) * Real.log x / (Real.sqrt x + Real.log x) :=
      inadmissible_prob_le G w hw hx hEdge hComm hHj
    have hnum_nn : 0 ≤ (A_const C + 1) * Real.log x :=
      mul_nonneg (by linarith [A_const_nonneg hC]) hlog_pos.le
    exact h52.trans (div_le_div_of_nonneg_left hnum_nn hsqrt_pos (by linarith))
  have hinadm_sum :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) =
      (6 * triMass G w) * I_avg := by
    rw [triSum_edge_eq G w inadmRow]
    dsimp only [I_avg]
    have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
    field_simp
  have hexp_loss :
      ∑ Y : V → V → V, ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1))) ≤
        (6 * triMass G w) * (3 * (2 * avgTriTV G w j + ε) + 6 * I_avg) := by
    calc ∑ Y : V → V → V,
            ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1)))
        ≤ ∑ Y : V → V → V, ν Y *
            (∑ u : V, ∑ v : V, ∑ z : V,
              if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z *
                  ((if Y u v ≠ Y u z then (1 : ℝ) else 0) +
                   (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
                   (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
                   (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0))
              else 0) :=
            Finset.sum_le_sum fun Y _ =>
              mul_le_mul_of_nonneg_left (splitGraph_triMass_loss_le G w hw x j Y) (hν.1 Y)
      _ = ∑ u : V, ∑ v : V, ∑ z : V,
            if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z *
                ((∑ Y, ν Y * (if Y u v ≠ Y u z then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if Y v u ≠ Y v z then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if Y z u ≠ Y z v then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)))
            else 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
            · simp only [ite_eq_left htri]
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun Y _ => ?_
              ring
            · simp [htri]
      _ ≤ ∑ u : V, ∑ v : V, ∑ z : V,
            if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z *
                ((2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε) +
                 (2 * tvDist (K_walk G w v j u) (K_walk G w v j z) + ε) +
                 (2 * tvDist (K_walk G w z j u) (K_walk G w z j v) + ε) +
                 inadmRow u v + inadmRow v u + inadmRow v z +
                 inadmRow z v + inadmRow u z + inadmRow z u)
            else 0 := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun z _ => ?_
            by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
            · rw [ite_eq_left htri, ite_eq_left htri]
              rcases htri with ⟨huv, hvz, huz⟩
              have hwt_nn : 0 ≤ w u * w v * w z :=
                mul_nonneg (mul_nonneg (hw u).le (hw v).le) (hw z).le
              have d1 := hE_dis u v z huv huz
              have d2 := hE_dis v u z huv.symm hvz
              have d3 := hE_dis z u v huz.symm hvz.symm
              have i1 := hE_inadm u v huv
              have i2 := hE_inadm v u huv.symm
              have i3 := hE_inadm v z hvz
              have i4 := hE_inadm z v hvz.symm
              have i5 := hE_inadm u z huz
              have i6 := hE_inadm z u huz.symm
              exact mul_le_mul_of_nonneg_left (by linarith) hwt_nn
            · simp [htri]
      _ = (6 * triMass G w) * (3 * (2 * avgTriTV G w j + ε) + 6 * I_avg) := by
            let D : V → V → V → ℝ := fun a b c => 2 * tvDist (K_walk G w a j b) (K_walk G w a j c) + ε
            have hdecomp :
                (∑ u : V, ∑ v : V, ∑ z : V,
                  if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                    w u * w v * w z *
                      (D u v z + D v u z + D z u v +
                       inadmRow u v + inadmRow v u + inadmRow v z +
                       inadmRow z v + inadmRow u z + inadmRow z u)
                  else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D v u z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D z u v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v u else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z u else 0) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun z _ => ?_
              split_ifs <;> ring
            change (∑ u : V, ∑ v : V, ∑ z : V,
              if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z *
                  (D u v z + D v u z + D z u v +
                   inadmRow u v + inadmRow v u + inadmRow v z +
                   inadmRow z v + inadmRow u z + inadmRow z u)
              else 0) = _
            rw [hdecomp]
            have hc2 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D v u z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) :=
              triSum_swap_uv G w D
            have hc3 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D z u v else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) :=
              triSum_cycle_zuv G w D
            have hi2 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v u else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_swap_uv G w (fun a b _ => inadmRow a b)
            have hi3 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) := by
              rw [triSum_swap_uv G w (fun a b c => inadmRow a c)]
              exact triSum_swap_vz G w (fun a b _ => inadmRow a b)
            have hi4 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z v else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              (triSum_swap_uv G w (fun a b c => inadmRow c b)).symm.trans
                (triSum_cycle_zuv G w (fun a b _ => inadmRow a b))
            have hi5 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_swap_vz G w (fun a b _ => inadmRow a b)
            have hi6 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z u else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_cycle_zuv G w (fun a b _ => inadmRow a b)
            rw [hc2, hc3, hi2, hi3, hi4, hi5, hi6, hcorner_sum, hinadm_sum]
            ring
  -- Step 5: Combine the TV, `ε`, and inadmissibility bounds into `a_const C * log x / sqrt x`.
  have hrate :
      3 * (2 * avgTriTV G w j + ε) + 6 * I_avg ≤ a_const C * Real.log x / Real.sqrt x := by
    have hTV' : avgTriTV G w j ≤ B_const C * (Real.log x / Real.sqrt x) :=
      hTV.trans (mul_le_mul_of_nonneg_left (sqrt_log_div_le_log_div_sqrt hx) B_const_nonneg)
    have hlog_div_nn : 0 ≤ Real.log x / Real.sqrt x := div_nonneg hlog_pos.le hsqrt_pos.le
    unfold a_const
    dsimp only [ε]
    have hε_eq : 3 * (Real.log x / (6 * Real.sqrt x)) = (1 / 2 : ℝ) * (Real.log x / Real.sqrt x) := by
      ring
    have h6B : 6 * avgTriTV G w j ≤ 6 * B_const C * (Real.log x / Real.sqrt x) := by linarith
    have h6I : 6 * I_avg ≤ 6 * (A_const C + 1) * (Real.log x / Real.sqrt x) := by
      have : (A_const C + 1) * Real.log x / Real.sqrt x = (A_const C + 1) * (Real.log x / Real.sqrt x) := by ring
      linarith
    have hhead : (6 * B_const C + 1 / 2 + 6 * (A_const C + 1)) * (Real.log x / Real.sqrt x) ≤
        6 * (B_const C + A_const C + 2) * (Real.log x / Real.sqrt x) := by
      nlinarith
    have hrhs_eq :
        6 * (B_const C + A_const C + 2) * (Real.log x / Real.sqrt x) =
          6 * (B_const C + A_const C + 2) * Real.log x / Real.sqrt x := by ring
    linarith
  have hexp_bound :
      ∑ Y : V → V → V, ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1))) ≤
        (6 * triMass G w) * (a_const C * Real.log x / Real.sqrt x) :=
    hexp_loss.trans (mul_le_mul_of_nonneg_left hrate h6Tpos.le)
  -- Step 6: Extract a deterministic `Y₀` achieving at most the expectation.
  obtain ⟨Y₀, hY₀⟩ := exists_le_of_expectation_le hν hexp_bound
  refine ⟨splitGraph G w x j Y₀, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hab.1
  · intro a₁ b₁ a₂ b₂ h₁ h₂ ha hb
    refine ⟨Prod.ext ha ?_, Prod.ext hb ?_⟩
    · rw [h₁.2.1, h₂.2.1, ha, hb]
    · rw [h₁.2.2.1, h₂.2.2.1, ha, hb]
  · intro a
    exact splitGraph_nbhdWeight_le G w hw hxpos hComm j Y₀ a
  · linarith

/-! ### Part 5: Proposition 5.4 (Combined Peeling and Splitting Reduction Step) -/

/-- **Proposition 5.4**: peeling low common-neighbor edges at threshold $x^{-1}$ and applying
Lemma 5.3 yields a positive-weighted graph on `Fin m` with the same cross-mass constant $C$,
non-increasing edge mass, neighborhood weights at most $e^{\sqrt{x}}$, and controlled triangle
loss. -/
theorem exists_reduction_step
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : X_thresh C < x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ v, nbhdWeight G w v ≤ Real.exp x) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj) (w' : Fin m → ℝ),
      (∀ v, 0 < w' v) ∧
      CrossMassBound G' w' C ∧
      edgeMass G' w' ≤ edgeMass G w ∧
      (∀ v, nbhdWeight G' w' v ≤ Real.exp (Real.sqrt x)) ∧
      (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w - edgeMass G w / x ≤
        triMass G' w' := by
  have hx32 : 32 ≤ x := le_trans (le_max_left _ _) hx.le
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := by linarith [one_le_log_of_ge_32 hx32]
  have hrate_nn : 0 ≤ a_const C * Real.log x / Real.sqrt x := by
    have := (a_const_pos hC).le
    have := Real.sqrt_nonneg x
    positivity
  have hrate_le : a_const C * Real.log x / Real.sqrt x ≤ 1 / 4 := by
    have h := two_mul_a_const_log_div_sqrt_le_half hC hx.le
    have heq : 2 * a_const C * (Real.log x / Real.sqrt x) =
        2 * (a_const C * Real.log x / Real.sqrt x) := by ring
    linarith
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  -- Peel `G` at threshold `τ = x⁻¹`.
  obtain ⟨H, instH, hH_le, hH_comm, hH_tri, _, hH_cm_fn⟩ :=
    exists_peeled_subgraph G w hw_nn (inv_nonneg.mpr hxpos.le)
  have hH_cm : CrossMassBound H w C := hH_cm_fn C hCM
  have hH_nbhd : ∀ v, nbhdWeight H w v ≤ Real.exp x := fun v => by
    have hle : nbhdWeight H w v ≤ nbhdWeight G w v := by
      unfold nbhdWeight
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hHu : H.Adj v u
      · rw [ite_eq_left hHu, ite_eq_left (hH_le hHu)]
      · rw [ite_eq_right hHu]
        split_ifs
        · exact hw_nn u
        · exact le_rfl
    exact hle.trans (hNbhd v)
  by_cases hEdge : ∃ u v, H.Adj u v
  · -- Nonempty peeled graph: apply Lemma 5.3 and re-index `Fin n × Fin n` to `Fin m`.
    obtain ⟨H', instH', hmap, hinj, hNbhd', hTri'⟩ :=
      exists_split_step H w hw hC hx32 hH_cm hEdge hH_nbhd hH_comm
    let m : ℕ := Fintype.card (Fin n × Fin n)
    let e : (Fin n × Fin n) ≃ Fin m := Fintype.equivFin (Fin n × Fin n)
    let G' : SimpleGraph (Fin m) := H'.comap e.symm
    let instG' : DecidableRel G'.Adj := fun i j => instH' (e.symm i) (e.symm j)
    let π : Fin m → Fin n := fun i => (e.symm i).1
    let w' : Fin m → ℝ := fun i => w (π i)
    have hmapG : ∀ i j, G'.Adj i j → G.Adj (π i) (π j) := fun i j hij =>
      hH_le (hmap (e.symm i) (e.symm j) hij)
    have hinjG : ∀ i₁ j₁ i₂ j₂, G'.Adj i₁ j₁ → G'.Adj i₂ j₂ →
        π i₁ = π i₂ → π j₁ = π j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h₁ h₂ hi hj
      have hpair := hinj (e.symm i₁) (e.symm j₁) (e.symm i₂) (e.symm j₂) h₁ h₂ hi hj
      exact ⟨e.symm.injective hpair.1, e.symm.injective hpair.2⟩
    have hG'_nbhd : ∀ i : Fin m, nbhdWeight G' w' i ≤ Real.exp (Real.sqrt x) := fun i => by
      have heq : nbhdWeight G' w' i = nbhdWeight H' (fun p => w p.1) (e.symm i) := by
        unfold nbhdWeight
        exact Equiv.sum_comp e.symm (fun p => if H'.Adj (e.symm i) p then w p.1 else 0)
      rw [heq]
      exact hNbhd' (e.symm i)
    have hG'_tri : triMass G' w' = triMass H' (fun p => w p.1) := by
      unfold triMass
      congr 1
      have h1 : ∀ a b : Fin n × Fin n,
          (∑ k : Fin m,
            if H'.Adj a b ∧ H'.Adj b (e.symm k) ∧ H'.Adj a (e.symm k) then
              w a.1 * w b.1 * w (e.symm k).1 else 0) =
          (∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0) :=
        fun a b => Equiv.sum_comp e.symm
          (fun c => if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
      have h2 : ∀ a : Fin n × Fin n,
          (∑ j : Fin m, ∑ k : Fin m,
            if H'.Adj a (e.symm j) ∧ H'.Adj (e.symm j) (e.symm k) ∧ H'.Adj a (e.symm k) then
              w a.1 * w (e.symm j).1 * w (e.symm k).1 else 0) =
          (∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0) := fun a => by
        simp_rw [h1 a]
        exact Equiv.sum_comp e.symm
          (fun b => ∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
      change (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        if H'.Adj (e.symm i) (e.symm j) ∧ H'.Adj (e.symm j) (e.symm k) ∧
          H'.Adj (e.symm i) (e.symm k) then
          w (e.symm i).1 * w (e.symm j).1 * w (e.symm k).1 else 0) = _
      simp_rw [h2]
      exact Equiv.sum_comp e.symm
        (fun a => ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
          if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
    refine ⟨m, G', instG', w', fun i => hw (π i),
      crossMassBound_of_dirEdgeInj G G' w hw_nn π hmapG hinjG hCM,
      edgeMass_le_of_dirEdgeInj G G' w hw_nn π hmapG hinjG,
      hG'_nbhd, ?_⟩
    rw [hG'_tri]
    have hcoeff_nn : 0 ≤ 1 - a_const C * Real.log x / Real.sqrt x := by linarith
    have hcoeff_le1 : 1 - a_const C * Real.log x / Real.sqrt x ≤ 1 := by linarith
    have hem_div_nn : 0 ≤ edgeMass G w / x := div_nonneg (edgeMass_nonneg' G hw_nn) hxpos.le
    have hH_tri' : triMass G w - edgeMass G w / x ≤ triMass H w := by
      have : x⁻¹ * edgeMass G w = edgeMass G w / x := by ring
      linarith
    calc (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w - edgeMass G w / x
        ≤ (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w -
            (1 - a_const C * Real.log x / Real.sqrt x) * (edgeMass G w / x) := by nlinarith
      _ = (1 - a_const C * Real.log x / Real.sqrt x) * (triMass G w - edgeMass G w / x) := by ring
      _ ≤ (1 - a_const C * Real.log x / Real.sqrt x) * triMass H w :=
            mul_le_mul_of_nonneg_left hH_tri' hcoeff_nn
      _ ≤ triMass H' (fun p => w p.1) := hTri'
  · -- Empty peeled graph: return the empty graph on `Fin 0`.
    push Not at hEdge
    have htriH0 : triMass H w = 0 := by
      unfold triMass
      have h0 : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          (if H.Adj u v ∧ H.Adj v z ∧ H.Adj u z then w u * w v * w z else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => by
          simp [hEdge u v]
      rw [h0, mul_zero]
    have htriG_le : triMass G w ≤ edgeMass G w / x := by
      have : x⁻¹ * edgeMass G w = edgeMass G w / x := by ring
      linarith
    have hw_eq : (fun a : Fin 0 => w (Fin.elim0 a)) = Fin.elim0 := by
      funext a; exact Fin.elim0 a
    have hG0_cm : CrossMassBound (⊥ : SimpleGraph (Fin 0)) Fin.elim0 C := by
      rw [← hw_eq]
      exact crossMassBound_of_dirEdgeInj G (⊥ : SimpleGraph (Fin 0)) w hw_nn Fin.elim0
        (fun a _ _ => Fin.elim0 a) (fun a _ _ _ _ _ _ _ => Fin.elim0 a) hCM
    have hG0_em : edgeMass (⊥ : SimpleGraph (Fin 0)) Fin.elim0 ≤ edgeMass G w := by
      rw [← hw_eq]
      exact edgeMass_le_of_dirEdgeInj G (⊥ : SimpleGraph (Fin 0)) w hw_nn Fin.elim0
        (fun a _ _ => Fin.elim0 a) (fun a _ _ _ _ _ _ _ => Fin.elim0 a)
    refine ⟨0, (⊥ : SimpleGraph (Fin 0)), inferInstance, Fin.elim0,
      fun v => Fin.elim0 v, hG0_cm, hG0_em, fun v => Fin.elim0 v, ?_⟩
    have htri0 : triMass (⊥ : SimpleGraph (Fin 0)) Fin.elim0 = 0 := by
      unfold triMass; simp
    rw [htri0]
    have htriG_nn : 0 ≤ triMass G w := triMass_nonneg' G hw_nn
    nlinarith

/-! ### Part 6: Iteration Helpers, Theorem 3.1, and Corollary (5.10) -/

/-- Repeated square-root parameter sequence $x_0, \sqrt{x_0}, \sqrt{\sqrt{x_0}}, \dots$ -/
private noncomputable def stepSeq (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => Real.sqrt (stepSeq x₀ i)

private lemma stepSeq_ge_one {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (i : ℕ) : 1 ≤ stepSeq x₀ i := by
  induction i with
  | zero => exact hx₀
  | succ i ih =>
    change 1 ≤ Real.sqrt (stepSeq x₀ i)
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith

private lemma stepSeq_pow {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (i : ℕ) :
    (stepSeq x₀ i) ^ (2 ^ i) = x₀ := by
  induction i with
  | zero => simp [stepSeq]
  | succ i ih =>
    have hnn : 0 ≤ stepSeq x₀ i := by linarith [stepSeq_ge_one hx₀ i]
    calc (stepSeq x₀ (i + 1)) ^ (2 ^ (i + 1))
        = (Real.sqrt (stepSeq x₀ i)) ^ (2 * 2 ^ i) := by rw [pow_succ']; rfl
      _ = ((Real.sqrt (stepSeq x₀ i)) ^ (2 : ℕ)) ^ (2 ^ i) := pow_mul _ _ _
      _ = (stepSeq x₀ i) ^ (2 ^ i) := by rw [Real.sq_sqrt hnn]
      _ = x₀ := ih

private lemma stepSeq_reverse {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (j : ℕ) :
    ∀ r ≤ j, stepSeq x₀ (j - r) = (stepSeq x₀ j) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hr' : r ≤ j := Nat.le_of_succ_le hr
    have hsub : j - r = (j - (r + 1)) + 1 := by omega
    have hnn : 0 ≤ stepSeq x₀ (j - (r + 1)) := by
      linarith [stepSeq_ge_one hx₀ (j - (r + 1))]
    have hih := ih hr'
    rw [hsub] at hih
    calc stepSeq x₀ (j - (r + 1))
        = (Real.sqrt (stepSeq x₀ (j - (r + 1)))) ^ (2 : ℕ) := (Real.sq_sqrt hnn).symm
      _ = (stepSeq x₀ ((j - (r + 1)) + 1)) ^ (2 : ℕ) := rfl
      _ = ((stepSeq x₀ j) ^ (2 ^ r)) ^ (2 : ℕ) := by rw [hih]
      _ = (stepSeq x₀ j) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

private lemma exists_stepSeq_le {x₀ X : ℝ} (hx₀ : 1 ≤ x₀) (hX : 2 ≤ X) :
    ∃ k : ℕ, stepSeq x₀ k ≤ X := by
  let k : ℕ := Nat.ceil x₀
  refine ⟨k, ?_⟩
  by_contra hgt
  push Not at hgt
  have h2lt : (2 : ℝ) < stepSeq x₀ k := lt_of_le_of_lt hX hgt
  have hpow_lt : (2 : ℝ) ^ (2 ^ k) < x₀ := by
    rw [← stepSeq_pow hx₀ k]
    exact pow_lt_pow_left₀ h2lt (by norm_num) (pow_ne_zero k (by norm_num))
  have hk_lt_nat : k < 2 ^ (2 ^ k) := lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hk_lt_nat
  have hx₀_le : x₀ ≤ (k : ℝ) := Nat.le_ceil x₀
  linarith

private lemma log_div_sqrt_pow_two_pow_le {y : ℝ} (hy : 32 ≤ y) (r : ℕ) :
    Real.log (y ^ (2 ^ r)) / Real.sqrt (y ^ (2 ^ r)) ≤
      (1 / 2 : ℝ) ^ r * (Real.log y / Real.sqrt y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : 32 ≤ y ^ (2 ^ r) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      calc (32 : ℝ) ≤ y := hy
        _ = y ^ (1 : ℕ) := (pow_one y).symm
        _ ≤ y ^ (2 ^ r) := pow_le_pow_right₀ (by linarith) h1
    have hpow : y ^ (2 ^ (r + 1)) = (y ^ (2 ^ r)) ^ (2 : ℕ) := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    calc Real.log ((y ^ (2 ^ r)) ^ (2 : ℕ)) / Real.sqrt ((y ^ (2 ^ r)) ^ (2 : ℕ))
        ≤ (1 / 2 : ℝ) * (Real.log (y ^ (2 ^ r)) / Real.sqrt (y ^ (2 ^ r))) :=
            log_div_sqrt_sq_le_half hyr
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (Real.log y / Real.sqrt y)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * (Real.log y / Real.sqrt y) := by rw [pow_succ']; ring

private lemma inv_pow_two_pow_le {y : ℝ} (hy : 32 ≤ y) (r : ℕ) :
    1 / (y ^ (2 ^ r)) ≤ (1 / 2 : ℝ) ^ r * (1 / y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : 32 ≤ y ^ (2 ^ r) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      calc (32 : ℝ) ≤ y := hy
        _ = y ^ (1 : ℕ) := (pow_one y).symm
        _ ≤ y ^ (2 ^ r) := pow_le_pow_right₀ (by linarith) h1
    have hpow : y ^ (2 ^ (r + 1)) = (y ^ (2 ^ r)) ^ (2 : ℕ) := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    have hstep : 1 / (y ^ (2 ^ r)) ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * (1 / (y ^ (2 ^ r))) := by
      have hyr_pos : 0 < y ^ (2 ^ r) := by linarith
      rw [show (1 / (y ^ (2 ^ r)) ^ (2 : ℕ) : ℝ) = (1 / y ^ (2 ^ r)) * (1 / y ^ (2 ^ r)) by ring]
      have hhalf : 1 / y ^ (2 ^ r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hyr_pos (by norm_num)]
        linarith
      exact mul_le_mul_of_nonneg_right hhalf (div_nonneg zero_le_one hyr_pos.le)
    calc 1 / (y ^ (2 ^ r)) ^ (2 : ℕ)
        ≤ (1 / 2 : ℝ) * (1 / (y ^ (2 ^ r))) := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (1 / y)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * (1 / y) := by rw [pow_succ']; ring

private lemma sum_half_pow_le_two (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r ≤ 2 := by
  have hexact : ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma one_sub_sum_le_prod_one_sub {ε : ℕ → ℝ} :
    ∀ (k : ℕ), (∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) →
      1 - ∑ i ∈ Finset.range k, ε i ≤ ∏ i ∈ Finset.range k, (1 - ε i)
  | 0, _ => by simp
  | k + 1, hε => by
    have hprev := one_sub_sum_le_prod_one_sub k (fun i hi => hε i (Nat.lt_succ_of_lt hi))
    have hk := hε k (Nat.lt_succ_self k)
    have hS_nn : 0 ≤ ∑ i ∈ Finset.range k, ε i :=
      Finset.sum_nonneg fun i hi => (hε i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right hprev (sub_nonneg.mpr hk.2)
    nlinarith

/-- **Theorem 3.1**: every positive-vertex-weighted finite graph satisfying the cross-mass bound
with constant $C \ge 1$ obeys $T_G(w) \le C_{\triangle}(C) M_G(w)$. -/
theorem triMass_le_of_crossMassBound
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v)
    {C : ℝ} (hC : 1 ≤ C) (hCM : CrossMassBound G w C) :
    triMass G w ≤ C_tri C * edgeMass G w := by
  classical
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  have hem_nn : 0 ≤ edgeMass G w := edgeMass_nonneg' G hw_nn
  have htri_nn : 0 ≤ triMass G w := triMass_nonneg' G hw_nn
  have hX32 : 32 ≤ X_thresh C := le_max_left _ _
  let x₀ : ℝ := max (X_thresh C) (Real.log (1 + ∑ v : Fin n, w v))
  have hx₀_ge_X : X_thresh C ≤ x₀ := le_max_left _ _
  have hx₀_ge_1 : 1 ≤ x₀ := by linarith
  have hNbhd0 : ∀ v : Fin n, nbhdWeight G w v ≤ Real.exp x₀ := fun v => by
    have hsum_nn : 0 ≤ ∑ u : Fin n, w u := Finset.sum_nonneg fun u _ => hw_nn u
    have h1 : nbhdWeight G w v ≤ ∑ u : Fin n, w u := by
      unfold nbhdWeight
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw_nn u
    have h2 : 1 + ∑ u : Fin n, w u ≤ Real.exp x₀ := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + ∑ u : Fin n, w u)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    linarith
  have h_exists : ∃ k : ℕ, stepSeq x₀ k ≤ X_thresh C :=
    exists_stepSeq_le hx₀_ge_1 (by linarith)
  let k : ℕ := Nat.find h_exists
  have hk_le : stepSeq x₀ k ≤ X_thresh C := Nat.find_spec h_exists
  have hk_gt : ∀ i < k, X_thresh C < stepSeq x₀ i := fun i hi =>
    lt_of_not_ge (Nat.find_min h_exists hi)
  let f : ℝ → ℝ := fun t => Real.log t / Real.sqrt t
  -- Step 1: Bound the total multiplicative loss `∑ ε_i ≤ 1 / 2` and additive loss `∑ 1 / x_i ≤ 1`.
  have hε_bounds : ∀ i < k, 0 ≤ a_const C * f (stepSeq x₀ i) ∧
      a_const C * f (stepSeq x₀ i) ≤ 1 := fun i hi => by
    have hgt : X_thresh C < stepSeq x₀ i := hk_gt i hi
    have h32 : 32 ≤ stepSeq x₀ i := le_trans hX32 hgt.le
    have hf_nn : 0 ≤ f (stepSeq x₀ i) :=
      div_nonneg (by linarith [one_le_log_of_ge_32 h32]) (Real.sqrt_nonneg _)
    have hhalf := two_mul_a_const_log_div_sqrt_le_half hC hgt.le
    refine ⟨mul_nonneg (a_const_pos hC).le hf_nn, ?_⟩
    dsimp only [f]
    linarith
  have hsum_eps : ∑ i ∈ Finset.range k, a_const C * f (stepSeq x₀ i) ≤ 1 / 2 := by
    cases hk_eq : k with
    | zero => simp
    | succ m =>
      set y : ℝ := stepSeq x₀ m
      have hy_gt : X_thresh C < y := hk_gt m (by omega)
      have hy32 : 32 ≤ y := le_trans hX32 hy_gt.le
      have hrefl :
          ∑ i ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ i) =
            ∑ r ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ (m - r)) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun i => a_const C * f (stepSeq x₀ i)) (m + 1)).symm
      rw [hrefl]
      calc ∑ r ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ (m - r))
          = ∑ r ∈ Finset.range (m + 1), a_const C * f (y ^ (2 ^ r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [stepSeq_reverse hx₀_ge_1 m r hrm]
        _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r * (a_const C * f y) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have h1 := mul_le_mul_of_nonneg_left (log_div_sqrt_pow_two_pow_le hy32 r)
                (a_const_pos hC).le
              dsimp only [f]
              linarith
        _ = (∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * (a_const C * f y) :=
              (Finset.sum_mul ..).symm
        _ ≤ 2 * (a_const C * f y) := by
              have hfy_nn : 0 ≤ a_const C * f y :=
                mul_nonneg (a_const_pos hC).le
                  (div_nonneg (by linarith [one_le_log_of_ge_32 hy32]) (Real.sqrt_nonneg _))
              exact mul_le_mul_of_nonneg_right (sum_half_pow_le_two (m + 1)) hfy_nn
        _ ≤ 1 / 2 := by
              have := two_mul_a_const_log_div_sqrt_le_half hC hy_gt.le
              dsimp only [f]
              linarith
  have hsum_inv : ∑ i ∈ Finset.range k, (1 / stepSeq x₀ i) ≤ 1 := by
    cases hk_eq : k with
    | zero => simp
    | succ m =>
      set y : ℝ := stepSeq x₀ m
      have hy_gt : X_thresh C < y := hk_gt m (by omega)
      have hy32 : 32 ≤ y := le_trans hX32 hy_gt.le
      have hrefl :
          ∑ i ∈ Finset.range (m + 1), (1 / stepSeq x₀ i) =
            ∑ r ∈ Finset.range (m + 1), (1 / stepSeq x₀ (m - r)) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun i => 1 / stepSeq x₀ i) (m + 1)).symm
      rw [hrefl]
      calc ∑ r ∈ Finset.range (m + 1), (1 / stepSeq x₀ (m - r))
          = ∑ r ∈ Finset.range (m + 1), (1 / y ^ (2 ^ r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [stepSeq_reverse hx₀_ge_1 m r hrm]
        _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r * (1 / y) :=
              Finset.sum_le_sum fun r _ => inv_pow_two_pow_le hy32 r
        _ = (∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * (1 / y) := (Finset.sum_mul ..).symm
        _ ≤ 2 * (1 / y) :=
              mul_le_mul_of_nonneg_right (sum_half_pow_le_two (m + 1)) (by positivity)
        _ ≤ 1 := by
              have hypos : 0 < y := by linarith
              rw [mul_one_div, div_le_one hypos]
              linarith
  -- Step 2: Iterate Proposition 5.4 for `i = 0, 1, ..., k`.
  have hiter : ∀ i ≤ k,
      ∃ (m : ℕ) (Gi : SimpleGraph (Fin m)) (_ : DecidableRel Gi.Adj) (wi : Fin m → ℝ),
        (∀ v, 0 < wi v) ∧
        CrossMassBound Gi wi C ∧
        edgeMass Gi wi ≤ edgeMass G w ∧
        (∀ v, nbhdWeight Gi wi v ≤ Real.exp (stepSeq x₀ i)) ∧
        (∏ j ∈ Finset.range i, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w -
          edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j)) ≤ triMass Gi wi := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨n, G, inferInstance, w, hw, hCM, le_rfl, hNbhd0, ?_⟩
      simp
    | succ i ih =>
      intro hi_le
      have hi_lt : i < k := hi_le
      obtain ⟨mi, Gi, instGi, wi, hwi, hCMi, hemi, hnbi, htrii⟩ := ih (Nat.le_of_succ_le hi_le)
      have hx_gt : X_thresh C < stepSeq x₀ i := hk_gt i hi_lt
      obtain ⟨m', G', instG', w', hw', hCM', hem', hnb', htri'⟩ :=
        exists_reduction_step Gi wi hwi hC hx_gt hCMi hnbi
      have hεi := hε_bounds i hi_lt
      have hc_nn : 0 ≤ 1 - a_const C * f (stepSeq x₀ i) := sub_nonneg.mpr hεi.2
      have hc_le1 : 1 - a_const C * f (stepSeq x₀ i) ≤ 1 := by linarith [hεi.1]
      have hSi_nn : 0 ≤ ∑ j ∈ Finset.range i, (1 / stepSeq x₀ j) :=
        Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (by linarith [stepSeq_ge_one hx₀_ge_1 j])
      have hxi_pos : 0 < stepSeq x₀ i := by linarith [stepSeq_ge_one hx₀_ge_1 i]
      refine ⟨m', G', instG', w', hw', hCM', hem'.trans hemi, hnb', ?_⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 :
          (1 - a_const C * f (stepSeq x₀ i)) *
            ((∏ j ∈ Finset.range i, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w -
              edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j))) ≤
          (1 - a_const C * f (stepSeq x₀ i)) * triMass Gi wi :=
        mul_le_mul_of_nonneg_left htrii hc_nn
      have h2 : edgeMass Gi wi / stepSeq x₀ i ≤ edgeMass G w / stepSeq x₀ i :=
        div_le_div_of_nonneg_right hemi hxi_pos.le
      have h3 : (1 - a_const C * f (stepSeq x₀ i)) *
          (edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j))) ≤
          edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j)) := by
        nlinarith [mul_nonneg hem_nn hSi_nn]
      have h4 : a_const C * Real.log (stepSeq x₀ i) / Real.sqrt (stepSeq x₀ i) =
          a_const C * f (stepSeq x₀ i) := by
        dsimp only [f]; ring
      rw [h4] at htri'
      have h5 : edgeMass G w * (1 / stepSeq x₀ i) = edgeMass G w / stepSeq x₀ i := by ring
      linarith
  -- Step 3: Conclude at `i = k` using `triMass_le_of_nbhdWeight_le`.
  obtain ⟨mk, Gk, instGk, wk, hwk, _, hemk, hnbk, htrik⟩ := hiter k le_rfl
  have hnbk_X : ∀ v : Fin mk, nbhdWeight Gk wk v ≤ Real.exp (X_thresh C) := fun v =>
    (hnbk v).trans (Real.exp_le_exp.mpr hk_le)
  have hupper : triMass Gk wk ≤ (Real.exp (X_thresh C) / 3) * edgeMass G w := by
    calc triMass Gk wk
        ≤ (Real.exp (X_thresh C) / 3) * edgeMass Gk wk :=
            triMass_le_of_nbhdWeight_le Gk wk (fun v => (hwk v).le) hnbk_X
      _ ≤ (Real.exp (X_thresh C) / 3) * edgeMass G w :=
            mul_le_mul_of_nonneg_left hemk (by positivity)
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - a_const C * f (stepSeq x₀ j)) := by
    have hbern := one_sub_sum_le_prod_one_sub k hε_bounds
    linarith
  have hlower : (1 / 2 : ℝ) * triMass G w - edgeMass G w ≤ triMass Gk wk := by
    have h1 : (1 / 2 : ℝ) * triMass G w ≤
        (∏ j ∈ Finset.range k, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w :=
      mul_le_mul_of_nonneg_right hprod_ge htri_nn
    have h2 : edgeMass G w * (∑ j ∈ Finset.range k, (1 / stepSeq x₀ j)) ≤ edgeMass G w := by
      calc edgeMass G w * (∑ j ∈ Finset.range k, (1 / stepSeq x₀ j))
          ≤ edgeMass G w * 1 := mul_le_mul_of_nonneg_left hsum_inv hem_nn
        _ = edgeMass G w := mul_one _
    linarith
  unfold C_tri
  linarith

/-- **Corollary (5.10)**: for every $K_r$-free graph ($r \ge 2$) and every maximizer `w` of
`potF H`, the triangle mass obeys $T_H(w) \le C_{\triangle}(16 r^2) M_H(w)$. -/
theorem triMass_le_of_isMaxPotF
    {r : ℕ} (hr : 2 ≤ r)
    {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (w : Fin m → ℝ) (hKr : H.CliqueFree r) (hw : IsMaxPotF H w) :
    triMass H w ≤ C_tri (16 * (r : ℝ) ^ (2 : ℕ)) * edgeMass H w := by
  have hw_pos : ∀ v, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity H hw v).1
  have hC : 1 ≤ 16 * (r : ℝ) ^ (2 : ℕ) := by
    have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hCM : CrossMassBound H w (16 * (r : ℝ) ^ (2 : ℕ)) :=
    crossMassBound_of_isMaxPotF hr H hKr hw
  exact triMass_le_of_crossMassBound H w hw_pos hC hCM

end Erdos620.AEKS
