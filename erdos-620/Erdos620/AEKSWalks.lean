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

/-!
# Local Walks and Entropy Smoothing (AEKS Section 4)

This module formalizes Section 4 (Lemma 4.1: Smoothing the local walks) of the AEKS-style proof
for Erdős Problem 620:

1. Explicit constants `E_const`, `A_const`, `B_const`.
2. Weighted local random walk kernels `P_step`, `Q_step`, and `K_walk` on $V$ supported on each
   open neighborhood $N_G(u)$, together with the triangle-mass-averaged row entropy
   `avgWalkEntropy` ($H_j$) and ordered-triangle-averaged total variation distance `avgTriTV`.
3. Stochasticity, commutation (`K_walk_comm_Q`), uniform density bound (`K_walk_le_mul_weight`),
   detailed balance (`K_walk_reversible`), lower bound `-Real.log x ≤ avgWalkEntropy G w j`,
   and monotonicity (`avgWalkEntropy_mono`).
4. Cross-mass entropy upper bound (`avgWalkEntropy_le_A_const`) via the global escaping-mass sets
   $S_i(v)$ and bad-center sets $B_v$.
5. **Lemma 4.1** (`exists_smooth_walk_index`): existence of a walk horizon $j < \lceil x \rceil$
   achieving $H_j \le A_C \log x$ and ordered-triangle TV average at most
   $B_C \sqrt{(\log x) / x}$.
-/

@[expose] public section

namespace Erdos620.AEKS

/-! ### Part 1: Constants and Local Walk Kernels -/

/-- Auxiliary cross-mass constant $E_C = 42 C^2 + 2 C$. -/
def E_const (C : ℝ) : ℝ := 42 * C ^ 2 + 2 * C

/-- Entropy upper-bound constant $A_C = 10 + E_C$. -/
def A_const (C : ℝ) : ℝ := 10 + E_const C

/-- Total-variation smoothing constant $B_C = 2 \sqrt{A_C + 1}$. -/
noncomputable def B_const (C : ℝ) : ℝ := 2 * Real.sqrt (A_const C + 1)

/-- One weighted random-walk step $P_u(v, y)$ on the induced neighborhood $G[N_G(u)]$, extended by
`0` outside $N_G(u)$. -/
noncomputable def P_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) : ℝ :=
  if G.Adj u v ∧ G.Adj u y ∧ G.Adj v y then w y / commonWeight G w u v else 0

/-- Lazy local walk step $Q_u = (I + P_u) / 2$ on $N_G(u)$, extended by `0` outside $N_G(u)$. -/
noncomputable def Q_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) : ℝ :=
  if G.Adj u v then (if v = y then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u v y else 0

/-- Local walk kernel $K_u^j = Q_u^j P_u = P_u Q_u^j$ on $N_G(u)$, extended by `0` outside
$N_G(u)$. -/
noncomputable def K_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u : V) : ℕ → V → V → ℝ
  | 0, v, y => P_step G w u v y
  | j + 1, v, y => ∑ z : V, Q_step G w u v z * K_walk G w u j z y

/-- Triangle-mass-averaged row entropy $H_j = \mathbb{E}_{(u,v) \sim \mu} H_w(K_u^j(v, \cdot))$. -/
noncomputable def avgWalkEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (j : ℕ) : ℝ :=
  (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
    if G.Adj u v then w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v) else 0

/-- Ordered-triangle-averaged total variation distance
$\mathbb{E}_{(u,v,z)} \|K_u^j(v,\cdot) - K_u^j(z,\cdot)\|_{\mathrm{TV}}$. -/
noncomputable def avgTriTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (j : ℕ) : ℝ :=
  (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
    if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
      w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
    else 0

/-! ### Part 2: Elementary Analytic Bounds for $x \ge 32$ -/

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
    _ = 1 := Real.log_exp 1

private lemma three_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : 3 ≤ Real.log x := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he3 : Real.exp 3 < 32 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num at hlt
    linarith
  have hx_ge : Real.exp 3 ≤ x := le_trans he3.le hx
  calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 3) hx_ge

private lemma log_le_div_eight_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : Real.log x ≤ x / 8 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h32_lt : (32 : ℝ) < Real.exp 4 := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (5 / 2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at hlt
    linarith
  have hlog32 : Real.log 32 ≤ 4 := by
    calc Real.log 32 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h32_lt.le
      _ = 4 := Real.log_exp 4
  have hdiv : Real.log (x / 32) ≤ x / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hsplit : Real.log x = Real.log 32 + Real.log (x / 32) := by
    have hxpos : (0 : ℝ) < x := by linarith
    rw [Real.log_div hxpos.ne' (by norm_num)]
    ring
  linarith

private lemma exp_neg_le_inv_pow_seven {x : ℝ} (hx : 32 ≤ x) :
    Real.exp (-x) ≤ (x ^ (7 : ℕ))⁻¹ := by
  have hxpos : 0 < x := by linarith
  have h7log : 7 * Real.log x ≤ x := by
    have := log_le_div_eight_of_ge_32 hx
    linarith
  have hpow_le : x ^ (7 : ℕ) ≤ Real.exp x := by
    have hpow_eq : x ^ (7 : ℕ) = Real.exp (7 * Real.log x) := by
      rw [show (7 : ℝ) * Real.log x = ((7 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr h7log
  rw [Real.exp_neg]
  exact inv_anti₀ (pow_pos hxpos 7) hpow_le

private lemma one_add_exp_sq_mul_pow_six_le {x : ℝ} (hx : 32 ≤ x) :
    1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) ≤ Real.exp (4 * x) := by
  have hxpos : 0 < x := by linarith
  have h6log : 6 * Real.log x ≤ x := by
    have := log_le_div_eight_of_ge_32 hx
    linarith
  have hx6 : x ^ (6 : ℕ) ≤ Real.exp x := by
    have hpow_eq : x ^ (6 : ℕ) = Real.exp (6 * Real.log x) := by
      rw [show (6 : ℝ) * Real.log x = ((6 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr h6log
  have hexp2 : (Real.exp x) ^ (2 : ℕ) = Real.exp (2 * x) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hprod : (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) ≤ Real.exp (3 * x) := by
    calc (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)
        ≤ (Real.exp x) ^ (2 : ℕ) * Real.exp x :=
          mul_le_mul_of_nonneg_left hx6 (sq_nonneg _)
      _ = Real.exp (2 * x) * Real.exp x := by rw [hexp2]
      _ = Real.exp (3 * x) := by rw [← Real.exp_add]; ring_nf
  have h1le : (1 : ℝ) ≤ Real.exp (3 * x) := Real.one_le_exp (by linarith)
  have h2le : (2 : ℝ) ≤ Real.exp x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  calc 1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)
      ≤ Real.exp (3 * x) + Real.exp (3 * x) := by linarith
    _ = 2 * Real.exp (3 * x) := by ring
    _ ≤ Real.exp x * Real.exp (3 * x) :=
        mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
    _ = Real.exp (4 * x) := by rw [← Real.exp_add]; ring_nf

/-! ### Part 3: Basic Properties of `P_step`, `Q_step`, `K_walk`, and `triMass` -/

private lemma commonWeight_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v) (u v : V) :
    0 ≤ commonWeight G w u v := by
  unfold commonWeight
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact (hw z).le
  · exact le_rfl

private lemma commonWeight_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v : V) :
    commonWeight G w u v = commonWeight G w v u := by
  unfold commonWeight
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz]

private lemma commonWeight_le_nbhdWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v) (u v : V) :
    commonWeight G w u v ≤ nbhdWeight G w u := by
  unfold commonWeight nbhdWeight
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz, (hw z).le]

theorem triMass_pos_of_edge_and_commonWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    0 < triMass G w := by
  obtain ⟨u₀, v₀, huv₀⟩ := hEdge
  have hsum_eq :
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) =
        6 * triMass G w := by
    have h := sum_edge_commonWeight_eq G w
    linarith
  have hterm_nn : ∀ u v : V,
      0 ≤ (if G.Adj u v then w u * w v * commonWeight G w u v else 0) := fun u v => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
    · exact le_rfl
  have hterm_pos :
      0 < (if G.Adj u₀ v₀ then w u₀ * w v₀ * commonWeight G w u₀ v₀ else 0) := by
    rw [ite_eq_left huv₀]
    have hc : 0 < commonWeight G w u₀ v₀ := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u₀ v₀ huv₀)
    exact mul_pos (mul_pos (hw u₀) (hw v₀)) hc
  have hinner :
      (if G.Adj u₀ v₀ then w u₀ * w v₀ * commonWeight G w u₀ v₀ else 0) ≤
        ∑ v : V, (if G.Adj u₀ v then w u₀ * w v * commonWeight G w u₀ v else 0) :=
    Finset.single_le_sum (fun v _ => hterm_nn u₀ v) (Finset.mem_univ v₀)
  have houter :
      (∑ v : V, (if G.Adj u₀ v then w u₀ * w v * commonWeight G w u₀ v else 0)) ≤
        ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) :=
    Finset.single_le_sum
      (fun u _ => Finset.sum_nonneg fun v _ => hterm_nn u v) (Finset.mem_univ u₀)
  linarith

private lemma P_step_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u v y : V) : 0 ≤ P_step G w u v y := by
  unfold P_step
  split_ifs
  · exact div_nonneg (hw y).le (commonWeight_nonneg G w hw u v)
  · exact le_rfl

private lemma P_step_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (y : V) : P_step G w u v y = 0 := by
  simp [P_step, h]

private lemma P_step_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (v : V) : P_step G w u v y = 0 := by
  simp [P_step, h]

private lemma Q_step_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u v y : V) : 0 ≤ Q_step G w u v y := by
  unfold Q_step
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv]
    have hp := P_step_nonneg G w hw u v y
    have hdiag : (0 : ℝ) ≤ if v = y then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · rw [ite_eq_right huv]

private lemma Q_step_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (y : V) : Q_step G w u v y = 0 := by
  simp [Q_step, h]

private lemma Q_step_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (v : V) : Q_step G w u v y = 0 := by
  unfold Q_step
  split_ifs with huv hvy
  · subst hvy; exact (h huv).elim
  · rw [P_step_eq_zero_of_not_adj_right G w h v]; ring
  · rfl

private lemma P_step_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) : IsProbVec (P_step G w u v) := by
  refine ⟨fun y => P_step_nonneg G w hw u v y, ?_⟩
  have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v huv)
  have hsum :
      ∑ y : V, P_step G w u v y =
        (∑ y : V, if G.Adj u y ∧ G.Adj v y then w y else 0) / commonWeight G w u v := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold P_step
    by_cases huy : G.Adj u y <;> by_cases hvy : G.Adj v y <;> simp [huv, huy, hvy]
  rw [hsum]
  exact div_self hcpos.ne'

private lemma Q_step_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) : IsProbVec (Q_step G w u v) := by
  refine ⟨fun y => Q_step_nonneg G w hw u v y, ?_⟩
  have hp := (P_step_isProbVec G w hw hx hComm huv).2
  calc ∑ y : V, Q_step G w u v y
      = ∑ y : V, ((if v = y then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u v y) := by
          refine Finset.sum_congr rfl fun y _ => by simp [Q_step, huv]
    _ = (∑ y : V, if v = y then (1 / 2 : ℝ) else 0) +
          (1 / 2 : ℝ) * ∑ y : V, P_step G w u v y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 / 2 + (1 / 2 : ℝ) * 1 := by simp [hp]
    _ = 1 := by norm_num

private lemma sum_Q_step_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v : V) : ∑ y : V, Q_step G w u v y ≤ 1 := by
  by_cases huv : G.Adj u v
  · exact le_of_eq (Q_step_isProbVec G w hw hx hComm huv).2
  · have hzero : ∑ y : V, Q_step G w u v y = 0 :=
      Finset.sum_eq_zero fun y _ => Q_step_eq_zero_of_not_adj_left G w huv y
    linarith

theorem K_walk_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u : V) (j : ℕ) (v y : V) : 0 ≤ K_walk G w u j v y := by
  induction j generalizing v with
  | zero => exact P_step_nonneg G w hw u v y
  | succ j ih =>
    exact Finset.sum_nonneg fun z _ => mul_nonneg (Q_step_nonneg G w hw u v z) (ih z)

private lemma K_walk_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (j : ℕ) (y : V) : K_walk G w u j v y = 0 := by
  cases j with
  | zero => exact P_step_eq_zero_of_not_adj_left G w h y
  | succ j =>
    exact Finset.sum_eq_zero fun z _ => by
      rw [Q_step_eq_zero_of_not_adj_left G w h z, zero_mul]

private lemma K_walk_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (j : ℕ) (v : V) : K_walk G w u j v y = 0 := by
  induction j generalizing v with
  | zero => exact P_step_eq_zero_of_not_adj_right G w h v
  | succ j ih =>
    exact Finset.sum_eq_zero fun z _ => by rw [ih z, mul_zero]

theorem K_walk_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {u : V} {j : ℕ} {v y : V} (h : 0 < K_walk G w u j v y) :
    G.Adj u v ∧ G.Adj u y := by
  constructor
  · by_contra huv
    rw [K_walk_eq_zero_of_not_adj_left G w huv j y] at h
    exact lt_irrefl 0 h
  · by_contra huy
    rw [K_walk_eq_zero_of_not_adj_right G w huy j v] at h
    exact lt_irrefl 0 h

theorem K_walk_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) (j : ℕ) : IsProbVec (K_walk G w u j v) := by
  induction j generalizing v with
  | zero => exact P_step_isProbVec G w hw hx hComm huv
  | succ j ih =>
    refine ⟨fun y => K_walk_nonneg G w hw u (j + 1) v y, ?_⟩
    calc ∑ y : V, K_walk G w u (j + 1) v y
        = ∑ y : V, ∑ z : V, Q_step G w u v z * K_walk G w u j z y := rfl
      _ = ∑ z : V, ∑ y : V, Q_step G w u v z * K_walk G w u j z y := Finset.sum_comm
      _ = ∑ z : V, Q_step G w u v z * ∑ y : V, K_walk G w u j z y :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      _ = ∑ z : V, Q_step G w u v z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases huz : G.Adj u z
            · rw [(ih huz).2, mul_one]
            · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul]
      _ = 1 := (Q_step_isProbVec G w hw hx hComm huv).2

private lemma Q_step_comm_P_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) :
    ∑ z : V, Q_step G w u v z * P_step G w u z y =
      ∑ z : V, P_step G w u v z * Q_step G w u z y := by
  by_cases huv : G.Adj u v
  · have hlhs :
        ∑ z : V, Q_step G w u v z * P_step G w u z y =
          (1 / 2 : ℝ) * P_step G w u v y +
            (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
      calc ∑ z : V, Q_step G w u v z * P_step G w u z y
          = ∑ z : V,
              ((if v = z then (1 / 2 : ℝ) * P_step G w u z y else 0) +
                (1 / 2 : ℝ) * (P_step G w u v z * P_step G w u z y)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Q_step, ite_eq_left huv]
              split_ifs <;> ring
        _ = (∑ z : V, if v = z then (1 / 2 : ℝ) * P_step G w u z y else 0) +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * P_step G w u v y +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              simp
    have hrhs :
        ∑ z : V, P_step G w u v z * Q_step G w u z y =
          (1 / 2 : ℝ) * P_step G w u v y +
            (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
      calc ∑ z : V, P_step G w u v z * Q_step G w u z y
          = ∑ z : V,
              ((if z = y then (1 / 2 : ℝ) * P_step G w u v z else 0) +
                (1 / 2 : ℝ) * (P_step G w u v z * P_step G w u z y)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases huz : G.Adj u z
              · simp only [Q_step, ite_eq_left huz]
                split_ifs <;> ring
              · rw [P_step_eq_zero_of_not_adj_right G w huz v,
                  Q_step_eq_zero_of_not_adj_left G w huz y]
                split_ifs <;> ring
        _ = (∑ z : V, if z = y then (1 / 2 : ℝ) * P_step G w u v z else 0) +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * P_step G w u v y +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              simp
    rw [hlhs, hrhs]
  · have hl : ∑ z : V, Q_step G w u v z * P_step G w u z y = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [Q_step_eq_zero_of_not_adj_left G w huv z, zero_mul]
    have hr : ∑ z : V, P_step G w u v z * Q_step G w u z y = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [P_step_eq_zero_of_not_adj_left G w huv z, zero_mul]
    rw [hl, hr]

theorem K_walk_comm_Q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (u : V) (j : ℕ) (v y : V) :
    K_walk G w u (j + 1) v y = ∑ z : V, K_walk G w u j v z * Q_step G w u z y := by
  induction j generalizing v with
  | zero => exact Q_step_comm_P_step G w u v y
  | succ j ih =>
    calc K_walk G w u (j + 2) v y
        = ∑ z : V, Q_step G w u v z * K_walk G w u (j + 1) z y := rfl
      _ = ∑ z : V, Q_step G w u v z * ∑ t : V, K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_congr rfl fun z _ => by rw [ih z]
      _ = ∑ z : V, ∑ t : V, Q_step G w u v z * K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => (mul_assoc ..).symm
      _ = ∑ t : V, ∑ z : V, Q_step G w u v z * K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_comm
      _ = ∑ t : V, (∑ z : V, Q_step G w u v z * K_walk G w u j z t) * Q_step G w u t y :=
            Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
      _ = ∑ t : V, K_walk G w u (j + 1) v t * Q_step G w u t y := rfl

private lemma P_step_le_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) : P_step G w u v y ≤ x * w y := by
  unfold P_step
  split_ifs with h
  · have hc : x⁻¹ ≤ commonWeight G w u v := hComm u v h.1
    have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) hc
    rw [div_le_iff₀ hcpos]
    have h1 : 1 ≤ x * commonWeight G w u v := by
      have := mul_le_mul_of_nonneg_left hc hx.le
      rwa [mul_inv_cancel₀ hx.ne'] at this
    calc w y = 1 * w y := (one_mul _).symm
      _ ≤ (x * commonWeight G w u v) * w y := mul_le_mul_of_nonneg_right h1 (hw y).le
      _ = x * w y * commonWeight G w u v := by ring
  · exact mul_nonneg hx.le (hw y).le

theorem K_walk_le_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u : V) (j : ℕ) (v y : V) : K_walk G w u j v y ≤ x * w y := by
  induction j generalizing v with
  | zero => exact P_step_le_mul_weight G w hw hx hComm u v y
  | succ j ih =>
    calc K_walk G w u (j + 1) v y
        = ∑ z : V, Q_step G w u v z * K_walk G w u j z y := rfl
      _ ≤ ∑ z : V, Q_step G w u v z * (x * w y) :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (ih z) (Q_step_nonneg G w hw u v z)
      _ = (∑ z : V, Q_step G w u v z) * (x * w y) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (x * w y) :=
            mul_le_mul_of_nonneg_right (sum_Q_step_le_one G w hw hx hComm u v)
              (mul_nonneg hx.le (hw y).le)
      _ = x * w y := one_mul _

private lemma P_step_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) :
    w v * commonWeight G w u v * P_step G w u v y =
      w y * commonWeight G w u y * P_step G w u y v := by
  unfold P_step
  by_cases h : G.Adj u v ∧ G.Adj u y ∧ G.Adj v y
  · have h' : G.Adj u y ∧ G.Adj u v ∧ G.Adj y v := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h']
    have hcv : commonWeight G w u v ≠ 0 :=
      (lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v h.1)).ne'
    have hcy : commonWeight G w u y ≠ 0 :=
      (lt_of_lt_of_le (inv_pos.mpr hx) (hComm u y h.2.1)).ne'
    field_simp
  · have h' : ¬ (G.Adj u y ∧ G.Adj u v ∧ G.Adj y v) := fun ⟨h1, h2, h3⟩ =>
      h ⟨h2, h1, h3.symm⟩
    rw [ite_eq_right h, ite_eq_right h']
    ring

private lemma Q_step_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) :
    w v * commonWeight G w u v * Q_step G w u v y =
      w y * commonWeight G w u y * Q_step G w u y v := by
  have hQ_eq : ∀ a b : V,
      Q_step G w u a b =
        (if G.Adj u a ∧ a = b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u a b := by
    intro a b
    by_cases hua : G.Adj u a
    · simp [Q_step, hua]
    · simp [Q_step, hua, P_step_eq_zero_of_not_adj_left G w hua b]
  rw [hQ_eq v y, hQ_eq y v, mul_add, mul_add]
  have hdiag :
      w v * commonWeight G w u v * (if G.Adj u v ∧ v = y then (1 / 2 : ℝ) else 0) =
        w y * commonWeight G w u y * (if G.Adj u y ∧ y = v then (1 / 2 : ℝ) else 0) := by
    by_cases hvy : v = y
    · subst hvy; rfl
    · have hyv : y ≠ v := Ne.symm hvy
      simp [hvy, hyv]
  have hp :
      w v * commonWeight G w u v * ((1 / 2 : ℝ) * P_step G w u v y) =
        w y * commonWeight G w u y * ((1 / 2 : ℝ) * P_step G w u y v) := by
    have := P_step_reversible G w hx hComm u v y
    linarith
  rw [hdiag, hp]

theorem K_walk_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u : V) (j : ℕ) (v y : V) :
    w v * commonWeight G w u v * K_walk G w u j v y =
      w y * commonWeight G w u y * K_walk G w u j y v := by
  induction j generalizing v y with
  | zero => exact P_step_reversible G w hx hComm u v y
  | succ j ih =>
    calc w v * commonWeight G w u v * K_walk G w u (j + 1) v y
        = ∑ z : V, (w v * commonWeight G w u v * Q_step G w u v z) * K_walk G w u j z y := by
            change w v * commonWeight G w u v * ∑ z : V, Q_step G w u v z * K_walk G w u j z y = _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => (mul_assoc ..).symm
      _ = ∑ z : V, (w z * commonWeight G w u z * Q_step G w u z v) * K_walk G w u j z y :=
            Finset.sum_congr rfl fun z _ => by rw [Q_step_reversible G w hx hComm u v z]
      _ = ∑ z : V, Q_step G w u z v * (w z * commonWeight G w u z * K_walk G w u j z y) :=
            Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z : V, Q_step G w u z v * (w y * commonWeight G w u y * K_walk G w u j y z) :=
            Finset.sum_congr rfl fun z _ => by rw [ih z y]
      _ = w y * commonWeight G w u y * ∑ z : V, K_walk G w u j y z * Q_step G w u z v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      _ = w y * commonWeight G w u y * K_walk G w u (j + 1) y v := by
            rw [← K_walk_comm_Q G w u j y v]

/-! ### Part 4: Entropy Lower Bound, Increment Identity, and Monotonicity -/

theorem avgWalkEntropy_ge_neg_log {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) : -Real.log x ≤ avgWalkEntropy G w j := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have hsum_ge :
      (-Real.log x) * (6 * triMass G w) ≤
        ∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v)
          else 0 := by
    have h6T :
        6 * triMass G w =
          ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
      have := sum_edge_commonWeight_eq G w
      linarith
    rw [h6T, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [ite_eq_left huv]
      have hent : -Real.log x ≤ weightedEntropy w (K_walk G w u j v) :=
        weightedEntropy_ge_neg_log (K_walk_isProbVec G w hw hx hComm huv j) hw hx
          (K_walk_le_mul_weight G w hw hx hComm u j v)
      have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
        mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
      have hmul := mul_le_mul_of_nonneg_left hent hwt_nn
      linarith
    · simp [huv]
  unfold avgWalkEntropy
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h6Tpos]
  exact hsum_ge

private lemma avgWalkEntropy_sub_eq_avgKL {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j =
      (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0 := by
  have hrow : ∀ u v : V, G.Adj u v →
      (∑ z : V, Q_step G w u v z * klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
        weightedEntropy w (K_walk G w u (j + 1) v) -
          ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z) := by
    intro u v huv
    let p : V → V → ℝ := fun z =>
      if G.Adj u z then K_walk G w u j z else fun y => if y = v then (1 : ℝ) else 0
    have hp : ∀ z : V, IsProbVec (p z) := fun z => by
      dsimp only [p]
      split_ifs with huz
      · exact K_walk_isProbVec G w hw hx hComm huz j
      · refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
        simp
    have hm : ∀ y : V, K_walk G w u (j + 1) v y = ∑ z : V, Q_step G w u v z * p z y := fun y => by
      change ∑ z : V, Q_step G w u v z * K_walk G w u j z y = _
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [ite_eq_right huz, Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    have hmix := weightedEntropy_mixture_sub
      (Q_step_isProbVec G w hw hx hComm huv) hp hw hm
    have hlhs :
        ∑ z : V, Q_step G w u v z * klDiv (p z) (K_walk G w u (j + 1) v) =
          ∑ z : V, Q_step G w u v z * klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    have hrhs :
        ∑ z : V, Q_step G w u v z * weightedEntropy w (p z) =
          ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    rw [← hlhs, hmix, hrhs]
  have hstat : ∀ u : V,
      (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z)
        else 0) =
      ∑ z : V, if G.Adj u z then
          w u * w z * commonWeight G w u z * weightedEntropy w (K_walk G w u j z)
        else 0 := fun u => by
    calc (∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z)
          else 0)
        = ∑ v : V, ∑ z : V,
            w u * (w v * commonWeight G w u v * Q_step G w u v z) *
              weightedEntropy w (K_walk G w u j z) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases huv : G.Adj u v
            · rw [ite_eq_left huv, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
            · rw [ite_eq_right huv]
              symm
              exact Finset.sum_eq_zero fun z _ => by
                rw [Q_step_eq_zero_of_not_adj_left G w huv z]; ring
      _ = ∑ v : V, ∑ z : V,
            w u * (w z * commonWeight G w u z * Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by
              rw [Q_step_reversible G w hx hComm u v z]
      _ = ∑ z : V, ∑ v : V,
            w u * (w z * commonWeight G w u z * Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) := Finset.sum_comm
      _ = ∑ z : V,
            w u * w z * commonWeight G w u z * (∑ v : V, Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ z : V, if G.Adj u z then
            w u * w z * commonWeight G w u z * weightedEntropy w (K_walk G w u j z)
          else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases huz : G.Adj u z
            · rw [ite_eq_left huz, (Q_step_isProbVec G w hw hx hComm huz).2, mul_one]
            · rw [ite_eq_right huz]
              have hzero : ∑ v : V, Q_step G w u z v = 0 :=
                Finset.sum_eq_zero fun v _ => Q_step_eq_zero_of_not_adj_left G w huz v
              rw [hzero]; ring
  unfold avgWalkEntropy
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hstat u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · simp only [ite_eq_left huv]
    rw [← mul_sub, ← hrow u v huv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  · simp [huv]

private lemma K_walk_succ_pos_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {u v z y : V} {j : ℕ}
    (hq : 0 < Q_step G w u v z) (hk : 0 < K_walk G w u j z y) :
    0 < K_walk G w u (j + 1) v y := by
  change 0 < ∑ z' : V, Q_step G w u v z' * K_walk G w u j z' y
  exact lt_of_lt_of_le (mul_pos hq hk)
    (Finset.single_le_sum
      (fun z' _ => mul_nonneg (Q_step_nonneg G w hw u v z') (K_walk_nonneg G w hw u j z' y))
      (Finset.mem_univ z))

theorem avgWalkEntropy_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) : avgWalkEntropy G w j ≤ avgWalkEntropy G w (j + 1) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have hdiff := avgWalkEntropy_sub_eq_avgKL G w hw hx hComm j
  have hnn : 0 ≤ avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j := by
    rw [hdiff]
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
    split_ifs with huv
    · rcases (Q_step_nonneg G w hw u v z).eq_or_lt with hq0 | hqpos
      · rw [← hq0]; simp
      · have huz : G.Adj u z := by
          by_contra h
          rw [Q_step_eq_zero_of_not_adj_right G w h v] at hqpos
          exact lt_irrefl 0 hqpos
        have hkl : 0 ≤ klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v) :=
          klDiv_nonneg
            (K_walk_isProbVec G w hw hx hComm huz j)
            (K_walk_isProbVec G w hw hx hComm huv (j + 1))
            (fun y hy => K_walk_succ_pos_of_pos G w hw hqpos hy)
        have hwt : 0 ≤ w u * w v * commonWeight G w u v * Q_step G w u v z :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v))
            hqpos.le
        exact mul_nonneg hwt hkl
    · exact le_rfl
  linarith

private lemma avgWalkEntropy_mono_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : avgWalkEntropy G w j₁ ≤ avgWalkEntropy G w j₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (avgWalkEntropy_mono G w hw hx hEdge hComm _)

/-! ### Part 5: Escaping-Mass Sets $S_i(v)$, Bad Centers $B_v$, and Upper Bound on $H_R$ -/

/-- Global set $S_i(v)$ containing almost all of the $i$-step local walk mass for all centers
$u \in N_G(v)$ simultaneously. -/
private noncomputable def S_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) : ℕ → Finset V
  | 0 => Finset.univ.filter (G.Adj v)
  | i + 1 =>
      let prev := S_set G w x v i
      prev ∪ @Finset.filter V
        (fun y => x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ prev))
        (Classical.decPred _) Finset.univ

private lemma mem_S_set_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v y : V) :
    y ∈ S_set G w x v 0 ↔ G.Adj v y := by
  simp [S_set]

private lemma mem_S_set_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (i : ℕ) (y : V) :
    y ∈ S_set G w x v (i + 1) ↔
      y ∈ S_set G w x v i ∨
        x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) := by
  simp [S_set]

private lemma wSum_nbhd_eq_nbhdWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u : V) :
    wSum w (Finset.univ.filter (G.Adj u)) = nbhdWeight G w u := by
  unfold wSum nbhdWeight
  rw [Finset.sum_filter]

private lemma double_count_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {L : ℝ} (hNbhd : ∀ u, nbhdWeight G w u ≤ L) (S : Finset V) :
    ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S) ≤ L * wSum w S := by
  have heq :
      ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S) =
        ∑ z ∈ S, w z * nbhdWeight G w z := by
    calc ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S)
        = ∑ y : V, w y * ∑ z ∈ S, (if G.Adj y z then w z else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            unfold wSum
            rw [← Finset.sum_filter]
            congr 1
            ext z
            simp [Finset.mem_inter, and_comm]
      _ = ∑ y : V, ∑ z ∈ S, (if G.Adj y z then w y * w z else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      _ = ∑ z ∈ S, ∑ y : V, (if G.Adj y z then w y * w z else 0) := Finset.sum_comm
      _ = ∑ z ∈ S, w z * nbhdWeight G w z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold nbhdWeight
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyz : G.Adj y z
            · rw [ite_eq_left hyz, ite_eq_left hyz.symm]; ring
            · have hzy : ¬ G.Adj z y := fun h => hyz h.symm
              rw [ite_eq_right hyz, ite_eq_right hzy, mul_zero]
  rw [heq]
  calc ∑ z ∈ S, w z * nbhdWeight G w z
      ≤ ∑ z ∈ S, w z * L :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hNbhd z) (hw z).le
    _ = L * wSum w S := by unfold wSum; rw [← Finset.sum_mul, mul_comm]

private lemma wSum_S_set_succ_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) (i : ℕ) :
    wSum w (S_set G w x v (i + 1)) ≤
      (1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)) * wSum w (S_set G w x v i) := by
  let prev := S_set G w x v i
  let T : Finset V :=
    @Finset.filter V
      (fun y => x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ prev))
      (Classical.decPred _) Finset.univ
  have hT_bound :
      (x⁻¹ ^ (6 : ℕ) / Real.exp x) * wSum w T ≤ Real.exp x * wSum w prev := by
    calc (x⁻¹ ^ (6 : ℕ) / Real.exp x) * wSum w T
        = ∑ y ∈ T, w y * (x⁻¹ ^ (6 : ℕ) / Real.exp x) := by
            unfold wSum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      _ ≤ ∑ y ∈ T, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hcond : x⁻¹ ^ (6 : ℕ) / Real.exp x ≤
                wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
              simpa [T] using hy
            exact mul_le_mul_of_nonneg_left hcond (hw y).le
      _ ≤ ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
            exact mul_nonneg (hw y).le (Finset.sum_nonneg fun z _ => (hw z).le)
      _ ≤ Real.exp x * wSum w prev := double_count_inter_le G w hw hNbhd prev
  have hT_le : wSum w T ≤ (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) * wSum w prev := by
    have hcoeff_pos : 0 < x⁻¹ ^ (6 : ℕ) / Real.exp x :=
      div_pos (pow_pos (inv_pos.mpr hx) 6) (Real.exp_pos x)
    have hmul := mul_le_mul_of_nonneg_left hT_bound
      (mul_nonneg (Real.exp_pos x).le (pow_nonneg hx.le 6))
    have hlhs :
        Real.exp x * x ^ (6 : ℕ) * (x⁻¹ ^ (6 : ℕ) / Real.exp x * wSum w T) = wSum w T := by
      have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hx_ne : x ≠ 0 := hx.ne'
      rw [inv_pow]
      field_simp
    have hrhs :
        Real.exp x * x ^ (6 : ℕ) * (Real.exp x * wSum w prev) =
          (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) * wSum w prev := by ring
    linarith
  have hunion : wSum w (S_set G w x v (i + 1)) ≤ wSum w prev + wSum w T := by
    change wSum w (prev ∪ T) ≤ wSum w prev + wSum w T
    unfold wSum
    have h := Finset.sum_union_inter (s₁ := prev) (s₂ := T) (f := w)
    have hinter_nn : 0 ≤ ∑ y ∈ prev ∩ T, w y := Finset.sum_nonneg fun y _ => (hw y).le
    linarith
  linarith

private lemma wSum_S_set_le_exp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) (i : ℕ) :
    wSum w (S_set G w x v i) ≤ Real.exp (x + 4 * x * (i : ℝ)) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    change wSum w (Finset.univ.filter (G.Adj v)) ≤ Real.exp x
    rw [wSum_nbhd_eq_nbhdWeight]
    exact hNbhd v
  | succ i ih =>
    have hstep := wSum_S_set_succ_le G w hw (by linarith) hNbhd v i
    have hfac := one_add_exp_sq_mul_pow_six_le hx
    have hprev_nn : 0 ≤ wSum w (S_set G w x v i) := Finset.sum_nonneg fun y _ => (hw y).le
    calc wSum w (S_set G w x v (i + 1))
        ≤ (1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)) * wSum w (S_set G w x v i) := hstep
      _ ≤ Real.exp (4 * x) * wSum w (S_set G w x v i) :=
            mul_le_mul_of_nonneg_right hfac hprev_nn
      _ ≤ Real.exp (4 * x) * Real.exp (x + 4 * x * (i : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (x + 4 * x * ((i + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

private lemma wSum_S_set_ceil_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) :
    wSum w (S_set G w x v (Nat.ceil x)) ≤ Real.exp (20 * x ^ (2 : ℕ)) := by
  have hceil_le : ((Nat.ceil x : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hexp_le : x + 4 * x * ((Nat.ceil x : ℕ) : ℝ) ≤ 20 * x ^ (2 : ℕ) := by nlinarith
  exact (wSum_S_set_le_exp G w hw hx hNbhd v (Nat.ceil x)).trans (Real.exp_le_exp.mpr hexp_le)

private lemma K_walk_escape_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v : V) (i : ℕ) :
    ∑ y : V, (if y ∉ S_set G w x v i then K_walk G w u i v y else 0) ≤ (i : ℝ) / x ^ (4 : ℕ) := by
  induction i with
  | zero =>
    have hzero :
        ∑ y : V, (if y ∉ S_set G w x v 0 then K_walk G w u 0 v y else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ S_set G w x v 0
      · simp [hy]
      · rw [ite_eq_left hy]
        have hvy : ¬ G.Adj v y := by rwa [mem_S_set_zero] at hy
        simp [K_walk, P_step, hvy]
    rw [hzero]
    simp
  | succ i ih =>
    have hsplit :
        ∑ y : V, (if y ∉ S_set G w x v (i + 1) then K_walk G w u (i + 1) v y else 0) =
          (∑ z : V, if z ∉ S_set G w x v i then
              K_walk G w u i v z *
                ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
            else 0) +
          (∑ y : V, if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) := by
      have hcomm :
          ∑ y : V, (if y ∉ S_set G w x v (i + 1) then K_walk G w u (i + 1) v y else 0) =
            ∑ y : V, ∑ z : V,
              if y ∉ S_set G w x v (i + 1) then
                K_walk G w u i v z * Q_step G w u z y
              else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∉ S_set G w x v (i + 1)
        · simp only [ite_eq_left hy]
          exact K_walk_comm_Q G w u i v y
        · simp [hy]
      rw [hcomm]
      have hpart : ∀ y : V,
          (∑ z : V,
              if y ∉ S_set G w x v (i + 1) then K_walk G w u i v z * Q_step G w u z y else 0) =
          (∑ z : V,
              if z ∉ S_set G w x v i then
                (if y ∉ S_set G w x v (i + 1) then K_walk G w u i v z * Q_step G w u z y else 0)
              else 0) +
          (if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) := fun y => by
        rw [← Finset.sum_add_sum_compl (S_set G w x v i)]
        rw [add_comm]
        congr 1
        · symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z; simp
        · by_cases hy : y ∉ S_set G w x v (i + 1)
          · simp [hy]
          · simp [hy]
      simp_rw [hpart]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∉ S_set G w x v i
      · simp only [ite_eq_left hz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · simp [hz]
    have hterm1 :
        (∑ z : V, if z ∉ S_set G w x v i then
            K_walk G w u i v z *
              ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
          else 0) ≤ (i : ℝ) / x ^ (4 : ℕ) := by
      calc (∑ z : V, if z ∉ S_set G w x v i then
              K_walk G w u i v z *
                ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
            else 0)
          ≤ ∑ z : V, if z ∉ S_set G w x v i then K_walk G w u i v z else 0 := by
              refine Finset.sum_le_sum fun z _ => ?_
              by_cases hz : z ∈ S_set G w x v i
              · simp [hz]
              · rw [ite_eq_left hz, ite_eq_left hz]
                have hqle :
                    ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0) ≤ 1 := by
                  calc ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
                      ≤ ∑ y : V, Q_step G w u z y :=
                        Finset.sum_le_sum fun y _ => by
                          by_cases hy : y ∈ S_set G w x v (i + 1)
                          · simp [hy, Q_step_nonneg G w hw u z y]
                          · rw [ite_eq_left hy]
                    _ ≤ 1 := sum_Q_step_le_one G w hw hx hComm u z
                calc K_walk G w u i v z *
                      ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
                    ≤ K_walk G w u i v z * 1 :=
                      mul_le_mul_of_nonneg_left hqle (K_walk_nonneg G w hw u i v z)
                  _ = K_walk G w u i v z := mul_one _
        _ ≤ (i : ℝ) / x ^ (4 : ℕ) := ih
    have hterm2 :
        (∑ y : V, if y ∉ S_set G w x v (i + 1) then
            ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
          else 0) ≤ 1 / x ^ (4 : ℕ) := by
      have hpt_y : ∀ y : V,
          (if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) ≤
          if G.Adj u y then w y / (x ^ (4 : ℕ) * Real.exp x) else 0 := fun y => by
        by_cases hy : y ∉ S_set G w x v (i + 1)
        · rw [ite_eq_left hy]
          by_cases huy : G.Adj u y
          · rw [ite_eq_left huy]
            have hnot_cond :
                wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) <
                  x⁻¹ ^ (6 : ℕ) / Real.exp x := by
              rw [mem_S_set_succ] at hy
              push Not at hy
              exact hy.2
            have hnot_prev : y ∉ S_set G w x v i := by
              rw [mem_S_set_succ] at hy
              push Not at hy
              exact hy.1
            have hinner_le :
                ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y ≤
                  x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) := by
              have hrhs_eq :
                  x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) =
                    ∑ z ∈ S_set G w x v i, if G.Adj y z then (x * w z) * (x * w y) else 0 := by
                unfold wSum
                have hfilt :
                    Finset.univ.filter (G.Adj y) ∩ S_set G w x v i =
                      (S_set G w x v i).filter (G.Adj y) := by
                  ext z; simp [and_comm]
                rw [hfilt, Finset.sum_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                split_ifs <;> ring
              rw [hrhs_eq]
              refine Finset.sum_le_sum fun z hz => ?_
              have hzy_ne : z ≠ y := fun h => hnot_prev (h ▸ hz)
              have hq_le : Q_step G w u z y ≤ if G.Adj y z then x * w y else 0 := by
                unfold Q_step
                by_cases huz : G.Adj u z
                · rw [ite_eq_left huz, ite_eq_right hzy_ne, zero_add]
                  by_cases hyz : G.Adj y z
                  · rw [ite_eq_left hyz]
                    have hp_le := P_step_le_mul_weight G w hw hx hComm u z y
                    have hp_nn := P_step_nonneg G w hw u z y
                    linarith
                  · rw [ite_eq_right hyz]
                    have hzy : ¬ G.Adj z y := fun h => hyz h.symm
                    simp [P_step, hzy]
                · rw [ite_eq_right huz]
                  split_ifs
                  · exact mul_nonneg hx.le (hw y).le
                  · exact le_rfl
              have hk_le := K_walk_le_mul_weight G w hw hx hComm u i v z
              have hk_nn := K_walk_nonneg G w hw u i v z
              have hq_nn := Q_step_nonneg G w hw u z y
              by_cases hyz : G.Adj y z
              · rw [ite_eq_left hyz] at hq_le ⊢
                exact mul_le_mul hk_le hq_le hq_nn (mul_nonneg hx.le (hw z).le)
              · rw [ite_eq_right hyz] at hq_le ⊢
                have hq0 : Q_step G w u z y = 0 := le_antisymm hq_le hq_nn
                rw [hq0, mul_zero]
            calc ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
                ≤ x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) :=
                  hinner_le
              _ ≤ x ^ (2 : ℕ) * w y * (x⁻¹ ^ (6 : ℕ) / Real.exp x) :=
                  mul_le_mul_of_nonneg_left hnot_cond.le (mul_nonneg (sq_nonneg x) (hw y).le)
              _ = w y / (x ^ (4 : ℕ) * Real.exp x) := by
                  have hx_ne : x ≠ 0 := hx.ne'
                  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
                  rw [inv_pow]
                  field_simp
          · rw [ite_eq_right huy]
            have hzero :
                ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y = 0 :=
              Finset.sum_eq_zero fun z _ => by
                rw [Q_step_eq_zero_of_not_adj_right G w huy z, mul_zero]
            rw [hzero]
        · rw [ite_eq_right hy]
          split_ifs
          · exact div_nonneg (hw y).le (mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos x).le)
          · exact le_rfl
      calc (∑ y : V, if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0)
          ≤ ∑ y : V, if G.Adj u y then w y / (x ^ (4 : ℕ) * Real.exp x) else 0 :=
            Finset.sum_le_sum fun y _ => hpt_y y
        _ = nbhdWeight G w u / (x ^ (4 : ℕ) * Real.exp x) := by
            unfold nbhdWeight
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
        _ ≤ Real.exp x / (x ^ (4 : ℕ) * Real.exp x) :=
            div_le_div_of_nonneg_right (hNbhd u)
              (mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos x).le)
        _ = 1 / x ^ (4 : ℕ) := by
            have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
            have hx_ne : x ≠ 0 := hx.ne'
            field_simp
    rw [hsplit]
    have hadd : (i : ℝ) / x ^ (4 : ℕ) + 1 / x ^ (4 : ℕ) = ((i + 1 : ℕ) : ℝ) / x ^ (4 : ℕ) := by
      push_cast; ring
    linarith

/-- Bad centers $B_v = \{u \in N_G(v) : w(N_G(u) \cap S_R(v)) > x^8\}$ for fixed $v$ and $R$. -/
private noncomputable def B_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) : Finset V :=
  @Finset.filter V
    (fun u => G.Adj v u ∧ x ^ (8 : ℕ) < wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R))
    (Classical.decPred _) Finset.univ

private lemma mem_B_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) (u : V) :
    u ∈ B_set G w x v R ↔
      G.Adj v u ∧ x ^ (8 : ℕ) < wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R) := by
  simp [B_set]

private lemma B_set_subset_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) :
    B_set G w x v R ⊆ Finset.univ.filter (G.Adj v) := by
  intro u hu
  rw [mem_B_set] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1⟩

private lemma wSum_B_set_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (v : V) (hv : ∃ u, G.Adj v u) :
    wSum w (B_set G w x v (Nat.ceil x)) ≤ 21 * C * nbhdWeight G w v / x ^ (6 : ℕ) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set B := B_set G w x v R
  set Nv := Finset.univ.filter (G.Adj v)
  set SR := S_set G w x v R
  obtain ⟨u₀, hvu₀⟩ := hv
  have hsv_ge : x⁻¹ ≤ nbhdWeight G w v :=
    (hComm v u₀ hvu₀).trans (commonWeight_le_nbhdWeight G w hw v u₀)
  have hsv_pos : 0 < nbhdWeight G w v := lt_of_lt_of_le (inv_pos.mpr hxpos) hsv_ge
  have hcm1 :
      crossMass G w Nv SR ≤ C * gx (20 * x ^ (2 : ℕ)) (nbhdWeight G w v) := by
    have hNv_le : wSum w Nv ≤ Real.exp (20 * x ^ (2 : ℕ)) := by
      rw [wSum_nbhd_eq_nbhdWeight]
      exact (hNbhd v).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hSR_le : wSum w SR ≤ Real.exp (20 * x ^ (2 : ℕ)) :=
      wSum_S_set_ceil_le G w hw hx hNbhd v
    have h := hCM (20 * x ^ (2 : ℕ)) (by nlinarith) Nv SR hNv_le hSR_le
    rwa [wSum_nbhd_eq_nbhdWeight] at h
  have hgx_le : gx (20 * x ^ (2 : ℕ)) (nbhdWeight G w v) ≤ 21 * x ^ (2 : ℕ) * nbhdWeight G w v := by
    unfold gx
    rw [ite_eq_right (not_le.mpr hsv_pos)]
    have hinv_le : 1 / nbhdWeight G w v ≤ x := by
      rw [div_le_iff₀ hsv_pos]
      have := mul_le_mul_of_nonneg_left hsv_ge hxpos.le
      rwa [mul_inv_cancel₀ hxpos.ne'] at this
    have hlog_le : Real.log (1 / nbhdWeight G w v) ≤ x ^ (2 : ℕ) := by
      calc Real.log (1 / nbhdWeight G w v)
          ≤ Real.log x := Real.log_le_log (one_div_pos.mpr hsv_pos) hinv_le
        _ ≤ x / 8 := log_le_div_eight_of_ge_32 hx
        _ ≤ x ^ (2 : ℕ) := by nlinarith
    have hmax_le : max 0 (Real.log (1 / nbhdWeight G w v)) ≤ x ^ (2 : ℕ) :=
      max_le (sq_nonneg x) hlog_le
    nlinarith
  have hlower : x ^ (8 : ℕ) * wSum w B ≤ crossMass G w Nv SR := by
    have hcross_eq :
        crossMass G w Nv SR =
          ∑ u ∈ Nv, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) := by
      unfold crossMass wSum
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt : Finset.univ.filter (G.Adj u) ∩ SR = SR.filter (G.Adj u) := by
        ext z; simp [and_comm]
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hcross_eq]
    calc x ^ (8 : ℕ) * wSum w B
        = ∑ u ∈ B, w u * x ^ (8 : ℕ) := by
            unfold wSum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      _ ≤ ∑ u ∈ B, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hgt := ((mem_B_set G w x v R u).mp hu).2
            exact mul_le_mul_of_nonneg_left hgt.le (hw u).le
      _ ≤ ∑ u ∈ Nv, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) :=
            Finset.sum_le_sum_of_subset_of_nonneg (B_set_subset_nbhd G w x v R)
              fun u _ _ => mul_nonneg (hw u).le (Finset.sum_nonneg fun z _ => (hw z).le)
  have h8 : x ^ (8 : ℕ) * wSum w B ≤ 21 * C * x ^ (2 : ℕ) * nbhdWeight G w v := by
    have h1 := mul_le_mul_of_nonneg_left hgx_le (by linarith : 0 ≤ C)
    linarith
  rw [le_div_iff₀ (pow_pos hxpos 6)]
  have h2 : x ^ (2 : ℕ) * (wSum w B * x ^ (6 : ℕ)) ≤ x ^ (2 : ℕ) * (21 * C * nbhdWeight G w v) := by
    have hl : x ^ (2 : ℕ) * (wSum w B * x ^ (6 : ℕ)) = x ^ (8 : ℕ) * wSum w B := by ring
    have hr : x ^ (2 : ℕ) * (21 * C * nbhdWeight G w v) = 21 * C * x ^ (2 : ℕ) * nbhdWeight G w v := by
      ring
    linarith
  exact le_of_mul_le_mul_left h2 (pow_pos hxpos 2)

private lemma bad_center_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (v : V) :
    (∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v (Nat.ceil x) then
        w u * commonWeight G w u v else 0) ≤
      (E_const C / x ^ (4 : ℕ)) * nbhdTriSum G w v := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set B := B_set G w x v R
  set Nv := Finset.univ.filter (G.Adj v)
  have hlhs_eq :
      (∑ u : V, if G.Adj u v ∧ u ∈ B then w u * commonWeight G w u v else 0) =
        crossMass G w B Nv := by
    have h1 :
        (∑ u : V, if G.Adj u v ∧ u ∈ B then w u * commonWeight G w u v else 0) =
          ∑ u ∈ B, w u * commonWeight G w u v := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      exact ((mem_B_set G w x v R u).mp hu).1.symm
    rw [h1]
    unfold crossMass commonWeight
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    have h2 :
        ∑ z ∈ Nv, (if G.Adj u z then w u * w z else 0) =
          ∑ z : V, if G.Adj v z then (if G.Adj u z then w u * w z else 0) else 0 :=
      Finset.sum_filter (G.Adj v) (fun z => if G.Adj u z then w u * w z else 0)
    rw [h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases huvz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huvz, hvz]
  rw [hlhs_eq]
  by_cases hv : ∃ u, G.Adj v u
  · obtain ⟨u₀, hvu₀⟩ := hv
    have hsv_ge : x⁻¹ ≤ nbhdWeight G w v :=
      (hComm v u₀ hvu₀).trans (commonWeight_le_nbhdWeight G w hw v u₀)
    have hhv_ge : nbhdWeight G w v / x ≤ nbhdTriSum G w v := by
      unfold nbhdTriSum nbhdWeight
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hvu : G.Adj v u
      · rw [ite_eq_left hvu, ite_eq_left hvu, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hComm v u hvu) (hw u).le
      · simp [hvu]
    have hB_le : wSum w B ≤ 21 * C * nbhdWeight G w v / x ^ (6 : ℕ) :=
      wSum_B_set_le G w hw hC hx hCM hNbhd hComm v ⟨u₀, hvu₀⟩
    have hB_nn : 0 ≤ wSum w B := Finset.sum_nonneg fun u _ => (hw u).le
    have hB_exp : wSum w B ≤ Real.exp x := by
      calc wSum w B ≤ wSum w Nv :=
            Finset.sum_le_sum_of_subset_of_nonneg (B_set_subset_nbhd G w x v R)
              fun u _ _ => (hw u).le
        _ = nbhdWeight G w v := wSum_nbhd_eq_nbhdWeight G w v
        _ ≤ Real.exp x := hNbhd v
    have hNv_exp : wSum w Nv ≤ Real.exp x := by
      rw [wSum_nbhd_eq_nbhdWeight]
      exact hNbhd v
    have hcm2 : crossMass G w B Nv ≤ C * gx x (wSum w B) :=
      hCM x (by linarith) B Nv hB_exp hNv_exp
    have hgx2 : gx x (wSum w B) ≤ 2 * x * (wSum w B + Real.exp (-x)) := by
      have h1 := gx_le_two_mul_x_mul_max hB_nn (by linarith : 1 ≤ x)
      have hmax : max (wSum w B) (Real.exp (-x)) ≤ wSum w B + Real.exp (-x) :=
        max_le (by linarith [Real.exp_pos (-x)]) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hmax (by linarith))
    have h2Cx_nn : 0 ≤ 2 * C * x := by positivity
    have htermA :
        2 * C * x * wSum w B ≤ (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have hx_ne : x ≠ 0 := hxpos.ne'
      have h1 := mul_le_mul_of_nonneg_left hB_le h2Cx_nn
      have h2 :
          2 * C * x * (21 * C * nbhdWeight G w v / x ^ (6 : ℕ)) =
            (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
        field_simp
        ring
      linarith
    have htermB :
        2 * C * x * Real.exp (-x) ≤ (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have hexp7 := exp_neg_le_inv_pow_seven hx
      have hx_ne : x ≠ 0 := hxpos.ne'
      calc 2 * C * x * Real.exp (-x)
          ≤ 2 * C * x * (x ^ (7 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp7 h2Cx_nn
        _ = (2 * C / x ^ (4 : ℕ)) * (x⁻¹ / x) := by field_simp
        _ ≤ (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsv_ge hxpos.le)
              (div_nonneg (by linarith) (pow_nonneg hxpos.le 4))
    have hE_nonneg : 0 ≤ E_const C / x ^ (4 : ℕ) := by
      unfold E_const
      exact div_nonneg (by nlinarith) (pow_nonneg hxpos.le 4)
    have hcomb :
        crossMass G w B Nv ≤ (E_const C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have h1 : C * gx x (wSum w B) ≤ 2 * C * x * wSum w B + 2 * C * x * Real.exp (-x) := by
        have := mul_le_mul_of_nonneg_left hgx2 (by linarith : 0 ≤ C)
        linarith
      have hE_split :
          (E_const C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) =
            (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) +
              (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
        unfold E_const; ring
      linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_left hhv_ge hE_nonneg)
  · push Not at hv
    have hB_empty : B = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      exact hv u ((mem_B_set G w x v R u).mp hu).1
    have hcross0 : crossMass G w B Nv = 0 := by simp [crossMass, hB_empty]
    have htri_nn : 0 ≤ nbhdTriSum G w v := by
      unfold nbhdTriSum
      refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · exact mul_nonneg (hw u).le (commonWeight_nonneg G w hw v u)
      · exact le_rfl
    have hE_nonneg : 0 ≤ E_const C / x ^ (4 : ℕ) := by
      unfold E_const
      exact div_nonneg (by nlinarith) (pow_nonneg hxpos.le 4)
    rw [hcross0]
    exact mul_nonneg hE_nonneg htri_nn

private lemma weightedEntropy_K_walk_le_x {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) (j : ℕ) :
    weightedEntropy w (K_walk G w u j v) ≤ x := by
  have hsupp : ∀ y : V, 0 < K_walk G w u j v y → y ∈ Finset.univ.filter (G.Adj u) := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (K_walk_support G w hy).2⟩
  obtain ⟨hpos, hle⟩ :=
    weightedEntropy_le_log_weight (K_walk_isProbVec G w hw hx hComm huv j) hw hsupp
  have hsum_eq : ∑ y ∈ Finset.univ.filter (G.Adj u), w y = nbhdWeight G w u :=
    wSum_nbhd_eq_nbhdWeight G w u
  rw [hsum_eq] at hpos hle
  calc weightedEntropy w (K_walk G w u j v)
      ≤ Real.log (nbhdWeight G w u) := hle
    _ ≤ Real.log (Real.exp x) := Real.log_le_log hpos (hNbhd u)
    _ = x := Real.log_exp x

private lemma weightedEntropy_K_walk_good_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v)
    (hgood : u ∉ B_set G w x v (Nat.ceil x)) :
    weightedEntropy w (K_walk G w u (Nat.ceil x) v) ≤
      Real.log 2 + 8 * Real.log x + ((Nat.ceil x : ℕ) : ℝ) / x ^ (3 : ℕ) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set α := {y : V // G.Adj u y}
  let w' : α → ℝ := fun y => w y.1
  let a' : α → ℝ := fun y => K_walk G w u R v y.1
  let D' : Finset α := Finset.univ.filter (fun y : α => y.1 ∈ S_set G w x v R)
  have hsum_sub_filter : ∀ (f : V → ℝ),
      ∑ y : α, f y.1 = ∑ y ∈ Finset.univ.filter (G.Adj u), f y := fun f =>
    Finset.sum_bij (fun (y : α) _ => y.1)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_sub : ∀ (f : V → ℝ), (∀ y, ¬ G.Adj u y → f y = 0) →
      ∑ y : α, f y.1 = ∑ y : V, f y := fun f hf => by
    rw [hsum_sub_filter]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj u) f]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y => ¬ G.Adj u y), f y = 0 :=
      Finset.sum_eq_zero fun y hy => hf y (Finset.mem_filter.mp hy).2
    linarith
  have ha' : IsProbVec a' := by
    refine ⟨fun y => K_walk_nonneg G w hw u R v y.1, ?_⟩
    have h1 := hsum_sub (K_walk G w u R v) fun y hy => K_walk_eq_zero_of_not_adj_right G w hy R v
    rw [h1]
    exact (K_walk_isProbVec G w hw hxpos hComm huv R).2
  have hent_eq : weightedEntropy w' a' = weightedEntropy w (K_walk G w u R v) := by
    unfold weightedEntropy
    exact hsum_sub (fun y => K_walk G w u R v y * Real.log (w y / K_walk G w u R v y))
      fun y hy => by rw [K_walk_eq_zero_of_not_adj_right G w hy R v, zero_mul]
  have hWAll : ∑ y : α, w' y ≤ Real.exp x := by
    have h1 : ∑ y : α, w' y = nbhdWeight G w u := by
      change ∑ y : α, w y.1 = nbhdWeight G w u
      rw [hsum_sub_filter, ← wSum_nbhd_eq_nbhdWeight]
      rfl
    rw [h1]
    exact hNbhd u
  have hWD : ∑ y ∈ D', w' y ≤ x ^ (8 : ℕ) := by
    have h1 : ∑ y ∈ D', w' y = wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R) := by
      dsimp only [D', w']
      rw [Finset.sum_filter]
      have hsub :
          ∑ y : α, (if y.1 ∈ S_set G w x v R then w y.1 else 0) =
            ∑ y ∈ Finset.univ.filter (G.Adj u), if y ∈ S_set G w x v R then w y else 0 :=
        hsum_sub_filter (fun y => if y ∈ S_set G w x v R then w y else 0)
      rw [hsub, ← Finset.sum_filter]
      unfold wSum
      congr 1
    rw [h1]
    rw [mem_B_set] at hgood
    push Not at hgood
    exact hgood huv.symm
  have hδ_le : ∑ y ∈ D'ᶜ, a' y ≤ (R : ℝ) / x ^ (4 : ℕ) := by
    have h1 :
        ∑ y ∈ D'ᶜ, a' y =
          ∑ y : V, if y ∉ S_set G w x v R then K_walk G w u R v y else 0 := by
      have hc : D'ᶜ = Finset.univ.filter (fun y : α => y.1 ∉ S_set G w x v R) := by
        ext y; simp [D']
      rw [hc, Finset.sum_filter]
      exact hsum_sub (fun y => if y ∉ S_set G w x v R then K_walk G w u R v y else 0)
        fun y hy => by
          rw [K_walk_eq_zero_of_not_adj_right G w hy R v]
          simp
    rw [h1]
    exact K_walk_escape_mass_le G w hw hxpos hNbhd hComm u v R
  have hsplit := weightedEntropy_split_le ha' (fun y => hw y.1)
    (pow_pos hxpos 8) (Real.exp_pos x) hWD hWAll
  rw [hent_eq, Real.log_pow, Real.log_exp] at hsplit
  set δ := ∑ y ∈ D'ᶜ, a' y
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun y _ => ha'.1 y
  have hlogx_nn : 0 ≤ Real.log x := by linarith [three_le_log_of_ge_32 hx]
  have hterm1 : (1 - δ) * ((8 : ℕ) * Real.log x) ≤ 8 * Real.log x := by
    push_cast
    nlinarith
  have hterm2 : δ * x ≤ (R : ℝ) / x ^ (3 : ℕ) := by
    calc δ * x ≤ ((R : ℝ) / x ^ (4 : ℕ)) * x := mul_le_mul_of_nonneg_right hδ_le hxpos.le
      _ = (R : ℝ) / x ^ (3 : ℕ) := by
          have hx_ne : x ≠ 0 := hxpos.ne'
          field_simp
  linarith

theorem avgWalkEntropy_le_A_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    avgWalkEntropy G w (Nat.ceil x) ≤ A_const C * Real.log x := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  set R := Nat.ceil x
  set c0 := Real.log 2 + 8 * Real.log x + (R : ℝ) / x ^ (3 : ℕ)
  have hc0_nn : 0 ≤ c0 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogx : 0 ≤ Real.log x := by linarith [three_le_log_of_ge_32 hx]
    have hR : 0 ≤ (R : ℝ) / x ^ (3 : ℕ) := div_nonneg (Nat.cast_nonneg R) (pow_nonneg hxpos.le 3)
    linarith
  have hpt : ∀ u v : V, G.Adj u v →
      weightedEntropy w (K_walk G w u R v) ≤
        c0 + (if u ∈ B_set G w x v R then x else 0) := fun u v huv => by
    by_cases hbad : u ∈ B_set G w x v R
    · rw [ite_eq_left hbad]
      have := weightedEntropy_K_walk_le_x G w hw hxpos hNbhd hComm huv R
      linarith
    · rw [ite_eq_right hbad, add_zero]
      exact weightedEntropy_K_walk_good_le G w hw hx hNbhd hComm huv hbad
  have hsum_le :
      (∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u R v)
          else 0) ≤
        c0 * (6 * triMass G w) +
          x * ∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0 := by
    have h1 :
        (∑ u : V, ∑ v : V,
            if G.Adj u v then
              w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u R v)
            else 0) ≤
          ∑ u : V, ∑ v : V,
            ((if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
              (if G.Adj u v ∧ u ∈ B_set G w x v R then
                w u * w v * commonWeight G w u v * x else 0)) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
          mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
        have hmul := mul_le_mul_of_nonneg_left (hpt u v huv) hwt_nn
        by_cases hbad : u ∈ B_set G w x v R
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left ⟨huv, hbad⟩]
          rw [ite_eq_left hbad] at hmul
          linarith
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_right (fun h => hbad h.2), add_zero]
          rw [ite_eq_right hbad, add_zero] at hmul
          exact hmul
      · simp [huv]
    have hsplit :
        (∑ u : V, ∑ v : V,
            ((if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
              (if G.Adj u v ∧ u ∈ B_set G w x v R then
                w u * w v * commonWeight G w u v * x else 0))) =
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ B_set G w x v R then
            w u * w v * commonWeight G w u v * x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
    have hpart1 :
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) =
          c0 * (6 * triMass G w) := by
      have h6T :
          6 * triMass G w =
            ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
        have := sum_edge_commonWeight_eq G w
        linarith
      rw [h6T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hpart2 :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ B_set G w x v R then
            w u * w v * commonWeight G w u v * x else 0) =
          x * ∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    linarith
  have hbad_sum :
      (∑ v : V, w v *
          ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0) ≤
        (E_const C / x ^ (4 : ℕ)) * (6 * triMass G w) := by
    calc (∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0)
        ≤ ∑ v : V, w v * ((E_const C / x ^ (4 : ℕ)) * nbhdTriSum G w v) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left
              (bad_center_mass_le G w hw hC hx hCM hNbhd hComm v) (hw v).le
      _ = (E_const C / x ^ (4 : ℕ)) * ∑ v : V, w v * nbhdTriSum G w v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = (E_const C / x ^ (4 : ℕ)) * (6 * triMass G w) := by rw [sum_nbhdTriSum_eq G w]
  have havg_le : avgWalkEntropy G w R ≤ c0 + E_const C / x ^ (3 : ℕ) := by
    unfold avgWalkEntropy
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h6Tpos]
    have hmul := mul_le_mul_of_nonneg_left hbad_sum hxpos.le
    have hsimp :
        x * ((E_const C / x ^ (4 : ℕ)) * (6 * triMass G w)) =
          (E_const C / x ^ (3 : ℕ)) * (6 * triMass G w) := by
      have hx_ne : x ≠ 0 := hxpos.ne'
      field_simp
    linarith
  have hlog_ge : 3 ≤ Real.log x := three_le_log_of_ge_32 hx
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
  have hx2 : x ^ (2 : ℕ) ≥ 32 * 32 := by nlinarith
  have hx3 : x ^ (3 : ℕ) ≥ 32 * x ^ (2 : ℕ) := by
    have : x ^ (3 : ℕ) = x * x ^ (2 : ℕ) := by ring
    nlinarith
  have hR_le : (R : ℝ) / x ^ (3 : ℕ) ≤ 1 := by
    have hR_ub : (R : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    rw [div_le_one (pow_pos hxpos 3)]
    nlinarith
  have hE_le : E_const C / x ^ (3 : ℕ) ≤ E_const C * Real.log x := by
    have hE_nn : 0 ≤ E_const C := by unfold E_const; nlinarith
    have hinv : 1 / x ^ (3 : ℕ) ≤ Real.log x := by
      have h1 : 1 / x ^ (3 : ℕ) ≤ 1 := by
        rw [div_le_one (pow_pos hxpos 3)]
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hinv hE_nn
    simpa [div_eq_mul_inv] using this
  have hfinal : c0 + E_const C / x ^ (3 : ℕ) ≤ A_const C * Real.log x := by
    unfold A_const
    dsimp only [c0]
    linarith
  exact havg_le.trans hfinal

/-! ### Part 6: Ordered-Triangle TV Bound and Lemma 4.1 (`exists_smooth_walk_index`) -/

private lemma avgTriTV_le_two_mul_avgQTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    avgTriTV G w j ≤
      2 * ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have hinner : ∀ u v : V,
      (∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
        else 0) ≤
      2 * ∑ z : V, if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0 := fun u v => by
    by_cases huv : G.Adj u v
    · have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v huv)
      have hP_weight : ∀ z : V,
          (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) =
            w u * w v * commonWeight G w u v * P_step G w u v z := fun z => by
        unfold P_step
        by_cases hvz : G.Adj v z <;> by_cases huz : G.Adj u z
        · simp only [huv, hvz, huz, and_self, ↓reduceIte]
          have hcne : commonWeight G w u v ≠ 0 := hcpos.ne'
          field_simp
        · simp [huv, hvz, huz]
        · simp [huv, hvz, huz]
        · simp [huv, hvz, huz]
      have htri :
          (∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
            else 0) ≤
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) +
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have hwt_eq :
            (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
              else 0) =
            w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u j z) := by
          have := hP_weight z
          by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
          · rw [ite_eq_left h] at this ⊢
            rw [← this]
          · rw [ite_eq_right h] at this ⊢
            rw [← this, zero_mul]
        rw [hwt_eq, ← mul_add]
        have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v * P_step G w u v z :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (hw u).le (hw v).le) hcpos.le)
            (P_step_nonneg G w hw u v z)
        have hd := tvDist_triangle (K_walk G w u j v) (K_walk G w u (j + 1) v) (K_walk G w u j z)
        rw [tvDist_comm (K_walk G w u (j + 1) v) (K_walk G w u j z)] at hd
        exact mul_le_mul_of_nonneg_left hd hwt_nn
      have hfirst :
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) =
          ∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v) := by
        have hl :
            (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
                tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) =
              w u * w v * commonWeight G w u v * (∑ z : V, P_step G w u v z) *
                tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hl, (P_step_isProbVec G w hw hx hComm huv).2, mul_one]
        have hr :
            (∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
                tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
              ∑ z : V, if v = z then
                w u * w v * commonWeight G w u v *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0 :=
          Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hr]
        simp
      have hcombine :
          (∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) +
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
          2 * ∑ z : V, if G.Adj u v then
              w u * w v * commonWeight G w u v * Q_step G w u v z *
                tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
            else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Q_step, ite_eq_left huv]
        split_ifs <;> ring
      linarith
    · simp [huv]
  unfold avgTriTV
  calc (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
          (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
          else 0)
      ≤ (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
          (2 * ∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
          else 0) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hinner u v)
          (by positivity)
    _ = 2 * ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
          else 0) := by
        have hpull :
            (∑ u : V, ∑ v : V, 2 * ∑ z : V, if G.Adj u v then
                w u * w v * commonWeight G w u v * Q_step G w u v z *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0) =
            2 * ∑ u : V, ∑ v : V, ∑ z : V, if G.Adj u v then
                w u * w v * commonWeight G w u v * Q_step G w u v z *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
        rw [hpull]
        ring

private lemma avgQTV_le_sqrt_entropy_inc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v then
        w u * w v * commonWeight G w u v * Q_step G w u v z *
          tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
      else 0) ≤
    Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  let μQ : V × V × V → ℝ := fun t =>
    (1 / (6 * triMass G w)) *
      (if G.Adj t.1 t.2.1 then
        w t.1 * w t.2.1 * commonWeight G w t.1 t.2.1 * Q_step G w t.1 t.2.1 t.2.2
      else 0)
  let d : V × V × V → ℝ := fun t =>
    tvDist (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)
  have hμQ_nn : ∀ t : V × V × V, 0 ≤ μQ t := fun t => by
    dsimp only [μQ]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (hw t.1).le (hw t.2.1).le) (commonWeight_nonneg G w hw t.1 t.2.1))
        (Q_step_nonneg G w hw t.1 t.2.1 t.2.2)
    · exact le_rfl
  have hμQ_sum : ∑ t : V × V × V, μQ t = 1 := by
    simp only [μQ, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ u v : V,
        (∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z else 0) =
          if G.Adj u v then w u * w v * commonWeight G w u v else 0 := fun u v => by
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, ← Finset.mul_sum, (Q_step_isProbVec G w hw hx hComm huv).2,
          mul_one]
      · simp [huv]
    have hsum :
        (∑ u : V, ∑ v : V, ∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z else 0) = 6 * triMass G w := by
      simp_rw [hinner]
      have := sum_edge_commonWeight_eq G w
      linarith
    rw [hsum]
    field_simp
  have hlhs_eq :
      ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0) = ∑ t : V × V × V, μQ t * d t := by
    simp only [μQ, d, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hrhs_eq :
      avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j =
        ∑ t : V × V × V, μQ t * klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
    rw [avgWalkEntropy_sub_eq_avgKL G w hw hx hComm j]
    simp only [μQ, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun t : V × V × V => Real.sqrt (μQ t))
    (fun t : V × V × V => Real.sqrt (μQ t) * d t)
  have hleft_cs :
      ∑ t : V × V × V, Real.sqrt (μQ t) * (Real.sqrt (μQ t) * d t) =
        ∑ t : V × V × V, μQ t * d t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hμQ_nn t)]
  have hsq1 : ∑ t : V × V × V, Real.sqrt (μQ t) ^ (2 : ℕ) = 1 := by
    calc ∑ t : V × V × V, Real.sqrt (μQ t) ^ (2 : ℕ)
        = ∑ t : V × V × V, μQ t := Finset.sum_congr rfl fun t _ => Real.sq_sqrt (hμQ_nn t)
      _ = 1 := hμQ_sum
  have hsq2 :
      ∑ t : V × V × V, (Real.sqrt (μQ t) * d t) ^ (2 : ℕ) ≤
        ∑ t : V × V × V, μQ t * klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμQ_nn t)]
    rcases (hμQ_nn t).eq_or_lt with hμ0 | hμpos
    · rw [← hμ0]; simp
    · have huv : G.Adj t.1 t.2.1 := by
        by_contra h
        simp [μQ, h] at hμpos
      have hqpos : 0 < Q_step G w t.1 t.2.1 t.2.2 := by
        by_contra h
        push Not at h
        have hq0 : Q_step G w t.1 t.2.1 t.2.2 = 0 :=
          le_antisymm h (Q_step_nonneg G w hw t.1 t.2.1 t.2.2)
        simp [μQ, huv, hq0] at hμpos
      have huz : G.Adj t.1 t.2.2 := by
        by_contra h
        rw [Q_step_eq_zero_of_not_adj_right G w h t.2.1] at hqpos
        exact lt_irrefl 0 hqpos
      have hp_z := K_walk_isProbVec G w hw hx hComm huz j
      have hp_v := K_walk_isProbVec G w hw hx hComm huv (j + 1)
      have hab : ∀ y, 0 < K_walk G w t.1 j t.2.2 y → 0 < K_walk G w t.1 (j + 1) t.2.1 y :=
        fun y hy => K_walk_succ_pos_of_pos G w hw hqpos hy
      have htv_le : d t ≤ Real.sqrt (klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)) :=
        tvDist_le_sqrt_klDiv hp_z hp_v hab
      have hkl_nn : 0 ≤ klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) :=
        klDiv_nonneg hp_z hp_v hab
      have hd_sq : d t ^ (2 : ℕ) ≤ klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
        calc d t ^ (2 : ℕ)
            ≤ Real.sqrt (klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (tvDist_nonneg _ _) htv_le 2
          _ = klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) :=
              Real.sq_sqrt hkl_nn
      exact mul_le_mul_of_nonneg_left hd_sq hμpos.le
  rw [hlhs_eq, hrhs_eq]
  rw [hleft_cs, hsq1, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans hsq2)

/-- **Lemma 4.1 (Smoothing the local walks)**: under the cross-mass bound with constant $C \ge 1$,
neighborhood weight bound $w(N_G(u)) \le e^x$, and common-neighbor lower bound
$c_{uv} \ge x^{-1}$ for $x \ge 32$, there exists a walk index $j < \lceil x \rceil$ with
$H_j \le A_C \log x$ and ordered-triangle-averaged total variation distance at most
$B_C \sqrt{(\log x) / x}$. -/
theorem exists_smooth_walk_index
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    ∃ j : ℕ, j < Nat.ceil x ∧
      avgWalkEntropy G w j ≤ A_const C * Real.log x ∧
      avgTriTV G w j ≤ B_const C * Real.sqrt (Real.log x / x) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  have hR_ge_x : x ≤ (R : ℝ) := Nat.le_ceil x
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le hxpos hR_ge_x
    exact Nat.cast_pos.mp this
  have htele :
      ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) =
        avgWalkEntropy G w R - avgWalkEntropy G w 0 :=
    Finset.sum_range_sub (avgWalkEntropy G w) R
  have hHR := avgWalkEntropy_le_A_const G w hw hC hx hCM hEdge hNbhd hComm
  have hH0 := avgWalkEntropy_ge_neg_log G w hw hxpos hEdge hComm 0
  have hsum_le :
      ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
        (A_const C + 1) * Real.log x := by
    linarith
  have hex :
      ∃ j ∈ Finset.range R,
        (R : ℝ) * (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          (A_const C + 1) * Real.log x := by
    by_contra h
    push Not at h
    have hgt :
        ∑ _j ∈ Finset.range R, ((A_const C + 1) * Real.log x / (R : ℝ)) <
          ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hR_pos.ne') fun j hj => ?_
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hR_pos)]
      have := h j hj
      linarith
    have hconst :
        ∑ _j ∈ Finset.range R, ((A_const C + 1) * Real.log x / (R : ℝ)) =
          (A_const C + 1) * Real.log x := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR_pos).ne'
      field_simp
    linarith
  obtain ⟨j, hj_mem, hj_bound⟩ := hex
  have hj_lt : j < R := Finset.mem_range.mp hj_mem
  have hinc_nn : 0 ≤ avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j := by
    linarith [avgWalkEntropy_mono G w hw hxpos hEdge hComm j]
  have hinc_le :
      avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j ≤
        (A_const C + 1) * (Real.log x / x) := by
    have hxmul :
        x * (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          (A_const C + 1) * Real.log x :=
      (mul_le_mul_of_nonneg_right hR_ge_x hinc_nn).trans hj_bound
    rw [mul_div_assoc', le_div_iff₀ hxpos]
    linarith
  have hHj_le : avgWalkEntropy G w j ≤ A_const C * Real.log x :=
    (avgWalkEntropy_mono_le G w hw hxpos hEdge hComm hj_lt.le).trans hHR
  have hTV_le : avgTriTV G w j ≤ B_const C * Real.sqrt (Real.log x / x) := by
    have h1 := avgTriTV_le_two_mul_avgQTV G w hw hxpos hEdge hComm j
    have h2 := avgQTV_le_sqrt_entropy_inc G w hw hxpos hEdge hComm j
    have hA_nn : 0 ≤ A_const C + 1 := by
      unfold A_const E_const
      nlinarith
    have h3 :
        Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          Real.sqrt (A_const C + 1) * Real.sqrt (Real.log x / x) := by
      calc Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j)
          ≤ Real.sqrt ((A_const C + 1) * (Real.log x / x)) := Real.sqrt_le_sqrt hinc_le
        _ = Real.sqrt (A_const C + 1) * Real.sqrt (Real.log x / x) := Real.sqrt_mul hA_nn _
    unfold B_const
    linarith
  exact ⟨j, hj_lt, hHj_le, hTV_le⟩

end Erdos620.AEKS
