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
public import Erdos995.Defs

/-!
# Explicit Recursive Stage Parameters for Erdős Problem 995 Construction

This file defines the explicit recursive stage parameters `lam`, `C_stage`, `B_stage`,
`T_stage`, `ℓ_rec`, `P_step`, `P_at`, `N_star_stage`, `L_stage`, `d_stage`, `D_stage`,
the recursive stage state tuple `(P₀, m_last, V_max, Ω)`, and the trial exponent sequence `m`
with its exponential sequence `n j = 2 ^ (m j)`.

It proves:
- `m_strictMono : StrictMono m` and `n_lacunary : IsLacunary n`
- `B_stage_ge_sqrt_log_log`
- `P_le_ell` and `N_le_ell`
-/


@[expose] public section

namespace Ws50Params

/-- Stage-dependent density parameter $\lambda_k = 2^{-(k+2)}$. -/
noncomputable def lam (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))

/-- Stage constant $C_k(P_0) = (1 + P_0) + 600 (k + 2) 2^{k+2}$. -/
def C_stage (k P₀ : ℕ) : ℕ := (1 + P₀) + 600 * (k + 2) * 2 ^ (k + 2)

/-- Stage bound $B_k(P_0) = 100 + C_k(P_0) + 16 (k + 2)^2$. -/
def B_stage (k P₀ : ℕ) : ℕ := 100 + C_stage k P₀ + 16 * (k + 2) ^ 2

/-- Number of blocks in stage $k$: $T_k(P_0) = 150 (k + 2) 2^{k+2} B_k(P_0)^2$. -/
def T_stage (k P₀ : ℕ) : ℕ := 150 * (k + 2) * 2 ^ (k + 2) * (B_stage k P₀) ^ 2

/-- Block length function $\ell(P) = 20 (P + 1)$. -/
def ℓ_rec (P : ℕ) : ℕ := 20 * (P + 1)

/-- Single-block step $P \mapsto P + \ell(P)$. -/
def P_step (P : ℕ) : ℕ := P + ℓ_rec P

/-- Exponent count after $t$ blocks starting from $P_0$. -/
def P_at (P₀ t : ℕ) : ℕ := Nat.iterate P_step t P₀

/-- Total exponent count after stage $k$: $N^*_k(P_0) = P_{\mathrm{at}}(P_0, T_k(P_0))$. -/
def N_star_stage (k P₀ : ℕ) : ℕ := P_at P₀ (T_stage k P₀)

/-- Stage length bound $L_k(P_0) = 8 \ell(P_{\mathrm{at}}(P_0, T_k(P_0) - 1))$. -/
def L_stage (k P₀ : ℕ) : ℕ := 8 * ℓ_rec (P_at P₀ (T_stage k P₀ - 1))

/-- Bit-width parameter $d_k(P_0) = \lceil \log_2(64 B_k^2 L_k 2^{k+2}) \rceil$. -/
def d_stage (k P₀ : ℕ) : ℕ := Nat.clog 2 (64 * (B_stage k P₀) ^ 2 * L_stage k P₀ * 2 ^ (k + 2))

/-- Exponent step $D_k(P_0) = d_k(P_0) + 2$. -/
def D_stage (k P₀ : ℕ) : ℕ := d_stage k P₀ + 2

/-! ### Basic arithmetic lemmas for stage parameters -/

lemma P_le_ell (P : ℕ) : P ≤ ℓ_rec P / 20 := by
  unfold ℓ_rec
  omega

lemma N_le_ell (P : ℕ) : P + ℓ_rec P ≤ 21 * ℓ_rec P / 20 := by
  unfold ℓ_rec
  omega

lemma P_step_add_one (P : ℕ) : P_step P + 1 = 21 * (P + 1) := by
  unfold P_step ℓ_rec
  omega

lemma P_at_zero (P₀ : ℕ) : P_at P₀ 0 = P₀ := rfl

lemma P_at_succ (P₀ t : ℕ) : P_at P₀ (t + 1) = P_step (P_at P₀ t) :=
  Function.iterate_succ_apply' P_step t P₀

lemma P_at_add_one (P₀ t : ℕ) : P_at P₀ t + 1 = 21 ^ t * (P₀ + 1) := by
  induction t with
  | zero => simp [P_at_zero]
  | succ t ih =>
    rw [P_at_succ, P_step_add_one, ih]
    ring

lemma P_at_mono (P₀ : ℕ) : Monotone (P_at P₀) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [P_at_succ]
  unfold P_step
  omega

lemma P_at_strictMono (P₀ : ℕ) : StrictMono (P_at P₀) := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  rw [P_at_succ]
  unfold P_step ℓ_rec
  omega

lemma P_at_ge_self (P₀ t : ℕ) : P₀ ≤ P_at P₀ t :=
  P_at_mono P₀ (Nat.zero_le t)

lemma B_stage_ge_100 (k P₀ : ℕ) : 100 ≤ B_stage k P₀ := by
  unfold B_stage
  omega

lemma T_stage_pos (k P₀ : ℕ) : 1 ≤ T_stage k P₀ := by
  unfold T_stage
  have hB : 1 ≤ B_stage k P₀ := le_trans (by decide) (B_stage_ge_100 k P₀)
  have h1 : 1 ≤ (k + 2) * 2 ^ (k + 2) :=
    Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
  have h2 : 1 ≤ (B_stage k P₀) ^ 2 := Nat.one_le_pow _ _ hB
  nlinarith

lemma D_stage_ge_two (k P₀ : ℕ) : 2 ≤ D_stage k P₀ := by
  unfold D_stage
  omega

lemma N_star_stage_ge_21 (k P₀ : ℕ) : 21 ≤ N_star_stage k P₀ := by
  unfold N_star_stage
  have hT2 : 2 ≤ T_stage k P₀ := by
    unfold T_stage
    have hB : 100 ≤ B_stage k P₀ := B_stage_ge_100 k P₀
    have h1 : 1 ≤ (k + 2) * 2 ^ (k + 2) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have h2 : 100 ^ 2 ≤ (B_stage k P₀) ^ 2 := Nat.pow_le_pow_left hB 2
    nlinarith
  have h3 : P_at P₀ 2 ≤ P_at P₀ (T_stage k P₀) := P_at_mono P₀ hT2
  have h4 : P_at P₀ 2 + 1 = 21 ^ 2 * (P₀ + 1) := P_at_add_one P₀ 2
  omega

/-! ### Recursive stage state tuple `(P₀, m_last, V_max, Ω)` -/

/-- State carried across stages: `(P₀, m_last, V_max, Ω)`. -/
structure StageState where
  /-- Number of exponents before the stage. -/
  P₀ : ℕ
  /-- Largest exponent placed before the stage. -/
  m_last : ℕ
  /-- Upper bound on $2^{m}$ at the start of the stage. -/
  V_max : ℕ
  /-- Cumulative block count before the stage. -/
  Ω : ℕ
  deriving Repr, Inhabited

/-- Recursive stage tuple in `k : ℕ`. -/
def stageState : ℕ → StageState
  | 0 => ⟨0, 0, 1, 0⟩
  | k + 1 =>
    let s := stageState k
    let P₀' := N_star_stage k s.P₀
    let m_last' := s.m_last + T_stage k s.P₀ * (L_stage k s.P₀ + 2) * D_stage k s.P₀
    ⟨P₀', m_last', 2 ^ m_last', s.Ω + T_stage k s.P₀⟩

lemma stageState_P₀_zero : (stageState 0).P₀ = 0 := rfl

lemma stageState_P₀_succ (k : ℕ) :
    (stageState (k + 1)).P₀ = N_star_stage k (stageState k).P₀ := rfl

lemma stageState_m_last_succ (k : ℕ) :
    (stageState (k + 1)).m_last =
      (stageState k).m_last +
        T_stage k (stageState k).P₀ * (L_stage k (stageState k).P₀ + 2) *
          D_stage k (stageState k).P₀ := rfl

lemma stageState_P₀_strictMono : StrictMono (fun k => (stageState k).P₀) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [stageState_P₀_succ]
  unfold N_star_stage
  have hT : 0 < T_stage k (stageState k).P₀ := T_stage_pos k (stageState k).P₀
  simpa [P_at_zero] using P_at_strictMono (stageState k).P₀ hT

lemma stageState_P₀_ge (k : ℕ) : k ≤ (stageState k).P₀ := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (stageState k).P₀ < (stageState (k + 1)).P₀ :=
      stageState_P₀_strictMono (Nat.lt_succ_self k)
    omega

/-- Base exponent $M_{k, t}$ at the start of block $t$ in stage $k$. -/
def M_at (k t : ℕ) : ℕ :=
  (stageState k).m_last + t * (L_stage k (stageState k).P₀ + 2) * D_stage k (stageState k).P₀

/-- Trial exponent $M_{k, t} + r \cdot D_k$ for block $t$ and offset $r$. -/
def trial_exp (k t r : ℕ) : ℕ :=
  M_at k t + r * D_stage k (stageState k).P₀

/-! ### Indexing the sequence `m : ℕ → ℕ` and `n : ℕ → ℕ` -/

lemma exists_stage_gt (j : ℕ) : ∃ k, j < (stageState (k + 1)).P₀ :=
  ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (stageState_P₀_ge (j + 1))⟩

/-- Stage index `k` such that `(stageState k).P₀ ≤ j < (stageState (k + 1)).P₀`. -/
noncomputable def stageOf (j : ℕ) : ℕ := Nat.find (exists_stage_gt j)

lemma lt_stageOf_succ_P₀ (j : ℕ) : j < (stageState (stageOf j + 1)).P₀ :=
  Nat.find_spec (exists_stage_gt j)

lemma stageOf_P₀_le (j : ℕ) : (stageState (stageOf j)).P₀ ≤ j := by
  cases h : stageOf j with
  | zero => simp [stageState_P₀_zero]
  | succ k =>
    have hk : k < Nat.find (exists_stage_gt j) := by
      change k < stageOf j
      rw [h]
      exact Nat.lt_succ_self k
    have hmin := Nat.find_min (exists_stage_gt j) hk
    exact Nat.le_of_not_lt hmin

lemma stageOf_eq_iff (j k : ℕ) :
    stageOf j = k ↔ (stageState k).P₀ ≤ j ∧ j < (stageState (k + 1)).P₀ := by
  constructor
  · rintro rfl
    exact ⟨stageOf_P₀_le j, lt_stageOf_succ_P₀ j⟩
  · rintro ⟨hlo, hhi⟩
    have hle : stageOf j ≤ k := Nat.find_min' (exists_stage_gt j) hhi
    have hge : k ≤ stageOf j := by
      by_contra hlt
      have hlt' : stageOf j + 1 ≤ k := Nat.lt_of_not_ge hlt
      have hmono : (stageState (stageOf j + 1)).P₀ ≤ (stageState k).P₀ :=
        stageState_P₀_strictMono.monotone hlt'
      exact absurd (lt_of_lt_of_le (lt_stageOf_succ_P₀ j) (le_trans hmono hlo)) (lt_irrefl j)
    exact le_antisymm hle hge

lemma exists_block_gt (j : ℕ) :
    ∃ t, j < P_at (stageState (stageOf j)).P₀ (t + 1) := by
  refine ⟨T_stage (stageOf j) (stageState (stageOf j)).P₀, ?_⟩
  have hlt := lt_stageOf_succ_P₀ j
  rw [stageState_P₀_succ] at hlt
  unfold N_star_stage at hlt
  exact lt_of_lt_of_le hlt (P_at_mono _ (Nat.le_succ _))

/-- Block index `t` within stage `stageOf j` containing index `j`. -/
noncomputable def blockOf (j : ℕ) : ℕ := Nat.find (exists_block_gt j)

/-- Offset `r` within block `blockOf j` (`1 ≤ r ≤ ℓ_rec (P_at P₀ t)`). -/
noncomputable def offsetOf (j : ℕ) : ℕ :=
  j - P_at (stageState (stageOf j)).P₀ (blockOf j) + 1

lemma lt_P_at_blockOf_succ (j : ℕ) :
    j < P_at (stageState (stageOf j)).P₀ (blockOf j + 1) :=
  Nat.find_spec (exists_block_gt j)

lemma P_at_blockOf_le (j : ℕ) :
    P_at (stageState (stageOf j)).P₀ (blockOf j) ≤ j := by
  cases h : blockOf j with
  | zero => simpa [P_at_zero] using stageOf_P₀_le j
  | succ t =>
    have ht : t < Nat.find (exists_block_gt j) := by
      change t < blockOf j
      rw [h]
      exact Nat.lt_succ_self t
    have hmin := Nat.find_min (exists_block_gt j) ht
    exact Nat.le_of_not_lt hmin

lemma offsetOf_ge_one (j : ℕ) : 1 ≤ offsetOf j := by
  unfold offsetOf
  omega

lemma offsetOf_le_ell (j : ℕ) :
    offsetOf j ≤ ℓ_rec (P_at (stageState (stageOf j)).P₀ (blockOf j)) := by
  unfold offsetOf
  have hlt := lt_P_at_blockOf_succ j
  rw [P_at_succ] at hlt
  unfold P_step at hlt
  have hle := P_at_blockOf_le j
  omega

/-- The sequence `m : ℕ → ℕ` of all trial exponents `M_{k, t} + r * D_k`. -/
noncomputable def m (j : ℕ) : ℕ :=
  trial_exp (stageOf j) (blockOf j) (offsetOf j)

/-- The lacunary sequence `n j = 2 ^ (m j)`. -/
noncomputable def n (j : ℕ) : ℕ := 2 ^ (m j)

lemma blockOf_lt_T_stage (j : ℕ) :
    blockOf j < T_stage (stageOf j) (stageState (stageOf j)).P₀ := by
  by_contra hge
  have hle : T_stage (stageOf j) (stageState (stageOf j)).P₀ ≤ blockOf j := Nat.le_of_not_lt hge
  have h1 : N_star_stage (stageOf j) (stageState (stageOf j)).P₀ ≤
      P_at (stageState (stageOf j)).P₀ (blockOf j) :=
    P_at_mono _ hle
  have h2 : P_at (stageState (stageOf j)).P₀ (blockOf j) ≤ j := P_at_blockOf_le j
  have h3 : j < N_star_stage (stageOf j) (stageState (stageOf j)).P₀ := by
    simpa [stageState_P₀_succ] using lt_stageOf_succ_P₀ j
  omega

lemma ℓ_rec_le_L_stage (k t : ℕ) (ht : t < T_stage k (stageState k).P₀) :
    ℓ_rec (P_at (stageState k).P₀ t) ≤ L_stage k (stageState k).P₀ := by
  unfold L_stage
  have h1 : P_at (stageState k).P₀ t ≤ P_at (stageState k).P₀ (T_stage k (stageState k).P₀ - 1) :=
    P_at_mono _ (by omega)
  unfold ℓ_rec
  omega

lemma blockOf_eq_iff (j t : ℕ) :
    blockOf j = t ↔
      P_at (stageState (stageOf j)).P₀ t ≤ j ∧
        j < P_at (stageState (stageOf j)).P₀ (t + 1) := by
  constructor
  · rintro rfl
    exact ⟨P_at_blockOf_le j, lt_P_at_blockOf_succ j⟩
  · rintro ⟨hlo, hhi⟩
    have hle : blockOf j ≤ t := Nat.find_min' (exists_block_gt j) hhi
    have hge : t ≤ blockOf j := by
      by_contra hlt
      have hlt' : blockOf j + 1 ≤ t := Nat.lt_of_not_ge hlt
      have hmono : P_at (stageState (stageOf j)).P₀ (blockOf j + 1) ≤
          P_at (stageState (stageOf j)).P₀ t :=
        P_at_mono _ hlt'
      exact absurd (lt_of_lt_of_le (lt_P_at_blockOf_succ j) (le_trans hmono hlo)) (lt_irrefl j)
    exact le_antisymm hle hge

lemma m_step_ge_two (j : ℕ) : m j + 2 ≤ m (j + 1) := by
  unfold m trial_exp
  set k := stageOf j
  have hk_lo : (stageState k).P₀ ≤ j := stageOf_P₀_le j
  have hk_hi : j < (stageState (k + 1)).P₀ := lt_stageOf_succ_P₀ j
  set t := blockOf j
  have ht_lt : t < T_stage k (stageState k).P₀ := blockOf_lt_T_stage j
  have hr_le : offsetOf j ≤ L_stage k (stageState k).P₀ :=
    le_trans (offsetOf_le_ell j) (ℓ_rec_le_L_stage k t ht_lt)
  have hD : 2 ≤ D_stage k (stageState k).P₀ := D_stage_ge_two k _
  have ht_lo : P_at (stageState k).P₀ t ≤ j := P_at_blockOf_le j
  have ht_hi : j < P_at (stageState k).P₀ (t + 1) := lt_P_at_blockOf_succ j
  by_cases hsame_block : j + 1 < P_at (stageState k).P₀ (t + 1)
  · have hsame_stage : j + 1 < (stageState (k + 1)).P₀ := by
      have hle : P_at (stageState k).P₀ (t + 1) ≤ N_star_stage k (stageState k).P₀ :=
        P_at_mono _ (by omega)
      rw [stageState_P₀_succ]
      omega
    have hk1 : stageOf (j + 1) = k :=
      (stageOf_eq_iff (j + 1) k).2 ⟨Nat.le_succ_of_le hk_lo, hsame_stage⟩
    have ht1 : blockOf (j + 1) = t := by
      rw [blockOf_eq_iff, hk1]
      exact ⟨Nat.le_succ_of_le ht_lo, hsame_block⟩
    have hr1 : offsetOf (j + 1) = offsetOf j + 1 := by
      change j + 1 - P_at (stageState (stageOf (j + 1))).P₀ (blockOf (j + 1)) + 1 =
        (j - P_at (stageState (stageOf j)).P₀ (blockOf j) + 1) + 1
      rw [hk1, ht1]
      change j + 1 - P_at (stageState k).P₀ t + 1 = (j - P_at (stageState k).P₀ t + 1) + 1
      omega
    rw [hk1, ht1, hr1]
    nlinarith
  · have heq_block : j + 1 = P_at (stageState k).P₀ (t + 1) := by omega
    by_cases hsame_stage : j + 1 < (stageState (k + 1)).P₀
    · have hk1 : stageOf (j + 1) = k :=
        (stageOf_eq_iff (j + 1) k).2 ⟨Nat.le_succ_of_le hk_lo, hsame_stage⟩
      have ht1 : blockOf (j + 1) = t + 1 := by
        rw [blockOf_eq_iff, hk1, heq_block]
        exact ⟨le_rfl, P_at_strictMono _ (Nat.lt_succ_self (t + 1))⟩
      have hr1 : offsetOf (j + 1) = 1 := by
        unfold offsetOf
        rw [hk1, ht1, heq_block, Nat.sub_self]
      rw [hk1, ht1, hr1]
      unfold M_at
      nlinarith
    · have heq_stage : j + 1 = (stageState (k + 1)).P₀ := by omega
      have hk1 : stageOf (j + 1) = k + 1 := by
        have hlt_next : j + 1 < (stageState (k + 2)).P₀ := by
          have hmono : (stageState (k + 1)).P₀ < (stageState (k + 2)).P₀ :=
            stageState_P₀_strictMono (Nat.lt_succ_self (k + 1))
          omega
        exact (stageOf_eq_iff (j + 1) (k + 1)).2 ⟨heq_stage.ge, hlt_next⟩
      have ht1 : blockOf (j + 1) = 0 := by
        rw [blockOf_eq_iff, hk1, heq_stage, P_at_zero]
        exact ⟨le_rfl, by rw [← P_at_zero (stageState (k + 1)).P₀]; exact P_at_strictMono _ (Nat.zero_lt_succ 0)⟩
      have hr1 : offsetOf (j + 1) = 1 := by
        unfold offsetOf
        rw [hk1, ht1, heq_stage, P_at_zero, Nat.sub_self]
      rw [hk1, ht1, hr1]
      unfold M_at
      rw [Nat.zero_mul, Nat.add_zero, stageState_m_last_succ]
      have hD1 : 2 ≤ D_stage (k + 1) (stageState (k + 1)).P₀ := D_stage_ge_two (k + 1) _
      have hT_ge : t + 1 ≤ T_stage k (stageState k).P₀ := by omega
      have hmul_le : (t + 1) * (L_stage k (stageState k).P₀ + 2) * D_stage k (stageState k).P₀ ≤
          T_stage k (stageState k).P₀ * (L_stage k (stageState k).P₀ + 2) *
            D_stage k (stageState k).P₀ := by
        gcongr
      nlinarith

/-- The trial exponent sequence `m` is strictly increasing. -/
theorem m_strictMono : StrictMono m := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h := m_step_ge_two j
  omega

/-- The sequence `n j = 2 ^ (m j)` is lacunary. -/
theorem n_lacunary : IsLacunary n := by
  refine ⟨(3 / 2 : ℝ), by norm_num, Filter.eventually_atTop.2 ⟨0, fun j _ => ?_⟩⟩
  have hm : m j + 2 ≤ m (j + 1) := m_step_ge_two j
  have hpow : 4 * 2 ^ m j ≤ 2 ^ m (j + 1) := by
    calc
      4 * 2 ^ m j = 2 ^ (m j + 2) := by ring
      _ ≤ 2 ^ m (j + 1) := Nat.pow_le_pow_right (by decide) hm
  have hpos : (0 : ℝ) < (n j : ℝ) := by
    unfold n
    positivity
  have hreal : (4 : ℝ) * (n j : ℝ) ≤ (n (j + 1) : ℝ) := by
    unfold n
    exact_mod_cast hpow
  linarith

/-! ### Double-logarithmic bound for `B_stage` -/

theorem B_stage_ge_sqrt_log_log (k P₀ : ℕ) :
    (B_stage k P₀ : ℝ) - 1 ≥
      (k + 2 : ℝ) * Real.sqrt (Real.log (Real.log (N_star_stage k P₀ : ℝ))) := by
  set B : ℕ := B_stage k P₀
  set T : ℕ := T_stage k P₀
  set N : ℕ := N_star_stage k P₀
  have hB_ge_100 : (100 : ℝ) ≤ B := by exact_mod_cast B_stage_ge_100 k P₀
  have hB_pos : (0 : ℝ) < B := by linarith
  have hB_sub_one_nonneg : (0 : ℝ) ≤ (B : ℝ) - 1 := by linarith
  have hN_ge_21 : (21 : ℝ) ≤ N := by exact_mod_cast N_star_stage_ge_21 k P₀
  have hN_pos : (0 : ℝ) < N := by linarith
  -- Bound components of B in ℝ
  have hP₀_le_B : (P₀ : ℝ) + 1 ≤ B := by
    have : P₀ + 1 ≤ B_stage k P₀ := by
      unfold B_stage C_stage
      omega
    exact_mod_cast this
  have hC_le_B : 600 * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 2) ≤ B := by
    have : 600 * (k + 2) * 2 ^ (k + 2) ≤ B_stage k P₀ := by
      unfold B_stage C_stage
      omega
    exact_mod_cast this
  have hk_sq_le_B : 16 * ((k : ℝ) + 2) ^ 2 ≤ B := by
    have : 16 * (k + 2) ^ 2 ≤ B_stage k P₀ := by
      unfold B_stage
      omega
    exact_mod_cast this
  have hT_le : (T : ℝ) ≤ (B : ℝ) ^ 3 / 4 := by
    have hT_eq : (T : ℝ) = 150 * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 2) * (B : ℝ) ^ 2 := by
      unfold T T_stage
      push_cast
      ring
    rw [hT_eq]
    have h1 : 150 * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 2) ≤ (B : ℝ) / 4 := by linarith
    nlinarith [sq_nonneg (B : ℝ)]
  -- Bound N ≤ 21 ^ T * (P₀ + 1)
  have hN_le : (N : ℝ) ≤ (21 : ℝ) ^ T * ((P₀ : ℝ) + 1) := by
    have hnat : N ≤ 21 ^ T * (P₀ + 1) := by
      have h1 : N + 1 = 21 ^ T * (P₀ + 1) := P_at_add_one P₀ T
      omega
    exact_mod_cast hnat
  -- Lower bound log N > 1
  have hexp1_lt : Real.exp 1 < 21 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog21_gt_one : 1 < Real.log 21 := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 21 := Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hlogN_gt_one : 1 < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlog21_gt_one (Real.log_le_log (by norm_num) hN_ge_21)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Upper bound log N ≤ B ^ 4
  have hlog21_le : Real.log 21 ≤ 20 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21)
    linarith
  have hlogP_le : Real.log ((P₀ : ℝ) + 1) ≤ (P₀ : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (P₀ : ℝ) + 1)
    linarith
  have hlogN_le_B4 : Real.log (N : ℝ) ≤ (B : ℝ) ^ 4 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((21 : ℝ) ^ T * ((P₀ : ℝ) + 1)) :=
      Real.log_le_log hN_pos hN_le
    have h2 : Real.log ((21 : ℝ) ^ T * ((P₀ : ℝ) + 1)) =
        (T : ℝ) * Real.log 21 + Real.log ((P₀ : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h3 : (T : ℝ) * Real.log 21 + Real.log ((P₀ : ℝ) + 1) ≤ 5 * (B : ℝ) ^ 3 + (B : ℝ) := by
      nlinarith
    have h4 : 5 * (B : ℝ) ^ 3 + (B : ℝ) ≤ (B : ℝ) ^ 4 := by
      nlinarith [sq_nonneg (B : ℝ)]
    linarith
  -- Upper bound log (log N) ≤ 4 * (B - 1)
  have hloglogN_le : Real.log (Real.log (N : ℝ)) ≤ 4 * ((B : ℝ) - 1) := by
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log ((B : ℝ) ^ 4) :=
      Real.log_le_log hlogN_pos hlogN_le_B4
    have h2 : Real.log ((B : ℝ) ^ 4) = 4 * Real.log (B : ℝ) := by
      rw [Real.log_pow]
      norm_num
    have h3 : Real.log (B : ℝ) ≤ (B : ℝ) - 1 := Real.log_le_sub_one_of_pos hB_pos
    linarith
  -- Combine to get (k + 2)^2 * log (log N) ≤ (B - 1)^2
  have hsq_le : ((k : ℝ) + 2) ^ 2 * Real.log (Real.log (N : ℝ)) ≤ ((B : ℝ) - 1) ^ 2 := by
    have hloglog_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_nonneg (le_of_lt hlogN_gt_one)
    have h1 : ((k : ℝ) + 2) ^ 2 ≤ (B : ℝ) / 16 := by linarith
    have h2 : ((k : ℝ) + 2) ^ 2 * Real.log (Real.log (N : ℝ)) ≤
        ((B : ℝ) / 16) * (4 * ((B : ℝ) - 1)) := by
      exact mul_le_mul h1 hloglogN_le hloglog_nonneg (by positivity)
    have h3 : ((B : ℝ) / 16) * (4 * ((B : ℝ) - 1)) = ((B : ℝ) / 4) * ((B : ℝ) - 1) := by ring
    have h4 : ((B : ℝ) / 4) * ((B : ℝ) - 1) ≤ ((B : ℝ) - 1) ^ 2 := by
      nlinarith
    linarith
  -- Take square roots
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have hsqrt_le : Real.sqrt (((k : ℝ) + 2) ^ 2 * Real.log (Real.log (N : ℝ))) ≤ (B : ℝ) - 1 :=
    Real.sqrt_le_iff.2 ⟨hB_sub_one_nonneg, hsq_le⟩
  have hsqrt_mul :
      ((k : ℝ) + 2) * Real.sqrt (Real.log (Real.log (N : ℝ))) =
        Real.sqrt (((k : ℝ) + 2) ^ 2 * Real.log (Real.log (N : ℝ))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk_nonneg]
  linarith

end Ws50Params
