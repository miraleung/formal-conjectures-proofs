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
import Erdos1062.Ws43.Erdos1062Grid

/-!
# Erdős Problem 1062: Rotation, Return Identities, and Two-Cutoff Nonvanishing

Formalization of Section 6 of Kruer–Kohlmeyer:
- Irrationality of `α = log 4 / log 3`
- Lemma 6.1: Stern–Brocot brackets and three-distance gap property
- Proposition 6.2: Return identity for `(4^q - 1)(3^p - 1)(180c - 32) - N`
- Lemma 6.3: Event time separation, distinct visits, cutoffs `T₁, T₂`, tail bound
- Proposition 6.4 & Corollary 6.5: 2-adic nonvanishing `S(T₁) ≠ S(T₂)` and small linear form
-/


@[expose] public section

open Filter Real
open scoped Topology

namespace Erdos1062

section RotationAlpha

/-- The rotation number `α = log 4 / log 3`. -/
noncomputable def alpha : ℝ := Real.log 4 / Real.log 3

lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

lemma one_lt_alpha : 1 < alpha := by
  rw [alpha, one_lt_div log_three_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma alpha_lt_two : alpha < 2 := by
  rw [alpha, div_lt_iff₀ log_three_pos]
  have h : 2 * Real.log 3 = Real.log (3 ^ 2) := by rw [Real.log_pow]; ring
  rw [h]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma alpha_pos : 0 < alpha := lt_trans zero_lt_one one_lt_alpha

/-- `α = log 4 / log 3` is irrational. -/
theorem irrational_alpha : Irrational alpha := by
  intro ⟨q, hq⟩
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := hq.symm ▸ alpha_pos
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  set n : ℕ := q.num.toNat
  have hn_eq : (n : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hn_pos : 0 < n := by omega
  have hb_pos : 0 < q.den := q.den_pos
  have hlog : (q.den : ℝ) * Real.log 4 = (n : ℝ) * Real.log 3 := by
    have hq_real : (q : ℝ) = (n : ℝ) / (q.den : ℝ) := by
      have h1 : (q : ℝ) = ((q.num : ℤ) : ℝ) / (q.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den q).symm
      rw [h1, ← hn_eq]
      push_cast
      rfl
    have hb0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    rw [hq, alpha, div_eq_div_iff (ne_of_gt log_three_pos) hb0] at hq_real
    linarith
  have hpow : Real.log ((4 : ℝ) ^ q.den) = Real.log ((3 : ℝ) ^ n) := by
    rw [Real.log_pow, Real.log_pow]
    exact hlog
  have h_eq_nat : (4 : ℕ) ^ q.den = 3 ^ n := by
    have h_real : ((4 : ℕ) ^ q.den : ℝ) = ((3 : ℕ) ^ n : ℝ) := by
      push_cast
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) hpow
    exact_mod_cast h_real
  have h_even : Even (4 ^ q.den) :=
    (even_iff_two_dvd.mpr ⟨2, by ring⟩).pow_of_ne_zero hb_pos.ne'
  have h_odd : Odd (3 ^ n) := (by decide : Odd 3).pow
  rw [h_eq_nat] at h_even
  exact (Nat.not_odd_iff_even.mpr h_even) h_odd

lemma nat_mul_alpha_ne_int {m : ℕ} (hm : 0 < m) (n : ℤ) : (m : ℝ) * alpha ≠ n := by
  intro h
  have hrat : alpha = ((n / m : ℚ) : ℝ) := by
    push_cast
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hm.ne')).mpr (by linarith)
  exact irrational_alpha ⟨n / m, hrat.symm⟩

lemma int_mul_alpha_ne_int {m : ℤ} (hm : m ≠ 0) (n : ℤ) : (m : ℝ) * alpha ≠ n := by
  rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · have hk : 0 < (-m).toNat := by omega
    have h := nat_mul_alpha_ne_int hk (-n)
    intro heq
    apply h
    have hk_eq : ((-m).toNat : ℝ) = -(m : ℝ) := by
      have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hk_eq]
    push_cast
    linarith
  · have hk : 0 < m.toNat := by omega
    have h := nat_mul_alpha_ne_int hk n
    intro heq
    apply h
    have hk_eq : (m.toNat : ℝ) = (m : ℝ) := by
      have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
      exact_mod_cast this
    rw [hk_eq]
    exact heq

end RotationAlpha

section Lemma6_1

/-- A unimodular Stern–Brocot bracket `(p, q, P, Q)` for `α` with `q ≤ Q` and `0 < δ' < δ`.
-/
structure Bracket where
  p : ℕ
  q : ℕ
  P : ℕ
  Q : ℕ
  p_pos : 0 < p
  q_pos : 0 < q
  P_pos : 0 < P
  Q_pos : 0 < Q
  unimodular : (q : ℤ) * P - p * Q = 1
  q_le_Q : q ≤ Q
  delta_pos : 0 < (q : ℝ) * alpha - p
  delta'_pos : 0 < (P : ℝ) - Q * alpha
  delta'_lt_delta : (P : ℝ) - Q * alpha < (q : ℝ) * alpha - p

namespace Bracket

noncomputable def delta (b : Bracket) : ℝ := (b.q : ℝ) * alpha - b.p

noncomputable def delta' (b : Bracket) : ℝ := (b.P : ℝ) - b.Q * alpha

noncomputable def L (b : Bracket) : ℝ := (b.P : ℝ) * Real.log 3

lemma delta_eq (b : Bracket) : b.delta = (b.q : ℝ) * alpha - b.p := rfl
lemma delta'_eq (b : Bracket) : b.delta' = (b.P : ℝ) - b.Q * alpha := rfl

/-- Fundamental identity `q * δ' + Q * δ = 1`. -/
lemma q_delta'_add_Q_delta (b : Bracket) :
    (b.q : ℝ) * b.delta' + (b.Q : ℝ) * b.delta = 1 := by
  simp only [delta, delta']
  have h : ((b.q : ℝ) * b.P - b.p * b.Q : ℝ) = 1 := by exact_mod_cast b.unimodular
  linarith

lemma delta_le_inv_Q (b : Bracket) : b.delta ≤ 1 / b.Q := by
  have hQ : (0 : ℝ) < b.Q := Nat.cast_pos.mpr b.Q_pos
  rw [le_div_iff₀ hQ, mul_comm]
  have h1 := b.q_delta'_add_Q_delta
  have h2 : 0 < (b.q : ℝ) * b.delta' := mul_pos (Nat.cast_pos.mpr b.q_pos) b.delta'_pos
  linarith

lemma delta_lt_inv_Q (b : Bracket) : b.delta < 1 / b.Q := by
  have hQ : (0 : ℝ) < b.Q := Nat.cast_pos.mpr b.Q_pos
  rw [lt_div_iff₀ hQ, mul_comm]
  have h1 := b.q_delta'_add_Q_delta
  have h2 : 0 < (b.q : ℝ) * b.delta' := mul_pos (Nat.cast_pos.mpr b.q_pos) b.delta'_pos
  linarith

lemma p_lt_P (b : Bracket) : b.p < b.P := by
  have h1 : (b.p : ℝ) < b.q * alpha := sub_pos.mp b.delta_pos
  have h2 : (b.q : ℝ) * alpha ≤ b.Q * alpha :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b.q_le_Q) alpha_pos.le
  have h3 : (b.Q : ℝ) * alpha < b.P := sub_pos.mp b.delta'_pos
  exact_mod_cast h1.trans_le h2 |>.trans h3

lemma p_log3_lt_L (b : Bracket) : (b.p : ℝ) * Real.log 3 < b.L :=
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr b.p_lt_P) log_three_pos

lemma q_log4_lt_L (b : Bracket) : (b.q : ℝ) * Real.log 4 < b.L := by
  have hq : (b.q : ℝ) * Real.log 4 = (b.q : ℝ) * alpha * Real.log 3 := by
    rw [alpha, mul_assoc, div_mul_cancel₀ _ (ne_of_gt log_three_pos)]
  rw [hq, L]
  have h1 : (b.q : ℝ) * alpha ≤ b.Q * alpha :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b.q_le_Q) alpha_pos.le
  have h2 : (b.Q : ℝ) * alpha < b.P := sub_pos.mp b.delta'_pos
  exact mul_lt_mul_of_pos_right (h1.trans_lt h2) log_three_pos

lemma L_sub_log3_lt_Q_log4 (b : Bracket) : b.L - Real.log 3 < (b.Q : ℝ) * Real.log 4 := by
  have hQ : (b.Q : ℝ) * Real.log 4 = (b.Q : ℝ) * alpha * Real.log 3 := by
    rw [alpha, mul_assoc, div_mul_cancel₀ _ (ne_of_gt log_three_pos)]
  rw [hQ, L]
  have h1 : b.delta' < 1 := by
    have hd : b.delta < 1 / b.Q := b.delta_lt_inv_Q
    have hQ1 : (1 : ℝ) / b.Q ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt b.Q_pos) (by positivity)
    have hlt : b.delta' < b.delta := b.delta'_lt_delta
    linarith
  have h2 : (b.P : ℝ) - 1 < b.Q * alpha := by
    have : b.delta' = b.P - b.Q * alpha := rfl
    linarith
  nlinarith [log_three_pos]

/-- Construct the initial bracket from `(1, 1, 2, 1)`.
After 1 left step (since `δ = α - 1`, `δ' = 2 - α`), we just need `0 < δ' < δ`.
Actually `(1, 1, 2, 1)` has `δ = α - 1 < 1` and `δ' = 2 - α`. We build `next` on any
unimodular pair `(p, q, P, Q)` with `δ > 0, δ' > 0`! -/
structure RawBracket where
  p : ℕ
  q : ℕ
  P : ℕ
  Q : ℕ
  p_pos : 0 < p
  q_pos : 0 < q
  P_pos : 0 < P
  Q_pos : 0 < Q
  unimodular : (q : ℤ) * P - p * Q = 1
  delta_pos : 0 < (q : ℝ) * alpha - p
  delta'_pos : 0 < (P : ℝ) - Q * alpha

noncomputable def RawBracket.step (r : RawBracket) : Bracket :=
  let d : ℝ := (r.q : ℝ) * alpha - r.p
  let d' : ℝ := (r.P : ℝ) - r.Q * alpha
  let m : ℕ := Nat.floor (d / d')
  let p1 : ℕ := r.p + m * r.P
  let q1 : ℕ := r.q + m * r.Q
  let d1 : ℝ := (q1 : ℝ) * alpha - p1
  let k : ℕ := Nat.floor (d' / d1)
  let P2 : ℕ := k * p1 + r.P
  let Q2 : ℕ := k * q1 + r.Q
  have hd_pos : 0 < d := r.delta_pos
  have hd'_pos : 0 < d' := r.delta'_pos
  have hm_le : (m : ℝ) ≤ d / d' := Nat.floor_le (div_pos hd_pos hd'_pos).le
  have hlt_m : d / d' < (m : ℝ) + 1 := Nat.lt_floor_add_one (d / d')
  have hd1_eq : d1 = d - (m : ℝ) * d' := by
    simp only [d1, q1, p1, d, d']
    push_cast
    ring
  have hd1_nonneg : 0 ≤ d1 := by
    rw [hd1_eq, sub_nonneg, ← le_div_iff₀ hd'_pos]
    exact hm_le
  have hd1_ne : d1 ≠ 0 := by
    intro h0
    have heq : (q1 : ℝ) * alpha = ((p1 : ℤ) : ℝ) := by
      have : d1 = (q1 : ℝ) * alpha - (p1 : ℝ) := rfl
      push_cast
      linarith
    exact nat_mul_alpha_ne_int (Nat.add_pos_left r.q_pos _) p1 heq
  have hd1_pos : 0 < d1 := lt_of_le_of_ne hd1_nonneg (Ne.symm hd1_ne)
  have hd1_lt_d' : d1 < d' := by
    rw [hd1_eq]
    have : d < ((m : ℝ) + 1) * d' := (div_lt_iff₀ hd'_pos).mp hlt_m
    linarith
  have hk_pos : 1 ≤ k :=
    Nat.floor_pos.mpr ((one_le_div hd1_pos).mpr hd1_lt_d'.le)
  have hk_le : (k : ℝ) ≤ d' / d1 := Nat.floor_le (div_pos hd'_pos hd1_pos).le
  have hlt_k : d' / d1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (d' / d1)
  have hd2'_eq : (P2 : ℝ) - Q2 * alpha = d' - (k : ℝ) * d1 := by
    simp only [P2, Q2, d', d1, q1, p1]
    push_cast
    ring
  have hd2'_nonneg : 0 ≤ (P2 : ℝ) - Q2 * alpha := by
    rw [hd2'_eq, sub_nonneg, ← le_div_iff₀ hd1_pos]
    exact hk_le
  have hd2'_ne : (P2 : ℝ) - Q2 * alpha ≠ 0 := by
    intro h0
    have heq : (Q2 : ℝ) * alpha = ((P2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact nat_mul_alpha_ne_int (Nat.add_pos_right _ r.Q_pos) P2 heq
  have hd2'_pos : 0 < (P2 : ℝ) - Q2 * alpha := lt_of_le_of_ne hd2'_nonneg (Ne.symm hd2'_ne)
  have hd2'_lt_d1 : (P2 : ℝ) - Q2 * alpha < d1 := by
    rw [hd2'_eq]
    have : d' < ((k : ℝ) + 1) * d1 := (div_lt_iff₀ hd1_pos).mp hlt_k
    linarith
  { p := p1
    q := q1
    P := P2
    Q := Q2
    p_pos := Nat.add_pos_left r.p_pos _
    q_pos := Nat.add_pos_left r.q_pos _
    P_pos := Nat.add_pos_right _ r.P_pos
    Q_pos := Nat.add_pos_right _ r.Q_pos
    unimodular := by
      simp only [q1, P2, p1, Q2]
      push_cast
      linarith [r.unimodular]
    q_le_Q := by
      have : q1 ≤ k * q1 := Nat.le_mul_of_pos_left q1 hk_pos
      omega
    delta_pos := hd1_pos
    delta'_pos := hd2'_pos
    delta'_lt_delta := hd2'_lt_d1 }

lemma RawBracket.step_Q_gt (r : RawBracket) : r.Q < (r.step).Q := by
  unfold RawBracket.step
  dsimp only
  set d : ℝ := (r.q : ℝ) * alpha - r.p
  set d' : ℝ := (r.P : ℝ) - r.Q * alpha
  set m : ℕ := Nat.floor (d / d')
  set q1 : ℕ := r.q + m * r.Q
  set p1 : ℕ := r.p + m * r.P
  set d1 : ℝ := (q1 : ℝ) * alpha - p1
  have hd1_eq : d1 = d - (m : ℝ) * d' := by
    simp only [d1, q1, p1, d, d']
    push_cast
    ring
  have hd1_lt : d1 < d' := by
    rw [hd1_eq]
    have hlt := Nat.lt_floor_add_one (d / d')
    have : d < ((m : ℝ) + 1) * d' := (div_lt_iff₀ r.delta'_pos).mp hlt
    linarith
  have hd1_pos : 0 < d1 := by
    have hm_le : (m : ℝ) ≤ d / d' := Nat.floor_le (div_pos r.delta_pos r.delta'_pos).le
    have hd1_nonneg : 0 ≤ d1 := by
      rw [hd1_eq, sub_nonneg, ← le_div_iff₀ r.delta'_pos]
      exact hm_le
    have hd1_ne : d1 ≠ 0 := by
      intro h0
      have heq : (q1 : ℝ) * alpha = ((p1 : ℤ) : ℝ) := by
        have : d1 = (q1 : ℝ) * alpha - p1 := rfl
        push_cast
        linarith
      exact nat_mul_alpha_ne_int (Nat.add_pos_left r.q_pos _) p1 heq
    exact lt_of_le_of_ne hd1_nonneg (Ne.symm hd1_ne)
  have hk_pos : 1 ≤ Nat.floor (d' / d1) :=
    Nat.floor_pos.mpr ((one_le_div hd1_pos).mpr hd1_lt.le)
  have hq1_pos : 0 < q1 := Nat.add_pos_left r.q_pos _
  have hmul : 1 ≤ Nat.floor (d' / d1) * q1 := Nat.mul_pos hk_pos hq1_pos
  omega

noncomputable def RawBracket.initial : RawBracket :=
  { p := 1
    q := 1
    P := 2
    Q := 1
    p_pos := Nat.one_pos
    q_pos := Nat.one_pos
    P_pos := by norm_num
    Q_pos := Nat.one_pos
    unimodular := by norm_num
    delta_pos := by simpa using sub_pos.mpr one_lt_alpha
    delta'_pos := by simpa using sub_pos.mpr alpha_lt_two }

def toRaw (b : Bracket) : RawBracket :=
  { p := b.p, q := b.q, P := b.P, Q := b.Q
    p_pos := b.p_pos, q_pos := b.q_pos, P_pos := b.P_pos, Q_pos := b.Q_pos
    unimodular := b.unimodular, delta_pos := b.delta_pos, delta'_pos := b.delta'_pos }

/-- Sequence of Stern–Brocot brackets with `Q n ≥ n + 2`. -/
noncomputable def seq : ℕ → Bracket
  | 0 => RawBracket.initial.step
  | n + 1 => (seq n).toRaw.step

lemma seq_Q_ge (n : ℕ) : n + 2 ≤ (seq n).Q := by
  induction n with
  | zero =>
    have h : RawBracket.initial.Q < (seq 0).Q := RawBracket.initial.step_Q_gt
    have hinit : RawBracket.initial.Q = 1 := rfl
    omega
  | succ n ih =>
    have h : (seq n).Q < (seq (n + 1)).Q := (seq n).toRaw.step_Q_gt
    omega

lemma seq_Q_tendsto : Tendsto (fun n => (seq n).Q) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  exact ⟨N, fun n hn => by have := seq_Q_ge n; omega⟩

lemma seq_delta_tendsto : Tendsto (fun n => (seq n).delta) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (seq n).delta_pos.le) (fun n => (seq n).delta_le_inv_Q) ?_
  have hQ : Tendsto (fun n => ((seq n).Q : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp seq_Q_tendsto
  exact tendsto_const_nhds.div_atTop hQ

/-- Minimum distance of `m * α` to integers for `1 ≤ m < Q`. -/
lemma min_dist_alpha (b : Bracket) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < b.Q) (n : ℤ) :
    b.delta ≤ |(m : ℝ) * alpha - n| := by
  set x : ℤ := (m : ℤ) * b.P - n * b.Q
  set y : ℤ := n * b.q - (m : ℤ) * b.p
  have hm_eq : (m : ℤ) = x * b.q + y * b.Q := by
    have hu := b.unimodular
    calc (m : ℤ) = (m : ℤ) * ((b.q : ℤ) * b.P - b.p * b.Q) := by rw [hu, mul_one]
      _ = x * b.q + y * b.Q := by simp only [x, y]; ring
  have hn_eq : n = x * b.p + y * b.P := by
    have hu := b.unimodular
    calc n = n * ((b.q : ℤ) * b.P - b.p * b.Q) := by rw [hu, mul_one]
      _ = x * b.p + y * b.P := by simp only [x, y]; ring
  have h_diff : (m : ℝ) * alpha - n = (x : ℝ) * b.delta - (y : ℝ) * b.delta' := by
    have hmR : (m : ℝ) = (x : ℝ) * b.q + (y : ℝ) * b.Q := by exact_mod_cast hm_eq
    have hnR : (n : ℝ) = (x : ℝ) * b.p + (y : ℝ) * b.P := by exact_mod_cast hn_eq
    rw [hmR, hnR]
    simp only [Bracket.delta, Bracket.delta']
    ring
  rw [h_diff]
  have hd : 0 < b.delta := b.delta_pos
  have hd' : 0 < b.delta' := b.delta'_pos
  rcases lt_trichotomy y 0 with hy_neg | hy_zero | hy_pos
  · have hy_le : y ≤ -1 := by omega
    have hx_pos : 1 ≤ x := by
      by_contra hx
      have hx0 : x ≤ 0 := by omega
      have h1 : x * (b.q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
      have h2 : y * (b.Q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
      omega
    have hval : b.delta ≤ (x : ℝ) * b.delta - (y : ℝ) * b.delta' := by
      have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx_pos
      have hyR : (y : ℝ) ≤ -1 := by exact_mod_cast hy_le
      nlinarith
    exact hval.trans (le_abs_self _)
  · rw [hy_zero] at hm_eq ⊢
    have hm_pos : 0 < (m : ℤ) := by omega
    have hx_pos : 1 ≤ x := by
      by_contra hx
      have hx0 : x ≤ 0 := by omega
      have h1 : x * (b.q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
      omega
    have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx_pos
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact (le_mul_of_one_le_left hd.le hxR).trans (le_abs_self _)
  · have hy_ge : 1 ≤ y := hy_pos
    have hx_neg : x ≤ -1 := by
      by_contra hx
      have hx0 : 0 ≤ x := by omega
      have h1 : 0 ≤ x * (b.q : ℤ) := mul_nonneg hx0 (by positivity)
      have h2 : (b.Q : ℤ) ≤ y * b.Q := le_mul_of_one_le_left (by positivity) hy_ge
      omega
    have hval : b.delta ≤ -((x : ℝ) * b.delta - (y : ℝ) * b.delta') := by
      have hxR : (x : ℝ) ≤ -1 := by exact_mod_cast hx_neg
      have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy_ge
      nlinarith
    exact hval.trans (neg_le_abs _)

/-- Every block of `q + Q` consecutive integers contains a visit to `[1 - δ, 1)` for `kα - θ`. -/
lemma block_visit (b : Bracket) (k0 : ℤ) (θ : ℝ) :
    ∃ k : ℤ, k0 ≤ k ∧ k < k0 + b.q + b.Q ∧
      1 - b.delta ≤ Int.fract ((k : ℝ) * alpha - θ) := by
  set M : ℕ := b.q + b.Q
  have hM_pos : 0 < M := by positivity [b.q_pos]
  have hcop : Nat.Coprime b.q M := by
    have h1 : (b.q : ℤ) * b.P - b.p * b.Q = 1 := b.unimodular
    have hcop_qQ : Nat.Coprime b.q b.Q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : (Nat.gcd b.q b.Q : ℤ) ∣ (b.q : ℤ) * b.P - b.p * b.Q :=
        dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b.q b.Q)) _)
          (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b.q b.Q)) _)
      rw [h1] at hdvd
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd)
    simpa [M, Nat.coprime_add_self_left] using hcop_qQ
  by_contra h_none
  simp only [not_exists, not_and, not_le] at h_none
  let r : ℕ → ℕ := fun j => (j * b.q) % M
  let x : ℕ → ℝ := fun j => Int.fract (((k0 + r j : ℤ) : ℝ) * alpha - θ)
  have hx_lt : ∀ j, x j < 1 - b.delta := by
    intro j
    apply h_none (k0 + r j)
    · omega
    · have : r j < M := Nat.mod_lt _ hM_pos
      omega
  have hstep : ∀ j : ℕ, x (j + 1) = x j + (if r j + b.q < M then b.delta else b.delta') := by
    intro j
    have hrj : r j < M := Nat.mod_lt _ hM_pos
    have hqM : b.q < M := by have := b.Q_pos; omega
    by_cases hwrap : r j + b.q < M
    · have hr_next : r (j + 1) = r j + b.q := by
        simp only [r, Nat.add_mul, one_mul]
        rw [Nat.add_mod, Nat.mod_eq_of_lt hqM, Nat.mod_eq_of_lt hwrap]
      have harg : ((k0 + r (j + 1) : ℤ) : ℝ) * alpha - θ =
          (((k0 + r j : ℤ) : ℝ) * alpha - θ + b.delta) + ((b.p : ℤ) : ℝ) := by
        rw [hr_next]
        simp only [Bracket.delta]
        push_cast
        ring
      have hbound_lo : 0 ≤ x j + b.delta := add_nonneg (Int.fract_nonneg _) b.delta_pos.le
      have hbound_hi : x j + b.delta < 1 := by linarith [hx_lt j]
      simp only [x, ite_eq_left hwrap, harg, Int.fract_add_intCast]
      have hfract : Int.fract (((k0 + r j : ℤ) : ℝ) * alpha - θ + b.delta) =
          Int.fract (x j + b.delta) := by
        rw [← Int.fract_add_intCast (x j + b.delta) ⌊((k0 + r j : ℤ) : ℝ) * alpha - θ⌋]
        congr 1
        simp only [x, Int.fract]
        ring
      rw [hfract, Int.fract_eq_self.mpr ⟨hbound_lo, hbound_hi⟩]
    · have hge : M ≤ r j + b.q := le_of_not_gt hwrap
      have hr_next : r (j + 1) = r j + b.q - M := by
        simp only [r, Nat.add_mul, one_mul]
        rw [Nat.add_mod, Nat.mod_eq_of_lt hqM]
        have hlt : r j + b.q - M < M := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      have harg : ((k0 + r (j + 1) : ℤ) : ℝ) * alpha - θ =
          (((k0 + r j : ℤ) : ℝ) * alpha - θ + b.delta') + ((-(b.P : ℤ) : ℤ) : ℝ) := by
        rw [hr_next]
        have hsub : ((r j + b.q - M : ℕ) : ℤ) = (r j : ℤ) - b.Q := by omega
        have hsubR : ((r j + b.q - M : ℕ) : ℝ) = (r j : ℝ) - b.Q := by exact_mod_cast hsub
        simp only [Int.cast_add, Int.cast_natCast, hsubR, Bracket.delta']
        push_cast
        ring
      have hbound_lo : 0 ≤ x j + b.delta' := add_nonneg (Int.fract_nonneg _) b.delta'_pos.le
      have hbound_hi : x j + b.delta' < 1 := by
        have hlt : b.delta' < b.delta := b.delta'_lt_delta
        linarith [hx_lt j]
      simp only [x, ite_eq_right hwrap, harg, Int.fract_add_intCast]
      have hfract : Int.fract (((k0 + r j : ℤ) : ℝ) * alpha - θ + b.delta') =
          Int.fract (x j + b.delta') := by
        rw [← Int.fract_add_intCast (x j + b.delta') ⌊((k0 + r j : ℤ) : ℝ) * alpha - θ⌋]
        congr 1
        simp only [x, Int.fract]
        ring
      rw [hfract, Int.fract_eq_self.mpr ⟨hbound_lo, hbound_hi⟩]
  have hsum : x M - x 0 =
      ∑ j ∈ Finset.range M, (if r j + b.q < M then b.delta else b.delta') := by
    have htele : ∑ j ∈ Finset.range M, (x (j + 1) - x j) = x M - x 0 :=
      Finset.sum_range_sub x M
    rw [← htele]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hstep j]
    ring
  have hxM : x M = x 0 := by
    simp only [x, r, Nat.mul_mod_right, zero_mul, Nat.zero_mod]
  -- Count how many `j ∈ Finset.range M` have `r j + b.q < M` vs `M ≤ r j + b.q`.
  -- Since `gcd(q, M) = 1`, `j ↦ r j` is a bijection on `Finset.range M` (mod M).
  have h_inj : Set.InjOn r (Finset.range M) := by
    intro a ha b' hb' hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb'
    have hmod : a * b.q ≡ b' * b.q [MOD M] := hab
    have hmod2 : a ≡ b' [MOD M] := hmod.cancel_right_of_coprime hcop.symm
    change a % M = b' % M at hmod2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb'] at hmod2
  have h_img : (Finset.range M).image r = Finset.range M := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · rw [Finset.card_image_of_injOn h_inj, Finset.card_range]
  have h_sum_val :
      ∑ j ∈ Finset.range M, (if r j + b.q < M then b.delta else b.delta') =
        (b.Q : ℝ) * b.delta + (b.q : ℝ) * b.delta' := by
    have h1 : ∑ j ∈ Finset.range M, (if r j + b.q < M then b.delta else b.delta') =
        ∑ v ∈ Finset.range M, (if v + b.q < M then b.delta else b.delta') := by
      conv_rhs => rw [← h_img]
      rw [Finset.sum_image (fun a ha b' hb' h => h_inj ha hb' h)]
    rw [h1]
    have hsplit : Finset.range M = Finset.range b.Q ∪ Finset.Ico b.Q M := by
      ext v
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range b.Q) (Finset.Ico b.Q M) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha c hc
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hc
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ v ∈ Finset.range b.Q, (if v + b.q < M then b.delta else b.delta') =
        (b.Q : ℝ) * b.delta := by
      calc ∑ v ∈ Finset.range b.Q, (if v + b.q < M then b.delta else b.delta')
          = ∑ _v ∈ Finset.range b.Q, b.delta := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Finset.mem_range] at hv
              exact ite_eq_left (by omega)
        _ = (b.Q : ℝ) * b.delta := by simp
    have hs2 : ∑ v ∈ Finset.Ico b.Q M, (if v + b.q < M then b.delta else b.delta') =
        (b.q : ℝ) * b.delta' := by
      calc ∑ v ∈ Finset.Ico b.Q M, (if v + b.q < M then b.delta else b.delta')
          = ∑ _v ∈ Finset.Ico b.Q M, b.delta' := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Finset.mem_Ico] at hv
              exact ite_eq_right (by omega)
        _ = (b.q : ℝ) * b.delta' := by
              simp [M]
    rw [hs1, hs2]
  rw [hxM, sub_self, h_sum_val, add_comm] at hsum
  linarith [b.q_delta'_add_Q_delta]

end Bracket

end Lemma6_1

section Proposition6_2

/-- The step function `φ` on `[1, 3)`. -/
noncomputable def phi (t : ℝ) : ℤ :=
  (if t < 3 / 2 then 30 else 0) - (if 2 ≤ t then 60 else 0) -
    (if 10 / 9 ≤ t ∧ t < 4 / 3 then 60 else 0) +
    (if t < 16 / 15 ∨ 8 / 3 ≤ t then 48 else 0)

/-- The step function `ψ` on `[1, 4)`. -/
noncomputable def psi (s : ℝ) : ℤ :=
  (if s < 2 then 30 else 0) - (if 2 ≤ s then 60 else 0) -
    (if 8 / 5 ≤ s ∧ s < 2 then 6 else 0) +
    (if 4 / 3 ≤ s ∧ s < 5 / 3 then 5 else 0)

lemma abs_phi_le (t : ℝ) : |phi t| ≤ 78 := by
  unfold phi
  rw [abs_le]
  constructor <;> split_ifs <;> first | omega | (exfalso; linarith)

lemma abs_psi_le (s : ℝ) : |psi s| ≤ 60 := by
  unfold psi
  rw [abs_le]
  constructor <;> split_ifs <;> first | omega | (exfalso; linarith)

/-- `φ̃(x) = φ(3^{fract x})`. -/
noncomputable def phiTilde (x : ℝ) : ℤ := phi ((3 : ℝ) ^ Int.fract x)

/-- `ψ̃(y) = ψ(4^{fract y})`. -/
noncomputable def psiTilde (y : ℝ) : ℤ := psi ((4 : ℝ) ^ Int.fract y)

lemma phiTilde_add_int (x : ℝ) (n : ℤ) : phiTilde (x + n) = phiTilde x := by
  simp [phiTilde, Int.fract_add_intCast]

lemma psiTilde_add_int (y : ℝ) (n : ℤ) : psiTilde (y + n) = psiTilde y := by
  simp [psiTilde, Int.fract_add_intCast]

/-- `φ_k = φ([4^k]_3) = φ̃(kα)`. -/
noncomputable def phiSeq (k : ℤ) : ℤ := phiTilde ((k : ℝ) * alpha)

/-- `ψ_k = ψ([3^k]_4) = ψ̃(k/α)`. -/
noncomputable def psiSeq (k : ℤ) : ℤ := psiTilde ((k : ℝ) / alpha)

noncomputable def sigma4 : ℝ := ∑' k : ℕ, (phiSeq k : ℝ) / (4 : ℝ) ^ k

noncomputable def sigma3 : ℝ := ∑' k : ℕ, (psiSeq k : ℝ) / (3 : ℝ) ^ k

/-- The limiting density constant `c` via equation (5): `180c = 32 + Σ₄ + Σ₃`. -/
noncomputable def c_const : ℝ := (32 + sigma4 + sigma3) / 180

lemma summable_phiSeq_div : Summable (fun k : ℕ => (phiSeq k : ℝ) / (4 : ℝ) ^ k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (78 : ℝ) * ((1 / 4 : ℝ) ^ k))
    (Summable.mul_left 78 (summable_geometric_of_lt_one (by norm_num) (by norm_num))) ?_
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)]
  have hphi : |(phiSeq k : ℝ)| ≤ 78 := by exact_mod_cast abs_phi_le _
  rw [one_div, inv_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hphi (by positivity)

lemma summable_psiSeq_div : Summable (fun k : ℕ => (psiSeq k : ℝ) / (3 : ℝ) ^ k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (60 : ℝ) * ((1 / 3 : ℝ) ^ k))
    (Summable.mul_left 60 (summable_geometric_of_lt_one (by norm_num) (by norm_num))) ?_
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ k)]
  have hpsi : |(psiSeq k : ℝ)| ≤ 60 := by exact_mod_cast abs_psi_le _
  rw [one_div, inv_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hpsi (by positivity)

/-- Orbit representatives `θ₁, ..., θ₄` for `φ̃`. -/
noncomputable def theta : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.log 2 / Real.log 3
  | 2 => Real.log (9 / 5) / Real.log 3
  | 3 => Real.log (10 / 9) / Real.log 3

/-- Orbit representatives `θ'₁, ..., θ'₄` for `ψ̃`. -/
noncomputable def theta' : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.log 2 / Real.log 4
  | 2 => Real.log (8 / 5) / Real.log 4
  | 3 => Real.log (5 / 4) / Real.log 4

def C_coeff : Fin 4 → ℤ
  | 0 => 105
  | 1 => -168
  | 2 => -3
  | 3 => -60

def D_coeff : Fin 4 → ℤ
  | 0 => 105
  | 1 => -84
  | 2 => -6
  | 3 => -15

noncomputable def H_ind (b : Bracket) (i : Fin 4) (k : ℤ) : ℤ :=
  if 1 - b.delta ≤ Int.fract ((k : ℝ) * alpha - theta i) then 1 else 0

noncomputable def K_ind (b : Bracket) (i : Fin 4) (k : ℤ) : ℤ :=
  if Int.fract ((k : ℝ) / alpha - theta' i) < b.delta / alpha then 1 else 0

lemma H_ind_zero_zero (b : Bracket) : H_ind b 0 0 = 0 := by
  simp only [H_ind, theta, Int.cast_zero, zero_mul, sub_zero, Int.fract_zero]
  split_ifs with h
  · have := b.delta_lt_inv_Q
    have hQ : (1 : ℝ) ≤ b.Q := by exact_mod_cast Nat.succ_le_of_lt b.Q_pos
    have hd1 : b.delta < 1 := by
      calc b.delta < 1 / b.Q := this
        _ ≤ 1 := div_le_one_of_le₀ hQ (by positivity)
    linarith
  · rfl

lemma K_ind_zero_zero (b : Bracket) : K_ind b 0 0 = 1 := by
  simp only [K_ind, theta', Int.cast_zero, zero_div, sub_zero, Int.fract_zero]
  exact ite_eq_left (div_pos b.delta_pos alpha_pos)

/-- Helper: `3^δ < 25/24` when `0 < δ < 1/48`. -/
lemma rpow_three_lt_of_lt {δ : ℝ} (hδ : δ < 1 / 48) : (3 : ℝ) ^ δ < 25 / 24 := by
  have h1 : (3 : ℝ) ^ (1 / 48 : ℝ) < 25 / 24 := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 48)]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hδ).trans h1

/-- Equivalence between `1 - δ ≤ Int.fract (x - p)` and `Int.fract x ∈ [p - δ, p)` for
`p ∈ (δ, 1)`. -/
lemma fract_sub_ge_iff_mem_Ico {x p δ : ℝ} (hp0 : δ < p) (hp1 : p < 1) (hδ : 0 < δ) :
    1 - δ ≤ Int.fract (x - p) ↔ p - δ ≤ Int.fract x ∧ Int.fract x < p := by
  set fx := Int.fract x
  have hfx0 : 0 ≤ fx := Int.fract_nonneg x
  have hfx1 : fx < 1 := Int.fract_lt_one x
  have hsub : Int.fract (x - p) = Int.fract (fx - p) := by
    rw [← Int.fract_add_intCast (fx - p) ⌊x⌋]
    congr 1
    simp only [fx, Int.fract]
    ring
  rw [hsub]
  by_cases h : fx < p
  · have h_fl : fx - p ∈ Set.Ico (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hfr : Int.fract (fx - p) = fx - p + 1 := by
      rw [← Int.fract_add_intCast (fx - p) 1]
      simp only [Int.cast_one]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    constructor
    · intro h1; exact ⟨by linarith, h⟩
    · intro ⟨h1, _⟩; linarith
  · have hge : p ≤ fx := le_of_not_gt h
    have hfr : Int.fract (fx - p) = fx - p :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    constructor
    · intro h1; exfalso; linarith
    · intro ⟨_, h2⟩; exfalso; exact h h2

/-- Equivalence between `Int.fract (y - p) < η` and `Int.fract y ∈ [p, p + η)` for
`0 ≤ p`, `p + η < 1`, `0 < η`. -/
lemma fract_sub_lt_iff_mem_Ico {y p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p + η < 1) (hη : 0 < η) :
    Int.fract (y - p) < η ↔ p ≤ Int.fract y ∧ Int.fract y < p + η := by
  set fy := Int.fract y
  have hfy0 : 0 ≤ fy := Int.fract_nonneg y
  have hfy1 : fy < 1 := Int.fract_lt_one y
  have hsub : Int.fract (y - p) = Int.fract (fy - p) := by
    rw [← Int.fract_add_intCast (fy - p) ⌊y⌋]
    congr 1
    simp only [fy, Int.fract]
    ring
  rw [hsub]
  by_cases h : p ≤ fy
  · have hfr : Int.fract (fy - p) = fy - p :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    constructor
    · intro h1; exact ⟨h, by linarith⟩
    · intro ⟨_, h2⟩; linarith
  · have hlt : fy < p := lt_of_not_ge h
    have hfr : Int.fract (fy - p) = fy - p + 1 := by
      rw [← Int.fract_add_intCast (fy - p) 1]
      simp only [Int.cast_one]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    constructor
    · intro h1; exfalso; linarith
    · intro ⟨h1, _⟩; exfalso; exact h h1

lemma rpow_three_log3_div {r : ℝ} (hr : 0 < r) : (3 : ℝ) ^ (Real.log r / Real.log 3) = r := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  rw [mul_div_cancel₀ _ (ne_of_gt log_three_pos)]
  exact Real.exp_log hr

lemma rpow_four_log4_div {r : ℝ} (hr : 0 < r) : (4 : ℝ) ^ (Real.log r / Real.log 4) = r := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  rw [mul_div_cancel₀ _ (ne_of_gt log_four_pos)]
  exact Real.exp_log hr

lemma rpow_four_div_alpha (x : ℝ) : (4 : ℝ) ^ (x / alpha) = (3 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  rw [alpha]
  field_simp [ne_of_gt log_three_pos, ne_of_gt log_four_pos]

private lemma if_eq_if {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℤ) else 0) = (if Q then 1 else 0) := by
  split_ifs <;> simp_all

private lemma cross_Ico_lt_iff {t t' r : ℝ} (htt' : t < t') :
    ((if t' < r then (1 : ℤ) else 0) - (if t < r then 1 else 0)) =
      -(if t < r ∧ r ≤ t' then 1 else 0) := by
  by_cases h1 : t < r <;> by_cases h2 : r ≤ t' <;> by_cases h3 : t' < r
  all_goals simp [h1, h2, h3] <;> linarith

private lemma cross_Ico_le_iff {t t' r : ℝ} (htt' : t < t') :
    ((if r ≤ t' then (1 : ℤ) else 0) - (if r ≤ t then 1 else 0)) =
      (if t < r ∧ r ≤ t' then 1 else 0) := by
  by_cases h1 : t < r <;> by_cases h2 : r ≤ t' <;> by_cases h3 : r ≤ t
  all_goals simp [h1, h2, h3] <;> linarith

private lemma cross_Ico_band_iff {t t' a b : ℝ} (htt' : t < t') (hgap : ¬(t < a ∧ b ≤ t')) :
    ((if a ≤ t' ∧ t' < b then (1 : ℤ) else 0) - (if a ≤ t ∧ t < b then 1 else 0)) =
      (if t < a ∧ a ≤ t' then 1 else 0) - (if t < b ∧ b ≤ t' then 1 else 0) := by
  by_cases ha1 : t < a <;> by_cases ha2 : a ≤ t' <;>
    by_cases hb1 : t < b <;> by_cases hb2 : b ≤ t'
  all_goals
    simp only [ha1, ha2, hb1, hb2, and_true, and_false, false_and, true_and, ite_true, ite_false]
    try (exfalso; exact hgap ⟨ha1, hb2⟩)
    all_goals
      split_ifs <;> first | rfl | (exfalso; linarith)

lemma phiTilde_jump {x δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 48) :
    phiTilde (x + δ) - phiTilde x =
      90 * (if 1 - δ ≤ Int.fract x then 1 else 0) -
        48 * (if 1 - δ ≤ Int.fract (x - Real.log (16 / 15) / Real.log 3) then 1 else 0) -
        60 * (if 1 - δ ≤ Int.fract (x - Real.log (10 / 9) / Real.log 3) then 1 else 0) +
        60 * (if 1 - δ ≤ Int.fract (x - Real.log (4 / 3) / Real.log 3) then 1 else 0) -
        30 * (if 1 - δ ≤ Int.fract (x - Real.log (3 / 2) / Real.log 3) then 1 else 0) -
        60 * (if 1 - δ ≤ Int.fract (x - Real.log 2 / Real.log 3) then 1 else 0) +
        48 * (if 1 - δ ≤ Int.fract (x - Real.log (8 / 3) / Real.log 3) then 1 else 0) := by
  have h3d : (3 : ℝ) ^ δ < 25 / 24 := rpow_three_lt_of_lt hδ
  have h3d_gt1 : 1 < (3 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
  have h3_1md : (8 / 3 : ℝ) < (3 : ℝ) ^ (1 - δ) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_cross : ∀ r : ℝ, 25 / 24 < r → r ≤ 8 / 3 →
      (1 - δ ≤ Int.fract (x - Real.log r / Real.log 3) ↔
        Int.fract x < 1 - δ ∧ (3 : ℝ) ^ Int.fract x < r ∧
          r ≤ (3 : ℝ) ^ (Int.fract x + δ)) := by
    intro r hr_gap hr_top
    set p := Real.log r / Real.log 3
    have hr0 : 0 < r := by linarith
    have hp_lt_1md : p < 1 - δ := by
      rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3), rpow_three_log3_div hr0]
      exact hr_top.trans_lt h3_1md
    have hp_lt1 : p < 1 := by linarith
    have hp_gt_d : δ < p := by
      rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3), rpow_three_log3_div hr0]
      exact h3d.trans hr_gap
    rw [fract_sub_ge_iff_mem_Ico hp_gt_d hp_lt1 hδ0]
    have h1 : p - δ ≤ Int.fract x ↔ r ≤ (3 : ℝ) ^ (Int.fract x + δ) := by
      rw [sub_le_iff_le_add, ← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3),
        rpow_three_log3_div hr0]
    have h2 : Int.fract x < p ↔ (3 : ℝ) ^ Int.fract x < r := by
      rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3), rpow_three_log3_div hr0]
    rw [h1, h2]
    constructor
    · rintro ⟨ha, hb⟩
      have hfx : Int.fract x < 1 - δ := (h2.mpr hb).trans hp_lt_1md
      exact ⟨hfx, hb, ha⟩
    · rintro ⟨_, hb, ha⟩; exact ⟨ha, hb⟩
  by_cases hwrap : 1 - δ ≤ Int.fract x
  · have hwrap_pos : (if 1 - δ ≤ Int.fract x then (1 : ℤ) else 0) = 1 := ite_eq_left hwrap
    have h_false : ∀ r : ℝ, 25 / 24 < r → r ≤ 8 / 3 →
        (if 1 - δ ≤ Int.fract (x - Real.log r / Real.log 3) then (1 : ℤ) else 0) = 0 := by
      intro r hr1 hr2
      rw [ite_eq_right]
      rw [h_cross r hr1 hr2]
      intro ⟨h, _⟩
      linarith
    rw [hwrap_pos, h_false (16 / 15) (by norm_num) (by norm_num),
      h_false (10 / 9) (by norm_num) (by norm_num), h_false (4 / 3) (by norm_num) (by norm_num),
      h_false (3 / 2) (by norm_num) (by norm_num), h_false 2 (by norm_num) (by norm_num),
      h_false (8 / 3) (by norm_num) (by norm_num)]
    have hfr_add : Int.fract (x + δ) = Int.fract x + δ - 1 := by
      have h1 : Int.fract (x + δ) = Int.fract (Int.fract x + δ - 1) := by
        rw [← Int.fract_add_intCast (Int.fract x + δ - 1) (⌊x⌋ + 1)]
        congr 1
        simp only [Int.fract]
        push_cast
        ring
      rw [h1, Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one x]⟩]
    have h_lo : (8 / 3 : ℝ) ≤ (3 : ℝ) ^ Int.fract x :=
      h3_1md.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hwrap)
    have h_hi : (3 : ℝ) ^ Int.fract (x + δ) < 16 / 15 := by
      rw [hfr_add]
      have hexp : Int.fract x + δ - 1 < δ := by linarith [Int.fract_lt_one x]
      exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp).trans (h3d.trans (by norm_num))
    have h_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ Int.fract (x + δ) :=
      Real.one_le_rpow (by norm_num) (Int.fract_nonneg _)
    have h_lt3 : (3 : ℝ) ^ Int.fract x < 3 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1 : ℝ) < 3) (Int.fract_lt_one x)
    have h_phi1 : phi ((3 : ℝ) ^ Int.fract (x + δ)) = 78 := by
      unfold phi
      rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_right (fun h => by linarith), ite_eq_left (Or.inl h_hi)]
      norm_num
    have h_phi2 : phi ((3 : ℝ) ^ Int.fract x) = -12 := by
      unfold phi
      rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_left (by linarith),
        ite_eq_right (fun h => by linarith), ite_eq_left (Or.inr h_lo)]
      norm_num
    simp only [phiTilde, h_phi1, h_phi2]
    norm_num
  · have hwrap_lt : Int.fract x < 1 - δ := lt_of_not_ge hwrap
    have hwrap_neg : (if 1 - δ ≤ Int.fract x then (1 : ℤ) else 0) = 0 := ite_eq_right hwrap
    rw [hwrap_neg]
    have hfr_add : Int.fract (x + δ) = Int.fract x + δ := by
      have h1 : Int.fract (x + δ) = Int.fract (Int.fract x + δ) := by
        rw [← Int.fract_add_intCast (Int.fract x + δ) ⌊x⌋]
        congr 1
        simp only [Int.fract]
        ring
      rw [h1, Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) hδ0.le, by linarith⟩]
    set t := (3 : ℝ) ^ Int.fract x
    set t' := (3 : ℝ) ^ (Int.fract x + δ)
    have htt' : t < t' := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have ht'_bound : t' < t * (25 / 24) := by
      have : t' = t * (3 : ℝ) ^ δ := by
        simp only [t', t, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      rw [this]
      exact mul_lt_mul_of_pos_left h3d (Real.rpow_pos_of_pos (by norm_num) _)
    have ht_nonneg : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    have h_iff : ∀ r : ℝ, 25 / 24 < r → r ≤ 8 / 3 →
        (if 1 - δ ≤ Int.fract (x - Real.log r / Real.log 3) then (1 : ℤ) else 0) =
          (if t < r ∧ r ≤ t' then 1 else 0) := by
      intro r hr1 hr2
      exact if_eq_if ((h_cross r hr1 hr2).trans
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨hwrap_lt, h⟩⟩)
    rw [h_iff (16 / 15) (by norm_num) (by norm_num),
      h_iff (10 / 9) (by norm_num) (by norm_num), h_iff (4 / 3) (by norm_num) (by norm_num),
      h_iff (3 / 2) (by norm_num) (by norm_num), h_iff 2 (by norm_num) (by norm_num),
      h_iff (8 / 3) (by norm_num) (by norm_num)]
    simp only [phiTilde, hfr_add, phi]
    change ((if t' < 3 / 2 then (30 : ℤ) else 0) - (if 2 ≤ t' then 60 else 0) -
        (if 10 / 9 ≤ t' ∧ t' < 4 / 3 then 60 else 0) +
        (if t' < 16 / 15 ∨ 8 / 3 ≤ t' then 48 else 0)) -
      ((if t < 3 / 2 then 30 else 0) - (if 2 ≤ t then 60 else 0) -
        (if 10 / 9 ≤ t ∧ t < 4 / 3 then 60 else 0) +
        (if t < 16 / 15 ∨ 8 / 3 ≤ t then 48 else 0)) = _
    have h1 : (if t' < 3 / 2 then (1 : ℤ) else 0) - (if t < 3 / 2 then 1 else 0) =
        -(if t < 3 / 2 ∧ 3 / 2 ≤ t' then 1 else 0) := cross_Ico_lt_iff htt'
    have h2 : (if 2 ≤ t' then (1 : ℤ) else 0) - (if 2 ≤ t then 1 else 0) =
        (if t < 2 ∧ 2 ≤ t' then 1 else 0) := cross_Ico_le_iff htt'
    have h3 : (if 10 / 9 ≤ t' ∧ t' < 4 / 3 then (1 : ℤ) else 0) -
          (if 10 / 9 ≤ t ∧ t < 4 / 3 then 1 else 0) =
        (if t < 10 / 9 ∧ 10 / 9 ≤ t' then 1 else 0) -
          (if t < 4 / 3 ∧ 4 / 3 ≤ t' then 1 else 0) :=
      cross_Ico_band_iff htt' (fun ⟨ha, hb⟩ => by linarith)
    have h4 : (if t' < 16 / 15 ∨ 8 / 3 ≤ t' then (1 : ℤ) else 0) -
          (if t < 16 / 15 ∨ 8 / 3 ≤ t then 1 else 0) =
        -(if t < 16 / 15 ∧ 16 / 15 ≤ t' then 1 else 0) +
          (if t < 8 / 3 ∧ 8 / 3 ≤ t' then 1 else 0) := by
      have ha : (if t' < 16 / 15 ∨ 8 / 3 ≤ t' then (1 : ℤ) else 0) =
          (if t' < 16 / 15 then 1 else 0) + (if 8 / 3 ≤ t' then 1 else 0) := by
        by_cases h1 : t' < 16 / 15 <;> by_cases h2 : 8 / 3 ≤ t' <;> simp [h1, h2]; linarith
      have hb : (if t < 16 / 15 ∨ 8 / 3 ≤ t then (1 : ℤ) else 0) =
          (if t < 16 / 15 then 1 else 0) + (if 8 / 3 ≤ t then 1 else 0) := by
        by_cases h1 : t < 16 / 15 <;> by_cases h2 : 8 / 3 ≤ t <;> simp [h1, h2]; linarith
      rw [ha, hb]
      have ha' := cross_Ico_lt_iff (r := 16 / 15) htt'
      have hb' := cross_Ico_le_iff (r := 8 / 3) htt'
      linarith
    -- Rewrite each `if P then c else 0` as `c * if P then 1 else 0`
    have hc1 : ∀ P [Decidable P] (c : ℤ), (if P then c else 0) = c * (if P then 1 else 0) := by
      intro P _ c; split_ifs <;> ring
    simp only [hc1 (t' < 3 / 2) 30, hc1 (t < 3 / 2) 30, hc1 (2 ≤ t') 60, hc1 (2 ≤ t) 60,
      hc1 (10 / 9 ≤ t' ∧ t' < 4 / 3) 60, hc1 (10 / 9 ≤ t ∧ t < 4 / 3) 60,
      hc1 (t' < 16 / 15 ∨ 8 / 3 ≤ t') 48, hc1 (t < 16 / 15 ∨ 8 / 3 ≤ t) 48]
    linarith

lemma psiTilde_jump {y η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 48)
    (h4η : (4 : ℝ) ^ η < 25 / 24) :
    psiTilde (y - η) - psiTilde y =
      -90 * (if Int.fract y < η then 1 else 0) -
        5 * (if Int.fract (y - Real.log (4 / 3) / Real.log 4) < η then 1 else 0) +
        6 * (if Int.fract (y - Real.log (8 / 5) / Real.log 4) < η then 1 else 0) +
        5 * (if Int.fract (y - Real.log (5 / 3) / Real.log 4) < η then 1 else 0) +
        84 * (if Int.fract (y - Real.log 2 / Real.log 4) < η then 1 else 0) := by
  have h4_1mη : (2 : ℝ) < (4 : ℝ) ^ (1 - η) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, lt_div_iff₀ (by positivity)]
    linarith
  have h_cross : ∀ r : ℝ, 25 / 24 < r → r ≤ 2 →
      (Int.fract (y - Real.log r / Real.log 4) < η ↔
        η ≤ Int.fract y ∧ (4 : ℝ) ^ (Int.fract y - η) < r ∧
          r ≤ (4 : ℝ) ^ Int.fract y) := by
    intro r hr_gap hr_top
    set p := Real.log r / Real.log 4
    have hr0 : 0 < r := by linarith
    have hp0 : 0 ≤ p := div_nonneg (Real.log_nonneg (by linarith)) log_four_pos.le
    have hp_lt_1mη : p + η < 1 := by
      have hp_lt : p < 1 - η := by
        rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 4), rpow_four_log4_div hr0]
        exact hr_top.trans_lt h4_1mη
      linarith
    rw [fract_sub_lt_iff_mem_Ico hp0 hp_lt_1mη hη0]
    have h1 : p ≤ Int.fract y ↔ r ≤ (4 : ℝ) ^ Int.fract y := by
      rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 4), rpow_four_log4_div hr0]
    have h2 : Int.fract y < p + η ↔ (4 : ℝ) ^ (Int.fract y - η) < r := by
      rw [← sub_lt_iff_lt_add, ← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 4),
        rpow_four_log4_div hr0]
    have hp_ge_η : η < p := by
      rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 4), rpow_four_log4_div hr0]
      exact h4η.trans hr_gap
    rw [h1, h2]
    constructor
    · rintro ⟨ha, hb⟩
      have hfy : η ≤ Int.fract y := hp_ge_η.le.trans (h1.mpr ha)
      exact ⟨hfy, hb, ha⟩
    · rintro ⟨_, hb, ha⟩; exact ⟨ha, hb⟩
  by_cases hwrap : Int.fract y < η
  · have hwrap_pos : (if Int.fract y < η then (1 : ℤ) else 0) = 1 := ite_eq_left hwrap
    have h_false : ∀ r : ℝ, 25 / 24 < r → r ≤ 2 →
        (if Int.fract (y - Real.log r / Real.log 4) < η then (1 : ℤ) else 0) = 0 := by
      intro r hr1 hr2
      rw [ite_eq_right]
      rw [h_cross r hr1 hr2]
      intro ⟨h, _⟩
      linarith
    rw [hwrap_pos, h_false (4 / 3) (by norm_num) (by norm_num),
      h_false (8 / 5) (by norm_num) (by norm_num), h_false (5 / 3) (by norm_num) (by norm_num),
      h_false 2 (by norm_num) (by norm_num)]
    have hfr_sub : Int.fract (y - η) = Int.fract y - η + 1 := by
      have h1 : Int.fract (y - η) = Int.fract (Int.fract y - η + 1) := by
        rw [← Int.fract_add_intCast (Int.fract y - η + 1) (⌊y⌋ - 1)]
        congr 1
        simp only [Int.fract]
        push_cast
        ring
      rw [h1, Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg y], by linarith⟩]
    have h_lo : (2 : ℝ) ≤ (4 : ℝ) ^ Int.fract (y - η) := by
      rw [hfr_sub]
      exact h4_1mη.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Int.fract_nonneg y]))
    have h_hi : (4 : ℝ) ^ Int.fract y < 4 / 3 := by
      exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hwrap).trans (h4η.trans (by norm_num))
    have h_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ Int.fract y :=
      Real.one_le_rpow (by norm_num) (Int.fract_nonneg _)
    have h_psi1 : psi ((4 : ℝ) ^ Int.fract (y - η)) = -60 := by
      unfold psi
      rw [ite_eq_right (not_lt.mpr h_lo), ite_eq_left h_lo,
        ite_eq_right (fun h => by linarith), ite_eq_right (fun h => by linarith)]
      norm_num
    have h_psi2 : psi ((4 : ℝ) ^ Int.fract y) = 30 := by
      unfold psi
      rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_right (fun h => by linarith), ite_eq_right (fun h => by linarith)]
      norm_num
    simp only [psiTilde, h_psi1, h_psi2]
    norm_num
  · have hwrap_ge : η ≤ Int.fract y := le_of_not_gt hwrap
    have hwrap_neg : (if Int.fract y < η then (1 : ℤ) else 0) = 0 := ite_eq_right hwrap
    rw [hwrap_neg]
    have hfr_sub : Int.fract (y - η) = Int.fract y - η := by
      have h1 : Int.fract (y - η) = Int.fract (Int.fract y - η) := by
        rw [← Int.fract_add_intCast (Int.fract y - η) ⌊y⌋]
        congr 1
        simp only [Int.fract]
        ring
      rw [h1, Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one y]⟩]
    set s := (4 : ℝ) ^ Int.fract y
    set s' := (4 : ℝ) ^ (Int.fract y - η)
    have hs's : s' < s := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hs_bound : s < s' * (25 / 24) := by
      have : s = s' * (4 : ℝ) ^ η := by
        simp only [s, s', ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
        ring_nf
      rw [this]
      exact mul_lt_mul_of_pos_left h4η (Real.rpow_pos_of_pos (by norm_num) _)
    have hs'_pos : 0 < s' := Real.rpow_pos_of_pos (by norm_num) _
    have h_iff : ∀ r : ℝ, 25 / 24 < r → r ≤ 2 →
        (if Int.fract (y - Real.log r / Real.log 4) < η then (1 : ℤ) else 0) =
          (if s' < r ∧ r ≤ s then 1 else 0) := by
      intro r hr1 hr2
      exact if_eq_if ((h_cross r hr1 hr2).trans
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨hwrap_ge, h⟩⟩)
    rw [h_iff (4 / 3) (by norm_num) (by norm_num),
      h_iff (8 / 5) (by norm_num) (by norm_num), h_iff (5 / 3) (by norm_num) (by norm_num),
      h_iff 2 (by norm_num) (by norm_num)]
    simp only [psiTilde, hfr_sub, psi]
    change ((if s' < 2 then (30 : ℤ) else 0) - (if 2 ≤ s' then 60 else 0) -
        (if 8 / 5 ≤ s' ∧ s' < 2 then 6 else 0) +
        (if 4 / 3 ≤ s' ∧ s' < 5 / 3 then 5 else 0)) -
      ((if s < 2 then 30 else 0) - (if 2 ≤ s then 60 else 0) -
        (if 8 / 5 ≤ s ∧ s < 2 then 6 else 0) +
        (if 4 / 3 ≤ s ∧ s < 5 / 3 then 5 else 0)) = _
    have h1 : (if s' < 2 then (1 : ℤ) else 0) - (if s < 2 then 1 else 0) =
        (if s' < 2 ∧ 2 ≤ s then 1 else 0) := by
      have := cross_Ico_lt_iff (r := 2) hs's
      linarith
    have h2 : (if 2 ≤ s' then (1 : ℤ) else 0) - (if 2 ≤ s then 1 else 0) =
        -(if s' < 2 ∧ 2 ≤ s then 1 else 0) := by
      have := cross_Ico_le_iff (r := 2) hs's
      linarith
    have h3 : (if 8 / 5 ≤ s' ∧ s' < 2 then (1 : ℤ) else 0) -
          (if 8 / 5 ≤ s ∧ s < 2 then 1 else 0) =
        -(if s' < 8 / 5 ∧ 8 / 5 ≤ s then 1 else 0) +
          (if s' < 2 ∧ 2 ≤ s then 1 else 0) := by
      have := cross_Ico_band_iff (a := 8 / 5) (b := 2) hs's (fun ⟨ha, hb⟩ => by linarith)
      linarith
    have h4 : (if 4 / 3 ≤ s' ∧ s' < 5 / 3 then (1 : ℤ) else 0) -
          (if 4 / 3 ≤ s ∧ s < 5 / 3 then 1 else 0) =
        -(if s' < 4 / 3 ∧ 4 / 3 ≤ s then 1 else 0) +
          (if s' < 5 / 3 ∧ 5 / 3 ≤ s then 1 else 0) := by
      have := cross_Ico_band_iff (a := 4 / 3) (b := 5 / 3) hs's (fun ⟨ha, hb⟩ => by linarith)
      linarith
    have hc1 : ∀ P [Decidable P] (c : ℤ), (if P then c else 0) = c * (if P then 1 else 0) := by
      intro P _ c; split_ifs <;> ring
    simp only [hc1 (s' < 2) 30, hc1 (s < 2) 30, hc1 (2 ≤ s') 60, hc1 (2 ≤ s) 60,
      hc1 (8 / 5 ≤ s' ∧ s' < 2) 6, hc1 (8 / 5 ≤ s ∧ s < 2) 6,
      hc1 (4 / 3 ≤ s' ∧ s' < 5 / 3) 5, hc1 (4 / 3 ≤ s ∧ s < 5 / 3) 5]
    linarith

lemma phiSeq_diff (b : Bracket) (hδ : b.delta < 1 / 48) (k : ℤ) :
    phiSeq (k + b.q) - phiSeq k =
      90 * H_ind b 0 k + 60 * H_ind b 0 (k - 1) - 30 * H_ind b 1 (k + 1) -
        60 * H_ind b 1 k + 48 * H_ind b 1 (k - 1) - 48 * H_ind b 2 (k - 2) -
        60 * H_ind b 3 k := by
  have hq : phiSeq (k + b.q) = phiTilde ((k : ℝ) * alpha + b.delta) := by
    simp only [phiSeq]
    have h1 : ((k + b.q : ℤ) : ℝ) * alpha = ((k : ℝ) * alpha + b.delta) + (b.p : ℤ) := by
      simp only [Bracket.delta]
      push_cast
      ring
    rw [h1, phiTilde_add_int]
  rw [hq, phiSeq, phiTilde_jump (x := (k : ℝ) * alpha) (δ := b.delta) b.delta_pos hδ]
  have hf0 : Int.fract ((k : ℝ) * alpha) = Int.fract ((k : ℝ) * alpha - theta 0) := by
    simp [theta]
  have hf1 : Int.fract ((k : ℝ) * alpha - Real.log (16 / 15) / Real.log 3) =
      Int.fract (((k - 2 : ℤ) : ℝ) * alpha - theta 2) := by
    have hlog : Real.log (16 / 15 : ℝ) / Real.log 3 =
        theta 2 + 2 * alpha - 3 := by
      simp only [theta, alpha]
      have h1 : Real.log (16 / 15 : ℝ) = Real.log ((9 / 5 : ℝ) * 4 ^ 2 / 3 ^ 3) := by norm_num
      rw [h1, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      field_simp [ne_of_gt log_three_pos]
    rw [hlog, ← Int.fract_add_intCast _ (-3)]
    congr 1
    push_cast
    ring
  have hf2 : Int.fract ((k : ℝ) * alpha - Real.log (10 / 9) / Real.log 3) =
      Int.fract ((k : ℝ) * alpha - theta 3) := rfl
  have hf3 : Int.fract ((k : ℝ) * alpha - Real.log (4 / 3) / Real.log 3) =
      Int.fract (((k - 1 : ℤ) : ℝ) * alpha - theta 0) := by
    have hlog : Real.log (4 / 3 : ℝ) / Real.log 3 = theta 0 + alpha - 1 := by
      simp only [theta, alpha,
        Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
      field_simp [ne_of_gt log_three_pos]
      ring
    rw [hlog, ← Int.fract_add_intCast _ (-1)]
    congr 1
    push_cast
    ring
  have hf4 : Int.fract ((k : ℝ) * alpha - Real.log (3 / 2) / Real.log 3) =
      Int.fract (((k + 1 : ℤ) : ℝ) * alpha - theta 1) := by
    have hlog : Real.log (3 / 2 : ℝ) / Real.log 3 = theta 1 - alpha + 1 := by
      simp only [theta, alpha]
      have h1 : Real.log (3 / 2 : ℝ) = Real.log (2 * 3 / 4 : ℝ) := by norm_num
      rw [h1, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by norm_num)]
      field_simp [ne_of_gt log_three_pos]
      ring
    rw [hlog, ← Int.fract_add_intCast _ 1]
    congr 1
    push_cast
    ring
  have hf5 : Int.fract ((k : ℝ) * alpha - Real.log 2 / Real.log 3) =
      Int.fract ((k : ℝ) * alpha - theta 1) := rfl
  have hf6 : Int.fract ((k : ℝ) * alpha - Real.log (8 / 3) / Real.log 3) =
      Int.fract (((k - 1 : ℤ) : ℝ) * alpha - theta 1) := by
    have hlog : Real.log (8 / 3 : ℝ) / Real.log 3 = theta 1 + alpha - 1 := by
      simp only [theta, alpha]
      have h1 : Real.log (8 / 3 : ℝ) = Real.log (2 * 4 / 3 : ℝ) := by norm_num
      rw [h1, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by norm_num)]
      field_simp [ne_of_gt log_three_pos]
    rw [hlog, ← Int.fract_add_intCast _ (-1)]
    congr 1
    push_cast
    ring
  simp only [H_ind, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
  ring

lemma psiSeq_diff (b : Bracket) (hδ : b.delta < 1 / 48) (k : ℤ) :
    psiSeq (k + b.p) - psiSeq k =
      -90 * K_ind b 0 k - 5 * K_ind b 0 (k + 1) + 84 * K_ind b 1 k +
        6 * K_ind b 2 k + 5 * K_ind b 3 (k + 1) := by
  have hp : psiSeq (k + b.p) = psiTilde ((k : ℝ) / alpha - b.delta / alpha) := by
    simp only [psiSeq]
    have h1 : ((k + b.p : ℤ) : ℝ) / alpha =
        ((k : ℝ) / alpha - b.delta / alpha) + (b.q : ℤ) := by
      simp only [Bracket.delta]
      push_cast
      field_simp [ne_of_gt alpha_pos]
      ring
    rw [h1, psiTilde_add_int]
  have hη0 : 0 < b.delta / alpha := div_pos b.delta_pos alpha_pos
  have hη : b.delta / alpha < 1 / 48 :=
    (div_lt_self b.delta_pos one_lt_alpha).trans hδ
  have h4η : (4 : ℝ) ^ (b.delta / alpha) < 25 / 24 := by
    rw [rpow_four_div_alpha]
    exact rpow_three_lt_of_lt hδ
  rw [hp, psiSeq, psiTilde_jump hη0 hη h4η]
  have hf0 : Int.fract ((k : ℝ) / alpha) = Int.fract ((k : ℝ) / alpha - theta' 0) := by
    simp [theta']
  have hf1 : Int.fract ((k : ℝ) / alpha - Real.log (4 / 3) / Real.log 4) =
      Int.fract (((k + 1 : ℤ) : ℝ) / alpha - theta' 0) := by
    have hlog : Real.log (4 / 3 : ℝ) / Real.log 4 = theta' 0 + 1 - 1 / alpha := by
      simp only [theta', alpha,
        Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
      field_simp [ne_of_gt log_three_pos, ne_of_gt log_four_pos]
      ring
    rw [hlog, ← Int.fract_add_intCast _ 1]
    congr 1
    push_cast
    ring
  have hf2 : Int.fract ((k : ℝ) / alpha - Real.log (8 / 5) / Real.log 4) =
      Int.fract ((k : ℝ) / alpha - theta' 2) := rfl
  have hf3 : Int.fract ((k : ℝ) / alpha - Real.log (5 / 3) / Real.log 4) =
      Int.fract (((k + 1 : ℤ) : ℝ) / alpha - theta' 3) := by
    have hlog : Real.log (5 / 3 : ℝ) / Real.log 4 = theta' 3 + 1 - 1 / alpha := by
      simp only [theta', alpha]
      have h1 : Real.log (5 / 3 : ℝ) = Real.log ((5 / 4 : ℝ) * 4 / 3) := by norm_num
      rw [h1, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by norm_num)]
      field_simp [ne_of_gt log_three_pos, ne_of_gt log_four_pos]
    rw [hlog, ← Int.fract_add_intCast _ 1]
    congr 1
    push_cast
    ring
  have hf4 : Int.fract ((k : ℝ) / alpha - Real.log 2 / Real.log 4) =
      Int.fract ((k : ℝ) / alpha - theta' 1) := rfl
  simp only [K_ind, hf0, hf1, hf2, hf3, hf4]
  ring

lemma summation_by_parts {c : ℕ → ℤ} {β : ℝ} (hβ : 1 < β) {m : ℕ} (_hm : 1 ≤ m)
    (hc : Summable (fun k : ℕ => (c k : ℝ) / β ^ k)) :
    (β ^ m - 1) * (∑' k : ℕ, (c k : ℝ) / β ^ k) =
      (∑ k ∈ Finset.range m, (c k : ℝ) * β ^ (m - k)) +
        ∑' k : ℕ, ((c (k + m) - c k : ℤ) : ℝ) / β ^ k := by
  have hβ0 : β ≠ 0 := by linarith
  have h_shift : Summable (fun k : ℕ => (c (k + m) : ℝ) / β ^ k) := by
    have h1 : Summable (fun k : ℕ => (c (k + m) : ℝ) / β ^ (k + m)) :=
      (summable_nat_add_iff m).mpr hc
    have h2 : (fun k : ℕ => (c (k + m) : ℝ) / β ^ k) =
        fun k : ℕ => β ^ m * ((c (k + m) : ℝ) / β ^ (k + m)) := by
      ext k
      rw [pow_add]
      field_simp
    rw [h2]
    exact h1.mul_left _
  have h_mul : β ^ m * (∑' k : ℕ, (c k : ℝ) / β ^ k) =
      (∑ k ∈ Finset.range m, (c k : ℝ) * β ^ (m - k)) +
        ∑' k : ℕ, (c (k + m) : ℝ) / β ^ k := by
    rw [← Summable.sum_add_tsum_nat_add m hc, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      calc β ^ m * ((c k : ℝ) / β ^ k)
          = (c k : ℝ) * (β ^ m * (β ^ k)⁻¹) := by ring
        _ = (c k : ℝ) * β ^ (m - k) := by rw [pow_sub₀ _ hβ0 hk.le]
    · rw [← tsum_mul_left]
      congr 1
      ext k
      rw [pow_add]
      field_simp
  have h_sub : (β ^ m - 1) * (∑' k : ℕ, (c k : ℝ) / β ^ k) =
      β ^ m * (∑' k : ℕ, (c k : ℝ) / β ^ k) - ∑' k : ℕ, (c k : ℝ) / β ^ k := by ring
  rw [h_sub, h_mul, add_sub_assoc]
  congr 1
  rw [← h_shift.tsum_sub hc]
  refine tsum_congr fun k => ?_
  push_cast
  ring

lemma three_rpow_alpha : (3 : ℝ) ^ alpha = 4 := rpow_three_log3_div (by norm_num)

lemma four_rpow_inv_alpha : (4 : ℝ) ^ (1 / alpha) = 3 := by
  simpa using rpow_four_div_alpha 1

private lemma two_pow_three_pow_ne_two_mul (a b p q : ℕ) :
    (4 : ℕ) ^ a * 3 ^ b ≠ 2 * 4 ^ p * 3 ^ q := by
  intro h
  have h1 : (2 : ℕ) ^ (2 * a) * 3 ^ b = 2 ^ (2 * p + 1) * 3 ^ q := by
    calc (2 : ℕ) ^ (2 * a) * 3 ^ b
        = (2 ^ 2) ^ a * 3 ^ b := by rw [pow_mul]
      _ = 4 ^ a * 3 ^ b := by norm_num
      _ = 2 * 4 ^ p * 3 ^ q := h
      _ = 2 * (2 ^ 2) ^ p * 3 ^ q := by norm_num
      _ = 2 ^ (2 * p + 1) * 3 ^ q := by rw [← pow_mul]; ring
  have hv := congr_arg (padicValNat 2) h1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : ∀ m : ℕ, padicValNat 2 (3 ^ m) = 0 := fun m =>
    padicValNat.eq_zero_of_not_dvd
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
        ((by decide : Nat.Coprime 2 3).pow_right m))
  rw [padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.prime_pow, padicValNat.prime_pow, hc b, hc q] at hv
  omega

private lemma five_not_dvd_two_mul_three_pow (a b : ℕ) : ¬(5 ∣ 2 ^ a * 3 ^ b) := by
  intro h
  have hcop : Nat.Coprime 5 (2 ^ a * 3 ^ b) :=
    Nat.Coprime.mul_right ((by decide : Nat.Coprime 5 2).pow_right a)
      ((by decide : Nat.Coprime 5 3).pow_right b)
  exact (by decide : 5 ≠ 1) (Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd h (dvd_refl 5)))

private lemma four_zpow_mul_toNat (k : ℤ) :
    (4 : ℝ) ^ k * (4 : ℝ) ^ (-k).toNat = (4 : ℝ) ^ k.toNat := by
  have h : k + ((-k).toNat : ℤ) = (k.toNat : ℤ) := by omega
  rw [← zpow_natCast (4 : ℝ) (-k).toNat, ← zpow_add₀ (by norm_num), h, zpow_natCast]

private lemma three_zpow_mul_toNat (n : ℤ) :
    (3 : ℝ) ^ n * (3 : ℝ) ^ (-n).toNat = (3 : ℝ) ^ n.toNat := by
  have h : n + ((-n).toNat : ℤ) = (n.toNat : ℤ) := by omega
  rw [← zpow_natCast (3 : ℝ) (-n).toNat, ← zpow_add₀ (by norm_num), h, zpow_natCast]

lemma k_alpha_sub_theta_ne_int (i : Fin 4) (k : ℤ) (hik : ¬(i = 0 ∧ k = 0)) (n : ℤ) :
    (k : ℝ) * alpha - theta i ≠ n := by
  intro heq
  have hpow : (3 : ℝ) ^ ((k : ℝ) * alpha) = (3 : ℝ) ^ theta i * (3 : ℝ) ^ (n : ℝ) := by
    have h1 : (k : ℝ) * alpha = theta i + (n : ℝ) := by linarith
    rw [h1, Real.rpow_add (by norm_num)]
  have hlhs : (3 : ℝ) ^ ((k : ℝ) * alpha) = (4 : ℝ) ^ (k : ℝ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), three_rpow_alpha]
  rw [hlhs] at hpow
  have hzpow : (4 : ℝ) ^ k = (3 : ℝ) ^ theta i * (3 : ℝ) ^ n := by
    simpa [Real.rpow_intCast] using hpow
  fin_cases i <;> dsimp only at hzpow
  · exact hik ⟨rfl, by
      by_contra hk0
      simp only [theta, sub_zero] at heq
      exact int_mul_alpha_ne_int hk0 n heq⟩
  · change (4 : ℝ) ^ k = (3 : ℝ) ^ theta 1 * (3 : ℝ) ^ n at hzpow
    have hth : (3 : ℝ) ^ theta 1 = 2 := rpow_three_log3_div (by norm_num)
    rw [hth] at hzpow
    have hmul : (4 : ℝ) ^ k * (4 : ℝ) ^ (-k).toNat * (3 : ℝ) ^ (-n).toNat =
        2 * (4 : ℝ) ^ (-k).toNat * ((3 : ℝ) ^ n * (3 : ℝ) ^ (-n).toNat) := by
      rw [hzpow]; ring
    rw [four_zpow_mul_toNat, three_zpow_mul_toNat] at hmul
    have hnat : 4 ^ k.toNat * 3 ^ (-n).toNat = 2 * 4 ^ (-k).toNat * 3 ^ n.toNat := by
      exact_mod_cast hmul
    exact two_pow_three_pow_ne_two_mul k.toNat (-n).toNat (-k).toNat n.toNat hnat
  · change (4 : ℝ) ^ k = (3 : ℝ) ^ theta 2 * (3 : ℝ) ^ n at hzpow
    have hth : (3 : ℝ) ^ theta 2 = 9 / 5 := rpow_three_log3_div (by norm_num)
    rw [hth] at hzpow
    have hmul : (5 : ℝ) * ((4 : ℝ) ^ k * (4 : ℝ) ^ (-k).toNat) * (3 : ℝ) ^ (-n).toNat =
        9 * (4 : ℝ) ^ (-k).toNat * ((3 : ℝ) ^ n * (3 : ℝ) ^ (-n).toNat) := by
      rw [hzpow]; ring
    rw [four_zpow_mul_toNat, three_zpow_mul_toNat] at hmul
    have hnat : 5 * 4 ^ k.toNat * 3 ^ (-n).toNat = 9 * 4 ^ (-k).toNat * 3 ^ n.toNat := by
      exact_mod_cast hmul
    have h23 : 5 * (4 ^ k.toNat * 3 ^ (-n).toNat) = 2 ^ (2 * (-k).toNat) * 3 ^ (n.toNat + 2) := by
      calc 5 * (4 ^ k.toNat * 3 ^ (-n).toNat) = 5 * 4 ^ k.toNat * 3 ^ (-n).toNat := by ring
        _ = 9 * 4 ^ (-k).toNat * 3 ^ n.toNat := hnat
        _ = (2 ^ 2) ^ (-k).toNat * (3 ^ n.toNat * 3 ^ 2) := by norm_num; ring
        _ = 2 ^ (2 * (-k).toNat) * 3 ^ (n.toNat + 2) := by rw [← pow_mul, ← pow_add]
    exact five_not_dvd_two_mul_three_pow (2 * (-k).toNat) (n.toNat + 2)
      ⟨4 ^ k.toNat * 3 ^ (-n).toNat, h23.symm⟩
  · change (4 : ℝ) ^ k = (3 : ℝ) ^ theta 3 * (3 : ℝ) ^ n at hzpow
    have hth : (3 : ℝ) ^ theta 3 = 10 / 9 := rpow_three_log3_div (by norm_num)
    rw [hth] at hzpow
    have hmul : (9 : ℝ) * ((4 : ℝ) ^ k * (4 : ℝ) ^ (-k).toNat) * (3 : ℝ) ^ (-n).toNat =
        10 * (4 : ℝ) ^ (-k).toNat * ((3 : ℝ) ^ n * (3 : ℝ) ^ (-n).toNat) := by
      rw [hzpow]; ring
    rw [four_zpow_mul_toNat, three_zpow_mul_toNat] at hmul
    have hnat : 9 * 4 ^ k.toNat * 3 ^ (-n).toNat = 10 * 4 ^ (-k).toNat * 3 ^ n.toNat := by
      exact_mod_cast hmul
    have h23 : 5 * (2 ^ (2 * (-k).toNat + 1) * 3 ^ n.toNat) =
        2 ^ (2 * k.toNat) * 3 ^ ((-n).toNat + 2) := by
      calc 5 * (2 ^ (2 * (-k).toNat + 1) * 3 ^ n.toNat)
          = 10 * (2 ^ 2) ^ (-k).toNat * 3 ^ n.toNat := by rw [← pow_mul]; ring
        _ = 10 * 4 ^ (-k).toNat * 3 ^ n.toNat := by norm_num
        _ = 9 * 4 ^ k.toNat * 3 ^ (-n).toNat := hnat.symm
        _ = (2 ^ 2) ^ k.toNat * (3 ^ (-n).toNat * 3 ^ 2) := by norm_num; ring
        _ = 2 ^ (2 * k.toNat) * 3 ^ ((-n).toNat + 2) := by rw [← pow_mul, ← pow_add]
    exact five_not_dvd_two_mul_three_pow (2 * k.toNat) ((-n).toNat + 2)
      ⟨2 ^ (2 * (-k).toNat + 1) * 3 ^ n.toNat, h23.symm⟩

lemma k_div_alpha_sub_theta'_ne_int (i : Fin 4) (k : ℤ) (hik : ¬(i = 0 ∧ k = 0)) (n : ℤ) :
    (k : ℝ) / alpha - theta' i ≠ n := by
  intro heq
  have hpow : (4 : ℝ) ^ ((k : ℝ) / alpha) = (4 : ℝ) ^ theta' i * (4 : ℝ) ^ (n : ℝ) := by
    have h1 : (k : ℝ) / alpha = theta' i + (n : ℝ) := by linarith
    rw [h1, Real.rpow_add (by norm_num)]
  have hlhs : (4 : ℝ) ^ ((k : ℝ) / alpha) = (3 : ℝ) ^ (k : ℝ) := rpow_four_div_alpha k
  rw [hlhs] at hpow
  have hzpow : (3 : ℝ) ^ k = (4 : ℝ) ^ theta' i * (4 : ℝ) ^ n := by
    simpa [Real.rpow_intCast] using hpow
  fin_cases i <;> dsimp only at hzpow
  · exact hik ⟨rfl, by
      by_contra hk0
      simp only [theta', sub_zero] at heq
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, div_eq_zero_iff] at heq
        rcases heq with h | h
        · exact hk0 (Int.cast_eq_zero.mp h)
        · exact (ne_of_gt alpha_pos) h
      have hmul : (n : ℝ) * alpha = k := by
        rw [← heq]
        field_simp [ne_of_gt alpha_pos]
      exact int_mul_alpha_ne_int hn0 k hmul⟩
  · change (3 : ℝ) ^ k = (4 : ℝ) ^ theta' 1 * (4 : ℝ) ^ n at hzpow
    have hth : (4 : ℝ) ^ theta' 1 = 2 := rpow_four_log4_div (by norm_num)
    rw [hth] at hzpow
    have hmul : (3 : ℝ) ^ k * (3 : ℝ) ^ (-k).toNat * (4 : ℝ) ^ (-n).toNat =
        2 * (3 : ℝ) ^ (-k).toNat * ((4 : ℝ) ^ n * (4 : ℝ) ^ (-n).toNat) := by
      rw [hzpow]; ring
    rw [three_zpow_mul_toNat, four_zpow_mul_toNat] at hmul
    have hnat : 3 ^ k.toNat * 4 ^ (-n).toNat = 2 * 3 ^ (-k).toNat * 4 ^ n.toNat := by
      exact_mod_cast hmul
    exact two_pow_three_pow_ne_two_mul (-n).toNat k.toNat n.toNat (-k).toNat (by linarith)
  · change (3 : ℝ) ^ k = (4 : ℝ) ^ theta' 2 * (4 : ℝ) ^ n at hzpow
    have hth : (4 : ℝ) ^ theta' 2 = 8 / 5 := rpow_four_log4_div (by norm_num)
    rw [hth] at hzpow
    have hmul : (5 : ℝ) * ((3 : ℝ) ^ k * (3 : ℝ) ^ (-k).toNat) * (4 : ℝ) ^ (-n).toNat =
        8 * (3 : ℝ) ^ (-k).toNat * ((4 : ℝ) ^ n * (4 : ℝ) ^ (-n).toNat) := by
      rw [hzpow]; ring
    rw [three_zpow_mul_toNat, four_zpow_mul_toNat] at hmul
    have hnat : 5 * 3 ^ k.toNat * 4 ^ (-n).toNat = 8 * 3 ^ (-k).toNat * 4 ^ n.toNat := by
      exact_mod_cast hmul
    have h23 : 5 * (3 ^ k.toNat * 4 ^ (-n).toNat) =
        2 ^ (2 * n.toNat + 3) * 3 ^ (-k).toNat := by
      calc 5 * (3 ^ k.toNat * 4 ^ (-n).toNat) = 5 * 3 ^ k.toNat * 4 ^ (-n).toNat := by ring
        _ = 8 * 3 ^ (-k).toNat * 4 ^ n.toNat := hnat
        _ = 2 ^ 3 * (2 ^ 2) ^ n.toNat * 3 ^ (-k).toNat := by norm_num; ring
        _ = 2 ^ (2 * n.toNat + 3) * 3 ^ (-k).toNat := by rw [← pow_mul]; ring
    exact five_not_dvd_two_mul_three_pow (2 * n.toNat + 3) (-k).toNat
      ⟨3 ^ k.toNat * 4 ^ (-n).toNat, h23.symm⟩
  · change (3 : ℝ) ^ k = (4 : ℝ) ^ theta' 3 * (4 : ℝ) ^ n at hzpow
    have hth : (4 : ℝ) ^ theta' 3 = 5 / 4 := rpow_four_log4_div (by norm_num)
    rw [hth] at hzpow
    have hmul : (4 : ℝ) * ((3 : ℝ) ^ k * (3 : ℝ) ^ (-k).toNat) * (4 : ℝ) ^ (-n).toNat =
        5 * (3 : ℝ) ^ (-k).toNat * ((4 : ℝ) ^ n * (4 : ℝ) ^ (-n).toNat) := by
      rw [hzpow]; ring
    rw [three_zpow_mul_toNat, four_zpow_mul_toNat] at hmul
    have hnat : 4 * 3 ^ k.toNat * 4 ^ (-n).toNat = 5 * 3 ^ (-k).toNat * 4 ^ n.toNat := by
      exact_mod_cast hmul
    have h23 : 5 * (3 ^ (-k).toNat * 4 ^ n.toNat) =
        2 ^ (2 * (-n).toNat + 2) * 3 ^ k.toNat := by
      calc 5 * (3 ^ (-k).toNat * 4 ^ n.toNat) = 5 * 3 ^ (-k).toNat * 4 ^ n.toNat := by ring
        _ = 4 * 3 ^ k.toNat * 4 ^ (-n).toNat := hnat.symm
        _ = 2 ^ 2 * (2 ^ 2) ^ (-n).toNat * 3 ^ k.toNat := by norm_num; ring
        _ = 2 ^ (2 * (-n).toNat + 2) * 3 ^ k.toNat := by rw [← pow_mul]; ring
    exact five_not_dvd_two_mul_three_pow (2 * (-n).toNat + 2) k.toNat
      ⟨3 ^ (-k).toNat * 4 ^ n.toNat, h23.symm⟩

lemma exists_delta_H_ind_zero (i : Fin 4) (k : ℤ) (_hik : ¬(i = 0 ∧ k = 0)) :
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 → H_ind b i k = 0 := by
  have hne : Int.fract ((k : ℝ) * alpha - theta i) ≠ 1 := (Int.fract_lt_one _).ne
  have h_lt : Int.fract ((k : ℝ) * alpha - theta i) < 1 := Int.fract_lt_one _
  refine ⟨1 - Int.fract ((k : ℝ) * alpha - theta i), sub_pos.mpr h_lt, fun b hb => ?_⟩
  simp only [H_ind]
  exact ite_eq_right (not_le.mpr (by linarith))

lemma exists_delta_K_ind_zero (i : Fin 4) (k : ℤ) (hik : ¬(i = 0 ∧ k = 0)) :
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 → K_ind b i k = 0 := by
  have hne : Int.fract ((k : ℝ) / alpha - theta' i) ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    rcases h0 with ⟨n, hn⟩
    exact k_div_alpha_sub_theta'_ne_int i k hik n hn.symm
  have hpos : 0 < Int.fract ((k : ℝ) / alpha - theta' i) :=
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)
  refine ⟨alpha * Int.fract ((k : ℝ) / alpha - theta' i),
    mul_pos alpha_pos hpos, fun b hb => ?_⟩
  simp only [K_ind]
  have hdiv : Int.fract ((k : ℝ) / alpha - theta' i) > b.delta / alpha :=
    (div_lt_iff₀ alpha_pos).mpr (by linarith)
  exact ite_eq_right (not_lt.mpr hdiv.le)

noncomputable def A_q (b : Bracket) : ℤ :=
  ∑ k ∈ Finset.range b.q, phiSeq k * 4 ^ (b.q - k)

noncomputable def B_p (b : Bracket) : ℤ :=
  ∑ k ∈ Finset.range b.p, psiSeq k * 3 ^ (b.p - k)

noncomputable def N_val (b : Bracket) : ℤ :=
  (3 ^ b.p - 1) * A_q b + (4 ^ b.q - 1) * (B_p b - 90)

lemma summable_H_div (b : Bracket) (i : Fin 4) :
    Summable (fun k : ℕ => (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective
  · intro k
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))]
    have hH : |(H_ind b i (k + 1 : ℕ) : ℝ)| ≤ 1 := by
      simp only [H_ind]
      split_ifs <;> norm_num
    rw [one_div, inv_pow, div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right hH
      (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (k + 1)))

lemma summable_K_div (b : Bracket) (i : Fin 4) :
    Summable (fun k : ℕ => (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 3 : ℝ) ^ (k + 1)) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective
  · intro k
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k + 1))]
    have hK : |(K_ind b i (k + 1 : ℕ) : ℝ)| ≤ 1 := by
      simp only [K_ind]
      split_ifs <;> norm_num
    rw [one_div, inv_pow, div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right hK
      (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (k + 1)))

/-- **Proposition 6.2 (Return identity)**: for all sufficiently late brackets,
`(4^q - 1)(3^p - 1)(180c - 32) - N` equals the lacunary sum of visit indicators. -/
theorem proposition_6_2 :
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 →
      ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * (180 * c_const - 32) -
          (N_val b : ℝ) =
        ((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) *
            (∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)) -
          ((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) *
            (∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)) := by
  obtain ⟨d1, hd1, hH0m1⟩ := exists_delta_H_ind_zero 0 (-1) (by decide)
  obtain ⟨d2, hd2, hH11⟩ := exists_delta_H_ind_zero 1 1 (by decide)
  obtain ⟨d3, hd3, hH10⟩ := exists_delta_H_ind_zero 1 0 (by decide)
  obtain ⟨d4, hd4, hH1m1⟩ := exists_delta_H_ind_zero 1 (-1) (by decide)
  obtain ⟨d5, hd5, hH2m2⟩ := exists_delta_H_ind_zero 2 (-2) (by decide)
  obtain ⟨d6, hd6, hH2m1⟩ := exists_delta_H_ind_zero 2 (-1) (by decide)
  obtain ⟨d7, hd7, hH20⟩ := exists_delta_H_ind_zero 2 0 (by decide)
  obtain ⟨d8, hd8, hH30⟩ := exists_delta_H_ind_zero 3 0 (by decide)
  obtain ⟨e1, he1, hK01⟩ := exists_delta_K_ind_zero 0 1 (by decide)
  obtain ⟨e2, he2, hK10⟩ := exists_delta_K_ind_zero 1 0 (by decide)
  obtain ⟨e3, he3, hK20⟩ := exists_delta_K_ind_zero 2 0 (by decide)
  obtain ⟨e4, he4, hK31⟩ := exists_delta_K_ind_zero 3 1 (by decide)
  set δ0 := min (1 / 48) (min d1 (min d2 (min d3 (min d4 (min d5 (min d6 (min d7 (min d8
    (min e1 (min e2 (min e3 e4)))))))))))
  refine ⟨δ0, by positivity, fun b hb => ?_⟩
  simp only [δ0, lt_min_iff] at hb
  rcases hb with ⟨hδ, hbd1, hbd2, hbd3, hbd4, hbd5, hbd6, hbd7, hbd8, hbe1, hbe2, hbe3, hbe4⟩
  have h4q : ((4 ^ b.q - 1 : ℤ) : ℝ) * sigma4 =
      (A_q b : ℝ) +
        ∑' k : ℕ, ((phiSeq (k + b.q) - phiSeq k : ℤ) : ℝ) / (4 : ℝ) ^ k := by
    have h1 := summation_by_parts (c := fun k : ℕ => phiSeq k) (by norm_num : (1 : ℝ) < 4)
      b.q_pos summable_phiSeq_div
    have h4q_eq : ((4 ^ b.q - 1 : ℤ) : ℝ) = (4 : ℝ) ^ b.q - 1 := by push_cast; ring
    have hAq_eq : (A_q b : ℝ) =
        ∑ k ∈ Finset.range b.q, (phiSeq k : ℝ) * (4 : ℝ) ^ (b.q - k) := by
      simp only [A_q]
      push_cast
      rfl
    rw [h4q_eq, hAq_eq]
    simpa [sigma4, Nat.cast_add] using h1
  have h3p : ((3 ^ b.p - 1 : ℤ) : ℝ) * sigma3 =
      (B_p b : ℝ) +
        ∑' k : ℕ, ((psiSeq (k + b.p) - psiSeq k : ℤ) : ℝ) / (3 : ℝ) ^ k := by
    have h1 := summation_by_parts (c := fun k : ℕ => psiSeq k) (by norm_num : (1 : ℝ) < 3)
      b.p_pos summable_psiSeq_div
    have h3p_eq : ((3 ^ b.p - 1 : ℤ) : ℝ) = (3 : ℝ) ^ b.p - 1 := by push_cast; ring
    have hBp_eq : (B_p b : ℝ) =
        ∑ k ∈ Finset.range b.p, (psiSeq k : ℝ) * (3 : ℝ) ^ (b.p - k) := by
      simp only [B_p]
      push_cast
      rfl
    rw [h3p_eq, hBp_eq]
    simpa [sigma3, Nat.cast_add] using h1
  have hc_eq : 180 * c_const - 32 = sigma4 + sigma3 := by
    simp only [c_const]
    ring
  -- Helper lemmas for shifting `tsum` over `ℕ`
  have hS_H : ∀ i : Fin 4,
      Summable (fun k : ℕ => (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)) :=
    summable_H_div b
  have hS_H0 : ∀ i : Fin 4, Summable (fun k : ℕ => (H_ind b i k : ℝ) / (4 : ℝ) ^ k) := by
    intro i
    rw [← summable_nat_add_iff 1]
    exact (hS_H i).congr fun k => by push_cast; rfl
  have hS_Hm1 : ∀ i : Fin 4,
      Summable (fun k : ℕ => (H_ind b i (k - 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) := by
    intro i
    rw [← summable_nat_add_iff 1]
    refine ((hS_H0 i).mul_left (1 / 4 : ℝ)).congr fun k => ?_
    rw [pow_succ']
    field_simp
    push_cast
    ring_nf
  have hS_Hm2 : ∀ i : Fin 4,
      Summable (fun k : ℕ => (H_ind b i (k - 2 : ℤ) : ℝ) / (4 : ℝ) ^ k) := by
    intro i
    rw [← summable_nat_add_iff 1]
    refine ((hS_Hm1 i).mul_left (1 / 4 : ℝ)).congr fun k => ?_
    rw [pow_succ']
    field_simp
    push_cast
    ring_nf
  have hS_Hp1 : ∀ i : Fin 4,
      Summable (fun k : ℕ => (H_ind b i (k + 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) := by
    intro i
    refine ((hS_H i).mul_left 4).congr fun k => ?_
    rw [pow_succ']
    field_simp
    push_cast
    rfl
  -- Evaluate each shifted `tsum` in terms of `S_H i := ∑' k, H_ind b i (k + 1) / 4^(k+1)`
  let SH : Fin 4 → ℝ := fun i =>
    ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)
  have hT0 : ∀ i : Fin 4, H_ind b i 0 = 0 →
      (∑' k : ℕ, (H_ind b i k : ℝ) / (4 : ℝ) ^ k) = SH i := by
    intro i hi0
    rw [(hS_H0 i).tsum_eq_zero_add]
    simp only [pow_zero, div_one, Int.ofNat_zero]
    rw [hi0]
    simp only [Int.cast_zero, zero_add]
    rfl
  have hTp1 : ∀ i : Fin 4,
      (∑' k : ℕ, (H_ind b i (k + 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) = 4 * SH i := by
    intro i
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ']
    field_simp
    push_cast
    rfl
  have hTm1 : ∀ i : Fin 4, H_ind b i (-1) = 0 → H_ind b i 0 = 0 →
      (∑' k : ℕ, (H_ind b i (k - 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) = (1 / 4 : ℝ) * SH i := by
    intro i hm1 h0
    rw [(hS_Hm1 i).tsum_eq_zero_add]
    simp only [pow_zero, div_one, Int.ofNat_zero, zero_sub]
    rw [hm1]
    simp only [Int.cast_zero, zero_add]
    have h2 : (∑' k : ℕ, (H_ind b i ((k + 1 : ℕ) - 1 : ℤ) : ℝ) / (4 : ℝ) ^ (k + 1)) =
        (1 / 4 : ℝ) * (∑' k : ℕ, (H_ind b i k : ℝ) / (4 : ℝ) ^ k) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_succ']
      field_simp
      push_cast
      ring_nf
    rw [h2, hT0 i h0]
  have hTm2 : ∀ i : Fin 4, H_ind b i (-2) = 0 → H_ind b i (-1) = 0 → H_ind b i 0 = 0 →
      (∑' k : ℕ, (H_ind b i (k - 2 : ℤ) : ℝ) / (4 : ℝ) ^ k) = (1 / 16 : ℝ) * SH i := by
    intro i hm2 hm1 h0
    rw [(hS_Hm2 i).tsum_eq_zero_add]
    simp only [pow_zero, div_one, Int.ofNat_zero, zero_sub]
    rw [hm2]
    simp only [Int.cast_zero, zero_add]
    have h2 : (∑' k : ℕ, (H_ind b i ((k + 1 : ℕ) - 2 : ℤ) : ℝ) / (4 : ℝ) ^ (k + 1)) =
        (1 / 4 : ℝ) * (∑' k : ℕ, (H_ind b i (k - 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_succ']
      field_simp
      push_cast
      ring_nf
    rw [h2, hTm1 i hm1 h0]
    ring
  have vH00 : H_ind b 0 0 = 0 := H_ind_zero_zero b
  have vH0m1 : H_ind b 0 (-1) = 0 := hH0m1 b hbd1
  have vH11 : H_ind b 1 1 = 0 := hH11 b hbd2
  have vH10 : H_ind b 1 0 = 0 := hH10 b hbd3
  have vH1m1 : H_ind b 1 (-1) = 0 := hH1m1 b hbd4
  have vH2m2 : H_ind b 2 (-2) = 0 := hH2m2 b hbd5
  have vH2m1 : H_ind b 2 (-1) = 0 := hH2m1 b hbd6
  have vH20 : H_ind b 2 0 = 0 := hH20 b hbd7
  have vH30 : H_ind b 3 0 = 0 := hH30 b hbd8
  have vK00 : K_ind b 0 0 = 1 := K_ind_zero_zero b
  have vK01 : K_ind b 0 1 = 0 := hK01 b hbe1
  have vK10 : K_ind b 1 0 = 0 := hK10 b hbe2
  have vK20 : K_ind b 2 0 = 0 := hK20 b hbe3
  have vK31 : K_ind b 3 1 = 0 := hK31 b hbe4
  have hH_series : ∑' k : ℕ, ((phiSeq (k + b.q) - phiSeq k : ℤ) : ℝ) / (4 : ℝ) ^ k =
      ∑ i : Fin 4, (C_coeff i : ℝ) * SH i := by
    have hfun : (fun k : ℕ => ((phiSeq (k + b.q) - phiSeq k : ℤ) : ℝ) / (4 : ℝ) ^ k) =
        fun k : ℕ =>
          90 * ((H_ind b 0 k : ℝ) / (4 : ℝ) ^ k) +
          60 * ((H_ind b 0 (k - 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) -
          30 * ((H_ind b 1 (k + 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) -
          60 * ((H_ind b 1 k : ℝ) / (4 : ℝ) ^ k) +
          48 * ((H_ind b 1 (k - 1 : ℤ) : ℝ) / (4 : ℝ) ^ k) -
          48 * ((H_ind b 2 (k - 2 : ℤ) : ℝ) / (4 : ℝ) ^ k) -
          60 * ((H_ind b 3 k : ℝ) / (4 : ℝ) ^ k) := by
      ext k
      rw [phiSeq_diff b hδ k]
      push_cast
      ring
    rw [hfun]
    rw [Summable.tsum_sub ((Summable.add (Summable.sub (Summable.sub (Summable.add
        ((hS_H0 0).mul_left 90) ((hS_Hm1 0).mul_left 60)) ((hS_Hp1 1).mul_left 30))
        ((hS_H0 1).mul_left 60)) ((hS_Hm1 1).mul_left 48)).sub ((hS_Hm2 2).mul_left 48))
        ((hS_H0 3).mul_left 60)]
    rw [Summable.tsum_sub (Summable.add (Summable.sub (Summable.sub (Summable.add
        ((hS_H0 0).mul_left 90) ((hS_Hm1 0).mul_left 60)) ((hS_Hp1 1).mul_left 30))
        ((hS_H0 1).mul_left 60)) ((hS_Hm1 1).mul_left 48)) ((hS_Hm2 2).mul_left 48)]
    rw [Summable.tsum_add (Summable.sub (Summable.sub (Summable.add
        ((hS_H0 0).mul_left 90) ((hS_Hm1 0).mul_left 60)) ((hS_Hp1 1).mul_left 30))
        ((hS_H0 1).mul_left 60)) ((hS_Hm1 1).mul_left 48)]
    rw [Summable.tsum_sub (Summable.sub (Summable.add ((hS_H0 0).mul_left 90)
        ((hS_Hm1 0).mul_left 60)) ((hS_Hp1 1).mul_left 30)) ((hS_H0 1).mul_left 60)]
    rw [Summable.tsum_sub (Summable.add ((hS_H0 0).mul_left 90) ((hS_Hm1 0).mul_left 60))
        ((hS_Hp1 1).mul_left 30)]
    rw [Summable.tsum_add ((hS_H0 0).mul_left 90) ((hS_Hm1 0).mul_left 60)]
    simp only [tsum_mul_left]
    rw [hT0 0 vH00, hTm1 0 vH0m1 vH00, hTp1 1, hT0 1 vH10, hTm1 1 vH1m1 vH10,
      hTm2 2 vH2m2 vH2m1 vH20, hT0 3 vH30]
    simp only [Fin.sum_univ_four, C_coeff]
    norm_num
    ring
  -- Now the `K` series
  have hS_K : ∀ i : Fin 4,
      Summable (fun k : ℕ => (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)) :=
    summable_K_div b
  have hS_K0 : ∀ i : Fin 4, Summable (fun k : ℕ => (K_ind b i k : ℝ) / (3 : ℝ) ^ k) := by
    intro i
    rw [← summable_nat_add_iff 1]
    exact (hS_K i).congr fun k => by push_cast; rfl
  have hS_Kp1 : ∀ i : Fin 4,
      Summable (fun k : ℕ => (K_ind b i (k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ k) := by
    intro i
    refine ((hS_K i).mul_left 3).congr fun k => ?_
    rw [pow_succ']
    field_simp
    push_cast
    rfl
  let SK : Fin 4 → ℝ := fun i =>
    ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)
  have hKT0 : ∀ i : Fin 4,
      (∑' k : ℕ, (K_ind b i k : ℝ) / (3 : ℝ) ^ k) = (K_ind b i 0 : ℝ) + SK i := by
    intro i
    rw [(hS_K0 i).tsum_eq_zero_add]
    simp only [pow_zero, div_one]
    rfl
  have hKTp1 : ∀ i : Fin 4,
      (∑' k : ℕ, (K_ind b i (k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ k) = 3 * SK i := by
    intro i
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ']
    field_simp
    push_cast
    rfl
  have hK_series : ∑' k : ℕ, ((psiSeq (k + b.p) - psiSeq k : ℤ) : ℝ) / (3 : ℝ) ^ k =
      -90 - ∑ i : Fin 4, (D_coeff i : ℝ) * SK i := by
    have hfun : (fun k : ℕ => ((psiSeq (k + b.p) - psiSeq k : ℤ) : ℝ) / (3 : ℝ) ^ k) =
        fun k : ℕ =>
          -90 * ((K_ind b 0 k : ℝ) / (3 : ℝ) ^ k) -
          5 * ((K_ind b 0 (k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ k) +
          84 * ((K_ind b 1 k : ℝ) / (3 : ℝ) ^ k) +
          6 * ((K_ind b 2 k : ℝ) / (3 : ℝ) ^ k) +
          5 * ((K_ind b 3 (k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ k) := by
      ext k
      rw [psiSeq_diff b hδ k]
      push_cast
      ring
    rw [hfun]
    rw [Summable.tsum_add (Summable.add (Summable.add (Summable.sub
        ((hS_K0 0).mul_left (-90)) ((hS_Kp1 0).mul_left 5)) ((hS_K0 1).mul_left 84))
        ((hS_K0 2).mul_left 6)) ((hS_Kp1 3).mul_left 5)]
    rw [Summable.tsum_add (Summable.add (Summable.sub
        ((hS_K0 0).mul_left (-90)) ((hS_Kp1 0).mul_left 5)) ((hS_K0 1).mul_left 84))
        ((hS_K0 2).mul_left 6)]
    rw [Summable.tsum_add (Summable.sub ((hS_K0 0).mul_left (-90)) ((hS_Kp1 0).mul_left 5))
        ((hS_K0 1).mul_left 84)]
    rw [Summable.tsum_sub ((hS_K0 0).mul_left (-90)) ((hS_Kp1 0).mul_left 5)]
    simp only [tsum_mul_left]
    rw [hKT0 0, hKTp1 0, hKT0 1, hKT0 2, hKTp1 3, vK00, vK10, vK20]
    simp only [Fin.sum_univ_four, D_coeff]
    norm_num
    ring
  rw [hc_eq, mul_add]
  have hN_eq : (N_val b : ℝ) = ((3 ^ b.p - 1 : ℤ) : ℝ) * (A_q b : ℝ) +
      ((4 ^ b.q - 1 : ℤ) : ℝ) * ((B_p b : ℝ) - 90) := by
    simp only [N_val]
    push_cast
    ring
  rw [hN_eq]
  have h1 : ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * sigma4 =
      ((3 ^ b.p - 1 : ℤ) : ℝ) * ((A_q b : ℝ) + ∑ i : Fin 4, (C_coeff i : ℝ) * SH i) := by
    calc ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * sigma4
        = ((3 ^ b.p - 1 : ℤ) : ℝ) * (((4 ^ b.q - 1 : ℤ) : ℝ) * sigma4) := by ring
      _ = ((3 ^ b.p - 1 : ℤ) : ℝ) *
            ((A_q b : ℝ) + ∑ i : Fin 4, (C_coeff i : ℝ) * SH i) := by
          rw [h4q, hH_series]
  have h2 : ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * sigma3 =
      ((4 ^ b.q - 1 : ℤ) : ℝ) *
        (((B_p b : ℝ) - 90) - ∑ i : Fin 4, (D_coeff i : ℝ) * SK i) := by
    rw [mul_assoc, h3p, hK_series]
    ring_nf
  calc ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * sigma4 +
        ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * sigma3 -
        (((3 ^ b.p - 1 : ℤ) : ℝ) * (A_q b : ℝ) +
          ((4 ^ b.q - 1 : ℤ) : ℝ) * ((B_p b : ℝ) - 90))
      = ((3 ^ b.p - 1 : ℤ) : ℝ) * ((A_q b : ℝ) + ∑ i : Fin 4, (C_coeff i : ℝ) * SH i) +
        ((4 ^ b.q - 1 : ℤ) : ℝ) *
          (((B_p b : ℝ) - 90) - ∑ i : Fin 4, (D_coeff i : ℝ) * SK i) -
        (((3 ^ b.p - 1 : ℤ) : ℝ) * (A_q b : ℝ) +
          ((4 ^ b.q - 1 : ℤ) : ℝ) * ((B_p b : ℝ) - 90)) := by rw [← h1, ← h2]
    _ = ((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) * SH i -
        ((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) * SK i := by ring

end Proposition6_2

/-! ### Section 6.4: Events and two cutoffs (Lemma 6.3) -/

noncomputable section Lemma6_3

lemma Bracket.L_pos (b : Bracket) : 0 < b.L := by
  have h1 : (0 : ℝ) < (b.P : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) b.p_lt_P
  exact mul_pos h1 log_three_pos

def eventCoeff (fam i : Fin 4) : ℤ :=
  match fam with
  | 0 => C_coeff i
  | 1 => -C_coeff i
  | 2 => -D_coeff i
  | 3 => D_coeff i

def eventUnit (b : Bracket) (fam : Fin 4) (k : ℕ) : ℚ :=
  match fam with
  | 0 => (3 : ℚ) ^ b.p / (4 : ℚ) ^ k
  | 1 => ((4 : ℚ) ^ k)⁻¹
  | 2 => (4 : ℚ) ^ b.q / (3 : ℚ) ^ k
  | 3 => ((3 : ℚ) ^ k)⁻¹

def eventTime (b : Bracket) (fam : Fin 4) (k : ℕ) : ℝ :=
  match fam with
  | 0 => (k : ℝ) * Real.log 4 - (b.p : ℝ) * Real.log 3
  | 1 => (k : ℝ) * Real.log 4
  | 2 => (k : ℝ) * Real.log 3 - (b.q : ℝ) * Real.log 4
  | 3 => (k : ℝ) * Real.log 3

def eventActive (b : Bracket) (fam i : Fin 4) (k : ℕ) : Prop :=
  if fam = 0 ∨ fam = 1 then H_ind b i k = 1 else K_ind b i k = 1

noncomputable instance (b : Bracket) (fam i : Fin 4) (k : ℕ) :
    Decidable (eventActive b fam i k) := by
  unfold eventActive
  infer_instance

lemma abs_eventCoeff_le (fam i : Fin 4) : |(eventCoeff fam i : ℝ)| ≤ 168 := by
  fin_cases fam <;> fin_cases i <;>
    simp [eventCoeff, C_coeff, D_coeff] <;> norm_num

lemma eventUnit_pos (b : Bracket) (fam : Fin 4) (k : ℕ) : 0 < eventUnit b fam k := by
  fin_cases fam <;> simp only [eventUnit] <;> positivity

lemma eventUnit_cast_eq_exp_neg_time (b : Bracket) (fam : Fin 4) (k : ℕ) :
    ((eventUnit b fam k : ℚ) : ℝ) = Real.exp (-eventTime b fam k) := by
  fin_cases fam <;>
    simp only [eventUnit, eventTime, Rat.cast_div, Rat.cast_pow, Rat.cast_inv,
      Rat.cast_ofNat, neg_sub]
  · rw [Real.exp_sub, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      mul_comm (b.p : ℝ), mul_comm (k : ℝ)]
  · rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      mul_comm (k : ℝ)]
  · rw [Real.exp_sub, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      mul_comm (b.q : ℝ), mul_comm (k : ℝ)]
  · rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      mul_comm (k : ℝ)]

def eventKMax (b : Bracket) (T : ℝ) : ℕ :=
  Nat.ceil ((max T 0 + b.L) / Real.log 3) + 2

lemma lt_eventKMax_of_eventTime_lt (b : Bracket) (fam : Fin 4) (k : ℕ) (T : ℝ)
    (hT : eventTime b fam k < T) : k < eventKMax b T := by
  have hp : (b.p : ℝ) * Real.log 3 < b.L := b.p_log3_lt_L
  have hq : (b.q : ℝ) * Real.log 4 < b.L := b.q_log4_lt_L
  have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hk_lt : (k : ℝ) * Real.log 3 < max T 0 + b.L := by
    fin_cases fam <;> simp only [eventTime] at hT
    · have hk4 : (k : ℝ) * Real.log 3 ≤ (k : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_left h34 (Nat.cast_nonneg k)
      linarith [le_max_left T 0]
    · have hk4 : (k : ℝ) * Real.log 3 ≤ (k : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_left h34 (Nat.cast_nonneg k)
      linarith [le_max_left T 0, b.L_pos]
    · linarith [le_max_left T 0]
    · linarith [le_max_left T 0, b.L_pos]
  have hk_div : (k : ℝ) < (max T 0 + b.L) / Real.log 3 :=
    (lt_div_iff₀ log_three_pos).mpr hk_lt
  have hceil := Nat.le_ceil ((max T 0 + b.L) / Real.log 3)
  have hcast : (k : ℝ) < (eventKMax b T : ℝ) := by
    simp only [eventKMax, Nat.cast_add, Nat.cast_ofNat]
    linarith
  exact_mod_cast hcast

noncomputable def S_trunc (b : Bracket) (T : ℝ) : ℚ :=
  letI := Classical.propDecidable
  ∑ fam : Fin 4, ∑ i : Fin 4, ∑ k ∈ Finset.Ico 1 (eventKMax b T),
    if eventActive b fam i k ∧ eventTime b fam k < T then
      (eventCoeff fam i : ℚ) * eventUnit b fam k
    else 0

lemma S_trunc_eq_sum_of_le (b : Bracket) (T : ℝ) {M : ℕ} (hM : eventKMax b T ≤ M) :
    S_trunc b T =
      letI := Classical.propDecidable
      ∑ fam : Fin 4, ∑ i : Fin 4, ∑ k ∈ Finset.Ico 1 M,
        if eventActive b fam i k ∧ eventTime b fam k < T then
          (eventCoeff fam i : ℚ) * eventUnit b fam k
        else 0 := by
  classical
  simp only [S_trunc]
  refine Finset.sum_congr rfl fun fam _ => Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right hM) fun k _ hk => ?_
  simp only [Finset.mem_Ico, not_and, not_lt] at hk
  by_cases hk1 : 1 ≤ k
  · have hlt := hk hk1
    have hnot : ¬(eventTime b fam k < T) := fun h =>
      (lt_eventKMax_of_eventTime_lt b fam k T h).not_ge hlt
    simp [hnot]
  · simp_all

lemma eventTime_ge_neg_L (b : Bracket) (fam : Fin 4) (k : ℕ) :
    -b.L ≤ eventTime b fam k := by
  have hp : (b.p : ℝ) * Real.log 3 < b.L := b.p_log3_lt_L
  have hq : (b.q : ℝ) * Real.log 4 < b.L := b.q_log4_lt_L
  have hk3 : 0 ≤ (k : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg k) log_three_pos.le
  have hk4 : 0 ≤ (k : ℝ) * Real.log 4 := mul_nonneg (Nat.cast_nonneg k) log_four_pos.le
  fin_cases fam <;> simp only [eventTime] <;> linarith [b.L_pos]

lemma prop6_2_rhs_eq_events (b : Bracket) :
    ((3 ^ b.p - 1 : ℤ) : ℝ) *
        ∑ i : Fin 4, (C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) -
      ((4 ^ b.q - 1 : ℤ) : ℝ) *
        ∑ i : Fin 4, (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1) =
    ∑ fam : Fin 4, ∑ i : Fin 4,
      ∑' k : ℕ,
        if 1 ≤ k ∧ eventActive b fam i k then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0 := by
  have hH : ∀ i : Fin 4,
      ((3 ^ b.p - 1 : ℤ) : ℝ) * (C_coeff i : ℝ) *
        ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) =
      (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 0 i k then
          (eventCoeff 0 i : ℝ) * ((eventUnit b 0 k : ℚ) : ℝ) else 0) +
      (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 1 i k then
          (eventCoeff 1 i : ℝ) * ((eventUnit b 1 k : ℚ) : ℝ) else 0) := by
    intro i
    have hs := summable_H_div b i
    have hs0 : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b 0 i k then
          (eventCoeff 0 i : ℝ) * ((eventUnit b 0 k : ℚ) : ℝ) else 0) := by
      rw [← summable_nat_add_iff 1]
      refine (hs.mul_left ((3 : ℝ) ^ b.p * (C_coeff i : ℝ))).congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      by_cases h : H_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, h⟩, h]; norm_num; ring
      · have h0 : H_ind b i (k + 1 : ℕ) = 0 := by
          simp only [H_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h h'.2), h0]; norm_num
    have h0 : (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 0 i k then
        (eventCoeff 0 i : ℝ) * ((eventUnit b 0 k : ℚ) : ℝ) else 0) =
        (3 : ℝ) ^ b.p * (C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) := by
      rw [← tsum_mul_left, hs0.tsum_eq_zero_add]
      rw [ite_eq_right (fun h => by omega), zero_add]
      refine tsum_congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      by_cases h : H_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, h⟩, h]; norm_num; ring
      · have h0 : H_ind b i (k + 1 : ℕ) = 0 := by
          simp only [H_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h h'.2), h0]; norm_num
    have hs1 : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b 1 i k then
          (eventCoeff 1 i : ℝ) * ((eventUnit b 1 k : ℚ) : ℝ) else 0) := by
      rw [← summable_nat_add_iff 1]
      refine (hs.mul_left (-(C_coeff i : ℝ))).congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
        Int.cast_neg, Nat.cast_add, Nat.cast_one]
      by_cases h : H_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, by simpa using h⟩]; push_cast at h ⊢; rw [h]; norm_num
      · have h0 : H_ind b i (k + 1 : ℕ) = 0 := by
          simp only [H_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h (by simpa using h'.2))]; push_cast at h0 ⊢; rw [h0]; norm_num
    have h1 : (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 1 i k then
        (eventCoeff 1 i : ℝ) * ((eventUnit b 1 k : ℚ) : ℝ) else 0) =
        -(C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) := by
      rw [← tsum_mul_left, hs1.tsum_eq_zero_add]
      rw [ite_eq_right (fun h => by omega), zero_add]
      refine tsum_congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
        Int.cast_neg, Nat.cast_add, Nat.cast_one]
      by_cases h : H_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, by simpa using h⟩]; push_cast at h ⊢; rw [h]; norm_num
      · have h0 : H_ind b i (k + 1 : ℕ) = 0 := by
          simp only [H_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h (by simpa using h'.2))]; push_cast at h0 ⊢; rw [h0]; norm_num
    rw [h0, h1]
    push_cast
    ring
  have hK : ∀ i : Fin 4,
      -((4 ^ b.q - 1 : ℤ) : ℝ) * (D_coeff i : ℝ) *
        ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1) =
      (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 2 i k then
          (eventCoeff 2 i : ℝ) * ((eventUnit b 2 k : ℚ) : ℝ) else 0) +
      (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 3 i k then
          (eventCoeff 3 i : ℝ) * ((eventUnit b 3 k : ℚ) : ℝ) else 0) := by
    intro i
    have hs := summable_K_div b i
    have hs2 : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b 2 i k then
          (eventCoeff 2 i : ℝ) * ((eventUnit b 2 k : ℚ) : ℝ) else 0) := by
      rw [← summable_nat_add_iff 1]
      refine (hs.mul_left (-(4 : ℝ) ^ b.q * (D_coeff i : ℝ))).congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
        Int.cast_neg, Nat.cast_add, Nat.cast_one]
      by_cases h : K_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, by simpa using h⟩]; push_cast at h ⊢; rw [h]; norm_num; ring
      · have h0 : K_ind b i (k + 1 : ℕ) = 0 := by
          simp only [K_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h (by simpa using h'.2))]; push_cast at h0 ⊢; rw [h0]; norm_num
    have h2 : (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 2 i k then
        (eventCoeff 2 i : ℝ) * ((eventUnit b 2 k : ℚ) : ℝ) else 0) =
        -(4 : ℝ) ^ b.q * (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1) := by
      rw [← tsum_mul_left, hs2.tsum_eq_zero_add]
      rw [ite_eq_right (fun h => by omega), zero_add]
      refine tsum_congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
        Int.cast_neg, Nat.cast_add, Nat.cast_one]
      by_cases h : K_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, by simpa using h⟩]; push_cast at h ⊢; rw [h]; norm_num; ring
      · have h0 : K_ind b i (k + 1 : ℕ) = 0 := by
          simp only [K_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h (by simpa using h'.2))]; push_cast at h0 ⊢; rw [h0]; norm_num
    have hs3 : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b 3 i k then
          (eventCoeff 3 i : ℝ) * ((eventUnit b 3 k : ℚ) : ℝ) else 0) := by
      rw [← summable_nat_add_iff 1]
      refine (hs.mul_left (D_coeff i : ℝ)).congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
        Nat.cast_add, Nat.cast_one]
      by_cases h : K_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, by simpa using h⟩]; push_cast at h ⊢; rw [h]; norm_num
      · have h0 : K_ind b i (k + 1 : ℕ) = 0 := by
          simp only [K_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h (by simpa using h'.2))]; push_cast at h0 ⊢; rw [h0]; norm_num
    have h3 : (∑' k : ℕ, if 1 ≤ k ∧ eventActive b 3 i k then
        (eventCoeff 3 i : ℝ) * ((eventUnit b 3 k : ℚ) : ℝ) else 0) =
        (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1) := by
      rw [← tsum_mul_left, hs3.tsum_eq_zero_add]
      rw [ite_eq_right (fun h => by omega), zero_add]
      refine tsum_congr fun k => ?_
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [eventActive, eventCoeff, eventUnit, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
        Nat.cast_add, Nat.cast_one]
      by_cases h : K_ind b i (k + 1 : ℕ) = 1
      · rw [ite_eq_left ⟨hk1, by simpa using h⟩]; push_cast at h ⊢; rw [h]; norm_num
      · have h0 : K_ind b i (k + 1 : ℕ) = 0 := by
          simp only [K_ind] at h ⊢; split_ifs at h ⊢ <;> simp_all
        rw [ite_eq_right (fun h' => h (by simpa using h'.2))]; push_cast at h0 ⊢; rw [h0]; norm_num
    rw [h2, h3]
    push_cast
    ring
  rw [Finset.mul_sum, Finset.mul_sum]
  have hL : (∑ x : Fin 4, ((3 ^ b.p - 1 : ℤ) : ℝ) *
      ((C_coeff x : ℝ) * ∑' k : ℕ, (H_ind b x (k + 1 : ℕ) : ℝ) / 4 ^ (k + 1))) -
      (∑ x : Fin 4, ((4 ^ b.q - 1 : ℤ) : ℝ) *
        ((D_coeff x : ℝ) * ∑' k : ℕ, (K_ind b x (k + 1 : ℕ) : ℝ) / 3 ^ (k + 1))) =
      ∑ x : Fin 4,
        (((3 ^ b.p - 1 : ℤ) : ℝ) * (C_coeff x : ℝ) *
            ∑' k : ℕ, (H_ind b x (k + 1 : ℕ) : ℝ) / 4 ^ (k + 1) +
          (-((4 ^ b.q - 1 : ℤ) : ℝ) * (D_coeff x : ℝ) *
            ∑' k : ℕ, (K_ind b x (k + 1 : ℕ) : ℝ) / 3 ^ (k + 1))) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  rw [hH i, hK i]
  ring

/-- Lemma 6.3(i): Within each family, distinct active event times differ by at least `L/2`. -/
lemma event_time_sep (b : Bracket) (hL : 4 * Real.log 3 ≤ b.L) (hδ : b.delta < 1 / 2)
    (fam i : Fin 4) {k k' : ℕ} (_hk : 1 ≤ k) (hkk' : k < k')
    (ha : eventActive b fam i k) (ha' : eventActive b fam i k') :
    b.L / 2 ≤ eventTime b fam k' - eventTime b fam k := by
  have hk_sub : 1 ≤ k' - k := by omega
  fin_cases fam
  · -- fam = 0
    simp only [eventActive, H_ind] at ha ha'
    have hfa : 1 - b.delta ≤ Int.fract ((k : ℝ) * alpha - theta i) := by
      by_contra h; simp [h] at ha
    have hfa' : 1 - b.delta ≤ Int.fract ((k' : ℝ) * alpha - theta i) := by
      by_contra h; simp [h] at ha'
    let n : ℤ := ⌊(k' : ℝ) * alpha - theta i⌋ - ⌊(k : ℝ) * alpha - theta i⌋
    have hdiff : ((k' - k : ℕ) : ℝ) * alpha - (n : ℝ) =
        Int.fract ((k' : ℝ) * alpha - theta i) - Int.fract ((k : ℝ) * alpha - theta i) := by
      simp only [n, Int.fract, Nat.cast_sub hkk'.le]
      push_cast
      ring
    have habs : |((k' - k : ℕ) : ℝ) * alpha - (n : ℝ)| < b.delta := by
      rw [hdiff, abs_lt]
      constructor <;> linarith [Int.fract_lt_one ((k : ℝ) * alpha - theta i),
        Int.fract_lt_one ((k' : ℝ) * alpha - theta i)]
    have hQ : b.Q ≤ k' - k := by
      by_contra hlt
      exact absurd (b.min_dist_alpha hk_sub (not_le.mp hlt) n) (not_le.mpr habs)
    have hQ_real : (b.Q : ℝ) ≤ ((k' - k : ℕ) : ℝ) := by exact_mod_cast hQ
    have htime : eventTime b 0 k' - eventTime b 0 k = ((k' - k : ℕ) : ℝ) * Real.log 4 := by
      simp only [eventTime, Nat.cast_sub hkk'.le]; ring
    change b.L / 2 ≤ eventTime b 0 k' - eventTime b 0 k
    rw [htime]
    have h1 : b.Q * Real.log 4 ≤ ((k' - k : ℕ) : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hQ_real log_four_pos.le
    exact le_of_lt (calc b.L / 2 ≤ b.L - Real.log 3 := by linarith [hL, log_three_pos]
      _ < (b.Q : ℝ) * Real.log 4 := b.L_sub_log3_lt_Q_log4
      _ ≤ ((k' - k : ℕ) : ℝ) * Real.log 4 := h1)
  · -- fam = 1
    simp only [eventActive, H_ind] at ha ha'
    have hfa : 1 - b.delta ≤ Int.fract ((k : ℝ) * alpha - theta i) := by
      by_contra h; simp [h] at ha
    have hfa' : 1 - b.delta ≤ Int.fract ((k' : ℝ) * alpha - theta i) := by
      by_contra h; simp [h] at ha'
    let n : ℤ := ⌊(k' : ℝ) * alpha - theta i⌋ - ⌊(k : ℝ) * alpha - theta i⌋
    have hdiff : ((k' - k : ℕ) : ℝ) * alpha - (n : ℝ) =
        Int.fract ((k' : ℝ) * alpha - theta i) - Int.fract ((k : ℝ) * alpha - theta i) := by
      simp only [n, Int.fract, Nat.cast_sub hkk'.le]
      push_cast
      ring
    have habs : |((k' - k : ℕ) : ℝ) * alpha - (n : ℝ)| < b.delta := by
      rw [hdiff, abs_lt]
      constructor <;> linarith [Int.fract_lt_one ((k : ℝ) * alpha - theta i),
        Int.fract_lt_one ((k' : ℝ) * alpha - theta i)]
    have hQ : b.Q ≤ k' - k := by
      by_contra hlt
      exact absurd (b.min_dist_alpha hk_sub (not_le.mp hlt) n) (not_le.mpr habs)
    have hQ_real : (b.Q : ℝ) ≤ ((k' - k : ℕ) : ℝ) := by exact_mod_cast hQ
    have htime : eventTime b 1 k' - eventTime b 1 k = ((k' - k : ℕ) : ℝ) * Real.log 4 := by
      simp only [eventTime, Nat.cast_sub hkk'.le]; ring
    change b.L / 2 ≤ eventTime b 1 k' - eventTime b 1 k
    rw [htime]
    have h1 : b.Q * Real.log 4 ≤ ((k' - k : ℕ) : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hQ_real log_four_pos.le
    exact le_of_lt (calc b.L / 2 ≤ b.L - Real.log 3 := by linarith [hL, log_three_pos]
      _ < (b.Q : ℝ) * Real.log 4 := b.L_sub_log3_lt_Q_log4
      _ ≤ ((k' - k : ℕ) : ℝ) * Real.log 4 := h1)
  · -- fam = 2
    simp only [eventActive, K_ind] at ha ha'
    have hfa : Int.fract ((k : ℝ) / alpha - theta' i) < b.delta / alpha := by
      by_contra h; simp [h] at ha
    have hfa' : Int.fract ((k' : ℝ) / alpha - theta' i) < b.delta / alpha := by
      by_contra h; simp [h] at ha'
    let n : ℤ := ⌊(k' : ℝ) / alpha - theta' i⌋ - ⌊(k : ℝ) / alpha - theta' i⌋
    have hdiff : ((k' - k : ℕ) : ℝ) / alpha - (n : ℝ) =
        Int.fract ((k' : ℝ) / alpha - theta' i) - Int.fract ((k : ℝ) / alpha - theta' i) := by
      simp only [n, Int.fract, Nat.cast_sub hkk'.le]
      push_cast
      ring
    have habs_div : |((k' - k : ℕ) : ℝ) / alpha - (n : ℝ)| < b.delta / alpha := by
      rw [hdiff, abs_lt]
      constructor <;> linarith [Int.fract_nonneg ((k : ℝ) / alpha - theta' i),
        Int.fract_nonneg ((k' : ℝ) / alpha - theta' i)]
    have habs : |(n : ℝ) * alpha - ((k' - k : ℕ) : ℝ)| < b.delta := by
      have h1 : (n : ℝ) * alpha - ((k' - k : ℕ) : ℝ) =
          -alpha * (((k' - k : ℕ) : ℝ) / alpha - (n : ℝ)) := by
        field_simp [ne_of_gt alpha_pos]; ring
      rw [h1, abs_mul, abs_neg, abs_of_pos alpha_pos]
      calc alpha * |((k' - k : ℕ) : ℝ) / alpha - (n : ℝ)|
          < alpha * (b.delta / alpha) := mul_lt_mul_of_pos_left habs_div alpha_pos
        _ = b.delta := mul_div_cancel₀ _ (ne_of_gt alpha_pos)
    have hn_pos : 0 < n := by
      have h1 : ((k' - k : ℕ) : ℝ) - b.delta < (n : ℝ) * alpha :=
        (abs_lt.mp habs).1 |> fun h => by
        linarith
      have h2 : (1 : ℝ) ≤ ((k' - k : ℕ) : ℝ) := by exact_mod_cast hk_sub
      have hna : (0 : ℝ) < (n : ℝ) * alpha := by linarith
      exact_mod_cast (pos_of_mul_pos_left hna alpha_pos.le)
    let m : ℕ := n.toNat
    have hm_eq : (m : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
    have hm_pos : 1 ≤ m := by omega
    have hm_Q : b.Q ≤ m := by
      by_contra hlt
      have habs_m : |(m : ℝ) * alpha - ((k' - k : ℕ) : ℤ)| < b.delta := by
        rw [hm_eq]; exact habs
      exact absurd (b.min_dist_alpha hm_pos (not_le.mp hlt) (k' - k : ℕ)) (not_le.mpr habs_m)
    have hP_lt : (b.P : ℝ) - 1 < (b.Q : ℝ) * alpha := by
      have hdp : b.delta' < b.delta := b.delta'_lt_delta
      simp only [Bracket.delta'] at hdp
      linarith
    have hQm : (b.Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_Q
    have hma : (b.Q : ℝ) * alpha ≤ (m : ℝ) * alpha :=
      mul_le_mul_of_nonneg_right hQm alpha_pos.le
    have hkk_gt : (b.P : ℝ) - 2 < ((k' - k : ℕ) : ℝ) := by
      have h1 : (m : ℝ) * alpha - ((k' - k : ℕ) : ℝ) < b.delta := by
        have := (abs_lt.mp habs).2
        rw [hm_eq]; exact this
      linarith
    have htime : eventTime b 2 k' - eventTime b 2 k = ((k' - k : ℕ) : ℝ) * Real.log 3 := by
      simp only [eventTime, Nat.cast_sub hkk'.le]; ring
    change b.L / 2 ≤ eventTime b 2 k' - eventTime b 2 k
    rw [htime]
    have hmul : ((b.P : ℝ) - 2) * Real.log 3 < ((k' - k : ℕ) : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_right hkk_gt log_three_pos
    have hL_eq : ((b.P : ℝ) - 2) * Real.log 3 = b.L - 2 * Real.log 3 := by
      simp only [Bracket.L]; ring
    linarith
  · -- fam = 3
    simp only [eventActive, K_ind] at ha ha'
    have hfa : Int.fract ((k : ℝ) / alpha - theta' i) < b.delta / alpha := by
      by_contra h; simp [h] at ha
    have hfa' : Int.fract ((k' : ℝ) / alpha - theta' i) < b.delta / alpha := by
      by_contra h; simp [h] at ha'
    let n : ℤ := ⌊(k' : ℝ) / alpha - theta' i⌋ - ⌊(k : ℝ) / alpha - theta' i⌋
    have hdiff : ((k' - k : ℕ) : ℝ) / alpha - (n : ℝ) =
        Int.fract ((k' : ℝ) / alpha - theta' i) - Int.fract ((k : ℝ) / alpha - theta' i) := by
      simp only [n, Int.fract, Nat.cast_sub hkk'.le]
      push_cast
      ring
    have habs_div : |((k' - k : ℕ) : ℝ) / alpha - (n : ℝ)| < b.delta / alpha := by
      rw [hdiff, abs_lt]
      constructor <;> linarith [Int.fract_nonneg ((k : ℝ) / alpha - theta' i),
        Int.fract_nonneg ((k' : ℝ) / alpha - theta' i)]
    have habs : |(n : ℝ) * alpha - ((k' - k : ℕ) : ℝ)| < b.delta := by
      have h1 : (n : ℝ) * alpha - ((k' - k : ℕ) : ℝ) =
          -alpha * (((k' - k : ℕ) : ℝ) / alpha - (n : ℝ)) := by
        field_simp [ne_of_gt alpha_pos]; ring
      rw [h1, abs_mul, abs_neg, abs_of_pos alpha_pos]
      calc alpha * |((k' - k : ℕ) : ℝ) / alpha - (n : ℝ)|
          < alpha * (b.delta / alpha) := mul_lt_mul_of_pos_left habs_div alpha_pos
        _ = b.delta := mul_div_cancel₀ _ (ne_of_gt alpha_pos)
    have hn_pos : 0 < n := by
      have h1 : ((k' - k : ℕ) : ℝ) - b.delta < (n : ℝ) * alpha :=
        (abs_lt.mp habs).1 |> fun h => by
        linarith
      have h2 : (1 : ℝ) ≤ ((k' - k : ℕ) : ℝ) := by exact_mod_cast hk_sub
      have hna : (0 : ℝ) < (n : ℝ) * alpha := by linarith
      exact_mod_cast (pos_of_mul_pos_left hna alpha_pos.le)
    let m : ℕ := n.toNat
    have hm_eq : (m : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
    have hm_pos : 1 ≤ m := by omega
    have hm_Q : b.Q ≤ m := by
      by_contra hlt
      have habs_m : |(m : ℝ) * alpha - ((k' - k : ℕ) : ℤ)| < b.delta := by
        rw [hm_eq]; exact habs
      exact absurd (b.min_dist_alpha hm_pos (not_le.mp hlt) (k' - k : ℕ)) (not_le.mpr habs_m)
    have hP_lt : (b.P : ℝ) - 1 < (b.Q : ℝ) * alpha := by
      have hdp : b.delta' < b.delta := b.delta'_lt_delta
      simp only [Bracket.delta'] at hdp
      linarith
    have hQm : (b.Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_Q
    have hma : (b.Q : ℝ) * alpha ≤ (m : ℝ) * alpha :=
      mul_le_mul_of_nonneg_right hQm alpha_pos.le
    have hkk_gt : (b.P : ℝ) - 2 < ((k' - k : ℕ) : ℝ) := by
      have h1 : (m : ℝ) * alpha - ((k' - k : ℕ) : ℝ) < b.delta := by
        have := (abs_lt.mp habs).2
        rw [hm_eq]; exact this
      linarith
    have htime : eventTime b 3 k' - eventTime b 3 k = ((k' - k : ℕ) : ℝ) * Real.log 3 := by
      simp only [eventTime, Nat.cast_sub hkk'.le]; ring
    change b.L / 2 ≤ eventTime b 3 k' - eventTime b 3 k
    rw [htime]
    have hmul : ((b.P : ℝ) - 2) * Real.log 3 < ((k' - k : ℕ) : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_right hkk_gt log_three_pos
    have hL_eq : ((b.P : ℝ) - 2) * Real.log 3 = b.L - 2 * Real.log 3 := by
      simp only [Bracket.L]; ring
    linarith

private lemma three_rpow_theta (x : Fin 4) :
    (3 : ℝ) ^ theta x =
      match x with | 0 => 1 | 1 => 2 | 2 => 9 / 5 | 3 => 10 / 9 := by
  fin_cases x <;> simp only [theta, Real.rpow_zero]
  · exact rpow_three_log3_div (by norm_num)
  · exact rpow_three_log3_div (by norm_num)
  · exact rpow_three_log3_div (by norm_num)

private lemma theta_mem_Ico (x : Fin 4) : 0 ≤ theta x ∧ theta x < 1 := by
  have hx_ge : (1 : ℝ) ≤ (3 : ℝ) ^ theta x := by
    fin_cases x <;> rw [three_rpow_theta] <;> norm_num
  have hx_lt : (3 : ℝ) ^ theta x < (3 : ℝ) ^ (1 : ℝ) := by
    fin_cases x <;> rw [three_rpow_theta] <;> norm_num
  constructor
  · by_contra hlt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (not_le.mp hlt)
    rw [Real.rpow_zero] at this; linarith
  · by_contra hle
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (not_lt.mp hle)
    linarith

private lemma theta_diff_ne_int {i j : Fin 4} (hij : i ≠ j) (n : ℤ) :
    theta j - theta i ≠ n := by
  intro heq
  have h1 : (3 : ℝ) ^ (theta j - theta i) = (3 : ℝ) ^ (n : ℝ) := by rw [heq]
  have h2 : (3 : ℝ) ^ (theta j - theta i) = (3 : ℝ) ^ theta j / (3 : ℝ) ^ theta i :=
    Real.rpow_sub (by norm_num) _ _
  rw [h2, three_rpow_theta j, three_rpow_theta i] at h1
  have hi := theta_mem_Ico i
  have hj := theta_mem_Ico j
  have hlt : (-1 : ℝ) < (n : ℝ) := by linarith
  have hgt : (n : ℝ) < 1 := by linarith
  have hn1 : -1 < n := by exact_mod_cast hlt
  have hn2 : n < 1 := by exact_mod_cast hgt
  have hn : n = 0 := by omega
  subst hn
  fin_cases i <;> fin_cases j <;>
    first | exact hij rfl | (norm_num at h1)

private lemma alpha_add_theta_diff_ne_int (i j : Fin 4) (n : ℤ) :
    alpha + theta i - theta j ≠ n := by
  intro heq
  have h1 : (3 : ℝ) ^ (alpha + theta i - theta j) = (3 : ℝ) ^ (n : ℝ) := by rw [heq]
  have h2 : (3 : ℝ) ^ (alpha + theta i - theta j) =
      (3 : ℝ) ^ alpha * (3 : ℝ) ^ theta i / (3 : ℝ) ^ theta j := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
  rw [h2, three_rpow_alpha, three_rpow_theta i, three_rpow_theta j] at h1
  have hi := theta_mem_Ico i
  have hj := theta_mem_Ico j
  have hlt : (0 : ℝ) < (n : ℝ) := by linarith [one_lt_alpha]
  have hgt : (n : ℝ) < 3 := by linarith [alpha_lt_two]
  have hn1 : 0 < n := by exact_mod_cast hlt
  have hn2 : n < 3 := by exact_mod_cast hgt
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;> norm_num at h1

/-- Lemma 6.3(ii): Distinct forward visits satisfy `|k - k'| ≥ 2` for late brackets. -/
lemma exists_delta_H_visit_sep :
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 →
      ∀ (i j : Fin 4) (k k' : ℤ), (i, k) ≠ (j, k') →
        H_ind b i k = 1 → H_ind b j k' = 1 → 2 ≤ (k - k').natAbs := by
  have h1 : ∀ i j : Fin 4, i ≠ j → ∃ d > 0, ∀ n : ℤ, d ≤ |theta j - theta i - n| := by
    intro i j hij
    let s : Finset ℤ := Finset.Icc (-2) 2
    have hne : s.Nonempty := ⟨0, by decide⟩
    let d := s.inf' hne (fun n => |theta j - theta i - n|)
    have hd : 0 < d := by
      rw [Finset.lt_inf'_iff]
      intro n _
      exact abs_pos.mpr (sub_ne_zero.mpr (theta_diff_ne_int hij n))
    refine ⟨min (1 / 2) d, lt_min (by norm_num) hd, fun n => ?_⟩
    by_cases hn : n ∈ s
    · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hn)
    · have hbd : |theta j - theta i| < 1 := abs_lt.mpr ⟨by linarith [(theta_mem_Ico i).2,
        (theta_mem_Ico j).1], by linarith [(theta_mem_Ico i).1, (theta_mem_Ico j).2]⟩
      simp only [s, Finset.mem_Icc, not_and, not_le] at hn
      have hfar : 1 ≤ |theta j - theta i - n| := by
        by_cases hn2 : -2 ≤ n
        · have hn_gt : 2 < n := hn hn2
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
          rw [abs_of_nonpos (by linarith [(abs_lt.mp hbd).2])]
          linarith [(abs_lt.mp hbd).2]
        · have hn_lt : n ≤ -3 := by omega
          have : (n : ℝ) ≤ -3 := by exact_mod_cast hn_lt
          rw [abs_of_nonneg (by linarith [(abs_lt.mp hbd).1])]
          linarith [(abs_lt.mp hbd).1]
      linarith [min_le_left (1 / 2 : ℝ) d]
  have h2 : ∀ i j : Fin 4, ∃ d > 0, ∀ n : ℤ, d ≤ |alpha + theta i - theta j - n| := by
    intro i j
    let s : Finset ℤ := Finset.Icc (-2) 4
    have hne : s.Nonempty := ⟨0, by decide⟩
    let d := s.inf' hne (fun n => |alpha + theta i - theta j - n|)
    have hd : 0 < d := by
      rw [Finset.lt_inf'_iff]
      intro n _
      exact abs_pos.mpr (sub_ne_zero.mpr (alpha_add_theta_diff_ne_int i j n))
    refine ⟨min (1 / 2) d, lt_min (by norm_num) hd, fun n => ?_⟩
    by_cases hn : n ∈ s
    · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hn)
    · have hlo : 0 < alpha + theta i - theta j := by
        linarith [one_lt_alpha, (theta_mem_Ico i).1, (theta_mem_Ico j).2]
      have hhi : alpha + theta i - theta j < 3 := by
        linarith [alpha_lt_two, (theta_mem_Ico i).2, (theta_mem_Ico j).1]
      simp only [s, Finset.mem_Icc, not_and, not_le] at hn
      have hfar : 1 ≤ |alpha + theta i - theta j - n| := by
        by_cases hn2 : -2 ≤ n
        · have hn_gt : 4 < n := hn hn2
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hn_lt : n ≤ -3 := by omega
          have : (n : ℝ) ≤ -3 := by exact_mod_cast hn_lt
          rw [abs_of_nonneg (by linarith)]
          linarith
      linarith [min_le_left (1 / 2 : ℝ) d]
  choose d1 hd1_pos hd1 using fun p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} => h1 p.1.1 p.1.2 p.2
  choose d2 hd2_pos hd2 using fun p : Fin 4 × Fin 4 => h2 p.1 p.2
  classical
  let s1 : Finset {p : Fin 4 × Fin 4 // p.1 ≠ p.2} := Finset.univ
  let s2 : Finset (Fin 4 × Fin 4) := Finset.univ
  have hs1 : s1.Nonempty := ⟨⟨(0, 1), by decide⟩, Finset.mem_univ _⟩
  have hs2 : s2.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let δ1 := s1.inf' hs1 d1
  let δ2 := s2.inf' hs2 d2
  have hδ1 : 0 < δ1 := (Finset.lt_inf'_iff _).mpr fun p _ => hd1_pos p
  have hδ2 : 0 < δ2 := (Finset.lt_inf'_iff _).mpr fun p _ => hd2_pos p
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun b hb i j k k' hne hk hk' => ?_⟩
  by_contra hlt
  have hle : (k - k').natAbs ≤ 1 := by omega
  have hkey : ∀ (a c : Fin 4) (m : ℤ), H_ind b a m = 1 → H_ind b c (m + 1) = 1 → False := by
    intro a c m ha hc
    simp only [H_ind] at ha hc
    have hfa : 1 - b.delta ≤ Int.fract ((m : ℝ) * alpha - theta a) := by
      split_ifs at ha with h
      · exact h
      · simp at ha
    have hfc : 1 - b.delta ≤ Int.fract (((m + 1 : ℤ) : ℝ) * alpha - theta c) := by
      split_ifs at hc with h
      · exact h
      · simp at hc
    let n : ℤ := ⌊((m + 1 : ℤ) : ℝ) * alpha - theta c⌋ - ⌊(m : ℝ) * alpha - theta a⌋
    have hdiff : alpha + theta a - theta c - n =
        Int.fract (((m + 1 : ℤ) : ℝ) * alpha - theta c) -
          Int.fract ((m : ℝ) * alpha - theta a) := by
      simp only [n, Int.fract]
      push_cast
      ring
    have habs : |alpha + theta a - theta c - n| < b.delta := by
      rw [hdiff, abs_lt]
      constructor <;> linarith [Int.fract_lt_one ((m : ℝ) * alpha - theta a),
        Int.fract_lt_one (((m + 1 : ℤ) : ℝ) * alpha - theta c)]
    have hge : d2 (a, c) ≤ |alpha + theta a - theta c - n| := hd2 (a, c) n
    have hd2_ge : δ2 ≤ d2 (a, c) := Finset.inf'_le _ (Finset.mem_univ (a, c))
    linarith [min_le_right δ1 δ2]
  rcases (by omega : k = k' ∨ k' = k + 1 ∨ k = k' + 1) with rfl | rfl | rfl
  · have hij : i ≠ j := fun h => hne (by simp [h])
    simp only [H_ind] at hk hk'
    have hfa : 1 - b.delta ≤ Int.fract ((k : ℝ) * alpha - theta i) := by
      split_ifs at hk with h
      · exact h
      · simp at hk
    have hfb : 1 - b.delta ≤ Int.fract ((k : ℝ) * alpha - theta j) := by
      split_ifs at hk' with h
      · exact h
      · simp at hk'
    let n : ℤ := ⌊(k : ℝ) * alpha - theta i⌋ - ⌊(k : ℝ) * alpha - theta j⌋
    have hdiff : theta j - theta i - n =
        Int.fract ((k : ℝ) * alpha - theta i) - Int.fract ((k : ℝ) * alpha - theta j) := by
      simp only [n, Int.fract]
      push_cast
      ring
    have habs : |theta j - theta i - n| < b.delta := by
      rw [hdiff, abs_lt]
      constructor <;> linarith [Int.fract_lt_one ((k : ℝ) * alpha - theta i),
        Int.fract_lt_one ((k : ℝ) * alpha - theta j)]
    have hge : d1 ⟨(i, j), hij⟩ ≤ |theta j - theta i - n| := hd1 ⟨(i, j), hij⟩ n
    have hd1_ge : δ1 ≤ d1 ⟨(i, j), hij⟩ :=
      Finset.inf'_le _ (Finset.mem_univ (⟨(i, j), hij⟩ : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}))
    linarith [min_le_left δ1 δ2]
  · exact hkey i j k hk hk'
  · exact hkey j i k' hk' hk

private lemma card_le_of_sep (t : ℕ → ℝ) (a step : ℝ) (hstep : 0 < step) :
    ∀ (n : ℕ) (S : Finset ℕ),
      (∀ x ∈ S, a ≤ t x ∧ t x ≤ a + (n : ℝ) * step) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → step ≤ t y - t x) →
      S.card ≤ n + 1 := by
  intro n
  induction n generalizing a with
  | zero =>
    intro S hbd hsep
    by_contra hgt
    have h1 : 1 < S.card := by omega
    rw [Finset.one_lt_card] at h1
    rcases h1 with ⟨x, hx, y, hy, hxy⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · have := hsep x hx y hy h
      have := (hbd x hx).1
      have := (hbd y hy).2
      simp only [Nat.cast_zero, zero_mul, add_zero] at *
      linarith
    · have := hsep y hy x hx h
      have := (hbd y hy).1
      have := (hbd x hx).2
      simp only [Nat.cast_zero, zero_mul, add_zero] at *
      linarith
  | succ n ih =>
    intro S hbd hsep
    by_cases hne : S.Nonempty
    · let m := S.min' hne
      have hm_mem : m ∈ S := S.min'_mem hne
      have hm_le : ∀ y ∈ S, m ≤ y := fun y hy => S.min'_le y hy
      have h_erase : (S.erase m).card ≤ n + 1 := by
        refine ih (a + step) (S.erase m) ?_ ?_
        · intro y hy
          have hy_mem := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ m := Finset.ne_of_mem_erase hy
          have hm_lt : m < y := lt_of_le_of_ne (hm_le y hy_mem) hy_ne.symm
          have h1 := hsep m hm_mem y hy_mem hm_lt
          have h2 := (hbd m hm_mem).1
          have h3 := (hbd y hy_mem).2
          constructor
          · linarith
          · push_cast at h3 ⊢; linarith
        · intro x hx y hy hxy
          exact hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have hcard : S.card = (S.erase m).card + 1 := (Finset.card_erase_add_one hm_mem).symm
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private lemma exists_cutoff_in_interval (b : Bracket) (hL : 4 * Real.log 3 ≤ b.L)
    (hδ : b.delta < 1 / 2) (a : ℝ) :
    ∃ T, a < T ∧ T < a + b.L ∧
      ∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
        eventTime b fam k ∉ Set.Icc T (T + b.L / 100) := by
  classical
  let K : ℕ := eventKMax b (a + b.L + 1)
  let ev (fam i : Fin 4) : Finset ℕ :=
    (Finset.Ico 1 K).filter fun k =>
      eventActive b fam i k ∧ a ≤ eventTime b fam k ∧ eventTime b fam k ≤ a + b.L
  have hev_card : ∀ fam i : Fin 4, (ev fam i).card ≤ 3 := by
    intro fam i
    have hsep : ∀ x ∈ ev fam i, ∀ y ∈ ev fam i, x < y →
        b.L / 2 ≤ eventTime b fam y - eventTime b fam x := by
      intro x hx y hy hxy
      rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
      exact event_time_sep b hL hδ fam i hx.1.1 hxy hx.2.1 hy.2.1
    have hbd : ∀ x ∈ ev fam i, a ≤ eventTime b fam x ∧
        eventTime b fam x ≤ a + (2 : ℕ) * (b.L / 2) := by
      intro x hx
      have hx2 := (Finset.mem_filter.mp hx).2.2
      exact ⟨hx2.1, by push_cast; linarith⟩
    exact card_le_of_sep (eventTime b fam) a (b.L / 2) (by linarith [b.L_pos]) 2 (ev fam i)
      hbd hsep
  let allEv : Finset ((Fin 4 × Fin 4) × ℕ) :=
    (Finset.univ : Finset (Fin 4 × Fin 4)).biUnion fun p =>
      (ev p.1 p.2).map ⟨fun k => (p, k), fun _ _ h => by simpa using h⟩
  have hallEv_card : allEv.card ≤ 48 := by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ p : Fin 4 × Fin 4,
          ((ev p.1 p.2).map ⟨fun k => (p, k), fun _ _ h => by simpa using h⟩).card
        = ∑ p : Fin 4 × Fin 4, (ev p.1 p.2).card := by simp only [Finset.card_map]
      _ ≤ ∑ _p : Fin 4 × Fin 4, 3 := Finset.sum_le_sum fun p _ => hev_card p.1 p.2
      _ = 48 := by decide
  let cand : Finset ℕ := Finset.Icc 1 49
  let hit : Finset ℕ := cand.filter fun ℓ =>
    ∃ e ∈ allEv, eventTime b e.1.1 e.2 ∈
      Set.Icc (a + (ℓ : ℝ) * b.L / 50) (a + (ℓ : ℝ) * b.L / 50 + b.L / 100)
  have hhit_le : hit.card ≤ allEv.card := by
    have hsub : ∀ ℓ ∈ hit, ∃ e ∈ allEv, eventTime b e.1.1 e.2 ∈
        Set.Icc (a + (ℓ : ℝ) * b.L / 50) (a + (ℓ : ℝ) * b.L / 50 + b.L / 100) :=
      fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2
    choose f hf_mem hf_in using hsub
    refine Finset.card_le_card_of_injOn
      (fun ℓ => if h : ℓ ∈ hit then f ℓ h else ((0, 0), 0))
      (fun ℓ hℓ => by
        have hℓ' : ℓ ∈ hit := hℓ
        dsimp only; rw [dite_eq_left hℓ']; exact hf_mem ℓ hℓ') ?_
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have hℓ₁' : ℓ₁ ∈ hit := hℓ₁
    have hℓ₂' : ℓ₂ ∈ hit := hℓ₂
    dsimp only at heq
    rw [dite_eq_left hℓ₁', dite_eq_left hℓ₂'] at heq
    have h1 := hf_in ℓ₁ hℓ₁
    have h2 := hf_in ℓ₂ hℓ₂
    rw [heq] at h1
    rcases Set.mem_Icc.mp h1 with ⟨h1a, h1b⟩
    rcases Set.mem_Icc.mp h2 with ⟨h2a, h2b⟩
    have hL_pos := b.L_pos
    have hlt1 : (ℓ₁ : ℝ) < (ℓ₂ : ℝ) + 1 := by
      have : (ℓ₁ : ℝ) * b.L / 50 ≤ (ℓ₂ : ℝ) * b.L / 50 + b.L / 100 := by linarith
      nlinarith
    have hlt2 : (ℓ₂ : ℝ) < (ℓ₁ : ℝ) + 1 := by
      have : (ℓ₂ : ℝ) * b.L / 50 ≤ (ℓ₁ : ℝ) * b.L / 50 + b.L / 100 := by linarith
      nlinarith
    have h12 : ℓ₁ < ℓ₂ + 1 := by exact_mod_cast hlt1
    have h21 : ℓ₂ < ℓ₁ + 1 := by exact_mod_cast hlt2
    omega
  have hcand_card : cand.card = 49 := by decide
  have hdiff_ne : (cand \ hit).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : cand ⊆ hit := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    omega
  rcases hdiff_ne with ⟨ℓ, hℓ⟩
  rw [Finset.mem_sdiff] at hℓ
  rcases hℓ with ⟨hℓ_cand, hℓ_nhit⟩
  have hℓ_bd := Finset.mem_Icc.mp hℓ_cand
  have hℓ_lo : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_bd.1
  have hℓ_hi : (ℓ : ℝ) ≤ 49 := by exact_mod_cast hℓ_bd.2
  refine ⟨a + (ℓ : ℝ) * b.L / 50, ?_, ?_, ?_⟩
  · nlinarith [b.L_pos]
  · nlinarith [b.L_pos]
  · intro fam i k hk ha hin
    have hK : k < K := lt_eventKMax_of_eventTime_lt b fam k (a + b.L + 1) (by
      have h2 := (Set.mem_Icc.mp hin).2
      nlinarith [b.L_pos])
    have ha_le : a ≤ eventTime b fam k := by
      have h1 := (Set.mem_Icc.mp hin).1
      nlinarith [b.L_pos]
    have ha_hi : eventTime b fam k ≤ a + b.L := by
      have h2 := (Set.mem_Icc.mp hin).2
      nlinarith [b.L_pos]
    have h_in_all : ((fam, i), k) ∈ allEv :=
      Finset.mem_biUnion.mpr ⟨(fam, i), Finset.mem_univ _, Finset.mem_map.mpr
        ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hk, hK⟩, ha, ha_le, ha_hi⟩, rfl⟩⟩
    exact hℓ_nhit (Finset.mem_filter.mpr ⟨hℓ_cand, ⟨((fam, i), k), h_in_all, hin⟩⟩)

/-- Lemma 6.3(iii): Existence of cutoffs `T₁ ∈ (4L, 5L)` and `T₂ ∈ (10L, 11L)` with no
active
event in `[Tⱼ, Tⱼ + L/100]`. -/
lemma exists_two_cutoffs (b : Bracket) (hL : 4 * Real.log 3 ≤ b.L) (hδ : b.delta < 1 / 2) :
    ∃ T1 T2 : ℝ,
      4 * b.L < T1 ∧ T1 < 5 * b.L ∧
      10 * b.L < T2 ∧ T2 < 11 * b.L ∧
      (∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
        eventTime b fam k ∉ Set.Icc T1 (T1 + b.L / 100)) ∧
      (∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
        eventTime b fam k ∉ Set.Icc T2 (T2 + b.L / 100)) := by
  rcases exists_cutoff_in_interval b hL hδ (4 * b.L) with ⟨T1, h1a, h1b, h1c⟩
  rcases exists_cutoff_in_interval b hL hδ (10 * b.L) with ⟨T2, h2a, h2b, h2c⟩
  exact ⟨T1, T2, h1a, by linarith, h2a, by linarith, h1c, h2c⟩

private lemma family_tail_bound (b : Bracket) (hL : 4 * Real.log 3 ≤ b.L)
    (hδ : b.delta < 1 / 2) (fam i : Fin 4) (T : ℝ)
    (hgap : ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
      eventTime b fam k ∉ Set.Icc T (T + b.L / 100)) :
    Summable ({k : ℕ | 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k}.indicator
      (fun k => ((eventUnit b fam k : ℚ) : ℝ))) ∧
    (∑' k : ℕ,
      {k : ℕ | 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k}.indicator
      (fun k => ((eventUnit b fam k : ℚ) : ℝ)) k) ≤
      Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2)) := by
  classical
  have h_eq_ite :
      {k : ℕ | 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k}.indicator
      (fun k => ((eventUnit b fam k : ℚ) : ℝ)) =
      fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0 := by
    ext k; simp [Set.indicator]
  rw [h_eq_ite]
  have hunit_summ : Summable (fun k : ℕ => ((eventUnit b fam k : ℚ) : ℝ)) := by
    fin_cases fam <;> simp only [eventUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_inv,
      Rat.cast_ofNat]
    · have h4 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      exact (h4.mul_left ((3 : ℝ) ^ b.p)).congr fun k => by
        have h4k : (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
        rw [h4k, div_eq_mul_inv, mul_comm]
    · exact (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).congr
        fun k => by simp only [one_div, inv_pow]
    · have h3 : Summable (fun k : ℕ => (1 / 3 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      exact (h3.mul_left ((4 : ℝ) ^ b.q)).congr fun k => by
        have h3k : (1 / 3 : ℝ) ^ k = ((3 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
        rw [h3k, div_eq_mul_inv, mul_comm]
    · exact (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1)).congr
        fun k => by simp only [one_div, inv_pow]
  have hs_f : Summable (fun k : ℕ =>
      if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
        ((eventUnit b fam k : ℚ) : ℝ)
      else 0) := by
    refine Summable.of_nonneg_of_le
      (fun k => by
        split_ifs
        · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam k).le
        · exact le_rfl)
      (fun k => by
        split_ifs
        · exact le_rfl
        · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam k).le)
      hunit_summ
  refine ⟨hs_f, ?_⟩
  let r : ℝ := Real.exp (-b.L / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [b.L_pos])
  have hs_geom : Summable (fun m : ℕ => Real.exp (-T - b.L / 100) * r ^ m) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have hL2_pos : 0 < b.L / 2 := by linarith [b.L_pos]
  let idx (k : ℕ) : ℕ := Nat.floor ((eventTime b fam k - (T + b.L / 100)) / (b.L / 2))
  let g (m : ℕ) : ℝ := ∑' k : ℕ,
    if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k ∧ idx k = m then
      ((eventUnit b fam k : ℚ) : ℝ)
    else 0
  have hle_g : ∀ m : ℕ, g m ≤ Real.exp (-T - b.L / 100) * r ^ m := by
    intro m
    by_cases hne : ∃ k : ℕ,
        1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k ∧ idx k = m
    · rcases hne with ⟨k0, hk0_1, hk0_a, hk0_T, hk0_idx⟩
      have huniq : ∀ k : ℕ,
          (1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k ∧ idx k = m) →
            k = k0 := by
        intro k ⟨hk1, hka, hkT, hk_idx⟩
        by_contra hne_k
        have hgt : T + b.L / 100 < eventTime b fam k := by
          by_contra hle
          exact hgap k hk1 hka ⟨hkT, not_lt.mp hle⟩
        have hgt0 : T + b.L / 100 < eventTime b fam k0 := by
          by_contra hle
          exact hgap k0 hk0_1 hk0_a ⟨hk0_T, not_lt.mp hle⟩
        have hd_lo : (m : ℝ) * (b.L / 2) ≤ eventTime b fam k - (T + b.L / 100) := by
          have hfl := Nat.floor_le (a := (eventTime b fam k - (T + b.L / 100)) / (b.L / 2))
            (div_nonneg (by linarith) hL2_pos.le)
          change idx k = m at hk_idx
          rw [← hk_idx]
          exact (le_div_iff₀ hL2_pos).mp hfl
        have hd_hi : eventTime b fam k - (T + b.L / 100) < ((m : ℝ) + 1) * (b.L / 2) := by
          have hfl := Nat.lt_floor_add_one ((eventTime b fam k - (T + b.L / 100)) / (b.L / 2))
          change idx k = m at hk_idx
          rw [← hk_idx]
          exact (div_lt_iff₀ hL2_pos).mp hfl
        have hd0_lo : (m : ℝ) * (b.L / 2) ≤ eventTime b fam k0 - (T + b.L / 100) := by
          have hfl := Nat.floor_le (a := (eventTime b fam k0 - (T + b.L / 100)) / (b.L / 2))
            (div_nonneg (by linarith) hL2_pos.le)
          change idx k0 = m at hk0_idx
          rw [← hk0_idx]
          exact (le_div_iff₀ hL2_pos).mp hfl
        have hd0_hi : eventTime b fam k0 - (T + b.L / 100) < ((m : ℝ) + 1) * (b.L / 2) := by
          have hfl := Nat.lt_floor_add_one ((eventTime b fam k0 - (T + b.L / 100)) / (b.L / 2))
          change idx k0 = m at hk0_idx
          rw [← hk0_idx]
          exact (div_lt_iff₀ hL2_pos).mp hfl
        rcases lt_or_gt_of_ne hne_k with hlt | hlt
        · have hsep := event_time_sep b hL hδ fam i hk1 hlt hka hk0_a
          linarith
        · have hsep := event_time_sep b hL hδ fam i hk0_1 hlt hk0_a hka
          linarith
      have hg_eq : g m = ((eventUnit b fam k0 : ℚ) : ℝ) := by
        simp only [g]
        rw [tsum_eq_single k0]
        · simp [hk0_1, hk0_a, hk0_T, hk0_idx]
        · intro k hk
          rw [ite_eq_right (fun h => hk (huniq k h))]
      rw [hg_eq, eventUnit_cast_eq_exp_neg_time]
      have hgt0 : T + b.L / 100 < eventTime b fam k0 := by
        by_contra hle
        exact hgap k0 hk0_1 hk0_a ⟨hk0_T, not_lt.mp hle⟩
      have hd0_lo : (m : ℝ) * (b.L / 2) ≤ eventTime b fam k0 - (T + b.L / 100) := by
          have hfl := Nat.floor_le (a := (eventTime b fam k0 - (T + b.L / 100)) / (b.L / 2))
            (div_nonneg (by linarith) hL2_pos.le)
          change idx k0 = m at hk0_idx
          rw [← hk0_idx]
          exact (le_div_iff₀ hL2_pos).mp hfl
      have htime_lo : T + b.L / 100 + (m : ℝ) * (b.L / 2) ≤ eventTime b fam k0 := by linarith
      calc Real.exp (-eventTime b fam k0)
          ≤ Real.exp (-(T + b.L / 100 + (m : ℝ) * (b.L / 2))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-T - b.L / 100) * (Real.exp (-b.L / 2)) ^ m := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
    · have hg0 : g m = 0 := by
        simp only [g]
        rw [tsum_congr (fun k => ite_eq_right (fun h => hne ⟨k, h⟩)), tsum_zero]
      rw [hg0]
      positivity
  have hsum_eq : (∑' k : ℕ,
      if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
        ((eventUnit b fam k : ℚ) : ℝ)
      else 0) = ∑' m : ℕ, g m := by
    have hpart : ∀ k : ℕ,
        (if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0) =
        ∑' m : ℕ,
          if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k ∧ idx k = m then
            ((eventUnit b fam k : ℚ) : ℝ)
          else 0 := by
      intro k
      by_cases h : 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k
      · rw [ite_eq_left h, tsum_eq_single (idx k)]
        · simp [h]
        · intro m hm
          simp [hm.symm]
      · rw [ite_eq_right h]
        symm
        rw [tsum_congr (fun m => ite_eq_right (fun hm => h ⟨hm.1, hm.2.1, hm.2.2.1⟩)), tsum_zero]
    simp_rw [hpart]
    have hs2 : Summable (fun p : ℕ × ℕ =>
        if 1 ≤ p.1 ∧ eventActive b fam i p.1 ∧ T ≤ eventTime b fam p.1 ∧
            idx p.1 = p.2 then
          ((eventUnit b fam p.1 : ℚ) : ℝ)
        else 0) := by
      refine Summable.of_nonneg_of_le
        (f := fun p : ℕ × ℕ =>
          if p.2 = idx p.1 then ((eventUnit b fam p.1 : ℚ) : ℝ) else 0)
        (g := fun p : ℕ × ℕ =>
          if 1 ≤ p.1 ∧ eventActive b fam i p.1 ∧ T ≤ eventTime b fam p.1 ∧
            idx p.1 = p.2 then
            ((eventUnit b fam p.1 : ℚ) : ℝ)
          else 0)
        (fun p => by
          split_ifs
          · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam p.1).le
          · exact le_rfl)
        (fun p => by
          by_cases h1 :
              1 ≤ p.1 ∧ eventActive b fam i p.1 ∧ T ≤ eventTime b fam p.1 ∧ idx p.1 = p.2
          · rw [ite_eq_left h1, ite_eq_left h1.2.2.2.symm]
          · rw [ite_eq_right h1]
            split_ifs
            · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam p.1).le
            · exact le_rfl) ?_
      have h_eq : (fun k : ℕ => ∑' m : ℕ,
          if m = idx k then ((eventUnit b fam k : ℚ) : ℝ) else 0) =
          fun k : ℕ => ((eventUnit b fam k : ℚ) : ℝ) := by
        ext k
        rw [tsum_eq_single (idx k)]
        · simp
        · intro m hm; simp [hm]
      rw [summable_prod_of_nonneg (fun p => by
        split_ifs
        · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam p.1).le
        · exact le_rfl)]
      refine ⟨fun k => ?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := {idx k}) fun m hm => ?_
        simp only [Finset.mem_singleton] at hm
        simp [hm]
      · rw [show (fun k : ℕ => ∑' m : ℕ,
            if m = idx k then ((eventUnit b fam k : ℚ) : ℝ) else 0) =
          fun k : ℕ => ((eventUnit b fam k : ℚ) : ℝ) from h_eq]
        exact hunit_summ
    exact (Summable.tsum_comm (f := fun k m =>
      if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k ∧ idx k = m then
        ((eventUnit b fam k : ℚ) : ℝ)
      else 0) hs2).symm
  rw [hsum_eq]
  have hs_g : Summable g := by
    refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun k => by
      split_ifs
      · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam k).le
      · exact le_rfl) hle_g hs_geom
  calc ∑' m : ℕ, g m
      ≤ ∑' m : ℕ, Real.exp (-T - b.L / 100) * r ^ m := hs_g.tsum_le_tsum hle_g hs_geom
    _ = Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]
        rfl

/-- Lemma 6.3(iv): For `T` with no active event in `[T, T + L/100]`, the return identity RHS
differs from `S(T)` by at most `exp (-T - L/200)` once `L` is sufficiently large. -/
lemma return_rhs_sub_S_trunc_le (b : Bracket)
    (hL : max (4 * Real.log 3) (200 * Real.log (16 * 168 * 2)) ≤ b.L)
    (hδ : b.delta < 1 / 2) (T : ℝ)
    (hgap : ∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
      eventTime b fam k ∉ Set.Icc T (T + b.L / 100)) :
    |(((3 ^ b.p - 1 : ℤ) : ℝ) *
        ∑ i : Fin 4, (C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) -
      ((4 ^ b.q - 1 : ℤ) : ℝ) *
        ∑ i : Fin 4, (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)) -
            (S_trunc b T : ℝ)| ≤
      Real.exp (-T - b.L / 200) := by
  classical
  have hL4 : 4 * Real.log 3 ≤ b.L := le_trans (le_max_left _ _) hL
  have hL200 : 200 * Real.log (16 * 168 * 2) ≤ b.L := le_trans (le_max_right _ _) hL
  rw [prop6_2_rhs_eq_events]
  simp only [S_trunc, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul,
    Rat.cast_intCast]
  rw [← Finset.sum_sub_distrib]
  have hfam_sum : ∀ fam : Fin 4,
      (∑ i : Fin 4, ∑' k : ℕ,
        if 1 ≤ k ∧ eventActive b fam i k then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0) -
      (∑ i : Fin 4, ∑ k ∈ Finset.Ico 1 (eventKMax b T),
        if eventActive b fam i k ∧ eventTime b fam k < T then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0) =
      ∑ i : Fin 4, ∑' k : ℕ,
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0 := by
    intro fam
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htail_raw := family_tail_bound b hL4 hδ fam i T (hgap fam i)
    have htail_ind : (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0) =
        {k : ℕ | 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k}.indicator
          (fun k => ((eventUnit b fam k : ℚ) : ℝ)) := by
      ext k; simp [Set.indicator]
    have htail : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0) := by
      rw [htail_ind]; exact htail_raw.1
    have htail_c : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0) :=
      (htail.mul_left (eventCoeff fam i : ℝ)).congr fun k => by split_ifs <;> ring
    have hfin_eq : (∑ k ∈ Finset.Ico 1 (eventKMax b T),
        if eventActive b fam i k ∧ eventTime b fam k < T then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0) =
        ∑' k : ℕ,
          if 1 ≤ k ∧ eventActive b fam i k ∧ eventTime b fam k < T then
            (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
          else 0 := by
      rw [tsum_eq_sum (s := Finset.Ico 1 (eventKMax b T))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        simp [hk1]
      · intro k hk
        simp only [Finset.mem_Ico, not_and, not_lt] at hk
        by_cases hk1 : 1 ≤ k
        · have hnot : ¬(eventTime b fam k < T) := fun h =>
            (lt_eventKMax_of_eventTime_lt b fam k T h).not_ge (hk hk1)
          simp [hnot]
        · simp [hk1]
    have hfin_s : Summable (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b fam i k ∧ eventTime b fam k < T then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0) :=
      summable_of_ne_finset_zero (s := Finset.Ico 1 (eventKMax b T)) fun k hk => by
        simp only [Finset.mem_Ico, not_and, not_lt] at hk
        by_cases hk1 : 1 ≤ k
        · have hnot : ¬(eventTime b fam k < T) := fun h =>
            (lt_eventKMax_of_eventTime_lt b fam k T h).not_ge (hk hk1)
          simp [hnot]
        · simp [hk1]
    rw [hfin_eq, sub_eq_iff_eq_add', ← hfin_s.tsum_add htail_c]
    refine tsum_congr fun k => ?_
    by_cases hk1 : 1 ≤ k <;> by_cases hka : eventActive b fam i k <;>
      by_cases hkT : eventTime b fam k < T
    · have hnot : ¬(T ≤ eventTime b fam k) := not_le_of_gt hkT
      simp [hk1, hka, hkT, hnot]
    · have hle : T ≤ eventTime b fam k := not_lt.mp hkT
      simp [hk1, hka, hkT, hle]
    · simp [hk1, hka]
    · simp [hk1, hka]
    · simp [hk1]
    · simp [hk1]
    · simp [hk1]
    · simp [hk1]
  simp_rw [hfam_sum]
  have h_abs : |∑ fam : Fin 4, ∑ i : Fin 4, ∑' k : ℕ,
      if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
        (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
      else 0| ≤
      ∑ fam : Fin 4, ∑ i : Fin 4,
        168 * (Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun fam _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    have htail_raw := family_tail_bound b hL4 hδ fam i T (hgap fam i)
    have htail_ind : (fun k : ℕ =>
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0) =
        {k : ℕ | 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k}.indicator
          (fun k => ((eventUnit b fam k : ℚ) : ℝ)) := by
      ext k; simp [Set.indicator]
    have htail2 : (∑' k : ℕ,
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0) ≤ Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2)) := by
      rw [htail_ind]; exact htail_raw.2
    have h1 : (∑' k : ℕ,
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          (eventCoeff fam i : ℝ) * ((eventUnit b fam k : ℚ) : ℝ)
        else 0) =
        (eventCoeff fam i : ℝ) * ∑' k : ℕ,
          if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
            ((eventUnit b fam k : ℚ) : ℝ)
          else 0 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => by split_ifs <;> ring
    have hnn : 0 ≤ ∑' k : ℕ,
        if 1 ≤ k ∧ eventActive b fam i k ∧ T ≤ eventTime b fam k then
          ((eventUnit b fam k : ℚ) : ℝ)
        else 0 := tsum_nonneg fun k => by
      split_ifs
      · exact Rat.cast_nonneg.mpr (eventUnit_pos b fam k).le
      · exact le_rfl
    rw [h1, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul (abs_eventCoeff_le fam i) htail2 hnn (by norm_num)
  have hsum_val : (∑ fam : Fin 4, ∑ i : Fin 4,
      168 * (Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2)))) =
      16 * 168 * (Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2))) := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  rw [hsum_val] at h_abs
  have hL2_ge : Real.log 2 ≤ b.L / 2 := by
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [hL4, h3, h2pos]
  have hexp_half : Real.exp (-b.L / 2) ≤ 1 / 2 := by
    have h1 : Real.exp (-b.L / 2) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
    linarith
  have hdenom : 1 / 2 ≤ 1 - Real.exp (-b.L / 2) := by linarith
  have hexp_200 : 16 * 168 * 2 ≤ Real.exp (b.L / 200) := by
    have h1 : Real.log (16 * 168 * 2) ≤ b.L / 200 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith [hL200]
    calc (16 * 168 * 2 : ℝ) = Real.exp (Real.log (16 * 168 * 2)) :=
          (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (b.L / 200) := Real.exp_le_exp.mpr h1
  have h_final : 16 * 168 * (Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2))) ≤
      Real.exp (-T - b.L / 200) := by
    have hdiv : Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2)) ≤
        2 * Real.exp (-T - b.L / 100) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.exp_pos (-T - b.L / 100)]
    calc 16 * 168 * (Real.exp (-T - b.L / 100) / (1 - Real.exp (-b.L / 2)))
        ≤ (16 * 168 * 2) * Real.exp (-T - b.L / 100) := by linarith
      _ ≤ Real.exp (b.L / 200) * Real.exp (-T - b.L / 100) :=
          mul_le_mul_of_nonneg_right hexp_200 (Real.exp_pos _).le
      _ = Real.exp (-T - b.L / 200) := by
          rw [← Real.exp_add]; congr 1; ring
  exact le_trans h_abs h_final

end Lemma6_3

/-! ### Section 6.4–6.5: Two truncations differ (Proposition 6.4) & Corollary 6.5 -/

noncomputable section Prop6_4_Cor6_5

lemma exists_delta_of_L_ge (M : ℝ) :
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 → M ≤ b.L := by
  let M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨Real.log 4 / (2 * M'), div_pos log_four_pos (by positivity), fun b hb => ?_⟩
  have h1 : (1 : ℝ) < 2 * (b.Q : ℝ) * b.delta := by
    have hqQ : (b.q : ℝ) ≤ b.Q := Nat.cast_le.mpr b.q_le_Q
    have hqd : (b.q : ℝ) * b.delta' ≤ (b.Q : ℝ) * b.delta :=
      mul_le_mul hqQ b.delta'_lt_delta.le b.delta'_pos.le (Nat.cast_nonneg _)
    have hlt : (b.q : ℝ) * b.delta' < (b.Q : ℝ) * b.delta := by
      have hQpos : (0 : ℝ) < b.Q := Nat.cast_pos.mpr b.Q_pos
      have h1 : (b.q : ℝ) * b.delta' ≤ (b.Q : ℝ) * b.delta' :=
        mul_le_mul_of_nonneg_right hqQ b.delta'_pos.le
      have h2 : (b.Q : ℝ) * b.delta' < (b.Q : ℝ) * b.delta :=
        mul_lt_mul_of_pos_left b.delta'_lt_delta hQpos
      exact h1.trans_lt h2
    linarith [b.q_delta'_add_Q_delta]
  have hQ_gt : (1 : ℝ) / (2 * b.delta) < b.Q :=
    (div_lt_iff₀ (show (0 : ℝ) < 2 * b.delta from mul_pos (by norm_num) b.delta_pos)).mpr
      (by linarith)
  have hL_gt : (b.Q : ℝ) * Real.log 4 < b.L := by
    have hQ : (b.Q : ℝ) * Real.log 4 = (b.Q : ℝ) * alpha * Real.log 3 := by
      rw [alpha, mul_assoc, div_mul_cancel₀ _ (ne_of_gt log_three_pos)]
    rw [hQ, Bracket.L]
    exact mul_lt_mul_of_pos_right (sub_pos.mp b.delta'_pos) log_three_pos
  have hM_le : M' ≤ Real.log 4 / (2 * b.delta) := by
    have h4 : b.delta * (2 * M') < Real.log 4 :=
      (lt_div_iff₀ (by positivity : 0 < 2 * M')).mp hb
    exact (le_div_iff₀ (show (0 : ℝ) < 2 * b.delta from mul_pos (by norm_num) b.delta_pos)).mpr
      (by linarith)
  have h_log4_lt : Real.log 4 / (2 * b.delta) < (b.Q : ℝ) * Real.log 4 := by
    have h1 : Real.log 4 / (2 * b.delta) = (1 / (2 * b.delta)) * Real.log 4 := by ring
    rw [h1]
    exact mul_lt_mul_of_pos_right hQ_gt log_four_pos
  exact le_trans (le_max_left M 1) (le_trans hM_le (h_log4_lt.trans hL_gt).le)

def D_trunc (b : Bracket) (T : ℝ) : ℚ :=
  ∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4, ∑ k ∈ Finset.Ico 1 (eventKMax b T),
    if eventActive b fam i k ∧ eventTime b fam k < T then
      (eventCoeff fam i : ℚ) * eventUnit b fam k
    else 0

def G_trunc (b : Bracket) (T : ℝ) : ℚ :=
  ∑ fam ∈ ({2, 3} : Finset (Fin 4)), ∑ i : Fin 4, ∑ k ∈ Finset.Ico 1 (eventKMax b T),
    if eventActive b fam i k ∧ eventTime b fam k < T then
      (eventCoeff fam i : ℚ) * eventUnit b fam k
    else 0

lemma S_trunc_eq_D_add_G (b : Bracket) (T : ℝ) :
    S_trunc b T = D_trunc b T + G_trunc b T := by
  simp only [S_trunc, D_trunc, G_trunc]
  rw [Fin.sum_univ_four, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  ring

private lemma G_trunc_mul_three_pow_eq_int (b : Bracket) (T : ℝ) (M : ℕ)
    (hM : eventKMax b T ≤ M) :
    ∃ z : ℤ, (3 : ℚ) ^ M * G_trunc b T = z := by
  simp only [G_trunc, Finset.mul_sum]
  have hterm : ∀ fam ∈ ({2, 3} : Finset (Fin 4)), ∀ i : Fin 4,
      ∀ k ∈ Finset.Ico 1 (eventKMax b T),
        ∃ z : ℤ, (3 : ℚ) ^ M *
          (if eventActive b fam i k ∧ eventTime b fam k < T then
            (eventCoeff fam i : ℚ) * eventUnit b fam k
          else 0) = z := by
    intro fam hfam i k hk
    have hkM : k ≤ M := le_trans (Finset.mem_Ico.mp hk).2.le hM
    by_cases h : eventActive b fam i k ∧ eventTime b fam k < T
    · rw [ite_eq_left h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfam
      rcases hfam with rfl | rfl
      · refine ⟨-(D_coeff i) * (4 : ℤ) ^ b.q * (3 : ℤ) ^ (M - k), ?_⟩
        simp only [eventCoeff, eventUnit, Int.cast_mul, Int.cast_neg, Int.cast_pow,
          Int.cast_ofNat]
        have hkpow : (3 : ℚ) ^ M = (3 : ℚ) ^ (M - k) * (3 : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkM]
        rw [hkpow]
        have h3ne : (3 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [h3ne]
      · refine ⟨D_coeff i * (3 : ℤ) ^ (M - k), ?_⟩
        simp only [eventCoeff, eventUnit, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        have hkpow : (3 : ℚ) ^ M = (3 : ℚ) ^ (M - k) * (3 : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkM]
        rw [hkpow]
        have h3ne : (3 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [h3ne]
    · rw [ite_eq_right h, mul_zero]; exact ⟨0, rfl⟩
  choose f hf using fun p : {x : Fin 4 // x ∈ ({2, 3} : Finset (Fin 4))} × Fin 4 ×
      {k : ℕ // k ∈ Finset.Ico 1 (eventKMax b T)} =>
    hterm p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
  have hsum : ∀ (S : Finset (Fin 4)) (g : Fin 4 → ℚ),
      (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a S ha ih =>
      rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
      rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
      exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
  have hsumN : ∀ (S : Finset ℕ) (g : ℕ → ℚ),
      (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a S ha ih =>
      rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
      rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
      exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
  refine hsum _ _ fun fam hfam => hsum _ _ fun i _ => hsumN _ _ fun k hk =>
    hterm fam hfam i k hk

private lemma two_pow_not_dvd_three_pow (a b : ℕ) (ha : 1 ≤ a) : ¬ (2 ^ a ∣ 3 ^ b) := by
  intro hdvd
  have h2 : 2 ∣ 3 ^ b := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
  have hprime : Nat.Prime 2 := Nat.prime_two
  have h23 : 2 ∣ 3 := hprime.dvd_of_dvd_pow h2
  omega

private lemma C_coeff_not_dvd_16 (i : Fin 4) : ¬ ((16 : ℤ) ∣ C_coeff i) := by
  fin_cases i <;> decide

private lemma exists_pow_two_exact_dvd {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, ∃ m : ℤ, n = (2 : ℤ) ^ a * m ∧ ¬ ((2 : ℤ) ∣ m) ∧
      (2 : ℕ) ^ a ≤ n.natAbs := by
  have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  let a := padicValNat 2 n.natAbs
  have hdvd : 2 ^ a ∣ n.natAbs := pow_padicValNat_dvd
  have hndvd : ¬ (2 ^ (a + 1) ∣ n.natAbs) :=
    pow_succ_padicValNat_not_dvd hna
  rcases hdvd with ⟨k, hk⟩
  have hk_odd : ¬ (2 ∣ k) := by
    intro ⟨r, hr⟩
    apply hndvd
    refine ⟨r, ?_⟩
    rw [hk, hr, pow_succ]
    ring
  have hle : 2 ^ a ≤ n.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hna) ⟨k, hk⟩
  rcases Int.natAbs_eq n with hpos | hneg
  · refine ⟨a, (k : ℤ), ?_, ?_, hle⟩
    · calc n = (n.natAbs : ℤ) := hpos
        _ = (2 ^ a * k : ℕ) := by rw [hk]
        _ = (2 : ℤ) ^ a * k := by push_cast; rfl
    · intro ⟨r, hr⟩
      apply hk_odd
      exact ⟨r.natAbs, by omega⟩
  · refine ⟨a, -(k : ℤ), ?_, ?_, hle⟩
    · calc n = -(n.natAbs : ℤ) := hneg
        _ = -((2 ^ a * k : ℕ) : ℤ) := by rw [hk]
        _ = (2 : ℤ) ^ a * -(k : ℤ) := by push_cast; ring
    · intro ⟨r, hr⟩
      apply hk_odd
      exact ⟨r.natAbs, by omega⟩

private lemma D_trunc_mul_four_pow_eq_int (b : Bracket) (T : ℝ) (K : ℕ)
    (hK : ∀ fam ∈ ({0, 1} : Finset (Fin 4)), ∀ i : Fin 4,
      ∀ k ∈ Finset.Ico 1 (eventKMax b T),
        eventActive b fam i k → eventTime b fam k < T → k ≤ K) :
    ∃ z : ℤ, (4 : ℚ) ^ K * D_trunc b T = z := by
  simp only [D_trunc, Finset.mul_sum]
  have hsum : ∀ (S : Finset (Fin 4)) (g : Fin 4 → ℚ),
      (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a S ha ih =>
      rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
      rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
      exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
  have hsumN : ∀ (S : Finset ℕ) (g : ℕ → ℚ),
      (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a S ha ih =>
      rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
      rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
      exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
  refine hsum _ _ fun fam hfam => hsum _ _ fun i _ => hsumN _ _ fun k hk => ?_
  by_cases h : eventActive b fam i k ∧ eventTime b fam k < T
  · have hkK : k ≤ K := hK fam hfam i k hk h.1 h.2
    rw [ite_eq_left h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfam
    rcases hfam with rfl | rfl
    · refine ⟨C_coeff i * (3 : ℤ) ^ b.p * (4 : ℤ) ^ (K - k), ?_⟩
      simp only [eventCoeff, eventUnit, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      have hkpow : (4 : ℚ) ^ K = (4 : ℚ) ^ (K - k) * (4 : ℚ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkK]
      rw [hkpow]
      have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
      field_simp [h4ne]
    · refine ⟨-(C_coeff i) * (4 : ℤ) ^ (K - k), ?_⟩
      simp only [eventCoeff, eventUnit, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
      have hkpow : (4 : ℚ) ^ K = (4 : ℚ) ^ (K - k) * (4 : ℚ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkK]
      rw [hkpow]
      have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
      field_simp [h4ne]
  · rw [ite_eq_right h, mul_zero]; exact ⟨0, rfl⟩

/-- **Proposition 6.4 (Two truncations differ)**: For all sufficiently late brackets,
`S(T₁) ≠ S(T₂)` where `T₁, T₂` are the two cutoffs from Lemma 6.3(iii). -/
theorem proposition_6_4 :
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 →
      ∃ T1 T2 : ℝ,
        4 * b.L < T1 ∧ T1 < 5 * b.L ∧
        10 * b.L < T2 ∧ T2 < 11 * b.L ∧
        (∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
          eventTime b fam k ∉ Set.Icc T1 (T1 + b.L / 100)) ∧
        (∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
          eventTime b fam k ∉ Set.Icc T2 (T2 + b.L / 100)) ∧
        S_trunc b T1 ≠ S_trunc b T2 := by
  obtain ⟨δ_sep, hδ_sep_pos, hsep⟩ := exists_delta_H_visit_sep
  obtain ⟨δ_L, hδ_L_pos, hL_ge⟩ :=
    exists_delta_of_L_ge (max (4 * Real.log 3) (4 * Real.log 2))
  set δ0 := min (1 / 2) (min δ_sep δ_L)
  refine ⟨δ0, by positivity, fun b hb => ?_⟩
  have hδ : b.delta < 1 / 2 := lt_of_lt_of_le hb (min_le_left _ _)
  have hb_sep : b.delta < δ_sep :=
    lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_left _ _))
  have hb_L : b.delta < δ_L :=
    lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_max := hL_ge b hb_L
  have hL4 : 4 * Real.log 3 ≤ b.L := le_trans (le_max_left _ _) hL_max
  have hL2 : 4 * Real.log 2 ≤ b.L := le_trans (le_max_right _ _) hL_max
  rcases exists_two_cutoffs b hL4 hδ with
    ⟨T1, T2, hT1_lo, hT1_hi, hT2_lo, hT2_hi, hgap1, hgap2⟩
  refine ⟨T1, T2, hT1_lo, hT1_hi, hT2_lo, hT2_hi, hgap1, hgap2, fun hSeq => ?_⟩
  have hDG : D_trunc b T2 - D_trunc b T1 = G_trunc b T1 - G_trunc b T2 := by
    have h1 := S_trunc_eq_D_add_G b T1
    have h2 := S_trunc_eq_D_add_G b T2
    linarith
  -- Clear G_trunc by 3^M
  let M : ℕ := eventKMax b T1 + eventKMax b T2
  obtain ⟨g1, hg1⟩ := G_trunc_mul_three_pow_eq_int b T1 M (Nat.le_add_right _ _)
  obtain ⟨g2, hg2⟩ := G_trunc_mul_three_pow_eq_int b T2 M (Nat.le_add_left _ _)
  -- Clear D_trunc b T1 by 4^K1 with 2*K1*log 2 ≤ 6*L
  let K1 : ℕ := Nat.floor (6 * b.L / Real.log 4)
  have hK1_le : (K1 : ℝ) ≤ 6 * b.L / Real.log 4 :=
    Nat.floor_le (div_nonneg (by linarith [b.L_pos]) log_four_pos.le)
  have hK1_bd : ∀ fam ∈ ({0, 1} : Finset (Fin 4)), ∀ i : Fin 4,
      ∀ k ∈ Finset.Ico 1 (eventKMax b T1),
        eventActive b fam i k → eventTime b fam k < T1 → k ≤ K1 := by
    intro fam hfam i k _ _ hkT
    have hk_lt : (k : ℝ) < 6 * b.L / Real.log 4 := by
      rw [lt_div_iff₀ log_four_pos]
      have hp : (b.p : ℝ) * Real.log 3 < b.L := b.p_log3_lt_L
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfam
      rcases hfam with rfl | rfl <;> simp only [eventTime] at hkT <;> linarith
    exact Nat.le_of_lt_succ (Nat.lt_floor_add_one _ |>.trans_le' (by
      exact_mod_cast hk_lt.le) |> fun h => by
        exact Nat.lt_of_not_le fun hge => by
          have : (6 * b.L / Real.log 4) < (k : ℝ) := by
            have := Nat.lt_floor_add_one (6 * b.L / Real.log 4)
            have hge' : (K1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
            linarith
          linarith)
  obtain ⟨d1, hd1⟩ := D_trunc_mul_four_pow_eq_int b T1 K1 hK1_bd
  -- Find a visit k0 in (T2 - 2L, T2)
  let Kstart : ℕ := Nat.floor ((T2 - 2 * b.L) / Real.log 4) + 1
  have hKstart_pos : 1 ≤ Kstart := by omega
  obtain ⟨k0, hk0_lo, hk0_hi, hk0_vis⟩ := b.block_visit (Kstart : ℤ) (theta 0)
  have hk0_pos : 1 ≤ k0 := by
    have : (1 : ℤ) ≤ Kstart := by exact_mod_cast hKstart_pos
    omega
  let k0n : ℕ := k0.toNat
  have hk0n_eq : (k0n : ℤ) = k0 := Int.toNat_of_nonneg (by omega)
  have hk0n_1 : 1 ≤ k0n := by omega
  have hk0_time_lo : T2 - 2 * b.L < (k0n : ℝ) * Real.log 4 := by
    have hfl : (T2 - 2 * b.L) / Real.log 4 < (Kstart : ℝ) := by
      simpa [Kstart] using Nat.lt_floor_add_one ((T2 - 2 * b.L) / Real.log 4)
    have hle : (Kstart : ℝ) ≤ (k0n : ℝ) := by
      have : (Kstart : ℤ) ≤ (k0n : ℤ) := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ log_four_pos] at hfl
    nlinarith [log_four_pos]
  have hk0_time_hi : (k0n : ℝ) * Real.log 4 < T2 := by
    have hfl : (Kstart : ℝ) - 1 ≤ (T2 - 2 * b.L) / Real.log 4 := by
      have hfl0 : (Nat.floor ((T2 - 2 * b.L) / Real.log 4) : ℝ) ≤ (T2 - 2 * b.L) / Real.log 4 :=
        Nat.floor_le (div_nonneg (by linarith [b.L_pos]) log_four_pos.le)
      have hKs : (Kstart : ℝ) - 1 = (Nat.floor ((T2 - 2 * b.L) / Real.log 4) : ℝ) := by
        simp [Kstart]
      linarith
    have hle : (k0n : ℝ) ≤ (Kstart : ℝ) - 1 + (b.q : ℝ) + (b.Q : ℝ) := by
      have : (k0n : ℤ) ≤ (Kstart : ℤ) - 1 + b.q + b.Q := by omega
      exact_mod_cast this
    have hQ_log4 : (b.Q : ℝ) * Real.log 4 < b.L := by
      have hQ : (b.Q : ℝ) * Real.log 4 = (b.Q : ℝ) * alpha * Real.log 3 := by
        rw [alpha, mul_assoc, div_mul_cancel₀ _ (ne_of_gt log_three_pos)]
      rw [hQ, Bracket.L]
      exact mul_lt_mul_of_pos_right (sub_pos.mp b.delta'_pos) log_three_pos
    have hq_log4 : (b.q : ℝ) * Real.log 4 < b.L := b.q_log4_lt_L
    have h1 : (Kstart - 1 : ℝ) * Real.log 4 ≤ T2 - 2 * b.L :=
      (le_div_iff₀ log_four_pos).mp hfl
    nlinarith [log_four_pos]
  -- Active dyadic indices at T2
  let dyadSet : Finset ℕ := (Finset.Ico 1 (eventKMax b T2)).filter fun k =>
    ∃ fam ∈ ({0, 1} : Finset (Fin 4)), ∃ i : Fin 4,
      eventActive b fam i k ∧ eventTime b fam k < T2
  have hk0_mem : k0n ∈ dyadSet := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hk0n_1, ?_⟩, 1, by simp, 0, ?_, hk0_time_hi⟩
    · exact lt_eventKMax_of_eventTime_lt b 1 k0n T2 hk0_time_hi
    · simp only [eventActive, H_ind, hk0n_eq]; exact ite_eq_left hk0_vis
  have hdyad_ne : dyadSet.Nonempty := ⟨k0n, hk0_mem⟩
  let kStar : ℕ := dyadSet.max' hdyad_ne
  have hkStar_mem : kStar ∈ dyadSet := Finset.max'_mem dyadSet hdyad_ne
  have hk0_le_kStar : k0n ≤ kStar := Finset.le_max' dyadSet k0n hk0_mem
  have hkStar_time_lo : 8 * b.L < (kStar : ℝ) * Real.log 4 := by
    have h1 : (k0n : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast hk0_le_kStar
    have h2 : (k0n : ℝ) * Real.log 4 ≤ (kStar : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right h1 log_four_pos.le
    linarith
  have hkStar_spec := (Finset.mem_filter.mp hkStar_mem).2
  rcases hkStar_spec with ⟨fam0, hfam0, iStar, hiStar_act, hiStar_time⟩
  have hiStar_H : H_ind b iStar (kStar : ℤ) = 1 := by
    simp only [eventActive] at hiStar_act
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfam0
    rcases hfam0 with rfl | rfl <;> simpa using hiStar_act
  -- Uniqueness of iStar at kStar, and k ≤ kStar - 2 for any other retained dyadic index
  have huniq_i : ∀ i : Fin 4, H_ind b i (kStar : ℤ) = 1 → i = iStar := by
    intro i hi
    by_contra hne
    have h2 := hsep b hb_sep i iStar (kStar : ℤ) (kStar : ℤ)
      (fun h => hne (congrArg Prod.fst h)) hi hiStar_H
    simp at h2
  have hother_k : ∀ fam ∈ ({0, 1} : Finset (Fin 4)), ∀ i : Fin 4,
      ∀ k ∈ Finset.Ico 1 (eventKMax b T2),
        eventActive b fam i k → eventTime b fam k < T2 → k ≠ kStar → k + 2 ≤ kStar := by
    intro fam hfam i k hk hact hkT hne
    have hk_mem : k ∈ dyadSet :=
      Finset.mem_filter.mpr ⟨hk, fam, hfam, i, hact, hkT⟩
    have hk_le : k ≤ kStar := Finset.le_max' dyadSet k hk_mem
    have hk_H : H_ind b i (k : ℤ) = 1 := by
      simp only [eventActive] at hact
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfam
      rcases hfam with rfl | rfl <;> simpa using hact
    have h2 := hsep b hb_sep i iStar (k : ℤ) (kStar : ℤ)
      (fun h => hne (Int.ofNat.inj (congrArg Prod.snd h))) hk_H hiStar_H
    omega
  -- Split D_trunc b T2 into k = kStar and k ≤ kStar - 2
  have hkStar_pos : 1 ≤ kStar := (Finset.mem_Ico.mp (Finset.mem_filter.mp hkStar_mem).1).1
  have hkStar_lt : kStar < eventKMax b T2 :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hkStar_mem).1).2
  have h2K1_le_2kStar : 2 * K1 + 4 ≤ 2 * kStar := by
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have h1 : (2 * K1 : ℝ) * Real.log 2 ≤ 6 * b.L := by
      have h' := mul_le_mul_of_nonneg_right hK1_le log_four_pos.le
      rw [div_mul_cancel₀ _ (ne_of_gt log_four_pos), hlog4_eq] at h'
      linarith
    have h2 : 8 * b.L < (2 * kStar : ℝ) * Real.log 2 := by
      rw [hlog4_eq] at hkStar_time_lo
      linarith
    have h3 : (4 : ℝ) * Real.log 2 ≤ b.L := hL2
    have h4 : ((2 * K1 + 4 : ℕ) : ℝ) * Real.log 2 < (2 * kStar : ℝ) * Real.log 2 := by
      push_cast; linarith
    have h5 : ((2 * K1 + 4 : ℕ) : ℝ) < (2 * kStar : ℝ) :=
      lt_of_mul_lt_mul_right h4 (Real.log_pos (by norm_num)).le
    exact_mod_cast h5.le
  -- From hDG: 3^M * 4^K1 * D_trunc b T2 = 3^M * 4^K1 * D_trunc b T1 + 4^K1 * (3^M * G1 - 3^M * G2)
  have hInt_T2 : ∃ zT : ℤ, (3 : ℚ) ^ M * (4 : ℚ) ^ K1 * D_trunc b T2 = zT := by
    refine ⟨(3 : ℤ) ^ M * d1 + (4 : ℤ) ^ K1 * (g1 - g2), ?_⟩
    have h1 : (3 : ℚ) ^ M * (4 : ℚ) ^ K1 * D_trunc b T2 =
        (3 : ℚ) ^ M * ((4 : ℚ) ^ K1 * D_trunc b T1) +
          (4 : ℚ) ^ K1 * ((3 : ℚ) ^ M * G_trunc b T1 - (3 : ℚ) ^ M * G_trunc b T2) := by
      linear_combination (3 : ℚ) ^ M * (4 : ℚ) ^ K1 * hDG
    rw [h1, hd1, hg1, hg2]
    push_cast; ring
  rcases hInt_T2 with ⟨zT, hzT⟩
  -- Multiply by 2^(2*kStar - 2*K1) so 3^M * (4^kStar * D_trunc b T2) = 2^(2*kStar - 2*K1) * zT
  have hpow4 : (4 : ℚ) ^ kStar = (4 : ℚ) ^ K1 * (2 : ℚ) ^ (2 * kStar - 2 * K1) := by
    have h42 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
    rw [h42, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  -- Helper: rest of D_trunc b T2 (excluding k = kStar) is divisible by 16 after * 4^kStar
  have hrest_div16 : ∃ zR : ℤ,
      (4 : ℚ) ^ kStar * (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
        ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
          if eventActive b fam i k ∧ eventTime b fam k < T2 then
            (eventCoeff fam i : ℚ) * eventUnit b fam k
          else 0) = 16 * zR := by
    let D_rest : ℚ := ∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
      ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
        if eventActive b fam i k ∧ eventTime b fam k < T2 then
          (eventCoeff fam i : ℚ) * eventUnit b fam k
        else 0
    have hK2 : 2 ≤ kStar := by omega
    have h_mul : ∃ zR : ℤ, (4 : ℚ) ^ (kStar - 2) * D_rest = zR := by
      simp only [D_rest, Finset.mul_sum]
      have hsum : ∀ (S : Finset (Fin 4)) (g : Fin 4 → ℚ),
          (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
        intro S g hg
        induction S using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert a S ha ih =>
          rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
          rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
          exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
      have hsumN : ∀ (S : Finset ℕ) (g : ℕ → ℚ),
          (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
        intro S g hg
        induction S using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert a S ha ih =>
          rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
          rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
          exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
      refine hsum _ _ fun fam hfam => hsum _ _ fun i _ => hsumN _ _ fun k hk => ?_
      rw [Finset.mem_erase] at hk
      by_cases h : eventActive b fam i k ∧ eventTime b fam k < T2
      · have hk_le : k + 2 ≤ kStar := hother_k fam hfam i k hk.2 h.1 h.2 hk.1
        have hkK : k ≤ kStar - 2 := by omega
        rw [ite_eq_left h]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfam
        rcases hfam with rfl | rfl
        · refine ⟨C_coeff i * (3 : ℤ) ^ b.p * (4 : ℤ) ^ (kStar - 2 - k), ?_⟩
          simp only [eventCoeff, eventUnit, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
          have hkpow : (4 : ℚ) ^ (kStar - 2) = (4 : ℚ) ^ (kStar - 2 - k) * (4 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkK]
          rw [hkpow]
          have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
          field_simp [h4ne]
        · refine ⟨-(C_coeff i) * (4 : ℤ) ^ (kStar - 2 - k), ?_⟩
          simp only [eventCoeff, eventUnit, Int.cast_mul, Int.cast_neg, Int.cast_pow,
            Int.cast_ofNat]
          have hkpow : (4 : ℚ) ^ (kStar - 2) = (4 : ℚ) ^ (kStar - 2 - k) * (4 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkK]
          rw [hkpow]
          have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
          field_simp [h4ne]
      · rw [ite_eq_right h, mul_zero]; exact ⟨0, rfl⟩
    rcases h_mul with ⟨zR, hzR⟩
    refine ⟨zR, ?_⟩
    have hpow : (4 : ℚ) ^ kStar = 16 * (4 : ℚ) ^ (kStar - 2) := by
      have : (4 : ℚ) ^ kStar = (4 : ℚ) ^ (kStar - 2 + 2) := by congr 1; omega
      rw [this, pow_add]; norm_num; ring
    change (4 : ℚ) ^ kStar * D_rest = 16 * zR
    rw [hpow, mul_assoc, hzR]
  -- Split D_trunc b T2 at kStar
  have hD2_split : D_trunc b T2 =
      (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
        if eventActive b fam i kStar ∧ eventTime b fam kStar < T2 then
          (eventCoeff fam i : ℚ) * eventUnit b fam kStar
        else 0) +
      (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
        ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
          if eventActive b fam i k ∧ eventTime b fam k < T2 then
            (eventCoeff fam i : ℚ) * eventUnit b fam k
          else 0) := by
    simp only [D_trunc]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun fam _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨hkStar_pos, hkStar_lt⟩)]
  by_cases hkStar_full : (kStar : ℝ) * Real.log 4 < T2
  · -- Case A: both fam = 0 and fam = 1 retained at kStar, so (3^p - 1) factors out!
    have h0_time : eventTime b 0 kStar < T2 := by
      simp only [eventTime]; linarith [mul_pos (Nat.cast_pos.mpr b.p_pos) log_three_pos]
    have h1_time : eventTime b 1 kStar < T2 := hkStar_full
    have hkStar_term : (4 : ℚ) ^ kStar *
        (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
          if eventActive b fam i kStar ∧ eventTime b fam kStar < T2 then
            (eventCoeff fam i : ℚ) * eventUnit b fam kStar
          else 0) =
        ((C_coeff iStar * ((3 : ℤ) ^ b.p - 1) : ℤ) : ℚ) := by
      have hfam_sum : (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
          if eventActive b fam i kStar ∧ eventTime b fam kStar < T2 then
            (eventCoeff fam i : ℚ) * eventUnit b fam kStar
          else 0) =
          (C_coeff iStar : ℚ) * ((3 : ℚ) ^ b.p - 1) / (4 : ℚ) ^ kStar := by
        rw [Finset.sum_pair (by decide)]
        have hi0 : (∑ i : Fin 4,
            if eventActive b 0 i kStar ∧ eventTime b 0 kStar < T2 then
              (eventCoeff 0 i : ℚ) * eventUnit b 0 kStar
            else 0) = (C_coeff iStar : ℚ) * (3 : ℚ) ^ b.p / (4 : ℚ) ^ kStar := by
          rw [Finset.sum_eq_single iStar]
          · rw [ite_eq_left ⟨by simpa [eventActive] using hiStar_H, h0_time⟩]
            simp only [eventCoeff, eventUnit]; ring
          · intro i _ hne
            rw [ite_eq_right]
            intro h
            apply hne (huniq_i i (by simpa [eventActive] using h.1))
          · intro h; exact absurd (Finset.mem_univ iStar) h
        have hi1 : (∑ i : Fin 4,
            if eventActive b 1 i kStar ∧ eventTime b 1 kStar < T2 then
              (eventCoeff 1 i : ℚ) * eventUnit b 1 kStar
            else 0) = -(C_coeff iStar : ℚ) / (4 : ℚ) ^ kStar := by
          rw [Finset.sum_eq_single iStar]
          · rw [ite_eq_left ⟨by simpa [eventActive] using hiStar_H, h1_time⟩]
            simp only [eventCoeff, eventUnit, Int.cast_neg]; ring
          · intro i _ hne
            rw [ite_eq_right]
            intro h
            apply hne (huniq_i i (by simpa [eventActive] using h.1))
          · intro h; exact absurd (Finset.mem_univ iStar) h
        rw [hi0, hi1]; ring
      rw [hfam_sum]
      have h4ne : (4 : ℚ) ^ kStar ≠ 0 := by positivity
      field_simp [h4ne]
      push_cast; ring
    -- Also for ALL retained k' in rest, k' ≤ kStar - 2 < kStar so k' * log 4 < T2!
    -- Therefore (3^p - 1) factors out of D_rest too!
    have hrest_fact : ∃ zR0 : ℤ,
        (4 : ℚ) ^ kStar * (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
          ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
            if eventActive b fam i k ∧ eventTime b fam k < T2 then
              (eventCoeff fam i : ℚ) * eventUnit b fam k
            else 0) = ((16 * ((3 : ℤ) ^ b.p - 1) * zR0 : ℤ) : ℚ) := by
      have hK2 : 2 ≤ kStar := by omega
      have h_pair : (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
          ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
            if eventActive b fam i k ∧ eventTime b fam k < T2 then
              (eventCoeff fam i : ℚ) * eventUnit b fam k
            else 0) =
          ((3 : ℚ) ^ b.p - 1) * ∑ i : Fin 4,
            ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
              if H_ind b i (k : ℤ) = 1 ∧ k + 2 ≤ kStar then
                (C_coeff i : ℚ) / (4 : ℚ) ^ k
              else 0 := by
        rw [Finset.sum_pair (by decide), ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_erase] at hk
        by_cases hH : H_ind b i (k : ℤ) = 1
        · by_cases hk_le : k + 2 ≤ kStar
          · have hk_lt : (k : ℝ) * Real.log 4 < T2 := by
              have : (k : ℝ) < (kStar : ℝ) := by exact_mod_cast (by omega : k < kStar)
              linarith [mul_lt_mul_of_pos_right this log_four_pos, hkStar_full]
            have hk_time0 : eventTime b 0 k < T2 := by
              simp only [eventTime]
              linarith [mul_pos (Nat.cast_pos.mpr b.p_pos) log_three_pos]
            have hk_time1 : eventTime b 1 k < T2 := hk_lt
            have ha0 : eventActive b 0 i k := by simpa [eventActive] using hH
            have ha1 : eventActive b 1 i k := by simpa [eventActive] using hH
            rw [ite_eq_left ⟨ha0, hk_time0⟩, ite_eq_left ⟨ha1, hk_time1⟩, ite_eq_left ⟨hH, hk_le⟩]
            simp only [eventCoeff, eventUnit, Int.cast_neg]; ring
          · have hnt0 : ¬ (eventTime b 0 k < T2) := fun ht =>
              hk_le (hother_k 0 (by simp) i k hk.2 (by simpa [eventActive] using hH) ht hk.1)
            have hnt1 : ¬ (eventTime b 1 k < T2) := fun ht =>
              hk_le (hother_k 1 (by simp) i k hk.2 (by simpa [eventActive] using hH) ht hk.1)
            rw [ite_eq_right (fun h => hnt0 h.2), ite_eq_right (fun h => hnt1 h.2),
              ite_eq_right (fun h => hk_le h.2)]
            ring
        · have hna0 : ¬ eventActive b 0 i k := by simpa [eventActive] using hH
          have hna1 : ¬ eventActive b 1 i k := by simpa [eventActive] using hH
          rw [ite_eq_right (fun h => hna0 h.1), ite_eq_right (fun h => hna1 h.1),
            ite_eq_right (fun h => hH h.1)]
          ring
      have h_mul : ∃ zR0 : ℤ, (4 : ℚ) ^ (kStar - 2) * ∑ i : Fin 4,
          ∑ k ∈ (Finset.Ico 1 (eventKMax b T2)).erase kStar,
            (if H_ind b i (k : ℤ) = 1 ∧ k + 2 ≤ kStar then
              (C_coeff i : ℚ) / (4 : ℚ) ^ k
            else 0) = zR0 := by
        rw [Finset.mul_sum]
        have hsum : ∀ (S : Finset (Fin 4)) (g : Fin 4 → ℚ),
            (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
          intro S g hg
          induction S using Finset.induction_on with
          | empty => exact ⟨0, by simp⟩
          | @insert a S ha ih =>
            rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
            rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
            exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
        have hsumN : ∀ (S : Finset ℕ) (g : ℕ → ℚ),
            (∀ x ∈ S, ∃ z : ℤ, g x = z) → ∃ z : ℤ, ∑ x ∈ S, g x = z := by
          intro S g hg
          induction S using Finset.induction_on with
          | empty => exact ⟨0, by simp⟩
          | @insert a S ha ih =>
            rcases hg a (Finset.mem_insert_self a S) with ⟨za, hza⟩
            rcases ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
            exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩
        refine hsum _ _ fun i _ => ?_
        rw [Finset.mul_sum]
        refine hsumN _ _ fun k _ => ?_
        by_cases h : H_ind b i (k : ℤ) = 1 ∧ k + 2 ≤ kStar
        · rw [ite_eq_left h]
          have hkK : k ≤ kStar - 2 := by omega
          refine ⟨C_coeff i * (4 : ℤ) ^ (kStar - 2 - k), ?_⟩
          have hkpow : (4 : ℚ) ^ (kStar - 2) = (4 : ℚ) ^ (kStar - 2 - k) * (4 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkK]
          rw [mul_div_assoc', hkpow]
          have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
          field_simp [h4ne]; push_cast; ring
        · rw [ite_eq_right h, mul_zero]; exact ⟨0, rfl⟩
      rcases h_mul with ⟨zR0, hzR0⟩
      refine ⟨zR0, ?_⟩
      have hpow : (4 : ℚ) ^ kStar = 16 * (4 : ℚ) ^ (kStar - 2) := by
        have : (4 : ℚ) ^ kStar = (4 : ℚ) ^ (kStar - 2 + 2) := by congr 1; omega
        rw [this, pow_add]; norm_num; ring
      rw [h_pair, ← mul_assoc, mul_comm ((4 : ℚ) ^ kStar), mul_assoc, hpow, mul_assoc, hzR0]
      push_cast; ring
    rcases hrest_fact with ⟨zR0, hzR0⟩
    have hnP_ne : ((3 : ℤ) ^ b.p - 1) ≠ 0 := by
      have h3p_gt : (1 : ℤ) < 3 ^ b.p := by
        exact_mod_cast Nat.one_lt_pow b.p_pos.ne' (by norm_num : 1 < 3)
      omega
    obtain ⟨a, m, hm_eq, hm_odd, ha_le⟩ := exists_pow_two_exact_dvd hnP_ne
    have ha_log : (a : ℝ) * Real.log 2 < b.L := by
      have ha_lt : ((2 : ℕ) ^ a : ℝ) < (3 : ℝ) ^ b.p := by
        have h1 : (2 : ℕ) ^ a ≤ ((3 : ℤ) ^ b.p - 1).natAbs := ha_le
        have h3p_ge : (1 : ℤ) ≤ 3 ^ b.p := by
          exact_mod_cast Nat.one_le_pow b.p 3 (by norm_num)
        have hnat_eq : (((3 : ℤ) ^ b.p - 1).natAbs : ℤ) = 3 ^ b.p - 1 :=
          Int.natAbs_of_nonneg (by omega)
        have h2 : ((3 : ℤ) ^ b.p - 1).natAbs < 3 ^ b.p :=
          Int.ofNat_lt.mp (by rw [hnat_eq]; push_cast; linarith)
        exact_mod_cast lt_of_le_of_lt h1 h2
      have h3_exp : (3 : ℝ) ^ b.p < Real.exp b.L := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact b.p_log3_lt_L)
      have h2_exp : Real.exp ((a : ℝ) * Real.log 2) = ((2 : ℕ) ^ a : ℝ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
        norm_cast
      have : Real.exp ((a : ℝ) * Real.log 2) < Real.exp b.L := by
        linarith [h2_exp, ha_lt, h3_exp]
      exact Real.exp_lt_exp.mp this
    have ha4_le : a + 4 ≤ 2 * kStar - 2 * K1 := by
      have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      have h1 : (2 * K1 : ℝ) * Real.log 2 ≤ 6 * b.L := by
        have h' := mul_le_mul_of_nonneg_right hK1_le log_four_pos.le
        rw [div_mul_cancel₀ _ (ne_of_gt log_four_pos), hlog4_eq] at h'
        linarith
      have h2 : 8 * b.L < (2 * kStar : ℝ) * Real.log 2 := by
        rw [hlog4_eq] at hkStar_time_lo
        linarith
      have h4 : ((2 * K1 + a + 4 : ℕ) : ℝ) * Real.log 2 < (2 * kStar : ℝ) * Real.log 2 := by
        push_cast; linarith [hL2]
      have h5 : ((2 * K1 + a + 4 : ℕ) : ℝ) < (2 * kStar : ℝ) :=
        lt_of_mul_lt_mul_right h4 (Real.log_pos (by norm_num)).le
      have h6 : 2 * K1 + a + 4 ≤ 2 * kStar := by exact_mod_cast h5.le
      omega
    have hD2_eq : (4 : ℚ) ^ kStar * D_trunc b T2 =
        ((((3 : ℤ) ^ b.p - 1) * (C_coeff iStar + 16 * zR0) : ℤ) : ℚ) := by
      rw [hD2_split, mul_add, hkStar_term, hzR0]
      push_cast; ring
    have h_int_eq : (3 : ℤ) ^ M * ((2 : ℤ) ^ a * m * (C_coeff iStar + 16 * zR0)) =
        (2 : ℤ) ^ (2 * kStar - 2 * K1) * zT := by
      have hq : ((3 : ℤ) ^ M * ((2 : ℤ) ^ a * m * (C_coeff iStar + 16 * zR0)) : ℚ) =
          ((2 : ℤ) ^ (2 * kStar - 2 * K1) * zT : ℚ) := by
        have hm_q : ((2 : ℤ) ^ a * m : ℚ) = ((3 : ℤ) ^ b.p - 1 : ℚ) := by
          exact_mod_cast hm_eq.symm
        calc ((3 : ℤ) ^ M * ((2 : ℤ) ^ a * m * (C_coeff iStar + 16 * zR0)) : ℚ)
            = (3 : ℚ) ^ M * (((3 : ℤ) ^ b.p - 1 : ℚ) * (C_coeff iStar + 16 * zR0)) := by
              rw [← hm_q]; push_cast; ring
          _ = (3 : ℚ) ^ M * ((4 : ℚ) ^ kStar * D_trunc b T2) := by
              rw [hD2_eq]; push_cast; ring
          _ = (2 : ℚ) ^ (2 * kStar - 2 * K1) *
                ((3 : ℚ) ^ M * (4 : ℚ) ^ K1 * D_trunc b T2) := by
              rw [hpow4]; ring
          _ = ((2 : ℤ) ^ (2 * kStar - 2 * K1) * zT : ℚ) := by
              rw [hzT]; push_cast; ring
      exact_mod_cast hq
    have hdvd_a4 : (2 : ℤ) ^ (a + 4) ∣
        (3 : ℤ) ^ M * ((2 : ℤ) ^ a * m * (C_coeff iStar + 16 * zR0)) := by
      rw [h_int_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) ha4_le) zT
    have hdvd_16 : (16 : ℤ) ∣ (3 : ℤ) ^ M * m * (C_coeff iStar + 16 * zR0) := by
      rcases hdvd_a4 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have h2a_ne : (2 : ℤ) ^ a ≠ 0 := by positivity
      have hpow : (2 : ℤ) ^ (a + 4) = (2 : ℤ) ^ a * 16 := by rw [pow_add]; norm_num
      rw [hpow] at hw
      have hw' : (2 : ℤ) ^ a * ((3 : ℤ) ^ M * m * (C_coeff iStar + 16 * zR0)) =
          (2 : ℤ) ^ a * (16 * w) := by linarith
      exact mul_left_cancel₀ h2a_ne hw'
    have hcop_nat : Nat.Coprime (((3 : ℤ) ^ M * m).natAbs) 16 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16]
      refine Nat.Coprime.pow_right 4 ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdvd
      have hdvdZ : (2 : ℤ) ∣ (3 : ℤ) ^ M * m := by
        exact Int.natAbs_dvd_natAbs.mp (by simpa using hdvd)
      have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
      rcases h2p.dvd_mul.mp hdvdZ with h3 | hm2
      · exact two_pow_not_dvd_three_pow 1 M (by omega)
          (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h3)
      · exact hm_odd hm2
    have hdvd_C16 : (16 : ℤ) ∣ C_coeff iStar + 16 * zR0 := by
      have hnat : 16 ∣ (((3 : ℤ) ^ M * m).natAbs * (C_coeff iStar + 16 * zR0).natAbs) := by
        rw [← Int.natAbs_mul]
        exact Int.natAbs_dvd_natAbs.mpr hdvd_16
      have hnat2 : 16 ∣ (C_coeff iStar + 16 * zR0).natAbs :=
        hcop_nat.symm.dvd_of_dvd_mul_left hnat
      exact Int.natAbs_dvd_natAbs.mp (by simpa using hnat2)
    have hdvd_C : (16 : ℤ) ∣ C_coeff iStar := by
      rcases hdvd_C16 with ⟨w, hw⟩
      exact ⟨w - zR0, by linarith⟩
    exact C_coeff_not_dvd_16 iStar hdvd_C
  · -- Case B: T2 ≤ kStar * log 4, so fam = 1 at kStar is NOT retained!
    have h1_ntime : ¬ (eventTime b 1 kStar < T2) := by
      simpa [eventTime] using hkStar_full
    have h0_time : eventTime b 0 kStar < T2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfam0
      rcases hfam0 with rfl | rfl
      · exact hiStar_time
      · exact absurd hiStar_time h1_ntime
    have hkStar_term : (4 : ℚ) ^ kStar *
        (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
          if eventActive b fam i kStar ∧ eventTime b fam kStar < T2 then
            (eventCoeff fam i : ℚ) * eventUnit b fam kStar
          else 0) =
        ((C_coeff iStar * (3 : ℤ) ^ b.p : ℤ) : ℚ) := by
      have hfam_sum : (∑ fam ∈ ({0, 1} : Finset (Fin 4)), ∑ i : Fin 4,
          if eventActive b fam i kStar ∧ eventTime b fam kStar < T2 then
            (eventCoeff fam i : ℚ) * eventUnit b fam kStar
          else 0) =
          (C_coeff iStar : ℚ) * (3 : ℚ) ^ b.p / (4 : ℚ) ^ kStar := by
        rw [Finset.sum_pair (by decide)]
        have hi0 : (∑ i : Fin 4,
            if eventActive b 0 i kStar ∧ eventTime b 0 kStar < T2 then
              (eventCoeff 0 i : ℚ) * eventUnit b 0 kStar
            else 0) = (C_coeff iStar : ℚ) * (3 : ℚ) ^ b.p / (4 : ℚ) ^ kStar := by
          rw [Finset.sum_eq_single iStar]
          · rw [ite_eq_left ⟨by simpa [eventActive] using hiStar_H, h0_time⟩]
            simp only [eventCoeff, eventUnit]; ring
          · intro i _ hne
            rw [ite_eq_right]
            intro h
            apply hne (huniq_i i (by simpa [eventActive] using h.1))
          · intro h; exact absurd (Finset.mem_univ iStar) h
        have hi1 : (∑ i : Fin 4,
            if eventActive b 1 i kStar ∧ eventTime b 1 kStar < T2 then
              (eventCoeff 1 i : ℚ) * eventUnit b 1 kStar
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [ite_eq_right (fun h => h1_ntime h.2)]
        rw [hi0, hi1, add_zero]
      rw [hfam_sum]
      have h4ne : (4 : ℚ) ^ kStar ≠ 0 := by positivity
      field_simp [h4ne]; push_cast; ring
    rcases hrest_div16 with ⟨zR, hzR⟩
    have h_int_eq : (3 : ℤ) ^ M * (C_coeff iStar * (3 : ℤ) ^ b.p + 16 * zR) =
        (2 : ℤ) ^ (2 * kStar - 2 * K1) * zT := by
      have hq : ((3 : ℤ) ^ M * (C_coeff iStar * (3 : ℤ) ^ b.p + 16 * zR) : ℚ) =
          ((2 : ℤ) ^ (2 * kStar - 2 * K1) * zT : ℚ) := by
        calc ((3 : ℤ) ^ M * (C_coeff iStar * (3 : ℤ) ^ b.p + 16 * zR) : ℚ)
            = (3 : ℚ) ^ M * ((4 : ℚ) ^ kStar * D_trunc b T2) := by
              conv_rhs => rw [hD2_split, mul_add, hkStar_term, hzR]
              push_cast; ring
          _ = (2 : ℚ) ^ (2 * kStar - 2 * K1) *
                ((3 : ℚ) ^ M * (4 : ℚ) ^ K1 * D_trunc b T2) := by
              rw [hpow4]; ring
          _ = ((2 : ℤ) ^ (2 * kStar - 2 * K1) * zT : ℚ) := by
              rw [hzT]; push_cast; ring
      exact_mod_cast hq
    have hdvd_16 : (16 : ℤ) ∣ (3 : ℤ) ^ M * (C_coeff iStar * (3 : ℤ) ^ b.p + 16 * zR) := by
      rw [h_int_eq]
      have h4_le : 4 ≤ 2 * kStar - 2 * K1 := by omega
      have h16_dvd : (16 : ℤ) ∣ (2 : ℤ) ^ (2 * kStar - 2 * K1) := by
        have : (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
        rw [this]
        exact pow_dvd_pow (2 : ℤ) h4_le
      exact dvd_mul_of_dvd_left h16_dvd zT
    have hcop3 : Nat.Coprime (3 ^ M) 16 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16]
      refine Nat.Coprime.pow_left M (Nat.Coprime.pow_right 4 ?_)
      decide
    have hdvd_sum : (16 : ℤ) ∣ C_coeff iStar * (3 : ℤ) ^ b.p + 16 * zR := by
      have hnat : 16 ∣ (3 ^ M * (C_coeff iStar * (3 : ℤ) ^ b.p + 16 * zR).natAbs) := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_16
        rw [Int.natAbs_mul] at this
        simpa using this
      exact Int.natAbs_dvd_natAbs.mp (by simpa using hcop3.symm.dvd_of_dvd_mul_left hnat)
    have hdvd_Cp : (16 : ℤ) ∣ C_coeff iStar * (3 : ℤ) ^ b.p := by
      rcases hdvd_sum with ⟨w, hw⟩
      exact ⟨w - zR, by linarith⟩
    have hcop3p : Nat.Coprime (3 ^ b.p) 16 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16]
      refine Nat.Coprime.pow_left b.p (Nat.Coprime.pow_right 4 ?_)
      decide
    have hdvd_C : (16 : ℤ) ∣ C_coeff iStar := by
      have hnat : 16 ∣ ((C_coeff iStar).natAbs * 3 ^ b.p) := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_Cp
        rw [Int.natAbs_mul] at this
        simpa using this
      exact Int.natAbs_dvd_natAbs.mp (by simpa using hcop3p.symm.dvd_of_dvd_mul_right hnat)
    exact C_coeff_not_dvd_16 iStar hdvd_C

/-- A rational `{2, 3}`-unit is a rational of the form `2^a * 3^b` with `a, b : ℤ`. -/
def IsTwoThreeUnitRot (u : ℚ) : Prop :=
  ∃ a b : ℤ, u = (2 : ℚ) ^ a * (3 : ℚ) ^ b

private lemma eventUnit_isTwoThreeUnit (b : Bracket) (fam : Fin 4) (k : ℕ) :
    IsTwoThreeUnitRot (eventUnit b fam k) := by
  have h4k : ((4 : ℚ) ^ k)⁻¹ = (2 : ℚ) ^ (-2 * (k : ℤ)) := by
    rw [← zpow_natCast, show (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_neg]
    congr 1
  have h3k : ((3 : ℚ) ^ k)⁻¹ = (3 : ℚ) ^ (-(k : ℤ)) := by
    rw [← zpow_natCast, ← zpow_neg]
  fin_cases fam <;> simp only [eventUnit]
  · refine ⟨-2 * (k : ℤ), (b.p : ℤ), ?_⟩
    rw [div_eq_mul_inv, h4k, ← zpow_natCast]; ring
  · refine ⟨-2 * (k : ℤ), 0, ?_⟩
    rw [h4k, zpow_zero, mul_one]
  · refine ⟨2 * (b.q : ℤ), -(k : ℤ), ?_⟩
    rw [div_eq_mul_inv, h3k, show (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) by norm_num,
      ← zpow_natCast ((2 : ℚ) ^ (2 : ℤ)) b.q, ← zpow_mul]
  · refine ⟨0, -(k : ℤ), ?_⟩
    rw [zpow_zero, one_mul, h3k]

private lemma card_retained_le_25 (b : Bracket) (hL : 4 * Real.log 3 ≤ b.L)
    (hδ : b.delta < 1 / 2)
    (T : ℝ) (hT : T < 11 * b.L) (fam i : Fin 4) :
    ((Finset.Ico 1 (eventKMax b T)).filter
      (fun k => eventActive b fam i k ∧ eventTime b fam k < T)).card ≤ 25 := by
  let S := (Finset.Ico 1 (eventKMax b T)).filter
    (fun k => eventActive b fam i k ∧ eventTime b fam k < T)
  have hL2_pos : 0 < b.L / 2 := by linarith [b.L_pos]
  let idx (k : ℕ) : ℕ := Nat.floor ((eventTime b fam k + b.L) / (b.L / 2))
  have hinj : ∀ k1 ∈ S, ∀ k2 ∈ S, idx k1 = idx k2 → k1 = k2 := by
    intro k1 hk1 k2 hk2 heq
    rcases Finset.mem_filter.mp hk1 with ⟨hk1_ico, ha1, ht1⟩
    rcases Finset.mem_filter.mp hk2 with ⟨hk2_ico, ha2, ht2⟩
    have hk1_1 : 1 ≤ k1 := (Finset.mem_Ico.mp hk1_ico).1
    have hk2_1 : 1 ≤ k2 := (Finset.mem_Ico.mp hk2_ico).1
    by_contra hne
    have hge1 : -b.L ≤ eventTime b fam k1 := eventTime_ge_neg_L b fam k1
    have hge2 : -b.L ≤ eventTime b fam k2 := eventTime_ge_neg_L b fam k2
    have hlo1 : (idx k1 : ℝ) * (b.L / 2) ≤ eventTime b fam k1 + b.L :=
      (le_div_iff₀ hL2_pos).mp (Nat.floor_le (div_nonneg (by linarith) hL2_pos.le))
    have hhi1 : eventTime b fam k1 + b.L < ((idx k1 : ℝ) + 1) * (b.L / 2) :=
      (div_lt_iff₀ hL2_pos).mp (Nat.lt_floor_add_one _)
    have hlo2 : (idx k2 : ℝ) * (b.L / 2) ≤ eventTime b fam k2 + b.L :=
      (le_div_iff₀ hL2_pos).mp (Nat.floor_le (div_nonneg (by linarith) hL2_pos.le))
    have hhi2 : eventTime b fam k2 + b.L < ((idx k2 : ℝ) + 1) * (b.L / 2) :=
      (div_lt_iff₀ hL2_pos).mp (Nat.lt_floor_add_one _)
    rw [heq] at hlo1 hhi1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsep := event_time_sep b hL hδ fam i hk1_1 hlt ha1 ha2
      linarith
    · have hsep := event_time_sep b hL hδ fam i hk2_1 hlt ha2 ha1
      linarith
  have himg : S.image idx ⊆ Finset.range 25 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨_, _, ht⟩
    rw [Finset.mem_range]
    have hge : -b.L ≤ eventTime b fam k := eventTime_ge_neg_L b fam k
    have hlo : (idx k : ℝ) * (b.L / 2) ≤ eventTime b fam k + b.L :=
      (le_div_iff₀ hL2_pos).mp (Nat.floor_le (div_nonneg (by linarith) hL2_pos.le))
    have hlt : (idx k : ℝ) * (b.L / 2) < 12 * b.L := by linarith
    have h24 : (idx k : ℝ) < 25 := by nlinarith [b.L_pos]
    exact_mod_cast h24
  calc S.card = (S.image idx).card :=
        (Finset.card_image_of_injOn fun x hx y hy => hinj x hx y hy).symm
    _ ≤ (Finset.range 25).card := Finset.card_le_card himg
    _ = 25 := Finset.card_range 25

private lemma N_val_abs_le (b : Bracket)
    (h62 : ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * (180 * c_const - 32) -
        (N_val b : ℝ) =
      ((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) -
        ((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1))
    (hL_c : 2 * Real.log (|180 * c_const - 32| + 1000) ≤ b.L) :
    |(N_val b : ℝ)| ≤ Real.exp (3 * b.L) := by
  have h4q : (4 : ℝ) ^ b.q ≤ Real.exp b.L := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact Real.exp_le_exp.mpr b.q_log4_lt_L.le
  have h3p : (3 : ℝ) ^ b.p ≤ Real.exp b.L := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact Real.exp_le_exp.mpr b.p_log3_lt_L.le
  have h4q1 : |((4 ^ b.q - 1 : ℤ) : ℝ)| ≤ Real.exp b.L := by
    push_cast
    have : (1 : ℝ) ≤ (4 : ℝ) ^ b.q := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h3p1 : |((3 ^ b.p - 1 : ℤ) : ℝ)| ≤ Real.exp b.L := by
    push_cast
    have : (1 : ℝ) ≤ (3 : ℝ) ^ b.p := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hH_sum : |∑ i : Fin 4, (C_coeff i : ℝ) *
      ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)| ≤ 250 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i : Fin 4, |(C_coeff i : ℝ) *
        ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)| ≤ 168 * (1 / 3) := by
      intro i
      rw [abs_mul]
      have hC : |(C_coeff i : ℝ)| ≤ 168 := by fin_cases i <;> simp [C_coeff] <;> norm_num
      have hS :
          |∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)| ≤ 1 / 3 := by
        have hnn : 0 ≤ ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) :=
          tsum_nonneg fun k => by
            have : (0 : ℝ) ≤ H_ind b i (k + 1 : ℕ) := by
              simp only [H_ind]; split_ifs <;> norm_num
            positivity
        rw [abs_of_nonneg hnn]
        have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
            Nat.succ_injective
        have hle : ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) ≤
            ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) := by
          refine (summable_H_div b i).tsum_le_tsum (fun k => ?_) hgeom
          have hH1 : (H_ind b i (k + 1 : ℕ) : ℝ) ≤ 1 := by
            simp only [H_ind]; split_ifs <;> norm_num
          rw [one_div, inv_pow, div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right hH1
            (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (k + 1)))
        have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
          have := tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 4) (by norm_num)
          have hshift : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) =
              (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
            rw [← tsum_mul_left]
            refine tsum_congr fun k => by ring
          rw [hshift, this]; norm_num
        linarith
      exact mul_le_mul hC hS (abs_nonneg _) (by norm_num)
    calc ∑ i : Fin 4, _ ≤ ∑ _i : Fin 4, (168 * (1 / 3) : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ ≤ 250 := by norm_num
  have hK_sum : |∑ i : Fin 4, (D_coeff i : ℝ) *
      ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)| ≤ 250 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i : Fin 4, |(D_coeff i : ℝ) *
        ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)| ≤ 105 * (1 / 2) := by
      intro i
      rw [abs_mul]
      have hD : |(D_coeff i : ℝ)| ≤ 105 := by fin_cases i <;> simp [D_coeff] <;> norm_num
      have hS :
          |∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)| ≤ 1 / 2 := by
        have hnn : 0 ≤ ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1) :=
          tsum_nonneg fun k => by
            have : (0 : ℝ) ≤ K_ind b i (k + 1 : ℕ) := by
              simp only [K_ind]; split_ifs <;> norm_num
            positivity
        rw [abs_of_nonneg hnn]
        have hgeom : Summable (fun k : ℕ => (1 / 3 : ℝ) ^ (k + 1)) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
            Nat.succ_injective
        have hle : ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1) ≤
            ∑' k : ℕ, (1 / 3 : ℝ) ^ (k + 1) := by
          refine (summable_K_div b i).tsum_le_tsum (fun k => ?_) hgeom
          have hK1 : (K_ind b i (k + 1 : ℕ) : ℝ) ≤ 1 := by
            simp only [K_ind]; split_ifs <;> norm_num
          rw [one_div, inv_pow, div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right hK1
            (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (k + 1)))
        have hgeom_val : (∑' k : ℕ, (1 / 3 : ℝ) ^ (k + 1)) = 1 / 2 := by
          have := tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 3) (by norm_num)
          have hshift : (∑' k : ℕ, (1 / 3 : ℝ) ^ (k + 1)) =
              (1 / 3 : ℝ) * ∑' k : ℕ, (1 / 3 : ℝ) ^ k := by
            rw [← tsum_mul_left]
            refine tsum_congr fun k => by ring
          rw [hshift, this]; norm_num
        linarith
      exact mul_le_mul hD hS (abs_nonneg _) (by norm_num)
    calc ∑ i : Fin 4, _ ≤ ∑ _i : Fin 4, (105 * (1 / 2) : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ ≤ 250 := by norm_num
  have hN_eq : (N_val b : ℝ) =
      ((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * (180 * c_const - 32) -
      (((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) -
        ((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)) := by
    linarith [h62]
  have h_exp_c : |180 * c_const - 32| + 1000 ≤ Real.exp b.L := by
    have hpos : 1 < |180 * c_const - 32| + 1000 := by
      linarith [abs_nonneg (180 * c_const - 32)]
    have hlog_pos : 0 < Real.log (|180 * c_const - 32| + 1000) := Real.log_pos hpos
    calc |180 * c_const - 32| + 1000
        = Real.exp (Real.log (|180 * c_const - 32| + 1000)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp b.L := Real.exp_le_exp.mpr (by linarith [hL_c, hlog_pos])
  calc |(N_val b : ℝ)|
      ≤ |((4 ^ b.q - 1 : ℤ) : ℝ) * ((3 ^ b.p - 1 : ℤ) : ℝ) * (180 * c_const - 32)| +
        |((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) *
            ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1)| +
        |((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) *
            ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)| := by
        rw [hN_eq]
        refine le_trans (abs_sub _ _) ?_
        linarith [abs_sub (((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) *
          ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1))
          (((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) *
          ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1))]
    _ ≤ Real.exp b.L * Real.exp b.L * |180 * c_const - 32| +
        Real.exp b.L * 250 + Real.exp b.L * 250 := by
        simp only [abs_mul]
        have h1 : |((4 ^ b.q - 1 : ℤ) : ℝ)| * |((3 ^ b.p - 1 : ℤ) : ℝ)| *
            |180 * c_const - 32| ≤ Real.exp b.L * Real.exp b.L * |180 * c_const - 32| :=
          mul_le_mul (mul_le_mul h4q1 h3p1 (abs_nonneg _) (by positivity)) le_rfl
            (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul h3p1 hH_sum (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul h4q1 hK_sum (abs_nonneg _) (by positivity)
        linarith
    _ ≤ Real.exp (2 * b.L) * (|180 * c_const - 32| + 1000) := by
        have h2e : Real.exp b.L * Real.exp b.L = Real.exp (2 * b.L) := by
          rw [← Real.exp_add]; congr 1; ring
        have he_le : Real.exp b.L ≤ Real.exp (2 * b.L) :=
          Real.exp_le_exp.mpr (by linarith [b.L_pos])
        rw [h2e]
        nlinarith [Real.exp_pos b.L]
    _ ≤ Real.exp (2 * b.L) * Real.exp b.L :=
        mul_le_mul_of_nonneg_left h_exp_c (Real.exp_pos _).le
    _ = Real.exp (3 * b.L) := by rw [← Real.exp_add]; congr 1; ring

private lemma list_prod_sum_eq_fin_sum (l : List (ℚ × ℚ)) :
    (∑ j : Fin l.length, l[j.1].1 * l[j.1].2) = (l.map fun p => p.1 * p.2).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    congr 1

/-- **Corollary 6.5**: For `c ∈ ℚ`, `z = 180c - 32`, and all sufficiently late brackets,
there exist `T ∈ {T₁, T₂}` (`4L < T < 11L`), `m ≤ 404`, `{2,3}`-units
`u₁, ..., uₘ ≥ e^{-T}`, coefficients `d₁, ..., dₘ` in the finite set
`{±z, ±3, ±6, ±15, ±60, ±84, ±105, ±168}`, such that `E = ∑ dᵢ uᵢ - N` satisfies
`0 < |E| ≤ e^{-T - L/200}` and a common denominator `D > 0` clears `N` and all `uᵢ` with
`D · |N|, D · |uᵢ| ≤ e^{27L}` (so `H(N : u₁ : ... : uₘ) ≤ e^{27L}`). -/
theorem corollary_6_5 (c : ℚ) (hc : (c : ℝ) = c_const) :
    let z : ℚ := 180 * c - 32
    let coeffSet : Set ℚ :=
      {z, -z, 3, -3, 6, -6, 15, -15, 60, -60, 84, -84, 105, -105, 168, -168}
    ∃ δ0 > 0, ∀ b : Bracket, b.delta < δ0 →
      ∃ (T : ℝ) (m : ℕ) (u : Fin m → ℚ) (d : Fin m → ℚ),
        4 * b.L < T ∧ T < 11 * b.L ∧ m ≤ 404 ∧
        (∀ j : Fin m, IsTwoThreeUnitRot (u j) ∧ Real.exp (-T) ≤ (u j : ℝ)) ∧
        (∀ j : Fin m, d j ∈ coeffSet) ∧
        0 < |((∑ j : Fin m, d j * u j - (N_val b : ℚ) : ℚ) : ℝ)| ∧
        |((∑ j : Fin m, d j * u j - (N_val b : ℚ) : ℚ) : ℝ)| ≤
          Real.exp (-T - b.L / 200) ∧
        ∃ D : ℕ, 0 < D ∧
          (∃ nZ : ℤ, (D : ℚ) * (N_val b : ℚ) = nZ) ∧
          (∀ j : Fin m, ∃ uZ : ℤ, (D : ℚ) * u j = uZ) ∧
          (D : ℝ) * |(N_val b : ℝ)| ≤ Real.exp (27 * b.L) ∧
          (∀ j : Fin m, (D : ℝ) * |(u j : ℝ)| ≤ Real.exp (27 * b.L)) := by
  intro z coeffSet
  obtain ⟨δ_62, hδ_62, hprop62⟩ := proposition_6_2
  obtain ⟨δ_64, hδ_64, hprop64⟩ := proposition_6_4
  let M0 : ℝ := max (max (4 * Real.log 3) (200 * Real.log (16 * 168 * 2)))
    (2 * Real.log (|180 * c_const - 32| + 1000))
  obtain ⟨δ_L, hδ_L, hL_ge⟩ := exists_delta_of_L_ge M0
  set δ0 := min (1 / 2) (min δ_62 (min δ_64 δ_L))
  refine ⟨δ0, by positivity, fun b hb => ?_⟩
  have hδ : b.delta < 1 / 2 := lt_of_lt_of_le hb (min_le_left _ _)
  have hb62 : b.delta < δ_62 :=
    lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_left _ _))
  have hb64 : b.delta < δ_64 :=
    lt_of_lt_of_le hb (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hbL : b.delta < δ_L :=
    lt_of_lt_of_le hb (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hL_M0 := hL_ge b hbL
  have hL_63 : max (4 * Real.log 3) (200 * Real.log (16 * 168 * 2)) ≤ b.L :=
    le_trans (le_max_left _ _) hL_M0
  have hL4 : 4 * Real.log 3 ≤ b.L := le_trans (le_max_left _ _) hL_63
  have hL_c : 2 * Real.log (|180 * c_const - 32| + 1000) ≤ b.L :=
    le_trans (le_max_right _ _) hL_M0
  rcases hprop64 b hb64 with ⟨T1, T2, hT1_lo, hT1_hi, hT2_lo, hT2_hi, hgap1, hgap2, hS_ne⟩
  let E_rat (T : ℝ) : ℚ :=
    ((4 ^ b.q - 1 : ℤ) : ℚ) * ((3 ^ b.p - 1 : ℤ) : ℚ) * z - (N_val b : ℚ) - S_trunc b T
  have hE_ne : E_rat T1 ≠ 0 ∨ E_rat T2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hS_ne
    have hsub : E_rat T1 - E_rat T2 = S_trunc b T2 - S_trunc b T1 := by
      simp only [E_rat]; ring
    rw [h.1, h.2, sub_zero] at hsub
    linarith
  -- Choose T ∈ {T1, T2} with E_rat T ≠ 0
  have hchoose : ∃ T : ℝ, 4 * b.L < T ∧ T < 11 * b.L ∧
      (∀ fam i : Fin 4, ∀ k : ℕ, 1 ≤ k → eventActive b fam i k →
        eventTime b fam k ∉ Set.Icc T (T + b.L / 100)) ∧
      E_rat T ≠ 0 := by
    rcases hE_ne with h1 | h2
    · exact ⟨T1, hT1_lo, by linarith [b.L_pos], hgap1, h1⟩
    · exact ⟨T2, by linarith [b.L_pos], hT2_hi, hgap2, h2⟩
  rcases hchoose with ⟨T, hT_lo, hT_hi, hgap, hET_ne⟩
  have hE_abs : 0 < |(E_rat T : ℝ)| ∧ |(E_rat T : ℝ)| ≤ Real.exp (-T - b.L / 200) := by
    refine ⟨abs_pos.mpr (Rat.cast_ne_zero.mpr hET_ne), ?_⟩
    have h62 := hprop62 b hb62
    have h63 := return_rhs_sub_S_trunc_le b hL_63 hδ T hgap
    have hE_cast : (E_rat T : ℝ) =
        (((3 ^ b.p - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (C_coeff i : ℝ) *
            ∑' k : ℕ, (H_ind b i (k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (k + 1) -
          ((4 ^ b.q - 1 : ℤ) : ℝ) * ∑ i : Fin 4, (D_coeff i : ℝ) *
            ∑' k : ℕ, (K_ind b i (k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1)) -
          (S_trunc b T : ℝ) := by
      simp only [E_rat, z, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]
      rw [hc, ← h62]
    rw [hE_cast]
    exact h63
  -- Build the finite list of (coeff, unit) pairs: 4 head terms + retained events
  let evFinset : Finset (Fin 4 × Fin 4 × ℕ) :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Ico 1 (eventKMax b T))).filter
      fun p => eventActive b p.1 p.2.1 p.2.2 ∧ eventTime b p.1 p.2.2 < T
  have hev_card : evFinset.card ≤ 400 := by
    have hsub : evFinset = (Finset.univ : Finset (Fin 4)).biUnion fun fam =>
        (Finset.univ : Finset (Fin 4)).biUnion fun i =>
          ((Finset.Ico 1 (eventKMax b T)).filter
            (fun k => eventActive b fam i k ∧ eventTime b fam k < T)).map
            ⟨fun k => (fam, i, k), fun a b hab => by cases hab; rfl⟩ := by
      ext ⟨fam, i, k⟩
      simp only [evFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map, Finset.mem_Ico]
      constructor
      · intro h
        exact ⟨fam, i, k, h, rfl⟩
      · rintro ⟨fam', i', k', hk', heq⟩
        cases heq
        exact hk'
    rw [hsub]
    refine le_trans (Finset.card_biUnion_le) ?_
    have hfam_le : ∀ fam : Fin 4,
        ((Finset.univ : Finset (Fin 4)).biUnion fun i =>
          ((Finset.Ico 1 (eventKMax b T)).filter
            (fun k => eventActive b fam i k ∧ eventTime b fam k < T)).map
            ⟨fun k => (fam, i, k), fun a b hab => by cases hab; rfl⟩).card ≤ 100 := by
      intro fam
      refine le_trans (Finset.card_biUnion_le) ?_
      calc ∑ i : Fin 4, (((Finset.Ico 1 (eventKMax b T)).filter
              (fun k => eventActive b fam i k ∧ eventTime b fam k < T)).map _).card
          = ∑ i : Fin 4, ((Finset.Ico 1 (eventKMax b T)).filter
              (fun k => eventActive b fam i k ∧ eventTime b fam k < T)).card := by
            refine Finset.sum_congr rfl fun i _ => Finset.card_map _
        _ ≤ ∑ _i : Fin 4, 25 := Finset.sum_le_sum fun i _ =>
            card_retained_le_25 b hL4 hδ T hT_hi fam i
        _ = 100 := by simp
    calc ∑ fam : Fin 4, _ ≤ ∑ _fam : Fin 4, 100 := Finset.sum_le_sum fun fam _ => hfam_le fam
      _ = 400 := by simp
  let headList : List (ℚ × ℚ) :=
    [ (z, (4 : ℚ) ^ b.q * (3 : ℚ) ^ b.p),
      (-z, (4 : ℚ) ^ b.q),
      (-z, (3 : ℚ) ^ b.p),
      (z, 1) ]
  let evList : List (ℚ × ℚ) :=
    evFinset.toList.map fun p => (-(eventCoeff p.1 p.2.1 : ℚ), eventUnit b p.1 p.2.2)
  let allList : List (ℚ × ℚ) := headList ++ evList
  let m : ℕ := allList.length
  have hm_le : m ≤ 404 := by
    simp only [m, allList, List.length_append, headList, evList, List.length_map,
      Finset.length_toList, List.length_cons, List.length_nil]
    omega
  let d : Fin m → ℚ := fun j => (allList.get j).1
  let u : Fin m → ℚ := fun j => (allList.get j).2
  have hsum_eq : ∑ j : Fin m, d j * u j - (N_val b : ℚ) = E_rat T := by
    have hlist_sum : ∑ j : Fin m, d j * u j = (allList.map fun p => p.1 * p.2).sum := by
      simpa [d, u, m, List.get_eq_getElem] using list_prod_sum_eq_fin_sum allList
    rw [hlist_sum]
    simp only [allList, List.map_append, List.sum_append, headList, evList, List.map_map,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def]
    have hev_sum : (evFinset.toList.map fun x => -(eventCoeff x.1 x.2.1 : ℚ) *
        eventUnit b x.1 x.2.2).sum = -S_trunc b T := by
      have hmap : (evFinset.toList.map fun x => -(eventCoeff x.1 x.2.1 : ℚ) *
          eventUnit b x.1 x.2.2).sum =
          ∑ x ∈ evFinset, -(eventCoeff x.1 x.2.1 : ℚ) * eventUnit b x.1 x.2.2 := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hmap]
      simp only [S_trunc, neg_mul, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_filter]
      have hprod : (Finset.univ : Finset (Fin 4)) ×ˢ ((Finset.univ : Finset (Fin 4)) ×ˢ
          Finset.Ico 1 (eventKMax b T)) =
          Finset.univ.product (Finset.univ.product (Finset.Ico 1 (eventKMax b T))) := rfl
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun fam _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    rw [hev_sum]
    simp only [E_rat]
    push_cast
    ring
  refine ⟨T, m, u, d, hT_lo, hT_hi, hm_le, ?_, ?_, ?_, ?_, ?_⟩
  · -- {2, 3}-unit and u_j ≥ exp (-T)
    intro j
    have hmem : allList.get j ∈ allList := List.get_mem _ _
    simp only [allList, List.mem_append] at hmem
    rcases hmem with hhead | hev
    · simp only [headList, List.mem_cons, List.not_mem_nil, or_false] at hhead
      have hT_nonneg : 0 ≤ T := by linarith [b.L_pos]
      have hexp_le1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rcases hhead with h0 | h0 | h0 | h0
      · rw [show u j = (4 : ℚ) ^ b.q * (3 : ℚ) ^ b.p from congrArg Prod.snd h0]
        refine ⟨⟨2 * (b.q : ℤ), (b.p : ℤ), ?_⟩, ?_⟩
        · have h4 : (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) := by norm_num
          rw [h4, ← zpow_natCast (2 ^ (2 : ℤ)) b.q,
            ← zpow_natCast (3 : ℚ) b.p, ← zpow_mul]
        · push_cast
          have : (1 : ℝ) ≤ (4 : ℝ) ^ b.q * (3 : ℝ) ^ b.p :=
            one_le_mul_of_one_le_of_one_le
              (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
          linarith
      · rw [show u j = (4 : ℚ) ^ b.q from congrArg Prod.snd h0]
        refine ⟨⟨2 * (b.q : ℤ), 0, ?_⟩, ?_⟩
        · have h4 : (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) := by norm_num
          rw [h4, zpow_zero, mul_one, ← zpow_natCast (2 ^ (2 : ℤ)) b.q, ← zpow_mul]
        · push_cast; exact le_trans hexp_le1 (one_le_pow₀ (by norm_num))
      · rw [show u j = (3 : ℚ) ^ b.p from congrArg Prod.snd h0]
        refine ⟨⟨0, (b.p : ℤ), ?_⟩, ?_⟩
        · rw [zpow_zero, one_mul, zpow_natCast]
        · push_cast; exact le_trans hexp_le1 (one_le_pow₀ (by norm_num))
      · rw [show u j = 1 from congrArg Prod.snd h0]
        refine ⟨⟨0, 0, by norm_num⟩, ?_⟩
        push_cast; exact hexp_le1
    · simp only [evList, List.mem_map, Finset.mem_toList] at hev
      rcases hev with ⟨⟨fam, i, k⟩, hmem_ev, heq⟩
      have hu_eq : u j = eventUnit b fam k := by
        simp only [u, List.get_eq_getElem]; exact congrArg Prod.snd heq.symm
      rw [hu_eq]
      refine ⟨eventUnit_isTwoThreeUnit b fam k, ?_⟩
      rw [eventUnit_cast_eq_exp_neg_time]
      exact Real.exp_le_exp.mpr (by linarith [(Finset.mem_filter.mp hmem_ev).2.2])
  · -- d j ∈ coeffSet
    intro j
    have hmem : allList.get j ∈ allList := List.get_mem _ _
    simp only [allList, List.mem_append] at hmem
    rcases hmem with hhead | hev
    · simp only [headList, List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with h0 | h0 | h0 | h0
      · rw [show d j = z from congrArg Prod.fst h0]; simp [coeffSet]
      · rw [show d j = -z from congrArg Prod.fst h0]; simp [coeffSet]
      · rw [show d j = -z from congrArg Prod.fst h0]; simp [coeffSet]
      · rw [show d j = z from congrArg Prod.fst h0]; simp [coeffSet]
    · simp only [evList, List.mem_map, Finset.mem_toList] at hev
      rcases hev with ⟨⟨fam, i, k⟩, _, heq⟩
      have hd_eq : d j = -(eventCoeff fam i : ℚ) := by
        simp only [d, List.get_eq_getElem]; exact congrArg Prod.fst heq.symm
      rw [hd_eq]
      fin_cases fam <;> fin_cases i <;>
        simp [eventCoeff, C_coeff, D_coeff, coeffSet]
  · rw [hsum_eq]; exact hE_abs.1
  · rw [hsum_eq]; exact hE_abs.2
  · -- Common denominator D ≤ exp(24L) and height bound ≤ exp(27L)
    let K4 : ℕ := Nat.floor (12 * b.L / Real.log 4)
    let K3 : ℕ := Nat.floor (12 * b.L / Real.log 3)
    let D : ℕ := 4 ^ K4 * 3 ^ K3
    have hD_pos : 0 < D := by positivity
    have hD_le : (D : ℝ) ≤ Real.exp (24 * b.L) := by
      have h4 : ((4 : ℕ) ^ K4 : ℝ) ≤ Real.exp (12 * b.L) := by
        have hfl : (K4 : ℝ) ≤ 12 * b.L / Real.log 4 :=
          Nat.floor_le (div_nonneg (by linarith [b.L_pos]) log_four_pos.le)
        have hmul : (K4 : ℝ) * Real.log 4 ≤ 12 * b.L :=
          (le_div_iff₀ log_four_pos).mp hfl
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        push_cast
        exact Real.exp_le_exp.mpr hmul
      have h3 : ((3 : ℕ) ^ K3 : ℝ) ≤ Real.exp (12 * b.L) := by
        have hfl : (K3 : ℝ) ≤ 12 * b.L / Real.log 3 :=
          Nat.floor_le (div_nonneg (by linarith [b.L_pos]) log_three_pos.le)
        have hmul : (K3 : ℝ) * Real.log 3 ≤ 12 * b.L :=
          (le_div_iff₀ log_three_pos).mp hfl
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        push_cast
        exact Real.exp_le_exp.mpr hmul
      calc (D : ℝ) = ((4 : ℕ) ^ K4 : ℝ) * ((3 : ℕ) ^ K3 : ℝ) := by
            simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ Real.exp (12 * b.L) * Real.exp (12 * b.L) :=
            mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = Real.exp (24 * b.L) := by rw [← Real.exp_add]; congr 1; ring
    have hu_le_e2L : ∀ j : Fin m, |(u j : ℝ)| ≤ Real.exp (2 * b.L) := by
      intro j
      have hmem : allList.get j ∈ allList := List.get_mem _ _
      simp only [allList, List.mem_append] at hmem
      have h4q : (4 : ℝ) ^ b.q ≤ Real.exp b.L := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        exact Real.exp_le_exp.mpr b.q_log4_lt_L.le
      have h3p : (3 : ℝ) ^ b.p ≤ Real.exp b.L := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        exact Real.exp_le_exp.mpr b.p_log3_lt_L.le
      have h1_le : (1 : ℝ) ≤ Real.exp b.L := Real.one_le_exp b.L_pos.le
      rcases hmem with hhead | hev
      · simp only [headList, List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with h0 | h0 | h0 | h0
        · rw [show u j = (4 : ℚ) ^ b.q * (3 : ℚ) ^ b.p from congrArg Prod.snd h0]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          calc (4 : ℝ) ^ b.q * (3 : ℝ) ^ b.p ≤ Real.exp b.L * Real.exp b.L :=
                mul_le_mul h4q h3p (by positivity) (by positivity)
            _ = Real.exp (2 * b.L) := by rw [← Real.exp_add]; congr 1; ring
        · rw [show u j = (4 : ℚ) ^ b.q from congrArg Prod.snd h0]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          calc (4 : ℝ) ^ b.q ≤ Real.exp b.L := h4q
            _ ≤ Real.exp (2 * b.L) := Real.exp_le_exp.mpr (by linarith [b.L_pos])
        · rw [show u j = (3 : ℚ) ^ b.p from congrArg Prod.snd h0]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          calc (3 : ℝ) ^ b.p ≤ Real.exp b.L := h3p
            _ ≤ Real.exp (2 * b.L) := Real.exp_le_exp.mpr (by linarith [b.L_pos])
        · rw [show u j = 1 from congrArg Prod.snd h0]
          simp only [Rat.cast_one, abs_one]
          exact Real.one_le_exp (by linarith [b.L_pos])
      · simp only [evList, List.mem_map, Finset.mem_toList] at hev
        rcases hev with ⟨⟨fam, i, k⟩, hmem_ev, heq⟩
        have hu_eq : u j = eventUnit b fam k := by
          simp only [u, List.get_eq_getElem]; exact congrArg Prod.snd heq.symm
        rw [hu_eq, abs_of_pos (Rat.cast_pos.mpr (eventUnit_pos b fam k))]
        fin_cases fam <;> simp only [eventUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_inv,
          Rat.cast_ofNat]
        · calc (3 : ℝ) ^ b.p / (4 : ℝ) ^ k ≤ (3 : ℝ) ^ b.p :=
                div_le_self (by positivity) (one_le_pow₀ (by norm_num))
            _ ≤ Real.exp b.L := h3p
            _ ≤ Real.exp (2 * b.L) := Real.exp_le_exp.mpr (by linarith [b.L_pos])
        · calc ((4 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            _ ≤ Real.exp (2 * b.L) := Real.one_le_exp (by linarith [b.L_pos])
        · calc (4 : ℝ) ^ b.q / (3 : ℝ) ^ k ≤ (4 : ℝ) ^ b.q :=
                div_le_self (by positivity) (one_le_pow₀ (by norm_num))
            _ ≤ Real.exp b.L := h4q
            _ ≤ Real.exp (2 * b.L) := Real.exp_le_exp.mpr (by linarith [b.L_pos])
        · calc ((3 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            _ ≤ Real.exp (2 * b.L) := Real.one_le_exp (by linarith [b.L_pos])
    have hN_le_e3L : |(N_val b : ℝ)| ≤ Real.exp (3 * b.L) :=
      N_val_abs_le b (hprop62 b hb62) hL_c
    refine ⟨D, hD_pos, ⟨D * N_val b, by push_cast; ring⟩, ?_, ?_, ?_⟩
    · intro j
      have hmem : allList.get j ∈ allList := List.get_mem _ _
      simp only [allList, List.mem_append] at hmem
      rcases hmem with hhead | hev
      · simp only [headList, List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with h0 | h0 | h0 | h0
        · rw [show u j = (4 : ℚ) ^ b.q * (3 : ℚ) ^ b.p from congrArg Prod.snd h0]
          exact ⟨(D : ℤ) * 4 ^ b.q * 3 ^ b.p, by push_cast; ring⟩
        · rw [show u j = (4 : ℚ) ^ b.q from congrArg Prod.snd h0]
          exact ⟨(D : ℤ) * 4 ^ b.q, by push_cast; ring⟩
        · rw [show u j = (3 : ℚ) ^ b.p from congrArg Prod.snd h0]
          exact ⟨(D : ℤ) * 3 ^ b.p, by push_cast; ring⟩
        · rw [show u j = 1 from congrArg Prod.snd h0]
          exact ⟨(D : ℤ), by push_cast; ring⟩
      · simp only [evList, List.mem_map, Finset.mem_toList] at hev
        rcases hev with ⟨⟨fam, i, k⟩, hmem_ev, heq⟩
        have hu_eq : u j = eventUnit b fam k := by
          simp only [u, List.get_eq_getElem]; exact congrArg Prod.snd heq.symm
        rw [hu_eq]
        have hk_lt_T : eventTime b fam k < T := (Finset.mem_filter.mp hmem_ev).2.2
        fin_cases fam <;> simp only [eventUnit]
        · have hk_le : k ≤ K4 := by
            have hk_lt : (k : ℝ) < 12 * b.L / Real.log 4 := by
              rw [lt_div_iff₀ log_four_pos]
              simp only [eventTime] at hk_lt_T
              linarith [b.p_log3_lt_L]
            exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun hge => by
              have := Nat.lt_floor_add_one (12 * b.L / Real.log 4)
              have hge' : (K4 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
              linarith)
          refine ⟨(3 : ℤ) ^ (b.p + K3) * (4 : ℤ) ^ (K4 - k), ?_⟩
          have hpow4 : (4 : ℚ) ^ K4 = (4 : ℚ) ^ (K4 - k) * (4 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
          simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hpow4]
          field_simp [h4ne]
          push_cast; rw [pow_add]; ring
        · have hk_le : k ≤ K4 := by
            have hk_lt : (k : ℝ) < 12 * b.L / Real.log 4 := by
              rw [lt_div_iff₀ log_four_pos]
              simp only [eventTime] at hk_lt_T
              linarith [b.L_pos]
            exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun hge => by
              have := Nat.lt_floor_add_one (12 * b.L / Real.log 4)
              have hge' : (K4 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
              linarith)
          refine ⟨(3 : ℤ) ^ K3 * (4 : ℤ) ^ (K4 - k), ?_⟩
          have hpow4 : (4 : ℚ) ^ K4 = (4 : ℚ) ^ (K4 - k) * (4 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          have h4ne : (4 : ℚ) ^ k ≠ 0 := by positivity
          simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hpow4]
          field_simp [h4ne]
          push_cast; ring
        · have hk_le : k ≤ K3 := by
            have hk_lt : (k : ℝ) < 12 * b.L / Real.log 3 := by
              rw [lt_div_iff₀ log_three_pos]
              simp only [eventTime] at hk_lt_T
              linarith [b.q_log4_lt_L]
            exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun hge => by
              have := Nat.lt_floor_add_one (12 * b.L / Real.log 3)
              have hge' : (K3 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
              linarith)
          refine ⟨(4 : ℤ) ^ (b.q + K4) * (3 : ℤ) ^ (K3 - k), ?_⟩
          have hpow3 : (3 : ℚ) ^ K3 = (3 : ℚ) ^ (K3 - k) * (3 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          have h3ne : (3 : ℚ) ^ k ≠ 0 := by positivity
          simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hpow3]
          field_simp [h3ne]
          push_cast; rw [pow_add]; ring
        · have hk_le : k ≤ K3 := by
            have hk_lt : (k : ℝ) < 12 * b.L / Real.log 3 := by
              rw [lt_div_iff₀ log_three_pos]
              simp only [eventTime] at hk_lt_T
              linarith [b.L_pos]
            exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun hge => by
              have := Nat.lt_floor_add_one (12 * b.L / Real.log 3)
              have hge' : (K3 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
              linarith)
          refine ⟨(4 : ℤ) ^ K4 * (3 : ℤ) ^ (K3 - k), ?_⟩
          have hpow3 : (3 : ℚ) ^ K3 = (3 : ℚ) ^ (K3 - k) * (3 : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          have h3ne : (3 : ℚ) ^ k ≠ 0 := by positivity
          simp only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hpow3]
          field_simp [h3ne]
          push_cast; ring
    · calc (D : ℝ) * |(N_val b : ℝ)| ≤ Real.exp (24 * b.L) * Real.exp (3 * b.L) :=
            mul_le_mul hD_le hN_le_e3L (abs_nonneg _) (by positivity)
        _ = Real.exp (27 * b.L) := by rw [← Real.exp_add]; congr 1; ring
    · intro j
      calc (D : ℝ) * |(u j : ℝ)| ≤ Real.exp (24 * b.L) * Real.exp (2 * b.L) :=
            mul_le_mul hD_le (hu_le_e2L j) (abs_nonneg _) (by positivity)
        _ ≤ Real.exp (27 * b.L) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [b.L_pos])

end Prop6_4_Cor6_5

end Erdos1062
