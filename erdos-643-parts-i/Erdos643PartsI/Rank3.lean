/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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

public import Erdos643PartsI.Defs
public import Mathlib

/-!
# Rank t = 3 TriGraph Framework and Potential Inequalities
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: Rank3 === -/
section Mod_Rank3
set_option maxHeartbeats 400000

namespace Erdos643Rank3

open scoped BigOperators
open Finset

/- Section 1: Elementary Rational Inequalities -/

def P (a b : ℕ) : ℚ :=
  (1 / 2 : ℚ) * ((a : ℚ) / (b + 1) + (b : ℚ) / (a + 1))

def g (a b : ℕ) : ℚ :=
  ((a : ℚ) - b) * ((a : ℚ) - b + 1) / (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1))

def L (c : ℕ) : ℚ :=
  1 / (((c : ℚ) + 1) * ((c : ℚ) + 2))

def B (c : ℕ) : ℚ :=
  3 / (((c : ℚ) + 1) * ((c : ℚ) + 3))

def fT (t : ℕ) (x : ℚ) : ℚ :=
  3 / (2 * (x + t)) - 1 / x

lemma int_mul_succ_nonneg (k : ℤ) : 0 ≤ k * (k + 1) := by
  rcases le_or_gt 0 k with hk | hk
  · positivity
  · have hk1 : k + 1 ≤ 0 := by omega
    nlinarith

lemma sub_mul_sub_add_one_nonneg (a b : ℕ) :
    (0 : ℚ) ≤ ((a : ℚ) - b) * ((a : ℚ) - b + 1) := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - b) * ((a : ℤ) - b + 1) := int_mul_succ_nonneg _
  exact_mod_cast h

lemma g_nonneg (a b : ℕ) : 0 ≤ g a b := by
  unfold g
  apply div_nonneg (sub_mul_sub_add_one_nonneg a b)
  positivity

lemma P_add_inv_eq (a b : ℕ) : P a b + 1 / ((b : ℚ) + 1) = 1 + g a b := by
  unfold P g
  have ha : ((a : ℚ) + 1) ≠ 0 := by positivity
  have hb : ((b : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma P_symm (a b : ℕ) : P a b = P b a := by
  unfold P; ring

lemma P_ge_balance (a b : ℕ) : ((a : ℚ) + b) / ((a : ℚ) + b + 2) ≤ P a b := by
  unfold P
  have h1 : ((a : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((b : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ((a : ℚ) + b + 2) ≠ 0 := by positivity
  have hdiff :
      (1 / 2 : ℚ) * ((a : ℚ) / (b + 1) + (b : ℚ) / (a + 1)) -
        ((a : ℚ) + b) / ((a : ℚ) + b + 2) =
      ((a : ℚ) + b + 1) * ((a : ℚ) - b) ^ 2 /
        (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1) * ((a : ℚ) + b + 2)) := by
    field_simp
    ring
  have hnn :
      0 ≤ ((a : ℚ) + b + 1) * ((a : ℚ) - b) ^ 2 /
        (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1) * ((a : ℚ) + b + 2)) := by
    positivity
  linarith

lemma P_ge_half (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : (1 / 2 : ℚ) ≤ P a b := by
  have h1 := P_ge_balance a b
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have h2 : (1 / 2 : ℚ) ≤ ((a : ℚ) + b) / ((a : ℚ) + b + 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

lemma isolate_delta_nonneg (h : ℕ) :
    (0 : ℚ) ≤ 1 / 2 - (1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2)) := by
  have h1 : ((h : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((h : ℚ) + 2) ≠ 0 := by positivity
  have heq :
      (1 / 2 : ℚ) - (1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2)) =
        ((h : ℚ) * ((h : ℚ) + 3)) / (2 * ((h : ℚ) + 1) * ((h : ℚ) + 2)) := by
    field_simp; ring
  rw [heq]; positivity

lemma isolate_delta_ge_third (h : ℕ) (hh : 1 ≤ h) :
    (1 / 3 : ℚ) ≤ 1 / 2 - (1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2)) := by
  have hh' : (1 : ℚ) ≤ h := by exact_mod_cast hh
  have h1 : (0 : ℚ) < ((h : ℚ) + 1) * ((h : ℚ) + 2) := by positivity
  have h2 : 1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2) =
      1 / (((h : ℚ) + 1) * ((h : ℚ) + 2)) := by
    field_simp; ring
  rw [h2]
  have h3 : (1 / (((h : ℚ) + 1) * ((h : ℚ) + 2))) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ h1 (by norm_num)]
    nlinarith
  linarith

lemma leaf_delta_nonneg (h d : ℕ) (hh : 1 ≤ h) (hd : 1 ≤ d) :
    (0 : ℚ) ≤ 1 / 4 - (1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2)) -
      (1 / (2 * ((d : ℚ) + 1)) - 1 / (2 * ((d : ℚ) + 2))) := by
  have hh' : (1 : ℚ) ≤ h := by exact_mod_cast hh
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hA : 1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2) ≤ 1 / 6 := by
    have : 1 / ((h : ℚ) + 1) - 1 / ((h : ℚ) + 2) =
        1 / (((h : ℚ) + 1) * ((h : ℚ) + 2)) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB : 1 / (2 * ((d : ℚ) + 1)) - 1 / (2 * ((d : ℚ) + 2)) ≤ 1 / 12 := by
    have : 1 / (2 * ((d : ℚ) + 1)) - 1 / (2 * ((d : ℚ) + 2)) =
        1 / (2 * ((d : ℚ) + 1) * ((d : ℚ) + 2)) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma switch_prune_nonneg (m h d1 d2 : ℕ) (hm : 3 ≤ m) (hh : m ≤ h)
    (hd1 : m ≤ d1) (hd2 : m ≤ d2) :
    (0 : ℚ) ≤ 1 / 6 - (1 / (h : ℚ) - 1 / ((h : ℚ) + 1)) -
      (1 / (2 * (d1 : ℚ)) - 1 / (2 * ((d1 : ℚ) + 1))) -
      (1 / (2 * (d2 : ℚ)) - 1 / (2 * ((d2 : ℚ) + 1))) := by
  have hh' : (3 : ℚ) ≤ h := by exact_mod_cast le_trans hm hh
  have hd1' : (3 : ℚ) ≤ d1 := by exact_mod_cast le_trans hm hd1
  have hd2' : (3 : ℚ) ≤ d2 := by exact_mod_cast le_trans hm hd2
  have hA : 1 / (h : ℚ) - 1 / ((h : ℚ) + 1) ≤ 1 / 12 := by
    have : 1 / (h : ℚ) - 1 / ((h : ℚ) + 1) = 1 / ((h : ℚ) * ((h : ℚ) + 1)) := by
      field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB : 1 / (2 * (d1 : ℚ)) - 1 / (2 * ((d1 : ℚ) + 1)) ≤ 1 / 24 := by
    have : 1 / (2 * (d1 : ℚ)) - 1 / (2 * ((d1 : ℚ) + 1)) =
        1 / (2 * (d1 : ℚ) * ((d1 : ℚ) + 1)) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hC : 1 / (2 * (d2 : ℚ)) - 1 / (2 * ((d2 : ℚ) + 1)) ≤ 1 / 24 := by
    have : 1 / (2 * (d2 : ℚ)) - 1 / (2 * ((d2 : ℚ) + 1)) =
        1 / (2 * (d2 : ℚ) * ((d2 : ℚ) + 1)) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma port_active_loss_k (d k : ℕ) (hd : 1 ≤ d) :
    1 / (2 * ((d : ℚ) + 1)) - 1 / (2 * ((d : ℚ) + k + 1)) ≤ (k : ℚ) / 12 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
    have hk' : (1 : ℚ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have heq : 1 / (2 * ((d : ℚ) + 1)) - 1 / (2 * ((d : ℚ) + k + 1)) =
        (k : ℚ) / (2 * ((d : ℚ) + 1) * ((d : ℚ) + k + 1)) := by
      field_simp; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h12 : (12 : ℚ) ≤ 2 * ((d : ℚ) + 1) * ((d : ℚ) + k + 1) := by nlinarith
    nlinarith

lemma port_inactive_ge_third (s : ℕ) (hs : 1 ≤ s) :
    (1 / 3 : ℚ) ≤ (s : ℚ) / 12 + 1 / (2 * ((s : ℚ) + 1)) := by
  have hs1 : (0 : ℚ) ≤ ((s : ℚ) - 1) * ((s : ℚ) - 2) := by
    have h : (0 : ℤ) ≤ ((s : ℤ) - 1) * ((s : ℤ) - 2) := by
      have : (0 : ℤ) ≤ ((s : ℤ) - 2) * (((s : ℤ) - 2) + 1) := int_mul_succ_nonneg _
      linarith
    exact_mod_cast h
  have heq : (s : ℚ) / 12 + 1 / (2 * ((s : ℚ) + 1)) - 1 / 3 =
      ((s : ℚ) - 1) * ((s : ℚ) - 2) / (12 * ((s : ℚ) + 1)) := by
    field_simp; ring
  have hnn : 0 ≤ ((s : ℚ) - 1) * ((s : ℚ) - 2) / (12 * ((s : ℚ) + 1)) := by
    apply div_nonneg hs1; positivity
  linarith

lemma cauchy_inv_sum {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, 0 < f i) :
    (S.card : ℚ) ^ 2 ≤ (∑ i ∈ S, f i) * (∑ i ∈ S, 1 / f i) := by
  have h0 : (0 : ℚ) ≤ ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 / (f i * f j) := by
    apply Finset.sum_nonneg; intro i hi
    apply Finset.sum_nonneg; intro j hj
    have hfi := hf i hi
    have hfj := hf j hj
    positivity
  have h1 :
      ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 / (f i * f j) =
        2 * ((∑ i ∈ S, f i) * (∑ i ∈ S, 1 / f i) - (S.card : ℚ) ^ 2) := by
    have hterm : ∀ i ∈ S, ∀ j ∈ S,
        (f i - f j) ^ 2 / (f i * f j) = f i * (1 / f j) + f j * (1 / f i) - 2 := by
      intro i hi j hj
      have hfi : f i ≠ 0 := ne_of_gt (hf i hi)
      have hfj : f j ≠ 0 := ne_of_gt (hf j hj)
      field_simp; ring
    calc ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 / (f i * f j)
        = ∑ i ∈ S, ∑ j ∈ S, (f i * (1 / f j) + f j * (1 / f i) - 2) := by
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro j hj
          exact hterm i hi j hj
      _ = (∑ i ∈ S, ∑ j ∈ S, f i * (1 / f j)) +
          (∑ i ∈ S, ∑ j ∈ S, f j * (1 / f i)) -
          ∑ i ∈ S, ∑ j ∈ S, (2 : ℚ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ S, f i) * (∑ j ∈ S, 1 / f j) +
          (∑ j ∈ S, f j) * (∑ i ∈ S, 1 / f i) -
          2 * (S.card : ℚ) ^ 2 := by
          rw [← Finset.sum_mul_sum]
          have hswap : ∑ i ∈ S, ∑ j ∈ S, f j * (1 / f i) =
              (∑ j ∈ S, f j) * (∑ i ∈ S, 1 / f i) := by
            rw [Finset.sum_comm, ← Finset.sum_mul_sum]
          rw [hswap]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = 2 * ((∑ i ∈ S, f i) * (∑ i ∈ S, 1 / f i) - (S.card : ℚ) ^ 2) := by ring
  linarith

lemma cauchy_inv_sum_div {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, 0 < f i) (hS : S.Nonempty) :
    (S.card : ℚ) ^ 2 / (∑ i ∈ S, f i) ≤ ∑ i ∈ S, 1 / f i := by
  have hsum : 0 < ∑ i ∈ S, f i := Finset.sum_pos hf hS
  rw [div_le_iff₀ hsum]
  have h := cauchy_inv_sum S f hf
  linarith

lemma lem_numerical_L (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    L c ≤ g a c + 1 / (2 * ((a : ℚ) + 2)) := by
  unfold L g
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  by_cases h1 : a ≤ c
  · have hle : 1 / (((c : ℚ) + 1) * ((c : ℚ) + 2)) ≤ 1 / (2 * ((a : ℚ) + 2)) := by
      have ha_le : (a : ℚ) ≤ c := by exact_mod_cast h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hg : 0 ≤ g a c := g_nonneg a c
    unfold g at hg
    linarith
  · have hs : c + 1 ≤ a := by omega
    have hs' : (c : ℚ) + 1 ≤ a := by exact_mod_cast hs
    have hle : 1 / (((c : ℚ) + 1) * ((c : ℚ) + 2)) ≤
        ((a : ℚ) - c) * ((a : ℚ) - c + 1) / (2 * ((a : ℚ) + 1) * ((c : ℚ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsub : 2 * ((a : ℚ) + 1) ≤ ((a : ℚ) - c) * ((a : ℚ) - c + 1) * ((c : ℚ) + 2) := by
        set s : ℚ := (a : ℚ) - c
        have hs1 : 1 ≤ s := by linarith
        have ha_eq : (a : ℚ) = c + s := by ring
        rw [ha_eq]
        nlinarith [sq_nonneg (s - 1)]
      nlinarith
    have hpos : (0 : ℚ) ≤ 1 / (2 * ((a : ℚ) + 2)) := by positivity
    linarith

lemma lem_numerical_B (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    B c ≤ g a c + 3 / (2 * ((a : ℚ) + 2)) := by
  unfold B g
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  by_cases h1 : a ≤ c + 1
  · have hle : 3 / (((c : ℚ) + 1) * ((c : ℚ) + 3)) ≤ 3 / (2 * ((a : ℚ) + 2)) := by
      have ha_le : (a : ℚ) ≤ c + 1 := by exact_mod_cast h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hg : 0 ≤ g a c := g_nonneg a c
    unfold g at hg
    linarith
  · have hs : c + 2 ≤ a := by omega
    have hs' : (c : ℚ) + 2 ≤ a := by exact_mod_cast hs
    have hle : 3 / (((c : ℚ) + 1) * ((c : ℚ) + 3)) ≤
        ((a : ℚ) - c) * ((a : ℚ) - c + 1) / (2 * ((a : ℚ) + 1) * ((c : ℚ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsub : 6 * ((a : ℚ) + 1) ≤ ((a : ℚ) - c) * ((a : ℚ) - c + 1) * ((c : ℚ) + 3) := by
        set s : ℚ := (a : ℚ) - c
        have hs2 : 2 ≤ s := by linarith
        have ha_eq : (a : ℚ) = c + s := by ring
        rw [ha_eq]
        nlinarith [sq_nonneg (s - 2)]
      nlinarith
    have hpos : (0 : ℚ) ≤ 3 / (2 * ((a : ℚ) + 2)) := by positivity
    linarith

lemma lem_numerical_sum1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (2 * ((a : ℚ) + 2)) + 1 / (2 * ((b : ℚ) + 2)) ≤
      1 / 6 + 1 / ((a : ℚ) + b + 3) := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  rcases le_or_gt a b with hab | hba
  · have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
    have h1 : 1 / (2 * ((a : ℚ) + 2)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / (2 * ((b : ℚ) + 2)) ≤ 1 / ((a : ℚ) + b + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  · have hba' : (b : ℚ) ≤ a := by exact_mod_cast le_of_lt hba
    have h1 : 1 / (2 * ((b : ℚ) + 2)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / (2 * ((a : ℚ) + 2)) ≤ 1 / ((a : ℚ) + b + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

lemma lem_numerical_sum2 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    3 / (2 * ((a : ℚ) + 2)) + 1 / (2 * ((b : ℚ) + 2)) ≤
      1 / 2 + 1 / ((a : ℚ) + b + 3) := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  by_cases h1 : a ≤ b + 1
  · have h1' : (a : ℚ) ≤ b + 1 := by exact_mod_cast h1
    have hA : 3 / (2 * ((a : ℚ) + 2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hB : 1 / (2 * ((b : ℚ) + 2)) ≤ 1 / ((a : ℚ) + b + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  · have h2 : 3 ≤ a := by omega
    have h2' : (3 : ℚ) ≤ a := by exact_mod_cast h2
    have hA : 3 / (2 * ((a : ℚ) + 2)) ≤ 3 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hB : 1 / (2 * ((b : ℚ) + 2)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpos : (0 : ℚ) ≤ 1 / ((a : ℚ) + b + 3) := by positivity
    linarith

lemma three_active_concavity (u1 u2 u3 : ℕ) (h1 : 2 ≤ u1) (h2 : 2 ≤ u2) (h3 : 2 ≤ u3) :
    (2 : ℚ) - 2 / ((u1 : ℚ) + u2 + u3 - 2) ≤
      (u1 : ℚ) / (u1 + 2) + (u2 : ℚ) / (u2 + 2) + (u3 : ℚ) / (u3 + 2) := by
  have h1' : (2 : ℚ) ≤ u1 := by exact_mod_cast h1
  have h2' : (2 : ℚ) ≤ u2 := by exact_mod_cast h2
  have h3' : (2 : ℚ) ≤ u3 := by exact_mod_cast h3
  have hx : (0 : ℚ) ≤ (u1 : ℚ) - 2 := by linarith
  have hy : (0 : ℚ) ≤ (u2 : ℚ) - 2 := by linarith
  have hz : (0 : ℚ) ≤ (u3 : ℚ) - 2 := by linarith
  set x : ℚ := (u1 : ℚ) - 2
  set y : ℚ := (u2 : ℚ) - 2
  set z : ℚ := (u3 : ℚ) - 2
  have hu1 : (u1 : ℚ) = x + 2 := by ring
  have hu2 : (u2 : ℚ) = y + 2 := by ring
  have hu3 : (u3 : ℚ) = z + 2 := by ring
  rw [hu1, hu2, hu3]
  have hstep : ∀ p q : ℚ, 0 ≤ p → 0 ≤ q →
      1 / (p + 4) + 1 / (q + 4) ≤ 1 / 4 + 1 / (p + q + 4) := by
    intro p q hp hq
    have hd1 : (0 : ℚ) < p + 4 := by linarith
    have hd2 : (0 : ℚ) < q + 4 := by linarith
    have hd3 : (0 : ℚ) < p + q + 4 := by linarith
    have heq : 1 / 4 + 1 / (p + q + 4) - (1 / (p + 4) + 1 / (q + 4)) =
        p * q * (p + q + 8) / (4 * (p + 4) * (q + 4) * (p + q + 4)) := by
      field_simp; ring
    have hnn : 0 ≤ p * q * (p + q + 8) / (4 * (p + 4) * (q + 4) * (p + q + 4)) := by
      positivity
    linarith
  have s1 := hstep x y hx hy
  have s2 := hstep (x + y) z (by linarith) hz
  have r1 : (x + 2) / (x + 2 + 2) = 1 - 2 / (x + 4) := by
    have : x + 4 ≠ 0 := by linarith
    field_simp; ring
  have r2 : (y + 2) / (y + 2 + 2) = 1 - 2 / (y + 4) := by
    have : y + 4 ≠ 0 := by linarith
    field_simp; ring
  have r3 : (z + 2) / (z + 2 + 2) = 1 - 2 / (z + 4) := by
    have : z + 4 ≠ 0 := by linarith
    field_simp; ring
  have r4 : x + 2 + (y + 2) + (z + 2) - 2 = x + y + z + 4 := by ring
  rw [r1, r2, r3, r4]
  have s3 : 1 / (x + 4) + 1 / (y + 4) + 1 / (z + 4) ≤ 1 / 2 + 1 / (x + y + z + 4) := by linarith
  have : 2 / (x + 4) = 2 * (1 / (x + 4)) := by ring
  have : 2 / (y + 4) = 2 * (1 / (y + 4)) := by ring
  have : 2 / (z + 4) = 2 * (1 / (z + 4)) := by ring
  have : 2 / (x + y + z + 4) = 2 * (1 / (x + y + z + 4)) := by ring
  linarith

lemma eq_one_pair_baseline (a b u v : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : u ≤ 2) (hv : v ≤ 2) :
    (1 : ℚ) ≤ P a b + 1 / ((a : ℚ) + u + 1) + 1 / ((b : ℚ) + v + 1) := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hu' : (u : ℚ) ≤ 2 := by exact_mod_cast hu
  have hv' : (v : ℚ) ≤ 2 := by exact_mod_cast hv
  have hP : P a b = 1 - 1 / (2 * ((a : ℚ) + 1)) - 1 / (2 * ((b : ℚ) + 1)) +
      ((a : ℚ) - b) ^ 2 / (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1)) := by
    unfold P; field_simp; ring
  have hA : 1 / (2 * ((a : ℚ) + 1)) ≤ 1 / ((a : ℚ) + u + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hB : 1 / (2 * ((b : ℚ) + 1)) ≤ 1 / ((b : ℚ) + v + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsq : (0 : ℚ) ≤ ((a : ℚ) - b) ^ 2 / (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1)) := by
    positivity
  linarith

lemma eq_integer_identity (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (2 : ℚ) - 1 / (x : ℚ) ≤ ((x : ℚ) + 1) / y + ((y : ℚ) - 2) / x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have hnn : (0 : ℚ) ≤ ((y : ℚ) - x) * ((y : ℚ) - x - 1) := by
    have h : (0 : ℤ) ≤ ((y : ℤ) - x - 1) * (((y : ℤ) - x - 1) + 1) := int_mul_succ_nonneg _
    have h' : (0 : ℤ) ≤ ((y : ℤ) - x) * ((y : ℤ) - x - 1) := by linarith
    exact_mod_cast h'
  have heq : ((x : ℚ) + 1) / y + ((y : ℚ) - 2) / x - (2 - 1 / (x : ℚ)) =
      ((y : ℚ) - x) * ((y : ℚ) - x - 1) / ((x : ℚ) * y) := by
    field_simp; ring
  have hdiv : 0 ≤ ((y : ℚ) - x) * ((y : ℚ) - x - 1) / ((x : ℚ) * y) :=
    div_nonneg hnn (by positivity)
  linarith

lemma eq_switch_groups (a b m n : ℕ) :
    3 / (2 * ((a : ℚ) + m + 1)) + 3 / (2 * ((b : ℚ) + n + 1)) +
      ((a : ℚ) - 1) / (2 * ((b : ℚ) + 1)) + ((b : ℚ) - 1) / (2 * ((a : ℚ) + 1)) =
    1 + ((a : ℚ) - b) ^ 2 / (2 * ((a : ℚ) + 1) * ((b : ℚ) + 1)) +
      fT m ((a : ℚ) + 1) + fT n ((b : ℚ) + 1) := by
  unfold fT
  have h1 : ((a : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((b : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ((a : ℚ) + m + 1) ≠ 0 := by positivity
  have h4 : ((b : ℚ) + n + 1) ≠ 0 := by positivity
  have h5 : ((a : ℚ) + 1 + m) ≠ 0 := by positivity
  have h6 : ((b : ℚ) + 1 + n) ≠ 0 := by positivity
  field_simp
  ring

lemma fT_one_nonneg (x : ℚ) (hx : 2 ≤ x) : 0 ≤ fT 1 x := by
  unfold fT
  have heq : 3 / (2 * (x + (1 : ℕ))) - 1 / x = (x - 2) / (2 * x * (x + 1)) := by
    push_cast; field_simp; ring
  rw [heq]
  exact div_nonneg (by linarith) (by positivity)

lemma fT_two_ge (x : ℚ) (hx : 2 ≤ x) : -(1 / 8 : ℚ) ≤ fT 2 x := by
  unfold fT
  have heq : 3 / (2 * (x + (2 : ℕ))) - 1 / x + 1 / 8 =
      (x - 2) * (x + 8) / (8 * x * (x + 2)) := by
    push_cast; field_simp; ring
  have hnn : 0 ≤ (x - 2) * (x + 8) / (8 * x * (x + 2)) :=
    div_nonneg (by nlinarith) (by positivity)
  linarith

lemma isolate_empty_part_gain (k : ℕ) (hk : 2 ≤ k) :
    (k : ℚ) / 6 ≤ (k : ℚ) / 2 + 1 / ((k : ℚ) + 1) - 1 := by
  have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have heq : (k : ℚ) / 2 + 1 / ((k : ℚ) + 1) - 1 - (k : ℚ) / 6 =
      (k : ℚ) * ((k : ℚ) - 2) / (3 * ((k : ℚ) + 1)) := by
    field_simp; ring
  have hnn : 0 ≤ (k : ℚ) * ((k : ℚ) - 2) / (3 * ((k : ℚ) + 1)) :=
    div_nonneg (by nlinarith) (by positivity)
  linarith

lemma outer_part_loss_bound (c k : ℕ) (hc : 1 ≤ c) :
    1 / ((c : ℚ) + 1) - 1 / ((c : ℚ) + k + 1) ≤ 1 / 2 - 1 / ((k : ℚ) + 2) := by
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have heq : (1 / 2 - 1 / ((k : ℚ) + 2)) - (1 / ((c : ℚ) + 1) - 1 / ((c : ℚ) + k + 1)) =
      (k : ℚ) * ((c : ℚ) - 1) * ((c : ℚ) + (k : ℚ) + 3) /
        (2 * ((k : ℚ) + 2) * ((c : ℚ) + 1) * ((c : ℚ) + k + 1)) := by
    field_simp; ring
  have hnn : 0 ≤ (k : ℚ) * ((c : ℚ) - 1) * ((c : ℚ) + (k : ℚ) + 3) /
      (2 * ((k : ℚ) + 2) * ((c : ℚ) + 1) * ((c : ℚ) + k + 1)) := by
    apply div_nonneg
    · have : 0 ≤ (c : ℚ) - 1 := by linarith
      positivity
    · positivity
  linarith

/- Section 2: Abstract Tripartite Graphs and Exact Tagged Graphs -/

/-- The unique third index in `Fin 3` distinct from `i` and `j`. -/
def otherIdx (i j : Fin 3) : Fin 3 := -(i + j)

lemma otherIdx_ne_left {i j : Fin 3} (h : i ≠ j) : otherIdx i j ≠ i := by
  revert h; fin_cases i <;> fin_cases j <;> decide

lemma otherIdx_ne_right {i j : Fin 3} (h : i ≠ j) : otherIdx i j ≠ j := by
  revert h; fin_cases i <;> fin_cases j <;> decide

lemma otherIdx_comm (i j : Fin 3) : otherIdx i j = otherIdx j i := by
  simp [otherIdx, add_comm]

lemma otherIdx_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    otherIdx i j = k := by
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

lemma fin3_eq_or_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    j = k ∨ otherIdx i j = k := by
  revert hij hik; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

lemma fin3_trichotomy (i j k : Fin 3) (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k)
    (x : Fin 3) : x = i ∨ x = j ∨ x = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all

structure TriGraph (V : Type*) [DecidableEq V] where
  parts : Fin 3 → Finset V
  adj : Fin 3 × V → Fin 3 × V → Prop
  decAdj : DecidableRel adj := by infer_instance
  adj_symm : ∀ u v, adj u v → adj v u
  adj_mem : ∀ u v, adj u v → u.2 ∈ parts u.1 ∧ v.2 ∈ parts v.1
  adj_part_ne : ∀ u v, adj u v → u.1 ≠ v.1

attribute [instance] TriGraph.decAdj

namespace TriGraph

variable {V : Type*} [DecidableEq V]

def verts (K : TriGraph V) : Finset (Fin 3 × V) :=
  Finset.univ.biUnion fun i => (K.parts i).image (i, ·)

@[simp]
lemma mem_verts (K : TriGraph V) (u : Fin 3 × V) :
    u ∈ K.verts ↔ u.2 ∈ K.parts u.1 := by
  rcases u with ⟨i, x⟩
  simp [verts]

def nbrs (K : TriGraph V) (u : Fin 3 × V) : Finset (Fin 3 × V) :=
  K.verts.filter (K.adj u)

@[simp]
lemma mem_nbrs (K : TriGraph V) (u v : Fin 3 × V) :
    v ∈ K.nbrs u ↔ K.adj u v := by
  simp only [nbrs, mem_filter, mem_verts, and_iff_right_iff_imp]
  intro h
  exact (K.adj_mem u v h).2

def deg (K : TriGraph V) (u : Fin 3 × V) : ℕ :=
  (K.nbrs u).card

def Phi (K : TriGraph V) : ℚ :=
  (∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) +
  (1 / 2 : ℚ) * ∑ u ∈ K.verts, (1 : ℚ) / (K.deg u + 1)

def isIsolate (K : TriGraph V) (u : Fin 3 × V) : Prop :=
  u ∈ K.verts ∧ K.deg u = 0

def isSwitch (K : TriGraph V) (u : Fin 3 × V) : Prop :=
  u ∈ K.verts ∧ ∃ v ∈ K.nbrs u, ∃ w ∈ K.nbrs u, v.1 ≠ w.1

def isOrdTo (K : TriGraph V) (i j : Fin 3) (x : V) : Prop :=
  i ≠ j ∧ x ∈ K.parts i ∧ (K.nbrs (i, x)).Nonempty ∧ ∀ w ∈ K.nbrs (i, x), w.1 = j

def isOrdinary (K : TriGraph V) (u : Fin 3 × V) : Prop :=
  u ∈ K.verts ∧ K.deg u ≠ 0 ∧ ¬ K.isSwitch u

instance (K : TriGraph V) : DecidablePred K.isIsolate := fun u =>
  inferInstanceAs (Decidable (u ∈ K.verts ∧ K.deg u = 0))

instance (K : TriGraph V) : DecidablePred K.isSwitch := fun u =>
  inferInstanceAs (Decidable (u ∈ K.verts ∧ ∃ v ∈ K.nbrs u, ∃ w ∈ K.nbrs u, v.1 ≠ w.1))

instance (K : TriGraph V) (i j : Fin 3) : DecidablePred (K.isOrdTo i j) := fun x =>
  inferInstanceAs (Decidable (i ≠ j ∧ x ∈ K.parts i ∧ (K.nbrs (i, x)).Nonempty ∧
    ∀ w ∈ K.nbrs (i, x), w.1 = j))

instance (K : TriGraph V) : DecidablePred K.isOrdinary := fun u =>
  inferInstanceAs (Decidable (u ∈ K.verts ∧ K.deg u ≠ 0 ∧ ¬ K.isSwitch u))

def isolates (K : TriGraph V) (i : Fin 3) : Finset V :=
  (K.parts i).filter fun x => K.deg (i, x) = 0

def switches (K : TriGraph V) (i : Fin 3) : Finset V :=
  (K.parts i).filter fun x => K.isSwitch (i, x)

def ordClass (K : TriGraph V) (i j : Fin 3) : Finset V :=
  (K.parts i).filter fun x => K.isOrdTo i j x

@[simp]
lemma mem_isolates (K : TriGraph V) (i : Fin 3) (x : V) :
    x ∈ K.isolates i ↔ x ∈ K.parts i ∧ K.deg (i, x) = 0 :=
  Finset.mem_filter

@[simp]
lemma mem_switches (K : TriGraph V) (i : Fin 3) (x : V) :
    x ∈ K.switches i ↔ x ∈ K.parts i ∧ K.isSwitch (i, x) :=
  Finset.mem_filter

@[simp]
lemma mem_ordClass (K : TriGraph V) (i j : Fin 3) (x : V) :
    x ∈ K.ordClass i j ↔ x ∈ K.parts i ∧ K.isOrdTo i j x :=
  Finset.mem_filter

def isActive (K : TriGraph V) (i j : Fin 3) : Prop :=
  i ≠ j ∧ (K.ordClass i j).Nonempty ∧ (K.ordClass j i).Nonempty

instance (K : TriGraph V) (i j : Fin 3) : Decidable (K.isActive i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ (K.ordClass i j).Nonempty ∧ (K.ordClass j i).Nonempty))

def NoIsolates (K : TriGraph V) : Prop :=
  ∀ u ∈ K.verts, K.deg u ≠ 0

def NoSwitches (K : TriGraph V) : Prop :=
  ∀ u ∈ K.verts, ¬ K.isSwitch u

/-- Axiomatization of Zhang's "exact tagged graph" properties from Section 2. -/
structure IsExact (K : TriGraph V) : Prop where
  adj_label_ne : ∀ u v, K.adj u v → u.2 ≠ v.2
  switch_targets : ∀ u v w, K.adj u v → K.adj u w → v.1 ≠ w.1 →
    v.2 = w.2 ∧ ∀ z, K.adj u z → z.2 = v.2
  label_inter : ∀ (i j k : Fin 3) (x y z : V),
    i ≠ j → i ≠ k → j ≠ k →
    K.adj (i, x) (j, y) → K.adj (i, x) (k, y) →
    z ∈ K.parts j → z ∈ K.parts k → z = x ∨ z = y
  cross_symm : ∀ (i j : Fin 3) (r s : V),
    r ∈ K.parts i → s ∈ K.parts j → s ∈ K.parts i → r ∈ K.parts j →
    (K.adj (i, r) (j, s) ↔ K.adj (i, s) (j, r))

/-- Induced subgraph obtained by deleting a set of tagged vertices `S`. -/
def delete (K : TriGraph V) (S : Finset (Fin 3 × V)) : TriGraph V where
  parts i := (K.parts i).filter fun x => (i, x) ∉ S
  adj u v := K.adj u v ∧ u ∉ S ∧ v ∉ S
  decAdj := fun u v => inferInstanceAs (Decidable (K.adj u v ∧ u ∉ S ∧ v ∉ S))
  adj_symm u v h := ⟨K.adj_symm u v h.1, h.2.2, h.2.1⟩
  adj_mem u v h := by
    have hm := K.adj_mem u v h.1
    exact ⟨mem_filter.2 ⟨hm.1, h.2.1⟩, mem_filter.2 ⟨hm.2, h.2.2⟩⟩
  adj_part_ne u v h := K.adj_part_ne u v h.1

lemma delete_isExact {K : TriGraph V} (hK : K.IsExact) (S : Finset (Fin 3 × V)) :
    (K.delete S).IsExact where
  adj_label_ne u v h := hK.adj_label_ne u v h.1
  switch_targets u v w hv hw hne := by
    obtain ⟨h1, h2⟩ := hK.switch_targets u v w hv.1 hw.1 hne
    exact ⟨h1, fun z hz => h2 z hz.1⟩
  label_inter i j k x y z hij hik hjk h1 h2 hzj hzk :=
    hK.label_inter i j k x y z hij hik hjk h1.1 h2.1
      (mem_filter.1 hzj).1 (mem_filter.1 hzk).1
  cross_symm i j r s hri hsj hsi hrj := by
    have hri' := mem_filter.1 hri
    have hsj' := mem_filter.1 hsj
    have hsi' := mem_filter.1 hsi
    have hrj' := mem_filter.1 hrj
    simp only [delete, hri'.2, hsj'.2, hsi'.2, hrj'.2, and_true, not_false_eq_true]
    exact hK.cross_symm i j r s hri'.1 hsj'.1 hsi'.1 hrj'.1

/-- Permuting the 3 parts by `σ : Equiv.Perm (Fin 3)`. -/
def permute (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) : TriGraph V where
  parts i := K.parts (σ i)
  adj u v := K.adj (σ u.1, u.2) (σ v.1, v.2)
  decAdj := fun u v => K.decAdj (σ u.1, u.2) (σ v.1, v.2)
  adj_symm u v h := K.adj_symm _ _ h
  adj_mem u v h := K.adj_mem _ _ h
  adj_part_ne u v h := fun heq => K.adj_part_ne _ _ h (by rw [heq])

lemma permute_isExact {K : TriGraph V} (hK : K.IsExact) (σ : Equiv.Perm (Fin 3)) :
    (K.permute σ).IsExact where
  adj_label_ne u v h := hK.adj_label_ne (σ u.1, u.2) (σ v.1, v.2) h
  switch_targets u v w hv hw hne := by
    have hne' : σ v.1 ≠ σ w.1 := fun h => hne (σ.injective h)
    obtain ⟨h1, h2⟩ := hK.switch_targets (σ u.1, u.2) (σ v.1, v.2) (σ w.1, w.2) hv hw hne'
    exact ⟨h1, fun z hz => h2 (σ z.1, z.2) hz⟩
  label_inter i j k x y z hij hik hjk h1 h2 hzj hzk :=
    hK.label_inter (σ i) (σ j) (σ k) x y z
      (fun h => hij (σ.injective h))
      (fun h => hik (σ.injective h))
      (fun h => hjk (σ.injective h))
      h1 h2 hzj hzk
  cross_symm i j r s hri hsj hsi hrj :=
    hK.cross_symm (σ i) (σ j) r s hri hsj hsi hrj

lemma permute_deg (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) (u : Fin 3 × V) :
    (K.permute σ).deg u = K.deg (σ u.1, u.2) := by
  unfold deg
  refine Finset.card_bij (fun w _ => (σ w.1, w.2)) ?_ ?_ ?_
  · intro w hw
    rw [mem_nbrs] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ.injective h.1) h.2
  · intro w hw
    refine ⟨(σ.symm w.1, w.2), ?_, ?_⟩
    · rw [mem_nbrs] at hw ⊢
      simpa [permute] using hw
    · simp

lemma permute_Phi (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) :
    (K.permute σ).Phi = K.Phi := by
  unfold Phi
  congr 1
  · exact Equiv.sum_comp σ (fun i => (1 : ℚ) / ((K.parts i).card + 1))
  · congr 1
    refine Finset.sum_bij (fun u _ => (σ u.1, u.2)) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_verts] at hu ⊢
      exact hu
    · intro u1 _ u2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (σ.injective h.1) h.2
    · intro u hu
      refine ⟨(σ.symm u.1, u.2), ?_, ?_⟩
      · rw [mem_verts] at hu ⊢
        simpa [permute] using hu
      · simp
    · intro u _
      rw [permute_deg]

lemma permute_isSwitch (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) (u : Fin 3 × V) :
    (K.permute σ).isSwitch u ↔ K.isSwitch (σ u.1, u.2) := by
  simp only [isSwitch, mem_verts, mem_nbrs]
  constructor
  · rintro ⟨hu, v, hv, w, hw, hne⟩
    exact ⟨hu, (σ v.1, v.2), hv, (σ w.1, w.2), hw, fun h => hne (σ.injective h)⟩
  · rintro ⟨hu, v, hv, w, hw, hne⟩
    refine ⟨hu, (σ.symm v.1, v.2), ?_, (σ.symm w.1, w.2), ?_, ?_⟩
    · simpa [permute] using hv
    · simpa [permute] using hw
    · intro h; exact hne (by simpa using congrArg σ h)

lemma permute_switches (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (K.permute σ).switches i = K.switches (σ i) := by
  ext x
  simp only [switches, mem_filter]
  rw [permute_isSwitch]
  rfl

lemma permute_ordClass (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (K.permute σ).ordClass i j = K.ordClass (σ i) (σ j) := by
  ext x
  simp only [mem_ordClass, isOrdTo, Finset.Nonempty, mem_nbrs]
  change (x ∈ K.parts (σ i) ∧ i ≠ j ∧ x ∈ K.parts (σ i) ∧
    (∃ w : Fin 3 × V, K.adj (σ i, x) (σ w.1, w.2)) ∧
    ∀ w : Fin 3 × V, K.adj (σ i, x) (σ w.1, w.2) → w.1 = j) ↔
    (x ∈ K.parts (σ i) ∧ σ i ≠ σ j ∧ x ∈ K.parts (σ i) ∧
    (∃ w : Fin 3 × V, K.adj (σ i, x) w) ∧
    ∀ w : Fin 3 × V, K.adj (σ i, x) w → w.1 = σ j)
  constructor
  · rintro ⟨hx, hij, _, ⟨w, hw⟩, hall⟩
    refine ⟨hx, fun h => hij (σ.injective h), hx, ⟨(σ w.1, w.2), hw⟩, ?_⟩
    intro z hz
    have := hall (σ.symm z.1, z.2) (by simpa using hz)
    simpa using congrArg σ this
  · rintro ⟨hx, hij, _, ⟨w, hw⟩, hall⟩
    refine ⟨hx, fun h => hij (by rw [h]), hx, ⟨(σ.symm w.1, w.2), by simpa using hw⟩, ?_⟩
    intro z hz
    have := hall (σ z.1, z.2) hz
    exact σ.injective this

lemma permute_isActive (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (K.permute σ).isActive i j ↔ K.isActive (σ i) (σ j) := by
  simp only [isActive, permute_ordClass]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (σ.injective h), h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (by rw [h]), h2, h3⟩⟩

lemma permute_noIsolates (K : TriGraph V) (σ : Equiv.Perm (Fin 3)) :
    (K.permute σ).NoIsolates ↔ K.NoIsolates := by
  constructor
  · intro h u hu
    have := h (σ.symm u.1, u.2) (by rw [mem_verts] at hu ⊢; simpa [permute] using hu)
    rwa [permute_deg, σ.apply_symm_apply] at this
  · intro h u hu
    rw [permute_deg]
    exact h (σ u.1, u.2) (by rw [mem_verts] at hu ⊢; exact hu)

lemma sum_verts_eq_sum_parts (K : TriGraph V) (f : Fin 3 × V → ℚ) :
    ∑ u ∈ K.verts, f u = ∑ i : Fin 3, ∑ x ∈ K.parts i, f (i, x) := by
  unfold verts
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact (Prod.mk.inj hab).2
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [mem_image] at hui huj
    obtain ⟨_, _, rfl⟩ := hui
    obtain ⟨_, _, h⟩ := huj
    exact hij (Prod.mk.inj h).1.symm

lemma part_partition_noIsolates (K : TriGraph V) (hni : K.NoIsolates)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    K.parts i = K.switches i ∪ K.ordClass i j ∪ K.ordClass i k := by
  ext x
  simp only [mem_union, mem_switches, mem_ordClass, isOrdTo]
  constructor
  · intro hx
    by_cases hsw : K.isSwitch (i, x)
    · exact Or.inl (Or.inl ⟨hx, hsw⟩)
    · have hdeg : K.deg (i, x) ≠ 0 := hni (i, x) (by simpa using hx)
      have hne : (K.nbrs (i, x)).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hdeg)
      obtain ⟨w0, hw0⟩ := hne
      have hw0_ne : w0.1 ≠ i := (K.adj_part_ne _ _ ((mem_nbrs K _ _).1 hw0)).symm
      have hall : ∀ w ∈ K.nbrs (i, x), w.1 = w0.1 := by
        intro w hw
        by_contra hneq
        exact hsw ⟨by simpa using hx, w, hw, w0, hw0, hneq⟩
      rcases fin3_trichotomy i j k hjk hij hik w0.1 with h0 | h0 | h0
      · exact absurd h0 hw0_ne
      · refine Or.inl (Or.inr ⟨hx, hij, hx, ⟨w0, hw0⟩, fun w hw => (hall w hw).trans h0⟩)
      · refine Or.inr ⟨hx, hik, hx, ⟨w0, hw0⟩, fun w hw => (hall w hw).trans h0⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

lemma disjoint_switches_ordClass (K : TriGraph V) (i j : Fin 3) :
    Disjoint (K.switches i) (K.ordClass i j) := by
  rw [Finset.disjoint_left]
  intro x hsw hord
  simp only [mem_switches, mem_ordClass, isOrdTo, isSwitch] at hsw hord
  obtain ⟨_, _, v, hv, w, hw, hvw⟩ := hsw
  exact hvw ((hord.2.2.2.2 v hv).trans (hord.2.2.2.2 w hw).symm)

lemma disjoint_ordClass (K : TriGraph V) (i j k : Fin 3) (hjk : j ≠ k) :
    Disjoint (K.ordClass i j) (K.ordClass i k) := by
  rw [Finset.disjoint_left]
  intro x hj hk
  simp only [mem_ordClass, isOrdTo] at hj hk
  obtain ⟨w, hw⟩ := hj.2.2.2.1
  exact hjk ((hj.2.2.2.2 w hw).symm.trans (hk.2.2.2.2 w hw))

lemma card_part_noIsolates (K : TriGraph V) (hni : K.NoIsolates)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (K.parts i).card = (K.switches i).card + (K.ordClass i j).card + (K.ordClass i k).card := by
  rw [part_partition_noIsolates K hni i j k hij hik hjk]
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · exact disjoint_switches_ordClass K i j
  · exact Finset.disjoint_union_left.2
      ⟨disjoint_switches_ordClass K i k, disjoint_ordClass K i j k hjk⟩

lemma sum_part_noIsolates (K : TriGraph V) (hni : K.NoIsolates)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : V → ℚ) :
    ∑ x ∈ K.parts i, f x =
      (∑ x ∈ K.switches i, f x) + (∑ x ∈ K.ordClass i j, f x) + (∑ x ∈ K.ordClass i k, f x) := by
  rw [part_partition_noIsolates K hni i j k hij hik hjk]
  rw [sum_union, sum_union]
  · exact disjoint_switches_ordClass K i j
  · exact Finset.disjoint_union_left.2
      ⟨disjoint_switches_ordClass K i k, disjoint_ordClass K i j k hjk⟩

lemma nbr_of_ordClass_mem (K : TriGraph V) {i j : Fin 3} {x : V}
    (hx : x ∈ K.ordClass i j) {w : Fin 3 × V} (hw : w ∈ K.nbrs (i, x)) :
    w.1 = j ∧ (w.2 ∈ K.switches j ∨ w.2 ∈ K.ordClass j i) := by
  have hx' := (mem_filter.1 hx).2
  have hw1 : w.1 = j := hx'.2.2.2 w hw
  have hw_adj : K.adj (i, x) w := (mem_nbrs K _ _).1 hw
  have hw_mem : w.2 ∈ K.parts j := by
    have := (K.adj_mem _ _ hw_adj).2
    rwa [hw1] at this
  refine ⟨hw1, ?_⟩
  by_cases hsw : K.isSwitch (j, w.2)
  · exact Or.inl (mem_filter.2 ⟨hw_mem, hsw⟩)
  · right
    refine mem_filter.2 ⟨hw_mem, hx'.1.symm, hw_mem, ⟨(i, x), ?_⟩, ?_⟩
    · rw [mem_nbrs]
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rw [this]
      exact K.adj_symm _ _ hw_adj
    · intro z hz
      by_contra hzi
      apply hsw
      refine ⟨by simpa using hw_mem, z, hz, (i, x), ?_, hzi⟩
      rw [mem_nbrs]
      have : (j, w.2) = w := Prod.ext hw1.symm rfl
      rw [this]
      exact K.adj_symm _ _ hw_adj

def swDeg (K : TriGraph V) (u : Fin 3 × V) : ℕ :=
  ((K.nbrs u).filter K.isSwitch).card

lemma ordClass_deg_le (K : TriGraph V) {i j : Fin 3} {x : V} (hx : x ∈ K.ordClass i j) :
    K.deg (i, x) ≤ (K.ordClass j i).card + K.swDeg (i, x) := by
  unfold deg swDeg
  have hsub : K.nbrs (i, x) ⊆
      ((K.ordClass j i).image (j, ·)) ∪ ((K.nbrs (i, x)).filter K.isSwitch) := by
    intro w hw
    obtain ⟨hw1, hmem⟩ := nbr_of_ordClass_mem K hx hw
    rcases hmem with hsw | hord
    · refine mem_union_right _ (mem_filter.2 ⟨hw, ?_⟩)
      have hsw' := (mem_filter.1 hsw).2
      rwa [show (j, w.2) = w from Prod.ext hw1.symm rfl] at hsw'
    · refine mem_union_left _ (mem_image.2 ⟨w.2, hord, Prod.ext hw1.symm rfl⟩)
  calc (K.nbrs (i, x)).card
      ≤ (((K.ordClass j i).image (j, ·)) ∪ ((K.nbrs (i, x)).filter K.isSwitch)).card :=
        card_le_card hsub
    _ ≤ ((K.ordClass j i).image (j, ·)).card + ((K.nbrs (i, x)).filter K.isSwitch).card :=
        card_union_le _ _
    _ ≤ (K.ordClass j i).card + ((K.nbrs (i, x)).filter K.isSwitch).card := by
        gcongr
        exact card_image_le

lemma ordClass_deg_eq_swDeg_of_empty (K : TriGraph V) {i j : Fin 3} {x : V}
    (hx : x ∈ K.ordClass i j) (hempty : K.ordClass j i = ∅) :
    K.deg (i, x) = K.swDeg (i, x) := by
  unfold deg swDeg
  congr 1
  ext w
  rw [mem_filter, iff_self_and]
  intro hw
  obtain ⟨hw1, hmem⟩ := nbr_of_ordClass_mem K hx hw
  rcases hmem with hsw | hord
  · have hsw' := (mem_filter.1 hsw).2
    rwa [show (j, w.2) = w from Prod.ext hw1.symm rfl] at hsw'
  · rw [hempty] at hord
    exact absurd hord (notMem_empty _)

/- Deleting isolated vertices: exact formula for `Phi` change (Lemma `lem:isolates-leaves` for isolates) -/

def allIsolates (K : TriGraph V) : Finset (Fin 3 × V) :=
  K.verts.filter fun u => K.deg u = 0

lemma delete_allIsolates_noIsolates (K : TriGraph V) :
    (K.delete K.allIsolates).NoIsolates := by
  intro u hu
  rw [mem_verts] at hu
  have hu' := mem_filter.1 hu
  have hu_v : u ∈ K.verts := (mem_verts K u).2 hu'.1
  have hu_pos : K.deg u ≠ 0 := by
    intro h0
    exact hu'.2 (mem_filter.2 ⟨hu_v, h0⟩)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu_pos)
  have hw_adj : K.adj u w := (mem_nbrs K u w).1 hw
  have hw_v : w ∈ K.verts := (mem_verts K w).2 (K.adj_mem u w hw_adj).2
  have hw_ni : w ∉ K.allIsolates := by
    intro hwi
    have hdeg0 : K.deg w = 0 := (mem_filter.1 hwi).2
    have : u ∈ K.nbrs w := (mem_nbrs K w u).2 (K.adj_symm u w hw_adj)
    have hpos : 0 < K.deg w := Finset.card_pos.2 ⟨u, this⟩
    omega
  have hw_in : w ∈ (K.delete K.allIsolates).nbrs u := by
    rw [mem_nbrs]
    exact ⟨hw_adj, hu'.2, hw_ni⟩
  exact ne_of_gt (Finset.card_pos.2 ⟨w, hw_in⟩)

lemma delete_allIsolates_deg (K : TriGraph V) {u : Fin 3 × V}
    (hu : u ∈ (K.delete K.allIsolates).verts) :
    (K.delete K.allIsolates).deg u = K.deg u := by
  unfold deg
  congr 1
  ext w
  simp only [mem_nbrs, delete]
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, ?_⟩
    · rw [mem_verts] at hu
      exact (mem_filter.1 hu).2
    · intro hwi
      have hdeg0 : K.deg w = 0 := (mem_filter.1 hwi).2
      have : 0 < K.deg w := Finset.card_pos.2 ⟨u, (mem_nbrs K w u).2 (K.adj_symm u w h)⟩
      omega

lemma delete_allIsolates_Phi_sub (K : TriGraph V) :
    K.Phi - (K.delete K.allIsolates).Phi =
      ∑ i : Fin 3,
        (((K.isolates i).card : ℚ) / 2 +
        ((1 : ℚ) / ((K.parts i).card + 1) - (1 : ℚ) / (((K.delete K.allIsolates).parts i).card + 1))) := by
  set K' := K.delete K.allIsolates
  have hpart_split : ∀ i : Fin 3,
      K.parts i = K'.parts i ∪ K.isolates i ∧ Disjoint (K'.parts i) (K.isolates i) := by
    intro i
    constructor
    · ext x
      simp only [mem_union, K', delete, isolates, allIsolates, mem_filter, mem_verts]
      constructor
      · intro hx
        by_cases h0 : K.deg (i, x) = 0
        · exact Or.inr ⟨hx, h0⟩
        · exact Or.inl ⟨hx, fun h => h0 h.2⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [K', delete, isolates, allIsolates, mem_filter, mem_verts] at h1 h2
      exact h1.2 ⟨h2.1, h2.2⟩
  unfold Phi
  rw [sum_verts_eq_sum_parts K, sum_verts_eq_sum_parts K']
  have hsum_v :
      (1 / 2 : ℚ) * (∑ i : Fin 3, ∑ x ∈ K.parts i, (1 : ℚ) / (K.deg (i, x) + 1)) -
      (1 / 2 : ℚ) * (∑ i : Fin 3, ∑ x ∈ K'.parts i, (1 : ℚ) / (K'.deg (i, x) + 1)) =
      ∑ i : Fin 3, ((K.isolates i).card : ℚ) / 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hu, hd⟩ := hpart_split i
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd]
    have heq1 : ∑ x ∈ K'.parts i, (1 : ℚ) / (K.deg (i, x) + 1) =
        ∑ x ∈ K'.parts i, (1 : ℚ) / (K'.deg (i, x) + 1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [delete_allIsolates_deg K (by rw [mem_verts]; exact hx)]
    have heq2 : ∑ x ∈ K.isolates i, (1 : ℚ) / (K.deg (i, x) + 1) =
        ((K.isolates i).card : ℚ) := by
      have : ∀ x ∈ K.isolates i, (1 : ℚ) / (K.deg (i, x) + 1) = 1 := by
        intro x hx
        have h0 : K.deg (i, x) = 0 := (mem_filter.1 hx).2
        simp [h0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq1, heq2]
    ring
  have hsum_p :
      (∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) -
      (∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1)) =
      ∑ i : Fin 3, ((1 : ℚ) / ((K.parts i).card + 1) - (1 : ℚ) / ((K'.parts i).card + 1)) := by
    rw [Finset.sum_sub_distrib]
  calc ((∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) +
        (1 / 2 : ℚ) * ∑ i : Fin 3, ∑ x ∈ K.parts i, (1 : ℚ) / (K.deg (i, x) + 1)) -
       ((∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1)) +
        (1 / 2 : ℚ) * ∑ i : Fin 3, ∑ x ∈ K'.parts i, (1 : ℚ) / (K'.deg (i, x) + 1))
      = ((∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) -
         (∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1))) +
        ((1 / 2 : ℚ) * (∑ i : Fin 3, ∑ x ∈ K.parts i, (1 : ℚ) / (K.deg (i, x) + 1)) -
         (1 / 2 : ℚ) * (∑ i : Fin 3, ∑ x ∈ K'.parts i, (1 : ℚ) / (K'.deg (i, x) + 1))) := by
        ring
    _ = (∑ i : Fin 3, ((1 : ℚ) / ((K.parts i).card + 1) - (1 : ℚ) / ((K'.parts i).card + 1))) +
        (∑ i : Fin 3, ((K.isolates i).card : ℚ) / 2) := by
        rw [hsum_p, hsum_v]
    _ = ∑ i : Fin 3,
        (((K.isolates i).card : ℚ) / 2 +
        ((1 : ℚ) / ((K.parts i).card + 1) - (1 : ℚ) / ((K'.parts i).card + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring

lemma part_card_eq_delete_allIsolates_add (K : TriGraph V) (i : Fin 3) :
    (K.parts i).card = ((K.delete K.allIsolates).parts i).card + (K.isolates i).card := by
  have hu : K.parts i = (K.delete K.allIsolates).parts i ∪ K.isolates i := by
    ext x
    simp only [mem_union, delete, isolates, allIsolates, mem_filter, mem_verts]
    constructor
    · intro hx
      by_cases h0 : K.deg (i, x) = 0
      · exact Or.inr ⟨hx, h0⟩
      · exact Or.inl ⟨hx, fun h => h0 h.2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd : Disjoint ((K.delete K.allIsolates).parts i) (K.isolates i) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [delete, isolates, allIsolates, mem_filter, mem_verts] at h1 h2
    exact h1.2 ⟨h2.1, h2.2⟩
  rw [hu, card_union_of_disjoint hd]

lemma delete_allIsolates_Phi_le (K : TriGraph V) :
    (K.delete K.allIsolates).Phi ≤ K.Phi := by
  have hsub := delete_allIsolates_Phi_sub K
  have hnn : 0 ≤ ∑ i : Fin 3,
      (((K.isolates i).card : ℚ) / 2 +
      (1 / ((K.parts i).card + 1) - 1 / (((K.delete K.allIsolates).parts i).card + 1))) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [part_card_eq_delete_allIsolates_add K i]
    set h := ((K.delete K.allIsolates).parts i).card
    set k := (K.isolates i).card
    rcases eq_or_ne k 0 with hk0 | hk
    · simp [hk0]
    · have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have heq : (k : ℚ) / 2 + (1 / (((h + k : ℕ) : ℚ) + 1) - 1 / ((h : ℚ) + 1)) =
          (k : ℚ) * (((h : ℚ) + 1) * ((h : ℚ) + k + 1) - 2) /
            (2 * ((h : ℚ) + 1) * ((h : ℚ) + k + 1)) := by
        push_cast; field_simp; ring
      rw [heq]
      apply div_nonneg
      · have : (2 : ℚ) ≤ ((h : ℚ) + 1) * ((h : ℚ) + k + 1) := by nlinarith
        nlinarith
      · positivity
  linarith

lemma delete_allIsolates_Phi_add_third (K : TriGraph V)
    (hne : ∀ i : Fin 3, ((K.delete K.allIsolates).parts i).Nonempty) :
    (K.delete K.allIsolates).Phi + ((K.allIsolates).card : ℚ) / 3 ≤ K.Phi := by
  have hcard : (K.allIsolates).card = ∑ i : Fin 3, (K.isolates i).card := by
    have heq : K.allIsolates = Finset.univ.biUnion fun i => (K.isolates i).image (i, ·) := by
      ext ⟨i, x⟩
      simp [allIsolates, isolates, mem_verts]
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective]
      intro a b hab; exact (Prod.mk.inj hab).2
    · intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      exact hij (Prod.mk.inj h).1.symm
  have hsub := delete_allIsolates_Phi_sub K
  have hge : ∑ i : Fin 3, ((K.isolates i).card : ℚ) / 3 ≤
      ∑ i : Fin 3, (((K.isolates i).card : ℚ) / 2 +
      (1 / ((K.parts i).card + 1) - 1 / (((K.delete K.allIsolates).parts i).card + 1))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [part_card_eq_delete_allIsolates_add K i]
    set h := ((K.delete K.allIsolates).parts i).card
    set k := (K.isolates i).card
    have hh : (1 : ℚ) ≤ h := by exact_mod_cast Finset.card_pos.2 (hne i)
    rcases eq_or_ne k 0 with hk0 | hk
    · simp [hk0]
    · have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have heq : ((k : ℚ) / 2 + (1 / (((h + k : ℕ) : ℚ) + 1) - 1 / ((h : ℚ) + 1))) -
          (k : ℚ) / 3 =
          (k : ℚ) * (((h : ℚ) + 1) * ((h : ℚ) + k + 1) - 6) /
            (6 * ((h : ℚ) + 1) * ((h : ℚ) + k + 1)) := by
        push_cast; field_simp; ring
      have hnn : 0 ≤ (k : ℚ) * (((h : ℚ) + 1) * ((h : ℚ) + k + 1) - 6) /
          (6 * ((h : ℚ) + 1) * ((h : ℚ) + k + 1)) := by
        apply div_nonneg
        · have : (6 : ℚ) ≤ ((h : ℚ) + 1) * ((h : ℚ) + k + 1) := by nlinarith
          nlinarith
        · positivity
      linarith
  have hcast : ((K.allIsolates).card : ℚ) / 3 = ∑ i : Fin 3, ((K.isolates i).card : ℚ) / 3 := by
    rw [hcard, Nat.cast_sum, Finset.sum_div]
  linarith

/- Lemma `lem:isolates-leaves` for single leaf deletion -/

lemma delete_leaf_Phi_le (K : TriGraph V) {u v : Fin 3 × V}
    (hu : u ∈ K.verts) (hnbr : K.nbrs u = {v})
    (hh : 1 ≤ ((K.delete {u}).parts u.1).card)
    (hd : 1 ≤ (K.delete {u}).deg v) :
    (K.delete {u}).Phi ≤ K.Phi := by
  set K' := K.delete {u}
  have huv : K.adj u v := (mem_nbrs K u v).1 (by rw [hnbr]; exact mem_singleton_self v)
  have hne : u ≠ v := fun heq => K.adj_part_ne u v huv (by rw [heq])
  have hv_mem : v ∈ K.verts := (mem_verts K v).2 (K.adj_mem u v huv).2
  have hv_mem' : v ∈ K'.verts := by
    rw [mem_verts]; exact mem_filter.2 ⟨(mem_verts K v).1 hv_mem, by simp [hne.symm]⟩
  have hparts : ∀ i : Fin 3,
      (K.parts i).card = (K'.parts i).card + if i = u.1 then 1 else 0 := by
    intro i
    by_cases hi : i = u.1
    · subst hi
      simp only [↓reduceIte]
      have hsub : K'.parts u.1 = (K.parts u.1).erase u.2 := by
        ext x
        simp only [K', delete, mem_filter, mem_singleton, mem_erase]
        rcases u with ⟨ui, ux⟩
        simp [and_comm]
      rw [hsub, card_erase_add_one ((mem_verts K u).1 hu)]
    · simp only [hi, ↓reduceIte, add_zero]
      congr 1
      ext x
      simp only [K', delete, mem_filter, mem_singleton, iff_self_and]
      intro _ heq
      exact hi (congrArg Prod.fst heq)
  have hverts : K.verts = insert u K'.verts ∧ u ∉ K'.verts := by
    constructor
    · ext w
      simp only [mem_insert, mem_verts, K', delete, mem_filter, mem_singleton]
      constructor
      · intro hw
        by_cases heq : w = u
        · exact Or.inl heq
        · exact Or.inr ⟨hw, heq⟩
      · rintro (rfl | ⟨hw, _⟩)
        · exact (mem_verts K w).1 hu
        · exact hw
    · simp [K', delete]
  have hdeg_other : ∀ w ∈ K'.verts, w ≠ v → K'.deg w = K.deg w := by
    intro w hw hwv
    unfold deg
    congr 1
    ext z
    simp only [mem_nbrs, K', delete, mem_singleton]
    have hwu : w ≠ u := fun h => hverts.2 (h ▸ hw)
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, hwu, ?_⟩
      intro hzu
      subst hzu
      have : w ∈ K.nbrs z := (mem_nbrs K z w).2 (K.adj_symm w z h)
      rw [hnbr, mem_singleton] at this
      exact hwv this
  have hdeg_v : K.deg v = K'.deg v + 1 := by
    unfold deg
    have heq : K.nbrs v = insert u (K'.nbrs v) ∧ u ∉ K'.nbrs v := by
      constructor
      · ext z
        simp only [mem_insert, mem_nbrs, K', delete, mem_singleton]
        constructor
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · exact Or.inr ⟨hz, hne.symm, hzu⟩
        · rintro (rfl | ⟨hz, _⟩)
          · exact K.adj_symm z v huv
          · exact hz
      · simp [K', delete]
    rw [heq.1, card_insert_of_notMem heq.2]
  have hdeg_u : K.deg u = 1 := by unfold deg; rw [hnbr, card_singleton]
  have hdiff : K.Phi - K'.Phi =
      1 / 4 - (1 / (((K'.parts u.1).card : ℚ) + 1) - 1 / (((K'.parts u.1).card : ℚ) + 2)) -
      (1 / (2 * ((K'.deg v : ℚ) + 1)) - 1 / (2 * ((K'.deg v : ℚ) + 2))) := by
    unfold Phi
    have hp : (∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) -
        (∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1)) =
        1 / (((K'.parts u.1).card : ℚ) + 2) - 1 / (((K'.parts u.1).card : ℚ) + 1) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u.1]
      · have h1 := hparts u.1
        simp only [↓reduceIte] at h1
        rw [h1]; push_cast; ring
      · intro i _ hi
        have h1 := hparts i
        simp only [hi, ↓reduceIte, add_zero] at h1
        rw [h1]; ring
      · intro h; exact absurd (mem_univ _) h
    have hv : (1 / 2 : ℚ) * (∑ w ∈ K.verts, (1 : ℚ) / (K.deg w + 1)) -
        (1 / 2 : ℚ) * (∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1)) =
        1 / 4 + (1 / (2 * ((K'.deg v : ℚ) + 2)) - 1 / (2 * ((K'.deg v : ℚ) + 1))) := by
      rw [hverts.1, Finset.sum_insert hverts.2, hdeg_u]
      have hrest : (∑ w ∈ K'.verts, (1 : ℚ) / (K.deg w + 1)) -
          (∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1)) =
          1 / ((K'.deg v : ℚ) + 2) - 1 / ((K'.deg v : ℚ) + 1) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
        · rw [hdeg_v]; push_cast; ring
        · intro w hw hwv
          rw [hdeg_other w hw hwv]; ring
        · intro h; exact absurd hv_mem' h
      have hrew : (1 / 2 : ℚ) * ((1 : ℚ) / ((1 : ℕ) + 1) + ∑ w ∈ K'.verts, (1 : ℚ) / (K.deg w + 1)) -
          (1 / 2 : ℚ) * ∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1) =
          1 / 4 + (1 / 2 : ℚ) * ((∑ w ∈ K'.verts, (1 : ℚ) / (K.deg w + 1)) -
            (∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1))) := by push_cast; ring
      rw [hrew, hrest]
      field_simp
    linarith
  have hnn := leaf_delta_nonneg ((K'.parts u.1).card) (K'.deg v) hh hd
  linarith

/- Lemma `lem:no-switch` -/

lemma no_switch_noIsolates_bound (K : TriGraph V) (hni : K.NoIsolates) (hns : K.NoSwitches) :
    2 + 1 / ((max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card) : ℚ) + 1) ≤ K.Phi := by
  have hsw0 : ∀ i : Fin 3, K.switches i = ∅ := by
    intro i; ext x; simp only [switches, mem_filter, notMem_empty, iff_false, not_and]
    intro hx; exact hns (i, x) (by simpa using hx)
  have hswDeg0 : ∀ u, K.swDeg u = 0 := by
    intro u; unfold swDeg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw; exact hns w ((mem_verts K w).2 (K.adj_mem u w ((mem_nbrs K u w).1 hw)).2)
  have hord_deg : ∀ i j : Fin 3, ∀ x ∈ K.ordClass i j, K.deg (i, x) ≤ (K.ordClass j i).card := by
    intro i j x hx
    have h := ordClass_deg_le K hx
    rwa [hswDeg0, add_zero] at h
  have hord_iff : ∀ i j : Fin 3, (K.ordClass i j).Nonempty ↔ (K.ordClass j i).Nonempty := by
    have hdir : ∀ i j : Fin 3, (K.ordClass i j).Nonempty → (K.ordClass j i).Nonempty := by
      intro i j ⟨x, hx⟩
      have hx' := (mem_filter.1 hx).2
      obtain ⟨w, hw⟩ := hx'.2.2.1
      obtain ⟨hw1, hmem⟩ := nbr_of_ordClass_mem K hx hw
      rcases hmem with hsw | hord
      · rw [hsw0] at hsw; exact absurd hsw (notMem_empty _)
      · exact ⟨w.2, hord⟩
    intro i j; exact ⟨hdir i j, hdir j i⟩
  have hord_sum : ∀ i j : Fin 3, i ≠ j →
      (1 / 2 : ℚ) * ((∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1)) +
        (∑ y ∈ K.ordClass j i, (1 : ℚ) / (K.deg (j, y) + 1))) ≥
      P (K.ordClass i j).card (K.ordClass j i).card := by
    intro i j _
    unfold P
    have h1 : ((K.ordClass i j).card : ℚ) / ((K.ordClass j i).card + 1) ≤
        ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) := by
      calc ((K.ordClass i j).card : ℚ) / ((K.ordClass j i).card + 1)
          = ∑ _x ∈ K.ordClass i j, (1 : ℚ) / ((K.ordClass j i).card + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hd : (K.deg (i, x) : ℚ) ≤ (K.ordClass j i).card := by
              exact_mod_cast hord_deg i j x hx
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h2 : ((K.ordClass j i).card : ℚ) / ((K.ordClass i j).card + 1) ≤
        ∑ y ∈ K.ordClass j i, (1 : ℚ) / (K.deg (j, y) + 1) := by
      calc ((K.ordClass j i).card : ℚ) / ((K.ordClass i j).card + 1)
          = ∑ _y ∈ K.ordClass j i, (1 : ℚ) / ((K.ordClass i j).card + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ y ∈ K.ordClass j i, (1 : ℚ) / (K.deg (j, y) + 1) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hd : (K.deg (j, y) : ℚ) ≤ (K.ordClass i j).card := by
              exact_mod_cast hord_deg j i y hy
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    linarith
  set a01 := (K.ordClass 0 1).card
  set a10 := (K.ordClass 1 0).card
  set a02 := (K.ordClass 0 2).card
  set a20 := (K.ordClass 2 0).card
  set a12 := (K.ordClass 1 2).card
  set a21 := (K.ordClass 2 1).card
  have hp0 : (K.parts 0).card = a01 + a02 := by
    have := card_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide)
    simpa [hsw0] using this
  have hp1 : (K.parts 1).card = a10 + a12 := by
    have := card_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide)
    simpa [hsw0] using this
  have hp2 : (K.parts 2).card = a20 + a21 := by
    have := card_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide)
    simpa [hsw0] using this
  have hPhi_ge :
      1 / ((a01 + a02 : ℕ) + 1 : ℚ) + 1 / ((a10 + a12 : ℕ) + 1 : ℚ) +
        1 / ((a20 + a21 : ℕ) + 1 : ℚ) +
        P a01 a10 + P a02 a20 + P a12 a21 ≤ K.Phi := by
    unfold Phi
    rw [Fin.sum_univ_three, sum_verts_eq_sum_parts, Fin.sum_univ_three]
    rw [hp0, hp1, hp2]
    rw [sum_part_noIsolates K hni 0 1 2 (by decide) (by decide) (by decide), hsw0 0, sum_empty, zero_add]
    rw [sum_part_noIsolates K hni 1 0 2 (by decide) (by decide) (by decide), hsw0 1, sum_empty, zero_add]
    rw [sum_part_noIsolates K hni 2 0 1 (by decide) (by decide) (by decide), hsw0 2, sum_empty, zero_add]
    have h01 := hord_sum 0 1 (by decide)
    have h02 := hord_sum 0 2 (by decide)
    have h12 := hord_sum 1 2 (by decide)
    linarith
  have h01_z : a01 = 0 ↔ a10 = 0 := by
    simp only [a01, a10, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, hord_iff 0 1]
  have h02_z : a02 = 0 ↔ a20 = 0 := by
    simp only [a02, a20, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, hord_iff 0 2]
  have h12_z : a12 = 0 ↔ a21 = 0 := by
    simp only [a12, a21, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, hord_iff 1 2]
  set M := max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card)
  rw [show max ((K.parts 0).card : ℚ) (max ((K.parts 1).card : ℚ) ((K.parts 2).card : ℚ)) = (M : ℚ) by
    simp only [M, Nat.cast_max]]
  have hM0 : a01 + a02 ≤ M := by rw [← hp0]; exact le_max_left _ _
  have hM1 : a10 + a12 ≤ M := by rw [← hp1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : a20 + a21 ≤ M := by rw [← hp2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- Helper for 1 component
  have h1comp : ∀ x y : ℕ, x ≤ M → y ≤ M →
      2 + 1 / ((M : ℚ) + 1) ≤ 1 / ((x : ℚ) + 1) + 1 / ((y : ℚ) + 1) + 1 + P x y := by
    intro x y hx hy
    have hx' : (x : ℚ) ≤ M := by exact_mod_cast hx
    have hy' : (y : ℚ) ≤ M := by exact_mod_cast hy
    have hident : 1 / ((x : ℚ) + 1) + 1 / ((y : ℚ) + 1) + 1 + P x y - 2 =
        (((x : ℚ) - y) ^ 2 + x + y + 2) / (2 * ((x : ℚ) + 1) * ((y : ℚ) + 1)) := by
      unfold P; field_simp; ring
    have hmid : (1 / 2 : ℚ) * (1 / ((x : ℚ) + 1) + 1 / ((y : ℚ) + 1)) ≤
        (((x : ℚ) - y) ^ 2 + x + y + 2) / (2 * ((x : ℚ) + 1) * ((y : ℚ) + 1)) := by
      have heq : (1 / 2 : ℚ) * (1 / ((x : ℚ) + 1) + 1 / ((y : ℚ) + 1)) =
          ((x : ℚ) + y + 2) / (2 * ((x : ℚ) + 1) * ((y : ℚ) + 1)) := by field_simp; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : (0 : ℚ) < 2 * ((x : ℚ) + 1) * ((y : ℚ) + 1) := by positivity
      have hsq : (0 : ℚ) ≤ ((x : ℚ) - y) ^ 2 := sq_nonneg _
      nlinarith
    have hMx : 1 / ((M : ℚ) + 1) ≤ 1 / ((x : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hMy : 1 / ((M : ℚ) + 1) ≤ 1 / ((y : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  -- Helper for 2 components sharing a part of size x + y ≤ M
  have h2comp : ∀ x y c e : ℕ, x + y ≤ M →
      2 + 1 / ((M : ℚ) + 1) ≤
        1 / (((x + y : ℕ) : ℚ) + 1) + 1 / ((c : ℚ) + 1) + 1 / ((e : ℚ) + 1) +
        P x c + P y e := by
    intro x y c e hxy
    have hxy' : ((x + y : ℕ) : ℚ) ≤ M := by exact_mod_cast hxy
    have h1 := P_add_inv_eq x c
    have h2 := P_add_inv_eq y e
    have hg1 := g_nonneg x c
    have hg2 := g_nonneg y e
    have hMle : 1 / ((M : ℚ) + 1) ≤ 1 / (((x + y : ℕ) : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  -- Helper for 3 components
  have h3comp : ∀ d f c e : ℕ, 1 ≤ c → 1 ≤ e →
      0 ≤ P d f + (1 / (((c + d : ℕ) : ℚ) + 1) - 1 / ((c : ℚ) + 1)) +
          (1 / (((e + f : ℕ) : ℚ) + 1) - 1 / ((e : ℚ) + 1)) := by
    intro d f c e hc he
    have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
    have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
    have hA : 1 / ((c : ℚ) + 1) - 1 / (((c + d : ℕ) : ℚ) + 1) ≤
        (d : ℚ) / (2 * ((d : ℚ) + 1)) := by
      have : 1 / ((c : ℚ) + 1) - 1 / (((c + d : ℕ) : ℚ) + 1) =
          (d : ℚ) / (((c : ℚ) + 1) * ((c : ℚ) + d + 1)) := by push_cast; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℚ) * ((d : ℚ) + 1) ≤ ((c : ℚ) + 1) * ((c : ℚ) + d + 1) := by nlinarith
      nlinarith
    have hB : 1 / ((e : ℚ) + 1) - 1 / (((e + f : ℕ) : ℚ) + 1) ≤
        (f : ℚ) / (2 * ((f : ℚ) + 1)) := by
      have : 1 / ((e : ℚ) + 1) - 1 / (((e + f : ℕ) : ℚ) + 1) =
          (f : ℚ) / (((e : ℚ) + 1) * ((e : ℚ) + f + 1)) := by push_cast; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℚ) * ((f : ℚ) + 1) ≤ ((e : ℚ) + 1) * ((e : ℚ) + f + 1) := by nlinarith
      nlinarith
    have hP : (d : ℚ) / (2 * ((d : ℚ) + 1)) + (f : ℚ) / (2 * ((f : ℚ) + 1)) ≤ P d f := by
      unfold P
      have heq : (1 / 2 : ℚ) * ((d : ℚ) / (f + 1) + (f : ℚ) / (d + 1)) -
          ((d : ℚ) / (2 * ((d : ℚ) + 1)) + (f : ℚ) / (2 * ((f : ℚ) + 1))) =
          ((d : ℚ) - f) ^ 2 / (2 * ((d : ℚ) + 1) * ((f : ℚ) + 1)) := by field_simp; ring
      have hnn : 0 ≤ ((d : ℚ) - f) ^ 2 / (2 * ((d : ℚ) + 1) * ((f : ℚ) + 1)) := by positivity
      linarith
    linarith
  -- Case split on which of the 3 pairs are zero
  have hP0 : P 0 0 = 0 := by unfold P; norm_num
  rcases eq_or_ne a01 0 with h01 | h01 <;>
  rcases eq_or_ne a02 0 with h02 | h02 <;>
  rcases eq_or_ne a12 0 with h12 | h12
  · have h10 := h01_z.1 h01; have h20 := h02_z.1 h02; have h21 := h12_z.1 h12
    have hM0' : M = 0 := by omega
    rw [h01, h02, h12, h10, h20, h21, hP0] at hPhi_ge
    rw [hM0']
    norm_num at hPhi_ge ⊢; linarith
  · have h10 := h01_z.1 h01; have h20 := h02_z.1 h02
    have h := h1comp a12 a21 (by omega) (by omega)
    rw [h01, h02, h10, h20, hP0] at hPhi_ge
    simp only [zero_add, add_zero, Nat.cast_zero, div_one] at hPhi_ge
    linarith
  · have h10 := h01_z.1 h01; have h21 := h12_z.1 h12
    have h := h1comp a02 a20 (by omega) (by omega)
    rw [h01, h12, h10, h21, hP0] at hPhi_ge
    simp only [zero_add, add_zero, Nat.cast_zero, div_one] at hPhi_ge
    linarith
  · have h10 := h01_z.1 h01
    have h := h2comp a20 a21 a02 a12 (by omega)
    rw [h01, h10, hP0] at hPhi_ge
    simp only [zero_add, add_zero] at hPhi_ge
    have hsym1 := P_symm a02 a20
    have hsym2 := P_symm a12 a21
    linarith
  · have h20 := h02_z.1 h02; have h21 := h12_z.1 h12
    have h := h1comp a01 a10 (by omega) (by omega)
    rw [h02, h12, h20, h21, hP0] at hPhi_ge
    simp only [zero_add, add_zero, Nat.cast_zero, div_one] at hPhi_ge
    linarith
  · have h20 := h02_z.1 h02
    have h := h2comp a10 a12 a01 a21 (by omega)
    rw [h02, h20, hP0] at hPhi_ge
    simp only [zero_add, add_zero] at hPhi_ge
    have hsym1 := P_symm a01 a10
    linarith
  · have h21 := h12_z.1 h12
    have h := h2comp a01 a02 a10 a20 (by omega)
    rw [h12, h21, hP0] at hPhi_ge
    simp only [add_zero] at hPhi_ge
    linarith
  · have h10 : 1 ≤ a10 := Nat.pos_of_ne_zero (fun h => h01 (h01_z.2 h))
    have h20 : 1 ≤ a20 := Nat.pos_of_ne_zero (fun h => h02 (h02_z.2 h))
    have h2c := h2comp a01 a02 a10 a20 hM0
    have h3c := h3comp a12 a21 a10 a20 h10 h20
    linarith

lemma lem_no_switch (K : TriGraph V) (hns : K.NoSwitches) :
    2 + 1 / ((max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card) : ℚ) + 1) ≤ K.Phi := by
  set K' := K.delete K.allIsolates
  have hns' : K'.NoSwitches := by
    intro u hu hsw
    obtain ⟨_, v, hv, w, hw, hvw⟩ := hsw
    have hv' := ((mem_nbrs K' u v).1 hv).1
    have hw' := ((mem_nbrs K' u w).1 hw).1
    exact hns u ((mem_verts K u).2 (K.adj_mem u v hv').1)
      ⟨(mem_verts K u).2 (K.adj_mem u v hv').1, v, (mem_nbrs K u v).2 hv',
       w, (mem_nbrs K u w).2 hw', hvw⟩
  have hni' : K'.NoIsolates := delete_allIsolates_noIsolates K
  have hbound := no_switch_noIsolates_bound K' hni' hns'
  have hle : K'.Phi ≤ K.Phi := delete_allIsolates_Phi_le K
  have hple : ∀ i : Fin 3, (K'.parts i).card ≤ (K.parts i).card := fun i =>
    Finset.card_le_card (Finset.filter_subset _ _)
  have hMle : max (K'.parts 0).card (max (K'.parts 1).card (K'.parts 2).card) ≤
      max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card) :=
    max_le_max (hple 0) (max_le_max (hple 1) (hple 2))
  have hMle' : (max (K'.parts 0).card (max (K'.parts 1).card (K'.parts 2).card) : ℚ) ≤
      (max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card) : ℚ) := by
    exact_mod_cast hMle
  have hinv : 1 / ((max (K.parts 0).card (max (K.parts 1).card (K.parts 2).card) : ℚ) + 1) ≤
      1 / ((max (K'.parts 0).card (max (K'.parts 1).card (K'.parts 2).card) : ℚ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/- Structural lemmas for `IsExact`: switches, `lem:labels`, `lem:pruning`, `lem:six-cycle`, `lem:inactive`, `eq:ports` -/

def isSwitchTarget (K : TriGraph V) (i : Fin 3) (x y : V) : Prop :=
  x ∈ K.parts i ∧ ∀ j : Fin 3, j ≠ i → K.adj (i, x) (j, y)

lemma isSwitch_iff_exists_target {K : TriGraph V} (hK : K.IsExact) (i : Fin 3) (x : V) :
    K.isSwitch (i, x) ↔ ∃ y : V, K.isSwitchTarget i x y := by
  constructor
  · rintro ⟨hx, v, hv, w, hw, hvw⟩
    have hv_adj := (mem_nbrs K _ _).1 hv
    have hw_adj := (mem_nbrs K _ _).1 hw
    obtain ⟨hveq, _⟩ := hK.switch_targets (i, x) v w hv_adj hw_adj hvw
    refine ⟨v.2, (mem_verts K _).1 hx, fun j hji => ?_⟩
    have hv1 : v.1 ≠ i := (K.adj_part_ne _ _ hv_adj).symm
    have hw1 : w.1 ≠ i := (K.adj_part_ne _ _ hw_adj).symm
    rcases fin3_trichotomy i v.1 w.1 hvw hv1.symm hw1.symm j with rfl | rfl | rfl
    · exact absurd rfl hji
    · exact hv_adj
    · rw [hveq]; exact hw_adj
  · rintro ⟨y, hx, hall⟩
    set j := i + 1
    set k := i + 2
    have hji : j ≠ i := by fin_cases i <;> decide
    have hki : k ≠ i := by fin_cases i <;> decide
    have hjk : j ≠ k := by fin_cases i <;> decide
    exact ⟨(mem_verts K _).2 hx, (j, y), (mem_nbrs K _ _).2 (hall j hji),
      (k, y), (mem_nbrs K _ _).2 (hall k hki), hjk⟩

lemma switchTarget_unique {K : TriGraph V} (hK : K.IsExact) {i : Fin 3} {x y1 y2 : V}
    (h1 : K.isSwitchTarget i x y1) (h2 : K.isSwitchTarget i x y2) : y1 = y2 := by
  set j := i + 1
  set k := i + 2
  have hji : j ≠ i := by fin_cases i <;> decide
  have hki : k ≠ i := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  exact (hK.switch_targets (i, x) (j, y1) (k, y2) (h1.2 j hji) (h2.2 k hki) hjk).1

lemma switchTarget_nbrs {K : TriGraph V} (hK : K.IsExact) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y : V}
    (ht : K.isSwitchTarget i x y) :
    K.nbrs (i, x) = {(j, y), (k, y)} := by
  ext w
  simp only [mem_nbrs, mem_insert, mem_singleton]
  constructor
  · intro hw
    have hw1 : w.1 ≠ i := (K.adj_part_ne _ _ hw).symm
    have hwy : w.2 = y :=
      (hK.switch_targets (i, x) (j, y) (k, y) (ht.2 j hij.symm) (ht.2 k hik.symm) hjk).2 w hw
    rcases fin3_trichotomy i j k hjk hij hik w.1 with h | h | h
    · exact absurd h hw1
    · exact Or.inl (Prod.ext h hwy)
    · exact Or.inr (Prod.ext h hwy)
  · rintro (rfl | rfl)
    · exact ht.2 j hij.symm
    · exact ht.2 k hik.symm

lemma switch_deg_eq_two {K : TriGraph V} (hK : K.IsExact) {u : Fin 3 × V}
    (hsw : K.isSwitch u) : K.deg u = 2 := by
  rcases u with ⟨i, x⟩
  obtain ⟨y, ht⟩ := (isSwitch_iff_exists_target hK i x).1 hsw
  set j := i + 1
  set k := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  unfold deg
  rw [switchTarget_nbrs hK hij hik hjk ht, card_pair]
  intro h; exact hjk (Prod.mk.inj h).1

lemma switch_unique_nbr_in_part {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3} {x y1 y2 : V}
    (hsw : K.isSwitch (i, x)) (h1 : K.adj (i, x) (j, y1)) (h2 : K.adj (i, x) (j, y2)) :
    y1 = y2 := by
  obtain ⟨y, ht⟩ := (isSwitch_iff_exists_target hK i x).1 hsw
  have hij : i ≠ j := K.adj_part_ne _ _ h1
  set k := otherIdx i j
  have hik : i ≠ k := (otherIdx_ne_left hij).symm
  have hjk : j ≠ k := (otherIdx_ne_right hij).symm
  have hnbr := switchTarget_nbrs hK hij hik hjk ht
  have m1 : (j, y1) ∈ K.nbrs (i, x) := (mem_nbrs K _ _).2 h1
  have m2 : (j, y2) ∈ K.nbrs (i, x) := (mem_nbrs K _ _).2 h2
  rw [hnbr, mem_insert, mem_singleton] at m1 m2
  rcases m1 with m1 | m1
  · rcases m2 with m2 | m2
    · exact (Prod.mk.inj m1).2.trans (Prod.mk.inj m2).2.symm
    · exact absurd (Prod.mk.inj m2).1 hjk
  · exact absurd (Prod.mk.inj m1).1 hjk

lemma not_isSwitch_of_two_nbrs_same_part {K : TriGraph V} (hK : K.IsExact)
    {i j : Fin 3} {x y1 y2 : V} (hne : y1 ≠ y2)
    (h1 : K.adj (i, x) (j, y1)) (h2 : K.adj (i, x) (j, y2)) :
    ¬ K.isSwitch (i, x) :=
  fun hsw => hne (switch_unique_nbr_in_part hK hsw h1 h2)

lemma ordClass_of_two_nbrs_same_part {K : TriGraph V} (hK : K.IsExact)
    {i j : Fin 3} {x y1 y2 : V} (hne : y1 ≠ y2)
    (h1 : K.adj (i, x) (j, y1)) (h2 : K.adj (i, x) (j, y2)) :
    x ∈ K.ordClass i j := by
  have hx : x ∈ K.parts i := (K.adj_mem _ _ h1).1
  have hij : i ≠ j := K.adj_part_ne _ _ h1
  have hns : ¬ K.isSwitch (i, x) := not_isSwitch_of_two_nbrs_same_part hK hne h1 h2
  refine mem_filter.2 ⟨hx, hij, hx, ⟨(j, y1), (mem_nbrs K _ _).2 h1⟩, ?_⟩
  intro w hw
  by_contra hwj
  exact hns ⟨(mem_verts K _).2 hx, w, hw, (j, y1), (mem_nbrs K _ _).2 h1, hwj⟩

/- Lemma `lem:labels` -/

lemma lem_labels_diff_targets {K : TriGraph V} (hK : K.IsExact)
    {i : Fin 3} {r s u v : V}
    (hr : K.isSwitchTarget i r u) (hs : K.isSwitchTarget i s v) (huv : u ≠ v) :
    r = v ∧ s = u := by
  set j := i + 1
  set k := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  have hvj : v ∈ K.parts j := (K.adj_mem _ _ (hs.2 j hij.symm)).2
  have hvk : v ∈ K.parts k := (K.adj_mem _ _ (hs.2 k hik.symm)).2
  have huj : u ∈ K.parts j := (K.adj_mem _ _ (hr.2 j hij.symm)).2
  have huk : u ∈ K.parts k := (K.adj_mem _ _ (hr.2 k hik.symm)).2
  have h1 := hK.label_inter i j k r u v hij hik hjk (hr.2 j hij.symm) (hr.2 k hik.symm) hvj hvk
  have h2 := hK.label_inter i j k s v u hij hik hjk (hs.2 j hij.symm) (hs.2 k hik.symm) huj huk
  constructor
  · rcases h1 with h | h
    · exact h.symm
    · exact absurd h.symm huv
  · rcases h2 with h | h
    · exact h.symm
    · exact absurd h huv

lemma lem_labels_shared_target {K : TriGraph V} (hK : K.IsExact)
    {i j : Fin 3} {r s y : V} (hrs : r ≠ s)
    (hr : K.isSwitch (i, r)) (hs : K.isSwitch (i, s))
    (h1 : K.adj (i, r) (j, y)) (h2 : K.adj (i, s) (j, y)) :
    K.isSwitchTarget i r y ∧ K.isSwitchTarget i s y ∧
      ∀ k : Fin 3, k ≠ i → y ∈ K.ordClass k i := by
  obtain ⟨yr, htr⟩ := (isSwitch_iff_exists_target hK i r).1 hr
  obtain ⟨ys, hts⟩ := (isSwitch_iff_exists_target hK i s).1 hs
  have hij : i ≠ j := K.adj_part_ne _ _ h1
  have hyr : yr = y := switch_unique_nbr_in_part hK hr (htr.2 j hij.symm) h1
  have hys : ys = y := switch_unique_nbr_in_part hK hs (hts.2 j hij.symm) h2
  subst hyr; subst hys
  refine ⟨htr, hts, fun k hki => ?_⟩
  exact ordClass_of_two_nbrs_same_part hK hrs
    (K.adj_symm _ _ (htr.2 k hki)) (K.adj_symm _ _ (hts.2 k hki))

lemma lem_labels_three_switches {K : TriGraph V} (hK : K.IsExact)
    {i : Fin 3} (h3 : 3 ≤ (K.switches i).card) :
    ∃ y : V, (∀ x ∈ K.switches i, K.isSwitchTarget i x y) ∧
      (∀ k : Fin 3, k ≠ i → y ∈ K.ordClass k i ∧ (K.switches i).card ≤ K.deg (k, y)) := by
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ :=
    Finset.two_lt_card.1 (by omega : 2 < (K.switches i).card)
  obtain ⟨y1, ht1⟩ := (isSwitch_iff_exists_target hK i x1).1 (mem_filter.1 hx1).2
  obtain ⟨y2, ht2⟩ := (isSwitch_iff_exists_target hK i x2).1 (mem_filter.1 hx2).2
  obtain ⟨y3, ht3⟩ := (isSwitch_iff_exists_target hK i x3).1 (mem_filter.1 hx3).2
  have hall : ∀ x ∈ K.switches i, K.isSwitchTarget i x y1 := by
    -- First show y1 = y2 = y3
    have heq12 : y1 = y2 := by
      by_contra hne
      obtain ⟨hx1_eq, hx2_eq⟩ := lem_labels_diff_targets hK ht1 ht2 hne
      by_cases h31 : y3 = y1
      · obtain ⟨hx3_eq, _⟩ := lem_labels_diff_targets hK ht3 ht2 (by rw [h31]; exact hne)
        exact h13 (hx1_eq.trans hx3_eq.symm)
      · obtain ⟨hx3_eq, _⟩ := lem_labels_diff_targets hK ht3 ht1 h31
        exact h23 (hx2_eq.trans hx3_eq.symm)
    -- Now any x ∈ K.switches i must have target y1
    intro x hx
    obtain ⟨yx, htx⟩ := (isSwitch_iff_exists_target hK i x).1 (mem_filter.1 hx).2
    by_cases hxy : yx = y1
    · rwa [← hxy]
    · obtain ⟨_, h_x1⟩ := lem_labels_diff_targets hK htx ht1 hxy
      obtain ⟨_, h_x2⟩ := lem_labels_diff_targets hK htx ht2 (by rwa [← heq12])
      exact absurd (h_x1.trans h_x2.symm) h12
  refine ⟨y1, hall, fun k hki => ?_⟩
  have hord : y1 ∈ K.ordClass k i :=
    ordClass_of_two_nbrs_same_part hK h12
      (K.adj_symm _ _ ((hall x1 hx1).2 k hki))
      (K.adj_symm _ _ ((hall x2 hx2).2 k hki))
  have hdeg : (K.switches i).card ≤ K.deg (k, y1) := by
    unfold deg
    have hsub : (K.switches i).image (i, ·) ⊆ K.nbrs (k, y1) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      exact (mem_nbrs K _ _).2 (K.adj_symm _ _ ((hall x hx).2 k hki))
    calc (K.switches i).card = ((K.switches i).image (i, ·)).card := by
          rw [card_image_of_injective]; intro a b h; exact (Prod.mk.inj h).2
      _ ≤ (K.nbrs (k, y1)).card := card_le_card hsub
  exact ⟨hord, hdeg⟩

/- Lemma `lem:pruning` -/

lemma prune_one_switch {K : TriGraph V} (hK : K.IsExact) {i : Fin 3}
    (h3 : 3 ≤ (K.switches i).card) :
    ∃ x ∈ K.switches i,
      let K' := K.delete {(i, x)}
      K'.IsExact ∧ K'.Phi ≤ K.Phi ∧
      (K.NoIsolates → K'.NoIsolates) ∧
      (∀ p q, K'.ordClass p q = K.ordClass p q) ∧
      (∀ p, (K'.switches p).card = (K.switches p).card - if p = i then 1 else 0) := by
  obtain ⟨y, hall, hord⟩ := lem_labels_three_switches hK h3
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (K.switches i).card)
  have htx := hall x hx
  set j := i + 1
  set k := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  set K' := K.delete {(i, x)}
  have hEx' : K'.IsExact := delete_isExact hK {(i, x)}
  have hnbr_x : K.nbrs (i, x) = {(j, y), (k, y)} := switchTarget_nbrs hK hij hik hjk htx
  have hdeg_x : K.deg (i, x) = 2 := switch_deg_eq_two hK (mem_filter.1 hx).2
  have h_other_two : ∃ x1 ∈ K.switches i, ∃ x2 ∈ K.switches i, x1 ≠ x ∧ x2 ≠ x ∧ x1 ≠ x2 := by
    have hcard : 2 ≤ ((K.switches i).erase x).card := by
      rw [card_erase_of_mem hx]; omega
    obtain ⟨x1, hx1, x2, hx2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < ((K.switches i).erase x).card)
    exact ⟨x1, (mem_erase.1 hx1).2, x2, (mem_erase.1 hx2).2,
      (mem_erase.1 hx1).1, (mem_erase.1 hx2).1, h12⟩
  obtain ⟨x1, hx1, x2, hx2, h1x, h2x, h12⟩ := h_other_two
  have hv_split : K.verts = insert (i, x) K'.verts ∧ (i, x) ∉ K'.verts := by
    constructor
    · ext w
      simp only [mem_insert, mem_verts, K', delete, mem_filter, mem_singleton]
      constructor
      · intro hw
        by_cases h : w = (i, x)
        · exact Or.inl h
        · exact Or.inr ⟨hw, h⟩
      · rintro (rfl | ⟨hw, _⟩)
        · exact (mem_filter.1 hx).1
        · exact hw
    · simp [K', delete]
  have hdeg_eq : ∀ w ∈ K'.verts, w ≠ (j, y) → w ≠ (k, y) → K'.deg w = K.deg w := by
    intro w hw hwj hwk
    unfold deg; congr 1; ext z
    simp only [mem_nbrs, K', delete, mem_singleton]
    have hwx : w ≠ (i, x) := fun h => hv_split.2 (h ▸ hw)
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, hwx, ?_⟩
      rintro rfl
      have : w ∈ K.nbrs (i, x) := (mem_nbrs K _ _).2 (K.adj_symm _ _ h)
      rw [hnbr_x, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact hwj rfl
      · exact hwk rfl
  have hdeg_target : ∀ t : Fin 3, t ≠ i → K.deg (t, y) = K'.deg (t, y) + 1 := by
    intro t hti
    unfold deg
    have heq : K.nbrs (t, y) = insert (i, x) (K'.nbrs (t, y)) ∧ (i, x) ∉ K'.nbrs (t, y) := by
      constructor
      · ext z
        simp only [mem_insert, mem_nbrs, K', delete, mem_singleton]
        constructor
        · intro hz
          by_cases hzx : z = (i, x)
          · exact Or.inl hzx
          · refine Or.inr ⟨hz, ?_, hzx⟩
            intro h; exact hti (Prod.mk.inj h).1
        · rintro (rfl | ⟨hz, _⟩)
          · exact K.adj_symm _ _ (htx.2 t hti)
          · exact hz
      · simp [K', delete]
    rw [heq.1, card_insert_of_notMem heq.2]
  have hy_in' : ∀ t : Fin 3, t ≠ i → (t, y) ∈ K'.verts := by
    intro t hti
    rw [mem_verts]
    refine mem_filter.2 ⟨(K.adj_mem _ _ (htx.2 t hti)).2, ?_⟩
    simp only [mem_singleton]; intro h; exact hti (Prod.mk.inj h).1
  have hPhi_le : K'.Phi ≤ K.Phi := by
    set h := (K.parts i).card
    set d1 := K.deg (j, y)
    set d2 := K.deg (k, y)
    set m := (K.switches i).card
    have hh : m ≤ h := card_le_card (filter_subset _ _)
    have hd1 : m ≤ d1 := (hord j hij.symm).2
    have hd2 : m ≤ d2 := (hord k hik.symm).2
    have hh' : (K'.parts i).card + 1 = h := by
      have : K'.parts i = (K.parts i).erase x := by ext z; simp [K', delete, and_comm]
      rw [this, card_erase_add_one (mem_filter.1 hx).1]
    have hd1' : K'.deg (j, y) + 1 = d1 := (hdeg_target j hij.symm).symm
    have hd2' : K'.deg (k, y) + 1 = d2 := (hdeg_target k hik.symm).symm
    have hparts_sub :
        (∑ p : Fin 3, (1 : ℚ) / ((K.parts p).card + 1)) -
        (∑ p : Fin 3, (1 : ℚ) / ((K'.parts p).card + 1)) =
        -(1 / (h : ℚ) - 1 / ((h : ℚ) + 1)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · have hq : ((K'.parts i).card : ℚ) + 1 = (h : ℚ) := by exact_mod_cast hh'
        rw [hq]; ring
      · intro p _ hpi
        have : K'.parts p = K.parts p := by ext z; simp [K', delete, hpi]
        rw [this]; ring
      · intro h'; exact absurd (mem_univ _) h'
    have hverts_sub :
        (1 / 2 : ℚ) * (∑ w ∈ K.verts, (1 : ℚ) / (K.deg w + 1)) -
        (1 / 2 : ℚ) * (∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1)) =
        1 / 6 - (1 / (2 * (d1 : ℚ)) - 1 / (2 * ((d1 : ℚ) + 1))) -
          (1 / (2 * (d2 : ℚ)) - 1 / (2 * ((d2 : ℚ) + 1))) := by
      rw [hv_split.1, Finset.sum_insert hv_split.2, hdeg_x]
      have hdiff_s : (∑ w ∈ K'.verts, ((1 : ℚ) / (K.deg w + 1) - 1 / (K'.deg w + 1))) =
          ((1 : ℚ) / (d1 + 1) - 1 / (d1 : ℚ)) + ((1 : ℚ) / (d2 + 1) - 1 / (d2 : ℚ)) := by
        have hsub_jk : ({(j, y), (k, y)} : Finset (Fin 3 × V)) ⊆ K'.verts := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hy_in' j hij.symm
          · exact hy_in' k hik.symm
        rw [← Finset.sum_subset hsub_jk]
        · rw [Finset.sum_pair (fun h => hjk (Prod.mk.inj h).1)]
          have q1 : (K'.deg (j, y) : ℚ) + 1 = (d1 : ℚ) := by exact_mod_cast hd1'
          have q2 : (K'.deg (k, y) : ℚ) + 1 = (d2 : ℚ) := by exact_mod_cast hd2'
          rw [q1, q2]
        · intro w hw hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          rw [hdeg_eq w hw hnot.1 hnot.2]; ring
      rw [Finset.sum_sub_distrib] at hdiff_s
      have hrew : (1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℕ) + 1) + ∑ w ∈ K'.verts, (1 : ℚ) / (K.deg w + 1)) -
          (1 / 2 : ℚ) * ∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1) =
          1 / 6 + (1 / 2 : ℚ) * ((∑ w ∈ K'.verts, (1 : ℚ) / (K.deg w + 1)) -
            (∑ w ∈ K'.verts, (1 : ℚ) / (K'.deg w + 1))) := by push_cast; ring
      rw [hrew, hdiff_s]
      have hd1_ne : (d1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d1 ≠ 0)
      have hd2_ne : (d2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d2 ≠ 0)
      field_simp; ring
    have hPhi_diff : K.Phi - K'.Phi =
        1 / 6 - (1 / (h : ℚ) - 1 / ((h : ℚ) + 1)) -
        (1 / (2 * (d1 : ℚ)) - 1 / (2 * ((d1 : ℚ) + 1))) -
        (1 / (2 * (d2 : ℚ)) - 1 / (2 * ((d2 : ℚ) + 1))) := by
      unfold Phi; linarith
    have hnn := switch_prune_nonneg m h d1 d2 h3 hh hd1 hd2
    linarith
  have hni' : K.NoIsolates → K'.NoIsolates := by
    intro hni w hw
    by_cases hwj : w = (j, y)
    · subst hwj
      have hd1 : 3 ≤ K.deg (j, y) := le_trans h3 (hord j hij.symm).2
      have := hdeg_target j hij.symm; omega
    · by_cases hwk : w = (k, y)
      · subst hwk
        have hd2 : 3 ≤ K.deg (k, y) := le_trans h3 (hord k hik.symm).2
        have := hdeg_target k hik.symm; omega
      · rw [hdeg_eq w hw hwj hwk]
        exact hni w (hv_split.1 ▸ mem_insert_of_mem hw)
  have hnbr_eq_other : ∀ w ∈ K'.verts, w ≠ (j, y) → w ≠ (k, y) → K'.nbrs w = K.nbrs w := by
    intro w hw hwj hwk
    ext z
    simp only [mem_nbrs, K', delete, mem_singleton]
    have hwx : w ≠ (i, x) := fun h => hv_split.2 (h ▸ hw)
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, hwx, ?_⟩
      rintro rfl
      have : w ∈ K.nbrs (i, x) := (mem_nbrs K _ _).2 (K.adj_symm _ _ h)
      rw [hnbr_x, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact hwj rfl
      · exact hwk rfl
  have htarget_ord' : ∀ t : Fin 3, t ≠ i → y ∈ K'.ordClass t i := by
    intro t hti
    refine ordClass_of_two_nbrs_same_part hEx' h12 ?_ ?_
    · refine ⟨K.adj_symm _ _ ((hall x1 hx1).2 t hti), ?_, ?_⟩
      · simp [hti]
      · simp [h1x]
    · refine ⟨K.adj_symm _ _ ((hall x2 hx2).2 t hti), ?_, ?_⟩
      · simp [hti]
      · simp [h2x]
  have hord_eq : ∀ p q, K'.ordClass p q = K.ordClass p q := by
    intro p q
    ext z
    by_cases hzx : (p, z) = (i, x)
    · obtain ⟨hp, hz⟩ := Prod.mk.inj hzx
      rw [hp, hz]
      have h1 : x ∉ K'.ordClass i q := fun h => by
        have hm := (mem_ordClass K' i q x).1 h |>.1
        simp [K', delete] at hm
      have h2 : x ∉ K.ordClass i q := fun h =>
        Finset.disjoint_left.1 (disjoint_switches_ordClass K i q) hx h
      simp [h1, h2]
    · by_cases hzj : (p, z) = (j, y)
      · obtain ⟨hp, hz⟩ := Prod.mk.inj hzj
        rw [hp, hz]
        by_cases hqi : q = i
        · subst hqi
          simp [htarget_ord' j hij.symm, (hord j hij.symm).1]
        · have h1 : y ∉ K'.ordClass j q := fun h =>
            Finset.disjoint_left.1 (disjoint_ordClass K' j i q (Ne.symm hqi))
              (htarget_ord' j hij.symm) h
          have h2 : y ∉ K.ordClass j q := fun h =>
            Finset.disjoint_left.1 (disjoint_ordClass K j i q (Ne.symm hqi))
              (hord j hij.symm).1 h
          simp [h1, h2]
      · by_cases hzk : (p, z) = (k, y)
        · obtain ⟨hp, hz⟩ := Prod.mk.inj hzk
          rw [hp, hz]
          by_cases hqi : q = i
          · subst hqi
            simp [htarget_ord' k hik.symm, (hord k hik.symm).1]
          · have h1 : y ∉ K'.ordClass k q := fun h =>
              Finset.disjoint_left.1 (disjoint_ordClass K' k i q (Ne.symm hqi))
                (htarget_ord' k hik.symm) h
            have h2 : y ∉ K.ordClass k q := fun h =>
              Finset.disjoint_left.1 (disjoint_ordClass K k i q (Ne.symm hqi))
                (hord k hik.symm).1 h
            simp [h1, h2]
        · simp only [mem_ordClass, isOrdTo]
          have hpart_iff : z ∈ K'.parts p ↔ z ∈ K.parts p := by
            simp only [K', delete, mem_filter, mem_singleton, and_iff_left_iff_imp]
            intro _; exact hzx
          constructor
          · intro h
            have hz' : (p, z) ∈ K'.verts := (mem_verts K' _).2 h.1
            have hnb := hnbr_eq_other (p, z) hz' hzj hzk
            exact ⟨hpart_iff.1 h.1, h.2.1, hpart_iff.1 h.1, hnb ▸ h.2.2.2.1, hnb ▸ h.2.2.2.2⟩
          · intro h
            have hz' : (p, z) ∈ K'.verts := (mem_verts K' _).2 (hpart_iff.2 h.1)
            have hnb := hnbr_eq_other (p, z) hz' hzj hzk
            exact ⟨hpart_iff.2 h.1, h.2.1, hpart_iff.2 h.1, hnb.symm ▸ h.2.2.2.1, hnb.symm ▸ h.2.2.2.2⟩
  have hsw_card : ∀ p, (K'.switches p).card = (K.switches p).card - if p = i then 1 else 0 := by
    intro p
    have hsw_eq : K'.switches p = (K.switches p).filter fun z => (p, z) ≠ (i, x) := by
      ext z
      by_cases hzx : (p, z) = (i, x)
      · obtain ⟨hp, hz⟩ := Prod.mk.inj hzx
        rw [hp, hz]
        simp [K', delete]
      · by_cases hzj : (p, z) = (j, y)
        · obtain ⟨hp, hz⟩ := Prod.mk.inj hzj
          rw [hp, hz]
          have h1 : y ∉ K'.switches j := fun h =>
            Finset.disjoint_left.1 (disjoint_switches_ordClass K' j i) h (htarget_ord' j hij.symm)
          have h2 : y ∉ K.switches j := fun h =>
            Finset.disjoint_left.1 (disjoint_switches_ordClass K j i) h (hord j hij.symm).1
          simp [h1, h2]
        · by_cases hzk : (p, z) = (k, y)
          · obtain ⟨hp, hz⟩ := Prod.mk.inj hzk
            rw [hp, hz]
            have h1 : y ∉ K'.switches k := fun h =>
              Finset.disjoint_left.1 (disjoint_switches_ordClass K' k i) h (htarget_ord' k hik.symm)
            have h2 : y ∉ K.switches k := fun h =>
              Finset.disjoint_left.1 (disjoint_switches_ordClass K k i) h (hord k hik.symm).1
            simp [h1, h2]
          · simp only [mem_filter, mem_switches, isSwitch, mem_verts, hzx, ne_eq, not_false_eq_true, and_true]
            have hpart_iff : z ∈ K'.parts p ↔ z ∈ K.parts p := by
              simp only [K', delete, mem_filter, mem_singleton, and_iff_left_iff_imp]
              intro _; exact hzx
            constructor
            · intro h
              have hz' : (p, z) ∈ K'.verts := (mem_verts K' _).2 h.1
              have hnb := hnbr_eq_other (p, z) hz' hzj hzk
              exact ⟨hpart_iff.1 h.1, hpart_iff.1 h.1, hnb ▸ h.2.2⟩
            · intro h
              have hz' : (p, z) ∈ K'.verts := (mem_verts K' _).2 (hpart_iff.2 h.1)
              have hnb := hnbr_eq_other (p, z) hz' hzj hzk
              exact ⟨hpart_iff.2 h.1, hpart_iff.2 h.1, hnb.symm ▸ h.2.2⟩
    rw [hsw_eq]
    by_cases hpi : p = i
    · subst hpi
      simp only [↓reduceIte]
      have : (K.switches p).filter (fun z => (p, z) ≠ (p, x)) = (K.switches p).erase x := by
        ext z; simp [and_comm]
      rw [this, card_erase_of_mem hx]
    · simp only [hpi, ↓reduceIte, Nat.sub_zero]
      congr 1
      ext z
      simp [hpi]
  exact ⟨x, hx, hEx', hPhi_le, hni', hord_eq, hsw_card⟩

lemma lem_pruning {K : TriGraph V} (hK : K.IsExact) :
    ∃ K' : TriGraph V,
      K'.IsExact ∧ K'.Phi ≤ K.Phi ∧
      (∀ i, (K'.switches i).card ≤ 2) ∧
      (K.NoIsolates → K'.NoIsolates) ∧
      (∀ i j, K'.ordClass i j = K.ordClass i j) ∧
      (∀ i, 2 ≤ (K.switches i).card → 2 ≤ (K'.switches i).card) := by
  -- Strong induction on total number of switches
  suffices ∀ n : ℕ, ∀ K : TriGraph V, K.IsExact →
      (∑ i : Fin 3, (K.switches i).card) ≤ n →
      ∃ K' : TriGraph V,
        K'.IsExact ∧ K'.Phi ≤ K.Phi ∧
        (∀ i, (K'.switches i).card ≤ 2) ∧
        (K.NoIsolates → K'.NoIsolates) ∧
        (∀ i j, K'.ordClass i j = K.ordClass i j) ∧
        (∀ i, 2 ≤ (K.switches i).card → 2 ≤ (K'.switches i).card) by
    exact this _ K hK le_rfl
  intro n
  induction n with
  | zero =>
    intro K hK hn
    refine ⟨K, hK, le_rfl, fun i => ?_, id, fun _ _ => rfl, fun _ h => h⟩
    have : (K.switches i).card ≤ ∑ j : Fin 3, (K.switches j).card :=
      Finset.single_le_sum (f := fun j => (K.switches j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  | succ n ih =>
    intro K hK hn
    by_cases hall : ∀ i : Fin 3, (K.switches i).card ≤ 2
    · exact ⟨K, hK, le_rfl, hall, id, fun _ _ => rfl, fun _ h => h⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨x, _, hEx1, hPhi1, hni1, hord1, hsw1⟩ := prune_one_switch hK hi
      set K1 := K.delete {(i, x)}
      have hsum1 : ∑ p : Fin 3, (K1.switches p).card ≤ n := by
        have heq : (∑ p : Fin 3, (K1.switches p).card) + 1 = ∑ p : Fin 3, (K.switches p).card := by
          have : ∀ p : Fin 3, (K1.switches p).card + (if p = i then 1 else 0) = (K.switches p).card := by
            intro p
            rw [hsw1 p]
            split_ifs with hp
            · subst hp; omega
            · omega
          calc (∑ p : Fin 3, (K1.switches p).card) + 1
              = (∑ p : Fin 3, (K1.switches p).card) + ∑ p : Fin 3, (if p = i then 1 else 0) := by
                simp
            _ = ∑ p : Fin 3, ((K1.switches p).card + if p = i then 1 else 0) := by
                rw [← Finset.sum_add_distrib]
            _ = ∑ p : Fin 3, (K.switches p).card := Finset.sum_congr rfl fun p _ => this p
        omega
      obtain ⟨K', hEx', hPhi', hle2', hni', hord', hge2'⟩ := ih K1 hEx1 hsum1
      refine ⟨K', hEx', le_trans hPhi' hPhi1, hle2', fun h => hni' (hni1 h),
        fun p q => (hord' p q).trans (hord1 p q), fun p hp => hge2' p ?_⟩
      rw [hsw1 p]
      split_ifs with hpi
      · subst hpi; omega
      · omega

/- Lemma `lem:six-cycle` -/

def HasSixCycle (K : TriGraph V) : Prop :=
  (∀ i : Fin 3, (K.switches i).card = 2) ∧
  (∀ u ∈ K.verts, K.isSwitch u → ∀ w ∈ K.nbrs u, K.isSwitch w)

lemma lem_six_cycle {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3}
    (h2 : 2 ≤ (K.switches i).card) {r s : V}
    (hr : r ∈ K.switches i) (hs : s ∈ K.switches j) (hadj : K.adj (i, r) (j, s)) :
    K.HasSixCycle := by
  have hij : i ≠ j := K.adj_part_ne _ _ hadj
  set k := otherIdx i j
  have hik : i ≠ k := (otherIdx_ne_left hij).symm
  have hjk : j ≠ k := (otherIdx_ne_right hij).symm
  have hrs : r ≠ s := hK.adj_label_ne _ _ hadj
  have hr_sw : K.isSwitch (i, r) := (mem_filter.1 hr).2
  have hs_sw : K.isSwitch (j, s) := (mem_filter.1 hs).2
  obtain ⟨yr, htr⟩ := (isSwitch_iff_exists_target hK i r).1 hr_sw
  obtain ⟨ys, hts⟩ := (isSwitch_iff_exists_target hK j s).1 hs_sw
  have hyr : yr = s := switch_unique_nbr_in_part hK hr_sw (htr.2 j hij.symm) hadj
  have hys : ys = r := switch_unique_nbr_in_part hK hs_sw (hts.2 i hij) (K.adj_symm _ _ hadj)
  rw [hyr] at htr; rw [hys] at hts
  -- Find a second switch in part i
  obtain ⟨x, hx, hxr⟩ : ∃ x ∈ K.switches i, x ≠ r := by
    have : 0 < ((K.switches i).erase r).card := by rw [card_erase_of_mem hr]; omega
    obtain ⟨x, hxe⟩ := Finset.card_pos.1 this
    exact ⟨x, (mem_erase.1 hxe).2, (mem_erase.1 hxe).1⟩
  obtain ⟨yx, htx⟩ := (isSwitch_iff_exists_target hK i x).1 (mem_filter.1 hx).2
  have hyxs : yx ≠ s := by
    intro heq; subst heq
    have := (lem_labels_shared_target hK hxr (mem_filter.1 hx).2 hr_sw
      (htx.2 j hij.symm) hadj).2.2 j hij.symm
    exact Finset.disjoint_left.1 (disjoint_switches_ordClass K j i) hs this
  obtain ⟨hreq, hxeq⟩ := lem_labels_diff_targets hK htr htx hyxs.symm
  have hx_eq : x = s := hxeq
  have hyx_eq : yx = r := hreq.symm
  rw [hx_eq, hyx_eq] at htx
  -- Now cross_symm gives adj (j, r) (k, s)
  have h_js_kr : K.adj (j, s) (k, r) := hts.2 k hjk.symm
  have h_jr_ks : K.adj (j, r) (k, s) :=
    (hK.cross_symm j k s r
      (K.adj_mem _ _ h_js_kr).1 (K.adj_mem _ _ h_js_kr).2
      (K.adj_mem _ _ (htx.2 j hij.symm)).2 (K.adj_mem _ _ (htr.2 k hik.symm)).2).1 h_js_kr
  -- All 6 vertices are switches with explicit targets
  have ht_jr : K.isSwitchTarget j r s :=
    ⟨(K.adj_mem _ _ (htx.2 j hij.symm)).2, fun t htj => by
      rcases fin3_trichotomy i j k hjk hij hik t with rfl | rfl | rfl
      · exact K.adj_symm _ _ (htx.2 j hij.symm)
      · exact absurd rfl htj
      · exact h_jr_ks⟩
  have ht_kr : K.isSwitchTarget k r s :=
    ⟨(K.adj_mem _ _ (htx.2 k hik.symm)).2, fun t htk => by
      rcases fin3_trichotomy i j k hjk hij hik t with rfl | rfl | rfl
      · exact K.adj_symm _ _ (htx.2 k hik.symm)
      · exact K.adj_symm _ _ h_js_kr
      · exact absurd rfl htk⟩
  have ht_ks : K.isSwitchTarget k s r :=
    ⟨(K.adj_mem _ _ (htr.2 k hik.symm)).2, fun t htk => by
      rcases fin3_trichotomy i j k hjk hij hik t with rfl | rfl | rfl
      · exact K.adj_symm _ _ (htr.2 k hik.symm)
      · exact K.adj_symm _ _ h_jr_ks
      · exact absurd rfl htk⟩
  have hsw_part : ∀ p : Fin 3, K.switches p = {r, s} := by
    intro p
    have htrp : K.isSwitchTarget p r s ∧ K.isSwitchTarget p s r := by
      rcases fin3_trichotomy i j k hjk hij hik p with rfl | rfl | rfl
      · exact ⟨htr, htx⟩
      · exact ⟨ht_jr, hts⟩
      · exact ⟨ht_kr, ht_ks⟩
    ext z
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hz
      by_contra hne
      push Not at hne
      have h3 : 3 ≤ (K.switches p).card := by
        have hsub : ({r, s, z} : Finset V) ⊆ K.switches p := by
          intro a ha
          simp only [mem_insert, mem_singleton] at ha
          rcases ha with ha | ha | ha
          · rw [ha]; exact mem_filter.2 ⟨htrp.1.1, (isSwitch_iff_exists_target hK p r).2 ⟨s, htrp.1⟩⟩
          · rw [ha]; exact mem_filter.2 ⟨htrp.2.1, (isSwitch_iff_exists_target hK p s).2 ⟨r, htrp.2⟩⟩
          · rw [ha]; exact hz
        calc 3 = ({r, s, z} : Finset V).card := by
              rw [card_insert_of_notMem, card_pair hne.2.symm]
              simp [hrs, hne.1.symm]
          _ ≤ (K.switches p).card := card_le_card hsub
      obtain ⟨y0, hall0, _⟩ := lem_labels_three_switches hK h3
      have hrp : r ∈ K.switches p :=
        mem_filter.2 ⟨htrp.1.1, (isSwitch_iff_exists_target hK p r).2 ⟨s, htrp.1⟩⟩
      have hsp : s ∈ K.switches p :=
        mem_filter.2 ⟨htrp.2.1, (isSwitch_iff_exists_target hK p s).2 ⟨r, htrp.2⟩⟩
      have e1 := switchTarget_unique hK htrp.1 (hall0 r hrp)
      have e2 := switchTarget_unique hK htrp.2 (hall0 s hsp)
      exact hrs (e2.trans e1.symm)
    · rintro (hz | hz)
      · rw [hz]; exact mem_filter.2 ⟨htrp.1.1, (isSwitch_iff_exists_target hK p r).2 ⟨s, htrp.1⟩⟩
      · rw [hz]; exact mem_filter.2 ⟨htrp.2.1, (isSwitch_iff_exists_target hK p s).2 ⟨r, htrp.2⟩⟩
  refine ⟨fun p => by rw [hsw_part p, card_pair hrs], fun u _ hu w hw => ?_⟩
  rcases u with ⟨p, z⟩
  have hzp : z ∈ K.switches p := mem_filter.2 ⟨(mem_verts K _).1 hu.1, hu⟩
  rw [hsw_part p, mem_insert, mem_singleton] at hzp
  have hw_adj := (mem_nbrs K _ _).1 hw
  have hwp : w.2 ∈ K.switches w.1 := by
    rw [hsw_part w.1, mem_insert, mem_singleton]
    have htrp : K.isSwitchTarget p r s ∧ K.isSwitchTarget p s r := by
      rcases fin3_trichotomy i j k hjk hij hik p with rfl | rfl | rfl
      · exact ⟨htr, htx⟩
      · exact ⟨ht_jr, hts⟩
      · exact ⟨ht_kr, ht_ks⟩
    rcases hzp with rfl | rfl
    · have : w.2 = s :=
        switch_unique_nbr_in_part hK hu hw_adj (htrp.1.2 w.1 (K.adj_part_ne _ _ hw_adj).symm)
      exact Or.inr this
    · have : w.2 = r :=
        switch_unique_nbr_in_part hK hu hw_adj (htrp.2.2 w.1 (K.adj_part_ne _ _ hw_adj).symm)
      exact Or.inl this
  exact (mem_filter.1 hwp).2

/- Lemma `lem:inactive` and port bound `eq:ports` -/

def swMatched (K : TriGraph V) (i j : Fin 3) : Finset V :=
  (K.switches i).filter fun x => ∃ y ∈ K.switches j, K.adj (i, x) (j, y)

def swEdgeCount (K : TriGraph V) (i j : Fin 3) : ℕ :=
  (K.swMatched i j).card

lemma swEdgeCount_comm {K : TriGraph V} (hK : K.IsExact) (i j : Fin 3) :
    K.swEdgeCount i j = K.swEdgeCount j i := by
  unfold swEdgeCount
  have hbij : ∀ x ∈ K.swMatched i j, ∃! y, y ∈ K.swMatched j i ∧ K.adj (i, x) (j, y) := by
    intro x hx
    obtain ⟨hxsw, y, hysw, hadj⟩ := mem_filter.1 hx
    refine ⟨y, ⟨mem_filter.2 ⟨hysw, x, hxsw, K.adj_symm _ _ hadj⟩, hadj⟩, ?_⟩
    rintro y' ⟨_, hadj'⟩
    exact switch_unique_nbr_in_part hK (mem_filter.1 hxsw).2 hadj' hadj
  -- Count directed edges in both directions
  have h1 : ((K.swMatched i j ×ˢ K.swMatched j i).filter fun p => K.adj (i, p.1) (j, p.2)).card =
      (K.swMatched i j).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (mem_product.1 (mem_filter.1 hp).1).1
    · intro p1 hp1 p2 hp2 h
      have h1' := mem_filter.1 hp1
      have h2' := mem_filter.1 hp2
      have hx1 := (mem_product.1 h1'.1).1
      have hsw1 := (mem_filter.1 (mem_filter.1 hx1).1).2
      have h2adj : K.adj (i, p1.1) (j, p2.2) := h ▸ h2'.2
      exact Prod.ext h (switch_unique_nbr_in_part hK hsw1 h1'.2 h2adj)
    · intro x hx
      obtain ⟨y, ⟨hy, hadj⟩, _⟩ := hbij x hx
      exact ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hadj⟩, rfl⟩
  have h2 : ((K.swMatched i j ×ˢ K.swMatched j i).filter fun p => K.adj (i, p.1) (j, p.2)).card =
      (K.swMatched j i).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; exact (mem_product.1 (mem_filter.1 hp).1).2
    · intro p1 hp1 p2 hp2 h
      have h1' := mem_filter.1 hp1
      have h2' := mem_filter.1 hp2
      have hy1 := (mem_product.1 h1'.1).2
      have hsw1 := (mem_filter.1 (mem_filter.1 hy1).1).2
      have h2adj : K.adj (j, p1.2) (i, p2.1) := h ▸ K.adj_symm _ _ h2'.2
      exact Prod.ext (switch_unique_nbr_in_part hK hsw1 (K.adj_symm _ _ h1'.2) h2adj) h
    · intro y hy
      obtain ⟨hysw, x, hxsw, hadj⟩ := mem_filter.1 hy
      have hx : x ∈ K.swMatched i j := mem_filter.2 ⟨hxsw, y, hysw, K.adj_symm _ _ hadj⟩
      exact ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, K.adj_symm _ _ hadj⟩, rfl⟩
  exact h1.symm.trans h2

lemma sum_swDeg_ordClass {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3} (hij : i ≠ j) :
    ∑ x ∈ K.ordClass i j, K.swDeg (i, x) = (K.switches j).card - K.swEdgeCount i j := by
  rw [swEdgeCount_comm hK i j]
  -- Every unmatched switch in part j has its unique part-i neighbor in ordClass i j!
  set U := (K.switches j) \ (K.swMatched j i)
  have hU_card : U.card = (K.switches j).card - K.swEdgeCount j i := by
    show ((K.switches j) \ (K.swMatched j i)).card = (K.switches j).card - (K.swMatched j i).card
    exact card_sdiff_of_subset (filter_subset _ _)
  rw [← hU_card]
  -- Bijection between {(x, y) | x ∈ ordClass i j, y ∈ switches j, adj (i, x) (j, y)} and U
  have hsum : ∑ x ∈ K.ordClass i j, K.swDeg (i, x) =
      ((K.ordClass i j ×ˢ U).filter fun p => K.adj (i, p.1) (j, p.2)).card := by
    have hdeg_eq : ∀ x ∈ K.ordClass i j,
        K.swDeg (i, x) = (U.filter fun y => K.adj (i, x) (j, y)).card := by
      intro x hx
      unfold swDeg
      refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
      · intro w hw
        have hw' := mem_filter.1 hw
        obtain ⟨hw1, _⟩ := nbr_of_ordClass_mem K hx hw'.1
        have hysw : w.2 ∈ K.switches j := by
          refine mem_filter.2 ⟨(K.adj_mem _ _ ((mem_nbrs K _ _).1 hw'.1)).2 |> fun h => hw1 ▸ h, ?_⟩
          have : (j, w.2) = w := Prod.ext hw1.symm rfl
          rw [this]; exact hw'.2
        have hy_unmatched : w.2 ∉ K.swMatched j i := by
          intro hm
          obtain ⟨_, z, hzsw, hadj⟩ := mem_filter.1 hm
          have hw_adj : K.adj (j, w.2) (i, x) := by
            have : (j, w.2) = w := Prod.ext hw1.symm rfl
            rw [this]; exact K.adj_symm _ _ ((mem_nbrs K _ _).1 hw'.1)
          have hzx : z = x := switch_unique_nbr_in_part hK (mem_filter.1 hysw).2 hadj hw_adj
          subst hzx
          exact Finset.disjoint_left.1 (disjoint_switches_ordClass K i j) hzsw hx
        refine mem_filter.2 ⟨mem_sdiff.2 ⟨hysw, hy_unmatched⟩, ?_⟩
        have : (j, w.2) = w := Prod.ext hw1.symm rfl
        rw [this]; exact (mem_nbrs K _ _).1 hw'.1
      · intro w1 hw1 w2 hw2 h
        have h1 := (nbr_of_ordClass_mem K hx (mem_filter.1 hw1).1).1
        have h2 := (nbr_of_ordClass_mem K hx (mem_filter.1 hw2).1).1
        exact Prod.ext (h1.trans h2.symm) h
      · intro y hy
        have hy' := mem_filter.1 hy
        have hysw := (mem_sdiff.1 hy'.1).1
        exact ⟨(j, y), mem_filter.2 ⟨(mem_nbrs K _ _).2 hy'.2, (mem_filter.1 hysw).2⟩, rfl⟩
    rw [Finset.sum_congr rfl hdeg_eq]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp; exact (mem_product.1 (mem_filter.1 hp).1).2
  · intro p1 hp1 p2 hp2 h
    have h1 := mem_filter.1 hp1
    have h2 := mem_filter.1 hp2
    have hsw := (mem_filter.1 (mem_sdiff.1 (mem_product.1 h1.1).2).1).2
    have h2adj : K.adj (j, p1.2) (i, p2.1) := h ▸ K.adj_symm _ _ h2.2
    exact Prod.ext (switch_unique_nbr_in_part hK hsw (K.adj_symm _ _ h1.2) h2adj) h
  · intro y hy
    have hysw := (mem_sdiff.1 hy).1
    have hyum := (mem_sdiff.1 hy).2
    obtain ⟨x, hty⟩ := (isSwitch_iff_exists_target hK j y).1 (mem_filter.1 hysw).2
    have hadj : K.adj (j, y) (i, x) := hty.2 i hij
    have hx_not_sw : x ∉ K.switches i := fun hxsw =>
      hyum (mem_filter.2 ⟨hysw, x, hxsw, hadj⟩)
    have hx_ord : x ∈ K.ordClass i j := by
      have hx_mem : x ∈ K.parts i := (K.adj_mem _ _ hadj).2
      refine mem_filter.2 ⟨hx_mem, hij, hx_mem, ⟨(j, y), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj)⟩, ?_⟩
      intro w hw
      by_contra hwj
      exact hx_not_sw (mem_filter.2 ⟨hx_mem, (mem_verts K _).2 hx_mem, w, hw,
        (j, y), (mem_nbrs K _ _).2 (K.adj_symm _ _ hadj), hwj⟩)
    exact ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx_ord, hy⟩, K.adj_symm _ _ hadj⟩, rfl⟩

lemma lem_inactive_matching {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3}
    (hij : i ≠ j) (hin : ¬ K.isActive i j) :
    K.swEdgeCount i j = min (K.switches i).card (K.switches j).card := by
  have hle1 : K.swEdgeCount i j ≤ (K.switches i).card := card_le_card (filter_subset _ _)
  have hle2 : K.swEdgeCount i j ≤ (K.switches j).card := by
    rw [swEdgeCount_comm hK i j]; exact card_le_card (filter_subset _ _)
  have hdisj : K.ordClass i j = ∅ ∨ K.ordClass j i = ∅ := by
    unfold isActive at hin
    push Not at hin
    by_cases h1 : (K.ordClass i j).Nonempty
    · exact Or.inr (hin hij h1)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 h1)
  rcases hdisj with h1 | h2
  · have hsum := sum_swDeg_ordClass hK hij
    rw [h1, sum_empty] at hsum
    omega
  · have hsum := sum_swDeg_ordClass hK hij.symm
    rw [h2, sum_empty, swEdgeCount_comm hK j i] at hsum
    omega

lemma lem_inactive_structure {K : TriGraph V} (hK : K.IsExact) {i j : Fin 3}
    (hij : i ≠ j) (hin : ¬ K.isActive i j) :
    ((K.switches i).card = (K.switches j).card →
      K.ordClass i j = ∅ ∧ K.ordClass j i = ∅) ∧
    ((K.switches i).card < (K.switches j).card →
      K.ordClass j i = ∅ ∧
      1 ≤ (K.ordClass i j).card ∧
      (K.ordClass i j).card ≤ (K.switches j).card - (K.switches i).card ∧
      (((K.ordClass i j).card : ℚ) ^ 2 /
        (2 * (((K.ordClass i j).card : ℚ) + ((K.switches j).card - (K.switches i).card : ℕ))) ≤
        (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1))) := by
  have hm := lem_inactive_matching hK hij hin
  have hsum_ij := sum_swDeg_ordClass hK hij
  have hsum_ji := sum_swDeg_ordClass hK hij.symm
  rw [swEdgeCount_comm hK j i] at hsum_ji
  constructor
  · intro heq
    rw [hm, heq, min_self, Nat.sub_self] at hsum_ij hsum_ji
    have hdeg_pos : ∀ p q, ∀ x ∈ K.ordClass p q, K.ordClass q p = ∅ → 1 ≤ K.swDeg (p, x) := by
      intro p q x hx hqe
      rw [← ordClass_deg_eq_swDeg_of_empty K hx hqe]
      exact Finset.card_pos.2 (mem_filter.1 hx).2.2.2.1
    have hdisj : K.ordClass i j = ∅ ∨ K.ordClass j i = ∅ := by
      unfold isActive at hin; push Not at hin
      by_cases h1 : (K.ordClass i j).Nonempty
      · exact Or.inr (hin hij h1)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 h1)
    rcases hdisj with h1 | h2
    · refine ⟨h1, ?_⟩
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos := hdeg_pos j i y hy h1
      have hle : K.swDeg (j, y) ≤ ∑ z ∈ K.ordClass j i, K.swDeg (j, z) :=
        Finset.single_le_sum (f := fun z => K.swDeg (j, z)) (fun _ _ => Nat.zero_le _) hy
      omega
    · refine ⟨?_, h2⟩
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos := hdeg_pos i j x hx h2
      have hle : K.swDeg (i, x) ≤ ∑ z ∈ K.ordClass i j, K.swDeg (i, z) :=
        Finset.single_le_sum (f := fun z => K.swDeg (i, z)) (fun _ _ => Nat.zero_le _) hx
      omega
  · intro hlt
    have hm' : K.swEdgeCount i j = (K.switches i).card := by rw [hm]; omega
    rw [hm'] at hsum_ij hsum_ji
    rw [Nat.sub_self] at hsum_ji
    have hji_empty : K.ordClass j i = ∅ := by
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hij_empty : K.ordClass i j = ∅ := by
        by_contra hne'
        exact hin ⟨hij, Finset.nonempty_iff_ne_empty.2 hne', Finset.nonempty_iff_ne_empty.2 hne⟩
      rw [hij_empty, sum_empty] at hsum_ij
      omega
    have hdeg_eq : ∀ x ∈ K.ordClass i j, K.deg (i, x) = K.swDeg (i, x) :=
      fun x hx => ordClass_deg_eq_swDeg_of_empty K hx hji_empty
    have hdeg_pos : ∀ x ∈ K.ordClass i j, 1 ≤ K.swDeg (i, x) := by
      intro x hx
      rw [← hdeg_eq x hx]
      exact Finset.card_pos.2 (mem_filter.1 hx).2.2.2.1
    have hne_ij : (K.ordClass i j).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.1 hemp, sum_empty] at hsum_ij
      omega
    have hcard_le : (K.ordClass i j).card ≤ (K.switches j).card - (K.switches i).card := by
      calc (K.ordClass i j).card = ∑ _x ∈ K.ordClass i j, 1 := by simp
        _ ≤ ∑ x ∈ K.ordClass i j, K.swDeg (i, x) := Finset.sum_le_sum hdeg_pos
        _ = (K.switches j).card - (K.switches i).card := hsum_ij
    have hcauchy : ((K.ordClass i j).card : ℚ) ^ 2 /
        (∑ x ∈ K.ordClass i j, ((K.deg (i, x) : ℚ) + 1)) ≤
        ∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1) :=
      cauchy_inv_sum_div (K.ordClass i j) (fun x => (K.deg (i, x) : ℚ) + 1)
        (fun x _ => by positivity) hne_ij
    have hsum_deg : ∑ x ∈ K.ordClass i j, ((K.deg (i, x) : ℚ) + 1) =
        ((K.ordClass i j).card : ℚ) + ((K.switches j).card - (K.switches i).card : ℕ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : ∑ x ∈ K.ordClass i j, (K.deg (i, x) : ℚ) =
          ((K.switches j).card - (K.switches i).card : ℕ) := by
        rw [← hsum_ij, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        exact_mod_cast hdeg_eq x hx
      rw [h1]; ring
    rw [hsum_deg] at hcauchy
    refine ⟨hji_empty, Finset.card_pos.2 hne_ij, hcard_le, ?_⟩
    set rQ : ℚ := ((K.ordClass i j).card : ℚ)
    set dQ : ℚ := (((K.switches j).card - (K.switches i).card : ℕ) : ℚ)
    have heq2 : rQ ^ 2 / (2 * (rQ + dQ)) = (1 / 2 : ℚ) * (rQ ^ 2 / (rQ + dQ)) := by
      rw [mul_comm (2 : ℚ), ← div_div]; ring
    rw [heq2]
    linarith

/- Port redistribution helper: for any pair {i, j} -/

lemma active_pair_port_bound (K : TriGraph V) {i j : Fin 3} (hact : K.isActive i j) :
    P (K.ordClass i j).card (K.ordClass j i).card ≤
      (1 / 2 : ℚ) * (∑ x ∈ K.ordClass i j, (1 : ℚ) / (K.deg (i, x) + 1)) +
      (1 / 2 : ℚ) * (∑ y ∈ K.ordClass j i, (1 : ℚ) / (K.deg (j, y) + 1)) +
      ((∑ x ∈ K.ordClass i j, K.swDeg (i, x) : ℕ) : ℚ) / 12 +
      ((∑ y ∈ K.ordClass j i, K.swDeg (j, y) : ℕ) : ℚ) / 12 := by
  have h1 : ∀ x ∈ K.ordClass i j,
      (1 : ℚ) / (2 * (((K.ordClass j i).card : ℚ) + 1)) ≤
        (1 : ℚ) / (2 * ((K.deg (i, x) : ℚ) + 1)) + (K.swDeg (i, x) : ℚ) / 12 := by
    intro x hx
    have hdeg := ordClass_deg_le K hx
    have hle : (1 : ℚ) / (2 * (((K.ordClass j i).card : ℚ) + (K.swDeg (i, x) : ℚ) + 1)) ≤
        (1 : ℚ) / (2 * ((K.deg (i, x) : ℚ) + 1)) := by
      have hd : (K.deg (i, x) : ℚ) ≤ (K.ordClass j i).card + K.swDeg (i, x) := by exact_mod_cast hdeg
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hloss := port_active_loss_k (K.ordClass j i).card (K.swDeg (i, x))
      (Finset.card_pos.2 hact.2.2)
    linarith
  have h2 : ∀ y ∈ K.ordClass j i,
      (1 : ℚ) / (2 * (((K.ordClass i j).card : ℚ) + 1)) ≤
        (1 : ℚ) / (2 * ((K.deg (j, y) : ℚ) + 1)) + (K.swDeg (j, y) : ℚ) / 12 := by
    intro y hy
    have hdeg := ordClass_deg_le K hy
    have hle : (1 : ℚ) / (2 * (((K.ordClass i j).card : ℚ) + (K.swDeg (j, y) : ℚ) + 1)) ≤
        (1 : ℚ) / (2 * ((K.deg (j, y) : ℚ) + 1)) := by
      have hd : (K.deg (j, y) : ℚ) ≤ (K.ordClass i j).card + K.swDeg (j, y) := by exact_mod_cast hdeg
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hloss := port_active_loss_k (K.ordClass i j).card (K.swDeg (j, y))
      (Finset.card_pos.2 hact.2.1)
    linarith
  have s1 := Finset.sum_le_sum h1
  have s2 := Finset.sum_le_sum h2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Nat.cast_sum] at s1 s2
  have eq1 : ∑ x ∈ K.ordClass i j, (1 : ℚ) / (2 * ((K.deg (i, x) : ℚ) + 1)) =
      (1 / 2 : ℚ) * ∑ x ∈ K.ordClass i j, (1 : ℚ) / ((K.deg (i, x) : ℚ) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by field_simp
  have eq2 : ∑ y ∈ K.ordClass j i, (1 : ℚ) / (2 * ((K.deg (j, y) : ℚ) + 1)) =
      (1 / 2 : ℚ) * ∑ y ∈ K.ordClass j i, (1 : ℚ) / ((K.deg (j, y) : ℚ) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by field_simp
  rw [eq1] at s1
  rw [eq2] at s2
  unfold P
  have eqP : (1 / 2 : ℚ) * (((K.ordClass i j).card : ℚ) / ((K.ordClass j i).card + 1) +
      ((K.ordClass j i).card : ℚ) / ((K.ordClass i j).card + 1)) =
      ((K.ordClass i j).card : ℚ) * (1 / (2 * (((K.ordClass j i).card : ℚ) + 1))) +
      ((K.ordClass j i).card : ℚ) * (1 / (2 * (((K.ordClass i j).card : ℚ) + 1))) := by
    field_simp
  linarith

lemma sum_switches_contrib {K : TriGraph V} (hK : K.IsExact) (i : Fin 3) :
    (1 / 2 : ℚ) * ∑ x ∈ K.switches i, (1 : ℚ) / (K.deg (i, x) + 1) =
      ((K.switches i).card : ℚ) / 6 := by
  have hterm : ∀ x ∈ K.switches i, (1 : ℚ) / (K.deg (i, x) + 1) = 1 / 3 := by
    intro x hx
    rw [switch_deg_eq_two hK (mem_filter.1 hx).2]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

end TriGraph

end Erdos643Rank3
end Mod_Rank3

end Erdos643
