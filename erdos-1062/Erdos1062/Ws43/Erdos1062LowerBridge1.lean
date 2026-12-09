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
public import Erdos1062.Ws43.Erdos1062ClosureCheck
public import Erdos1062.Ws43.Erdos1062Lower

/-!
# Erdős Problem 1062 — Lower Bound Bridge (Part 1: Arithmetic, Intervals, Windows)
-/


@[expose] public section

namespace Erdos1062LowerBridge

set_option Elab.async false

open Erdos1062Closure

/- ### Section 1: Rational Arithmetic and Farkas Soundness -/

def qVal (x : Erdos1062Closure.QRat) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

def nVal (x : NRat) : ℚ := (x.1 : ℚ) / (x.2 : ℚ)

lemma qLe_iff {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    Erdos1062Closure.qLe x y = true ↔ qVal x ≤ qVal y := by
  simp only [Erdos1062Closure.qLe, decide_eq_true_eq, qVal]
  have hx0 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hy0 : (0 : ℚ) < y.2 := by exact_mod_cast hy
  rw [div_le_div_iff₀ hx0 hy0]
  exact_mod_cast Iff.rfl

lemma qLt_iff {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    Erdos1062Closure.qLt x y = true ↔ qVal x < qVal y := by
  simp only [Erdos1062Closure.qLt, decide_eq_true_eq, qVal]
  have hx0 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hy0 : (0 : ℚ) < y.2 := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hx0 hy0]
  exact_mod_cast Iff.rfl

lemma qEq_iff {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    Erdos1062Closure.qEq x y = true ↔ qVal x = qVal y := by
  simp only [Erdos1062Closure.qEq, decide_eq_true_eq, qVal]
  have hx0 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hy0 : (0 : ℚ) < y.2 := by exact_mod_cast hy
  rw [div_eq_div_iff hx0.ne' hy0.ne']
  exact_mod_cast Iff.rfl

lemma qAdd_pos {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (qAdd x y).2 := by
  unfold qAdd
  split_ifs <;> simp_all

lemma qAdd_val {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qVal (qAdd x y) = qVal x + qVal y := by
  have hx0 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy0 : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold qAdd qVal
  split_ifs with h1 h2 h3 h4 h5
  · simp_all
  · simp_all
  · have h3' : x.2 = y.2 := by simpa using h3
    rw [h3']; push_cast; field_simp
  · have hd : y.2 ∣ x.2 := Nat.dvd_of_mod_eq_zero (by simpa using h4)
    have hmul : (y.2 : ℚ) * (((x.2 : ℤ) / (y.2 : ℤ) : ℤ) : ℚ) = (x.2 : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr hd)
    push_cast; field_simp; rw [← hmul]; ring
  · have hd : x.2 ∣ y.2 := Nat.dvd_of_mod_eq_zero (by simpa using h5)
    have hmul : (x.2 : ℚ) * (((y.2 : ℤ) / (x.2 : ℤ) : ℤ) : ℚ) = (y.2 : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr hd)
    push_cast; field_simp; rw [← hmul]; ring
  · push_cast; field_simp

lemma qSub_pos {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (qSub x y).2 := by
  unfold qSub
  split_ifs <;> simp_all

lemma qSub_val {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qVal (qSub x y) = qVal x - qVal y := by
  have hx0 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy0 : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold qSub qVal
  split_ifs with h2 h3 h4 h5
  · simp_all
  · have h3' : x.2 = y.2 := by simpa using h3
    rw [h3']; push_cast; field_simp
  · have hd : y.2 ∣ x.2 := Nat.dvd_of_mod_eq_zero (by simpa using h4)
    have hmul : (y.2 : ℚ) * (((x.2 : ℤ) / (y.2 : ℤ) : ℤ) : ℚ) = (x.2 : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr hd)
    push_cast; field_simp; rw [← hmul]; ring
  · have hd : x.2 ∣ y.2 := Nat.dvd_of_mod_eq_zero (by simpa using h5)
    have hmul : (x.2 : ℚ) * (((y.2 : ℤ) / (x.2 : ℤ) : ℤ) : ℚ) = (y.2 : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr hd)
    push_cast; field_simp; rw [← hmul]; ring
  · push_cast; field_simp

lemma qMul_pos {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (qMul x y).2 := by
  unfold qMul
  split_ifs <;> simp_all

lemma qMul_val {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qVal (qMul x y) = qVal x * qVal y := by
  have hx0 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy0 : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold qMul qVal
  split_ifs with h1 h2
  · rcases Bool.or_eq_true _ _ |>.mp h1 with h | h <;> simp_all
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨h2a, h2b⟩
    simp [h2a, h2b]
  · push_cast; field_simp

lemma qNeg_pos {x : Erdos1062Closure.QRat} (hx : 0 < x.2) : 0 < (qNeg x).2 := hx

lemma qNeg_val (x : Erdos1062Closure.QRat) : qVal (qNeg x) = -qVal x := by
  simp [qNeg, qVal, neg_div]

lemma nLe_iff {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    nLe x y = true ↔ nVal x ≤ nVal y := by
  simp only [nLe, Nat.ble_eq, nVal]
  have hx0 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hy0 : (0 : ℚ) < y.2 := by exact_mod_cast hy
  rw [div_le_div_iff₀ hx0 hy0]
  exact_mod_cast Iff.rfl

lemma nLt_iff {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    nLt x y = true ↔ nVal x < nVal y := by
  simp only [nLt, Nat.ble_eq, nVal]
  have hx0 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hy0 : (0 : ℚ) < y.2 := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hx0 hy0]
  constructor
  · intro h; exact_mod_cast (by omega : x.1 * y.2 < y.1 * x.2)
  · intro h
    have h' : x.1 * y.2 < y.1 * x.2 := by exact_mod_cast h
    omega

lemma nMul_pos {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (nMul x y).2 := by
  unfold nMul
  split_ifs <;> simp_all

lemma nMul_val {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    nVal (nMul x y) = nVal x * nVal y := by
  have hx0 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy0 : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold nMul nVal
  split_ifs with h1 h2
  · rcases Bool.or_eq_true _ _ |>.mp h1 with h | h <;> simp_all
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨h2a, h2b⟩
    simp [h2a, h2b]
  · push_cast; field_simp

lemma nMax_pos {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (nMax x y).2 := by
  unfold nMax; split_ifs <;> assumption

lemma nMax_val {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    nVal (nMax x y) = max (nVal x) (nVal y) := by
  unfold nMax
  split_ifs with h
  · rw [nLe_iff hx hy] at h; exact (max_eq_right h).symm
  · have h' : nVal y < nVal x := by
      by_contra hle
      exact h ((nLe_iff hx hy).mpr (not_lt.mp hle))
    exact (max_eq_left h'.le).symm

lemma nMin_pos {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (nMin x y).2 := by
  unfold nMin; split_ifs <;> assumption

lemma nMin_val {x y : NRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    nVal (nMin x y) = min (nVal x) (nVal y) := by
  unfold nMin
  split_ifs with h
  · rw [nLe_iff hx hy] at h; exact (min_eq_left h).symm
  · have h' : nVal y < nVal x := by
      by_contra hle
      exact h ((nLe_iff hx hy).mpr (not_lt.mp hle))
    exact (min_eq_right h'.le).symm

lemma toNRat_pos {q : Erdos1062Closure.QRat} (hq : 0 < q.2) : 0 < (toNRat q).2 := hq

lemma toNRat_val {q : Erdos1062Closure.QRat} (hq : 0 ≤ q.1) :
    nVal (toNRat q) = qVal q := by
  simp only [toNRat, nVal, qVal]
  have hcast : ((q.1.toNat : ℤ) : ℚ) = (q.1 : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hq
  rw [← hcast]
  push_cast
  rfl

def evalTerm (env : Nat → ℚ) (t : Term) : ℚ :=
  (t.1.map (fun (k, c) => qVal c * env k)).sum + qVal t.2

def termPos (t : Term) : Prop :=
  (∀ p ∈ t.1, 0 < p.2.2 ∧ (p.1 = 0 ∨ p.1 = 1)) ∧ 0 < t.2.2

def termVarsLt23 (t : Term) : Prop :=
  ∀ p ∈ t.1, p.1 < 23

def evalIneq (env : Nat → ℚ) (iq : Ineq) : Prop :=
  let lhs := (iq.coeffs.map (fun (k, c) => qVal c * env k)).sum
  if iq.strict then lhs < qVal iq.rhs else lhs ≤ qVal iq.rhs

def ineqPos (iq : Ineq) : Prop :=
  (∀ p ∈ iq.coeffs, 0 < p.2.2) ∧ 0 < iq.rhs.2

def ineqVarsLt23 (iq : Ineq) : Prop :=
  ∀ p ∈ iq.coeffs, p.1 < 23

lemma listGetD_mem {α : Type} (l : List α) (n : Nat) (d : α) (hn : n < l.length) :
    listGetD l n d ∈ l := by
  induction l generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp [listGetD]
    | succ k =>
      simp only [listGetD]
      exact List.mem_cons_of_mem x (ih k (by simpa using hn))

lemma listGetD_eq_getElem {α : Type} (l : List α) (n : Nat) (d : α) (hn : n < l.length) :
    listGetD l n d = l[n] := by
  induction l generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k (by simpa using hn)

lemma listSetAdd_length (l : List Erdos1062Closure.QRat) (idx : Nat)
    (dv : Erdos1062Closure.QRat) : (listSetAdd l idx dv).length = l.length := by
  induction l generalizing idx with
  | nil => simp [listSetAdd]
  | cons x xs ih =>
    cases idx with
    | zero => simp [listSetAdd]
    | succ k => simp [listSetAdd, ih]

lemma iNonneg_iff {z : Int} : iNonneg z = true ↔ 0 ≤ z := by
  cases z <;> simp [iNonneg]

lemma iNeg_iff {z : Int} : iNeg z = true ↔ z < 0 := by
  cases z with
  | ofNat n => simp [iNeg]
  | negSucc n => simp [iNeg]

lemma iZero_iff {z : Int} : iZero z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => change true = true ↔ (0 : Int) = 0; simp
    | succ k => change false = true ↔ Int.ofNat (k + 1) = 0; simp; omega
  | negSucc n => simp [iZero]

lemma qAddF_pos {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (qAddF x y).2 := by
  unfold qAddF
  split_ifs <;> simp_all

lemma qAddF_val {x y : Erdos1062Closure.QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qVal (qAddF x y) = qVal x + qVal y := by
  have hx0 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy0 : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold qAddF qVal
  split_ifs with h1 h2 h3 h4 h5
  · rw [iZero_iff.mp h1]; simp
  · rw [iZero_iff.mp h2]; simp
  · have h3' : x.2 = y.2 := Nat.beq_eq.mp h3
    rw [h3']; change ((x.1 + y.1 : ℤ) : ℚ) / (y.2 : ℚ) = _; push_cast; field_simp
  · have hd : y.2 ∣ x.2 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h4)
    have hmul : (y.2 : ℚ) * (((x.2 / y.2 : ℕ) : ℚ)) = (x.2 : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    change ((x.1 + y.1 * ((x.2 / y.2 : ℕ) : ℤ) : ℤ) : ℚ) / (x.2 : ℚ) = _
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp; rw [← hmul]; ring
  · have hd : x.2 ∣ y.2 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h5)
    have hmul : (x.2 : ℚ) * (((y.2 / x.2 : ℕ) : ℚ)) = (y.2 : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    change ((x.1 * ((y.2 / x.2 : ℕ) : ℤ) + y.1 : ℤ) : ℚ) / (y.2 : ℚ) = _
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp; rw [← hmul]; ring
  · change ((x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ) : ℤ) : ℚ) / ((x.2 * y.2 : ℕ) : ℚ) = _
    push_cast; field_simp

lemma qMulNatF_pos {x : Erdos1062Closure.QRat} (w : Nat) (hx : 0 < x.2) :
    0 < (qMulNatF x w).2 := by
  unfold qMulNatF
  split_ifs <;> simp [hx]

lemma qMulNatF_val {x : Erdos1062Closure.QRat} (w : Nat) (_hx : 0 < x.2) :
    qVal (qMulNatF x w) = qVal x * (w : ℚ) := by
  unfold qMulNatF qVal
  split_ifs with h1
  · rw [iZero_iff.mp h1]; simp
  · change ((x.1 * (w : ℤ) : ℤ) : ℚ) / (x.2 : ℚ) = _
    push_cast; ring

lemma listSetAdd_pos (l : List Erdos1062Closure.QRat) (idx : Nat) (dv : Erdos1062Closure.QRat)
    (hl : ∀ c ∈ l, 0 < c.2) (hdv : 0 < dv.2) :
    ∀ c ∈ listSetAdd l idx dv, 0 < c.2 := by
  induction l generalizing idx with
  | nil => intro c hc; simp [listSetAdd] at hc
  | cons x xs ih =>
    cases idx with
    | zero =>
      intro c hc
      simp only [listSetAdd, List.mem_cons] at hc
      rcases hc with rfl | hxs
      · exact qAddF_pos (hl x List.mem_cons_self) hdv
      · exact hl c (List.mem_cons_of_mem x hxs)
    | succ k =>
      intro c hc
      simp only [listSetAdd, List.mem_cons] at hc
      rcases hc with rfl | hxs
      · exact hl c List.mem_cons_self
      · exact ih k (fun z hz => hl z (List.mem_cons_of_mem x hz)) c hxs

lemma listGetD_listSetAdd (l : List Erdos1062Closure.QRat) (idx k : Nat)
    (dv : Erdos1062Closure.QRat) (hl : ∀ c ∈ l, 0 < c.2) (hdv : 0 < dv.2)
    (hidx : idx < l.length) :
    qVal (listGetD (listSetAdd l idx dv) k (0, 1)) =
      qVal (listGetD l k (0, 1)) + (if k = idx then qVal dv else 0) := by
  induction l generalizing idx k with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases k with
      | zero =>
        simp only [listSetAdd, listGetD, ↓reduceIte]
        exact qAddF_val (hl x List.mem_cons_self) hdv
      | succ k' =>
        simp [listSetAdd, listGetD]
    | succ idx' =>
      cases k with
      | zero =>
        simp [listSetAdd, listGetD]
      | succ k' =>
        simp only [listSetAdd, listGetD, Nat.succ.injEq]
        exact ih idx' k' (fun z hz => hl z (List.mem_cons_of_mem x hz)) (by simpa using hidx)

lemma listSetAdd_sum (l : List Erdos1062Closure.QRat) (idx : Nat) (dv : Erdos1062Closure.QRat)
    (env : Nat → ℚ) (hlen : l.length = 23) (hl : ∀ c ∈ l, 0 < c.2)
    (hdv : 0 < dv.2) (hidx : idx < 23) :
    (∑ k ∈ Finset.range 23, qVal (listGetD (listSetAdd l idx dv) k (0, 1)) * env k) =
      (∑ k ∈ Finset.range 23, qVal (listGetD l k (0, 1)) * env k) + qVal dv * env idx := by
  have hcongr : ∑ k ∈ Finset.range 23, qVal (listGetD (listSetAdd l idx dv) k (0, 1)) * env k =
      ∑ k ∈ Finset.range 23,
        (qVal (listGetD l k (0, 1)) * env k + (if k = idx then qVal dv * env k else 0)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [listGetD_listSetAdd l idx k dv hl hdv (by omega)]
    split_ifs <;> ring
  rw [hcongr, Finset.sum_add_distrib]
  simp [Finset.mem_range.mpr hidx]

lemma coeffs_foldl_sum (coeffs : List (Nat × Erdos1062Closure.QRat))
    (cols : List Erdos1062Closure.QRat) (w : Nat) (env : Nat → ℚ)
    (hlen : cols.length = 23) (hcols : ∀ c ∈ cols, 0 < c.2)
    (hpos : ∀ p ∈ coeffs, 0 < p.2.2) (hlt : ∀ p ∈ coeffs, p.1 < 23) :
    let cols' := coeffs.foldl (fun cs (k, c) => listSetAdd cs k (qMulNatF c w)) cols
    cols'.length = 23 ∧ (∀ c ∈ cols', 0 < c.2) ∧
    (∑ k ∈ Finset.range 23, qVal (listGetD cols' k (0, 1)) * env k) =
      (∑ k ∈ Finset.range 23, qVal (listGetD cols k (0, 1)) * env k) +
        (coeffs.map (fun (k, c) => qVal c * env k)).sum * (w : ℚ) := by
  induction coeffs generalizing cols with
  | nil => exact ⟨hlen, hcols, by simp⟩
  | cons p ps ih =>
    rcases p with ⟨k, c⟩
    have hc_pos : 0 < c.2 := hpos (k, c) List.mem_cons_self
    have hk_lt : k < 23 := hlt (k, c) List.mem_cons_self
    have hmul_pos : 0 < (qMulNatF c w).2 := qMulNatF_pos w hc_pos
    have hlen1 : (listSetAdd cols k (qMulNatF c w)).length = 23 := by
      rw [listSetAdd_length, hlen]
    have hcols1 : ∀ z ∈ listSetAdd cols k (qMulNatF c w), 0 < z.2 :=
      listSetAdd_pos cols k (qMulNatF c w) hcols hmul_pos
    have hsum1 := listSetAdd_sum cols k (qMulNatF c w) env hlen hcols hmul_pos hk_lt
    have hih := ih (listSetAdd cols k (qMulNatF c w)) hlen1 hcols1
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    refine ⟨hih.1, hih.2.1, ?_⟩
    change (∑ i ∈ Finset.range 23,
        qVal (listGetD (ps.foldl _ (listSetAdd cols k (qMulNatF c w))) i (0, 1)) * env i) = _
    rw [hih.2.2, hsum1, qMulNatF_val w hc_pos]
    simp only [List.map_cons, List.sum_cons]
    ring

lemma checkFarkasGo_sound (ineqs : List Ineq) (nLen : Nat) (hnLen : nLen = ineqs.length)
    (pairs : List (Nat × Nat))
    (cols : List Erdos1062Closure.QRat) (rhsSum : Erdos1062Closure.QRat) (hasStrict : Bool)
    (env : Nat → ℚ)
    (hineq : ∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (henv : ∀ k < 23, 0 ≤ env k)
    (hlen : cols.length = 23) (hcols : ∀ c ∈ cols, 0 < c.2) (hrhs : 0 < rhsSum.2)
    (hle : ∑ k ∈ Finset.range 23, qVal (listGetD cols k (0, 1)) * env k ≤ qVal rhsSum)
    (hst : hasStrict = true →
      ∑ k ∈ Finset.range 23, qVal (listGetD cols k (0, 1)) * env k < qVal rhsSum)
    (hchk : checkFarkasGo ineqs nLen pairs cols rhsSum hasStrict = true) : False := by
  induction pairs generalizing cols rhsSum hasStrict with
  | nil =>
    simp only [checkFarkasGo, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hchk
    have hnonneg : ∀ k < 23, 0 ≤ qVal (listGetD cols k (0, 1)) := by
      intro k hk
      have hmem : listGetD cols k (0, 1) ∈ cols := listGetD_mem cols k (0, 1) (by omega)
      have h01 : 0 ≤ (listGetD cols k (0, 1)).1 := iNonneg_iff.mp (hchk.1 _ hmem)
      unfold qVal
      exact div_nonneg (by exact_mod_cast h01) (by exact_mod_cast (hcols _ hmem).le)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 23, qVal (listGetD cols k (0, 1)) * env k := by
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_range] at hk
      exact mul_nonneg (hnonneg k hk) (henv k hk)
    rcases hchk.2 with hlt | ⟨heq, hstrict⟩
    · have hneg : rhsSum.1 < 0 := iNeg_iff.mp hlt
      have hrhs_neg : qVal rhsSum < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hneg) (by exact_mod_cast hrhs)
      linarith
    · have hz : rhsSum.1 = 0 := iZero_iff.mp heq
      have hrhs_zero : qVal rhsSum = 0 := by simp [qVal, hz]
      have hlt := hst hstrict
      linarith
  | cons p rest ih =>
    rcases p with ⟨idx, w⟩
    simp only [checkFarkasGo] at hchk
    split_ifs at hchk with hw0 hidx
    have hidx_lt : idx < ineqs.length := by
      have hnb : ¬(nLen ≤ idx) := by simpa [Nat.ble_eq] using hidx
      omega
    set ineq := listGetD ineqs (Nat.sub (Nat.sub nLen 1) idx) ⟨[], (0, 1), false⟩
    have hineq_mem : ineq ∈ ineqs := listGetD_mem ineqs _ _ (by change nLen - 1 - idx < ineqs.length; omega)
    rcases hineq ineq hineq_mem with ⟨⟨hpos_c, hpos_r⟩, hlt_v, heval⟩
    have hw_pos : (0 : ℚ) < (w : ℚ) := by
      have hw_ne : w ≠ 0 := by simpa [Nat.beq_eq] using hw0
      have : 0 < w := Nat.pos_of_ne_zero hw_ne
      exact_mod_cast this
    have hfold := coeffs_foldl_sum ineq.coeffs cols w env hlen hcols hpos_c hlt_v
    have heval' : (ineq.coeffs.map (fun (k, c) => qVal c * env k)).sum ≤ qVal ineq.rhs := by
      unfold evalIneq at heval
      split_ifs at heval <;> linarith
    have hle' : ∑ k ∈ Finset.range 23, qVal (listGetD
        (ineq.coeffs.foldl (fun cs (k, c) => listSetAdd cs k (qMulNatF c w)) cols) k (0, 1)) * env k
        ≤ qVal (qAddF rhsSum (qMulNatF ineq.rhs w)) := by
      rw [hfold.2.2, qAddF_val hrhs (qMulNatF_pos w hpos_r), qMulNatF_val w hpos_r]
      have hmul_le : (ineq.coeffs.map (fun (k, c) => qVal c * env k)).sum * (w : ℚ) ≤
          qVal ineq.rhs * (w : ℚ) := mul_le_mul_of_nonneg_right heval' hw_pos.le
      linarith
    have hst' : (hasStrict || ineq.strict) = true →
        ∑ k ∈ Finset.range 23, qVal (listGetD
          (ineq.coeffs.foldl (fun cs (k, c) => listSetAdd cs k (qMulNatF c w)) cols) k (0, 1)) * env k
          < qVal (qAddF rhsSum (qMulNatF ineq.rhs w)) := by
      intro hor
      rw [hfold.2.2, qAddF_val hrhs (qMulNatF_pos w hpos_r), qMulNatF_val w hpos_r]
      rcases Bool.or_eq_true _ _ |>.mp hor with h1 | h2
      · have hlt1 := hst h1
        have hmul_le : (ineq.coeffs.map (fun (k, c) => qVal c * env k)).sum * (w : ℚ) ≤
            qVal ineq.rhs * (w : ℚ) := mul_le_mul_of_nonneg_right heval' hw_pos.le
        linarith
      · unfold evalIneq at heval
        rw [ite_eq_left h2] at heval
        have hmul_lt : (ineq.coeffs.map (fun (k, c) => qVal c * env k)).sum * (w : ℚ) <
            qVal ineq.rhs * (w : ℚ) := mul_lt_mul_of_pos_right heval hw_pos
        linarith
    exact ih _ (qAddF rhsSum (qMulNatF ineq.rhs w)) (hasStrict || ineq.strict) hfold.1 hfold.2.1
      (qAddF_pos hrhs (qMulNatF_pos w hpos_r)) hle' hst' hchk

lemma checkFarkas_sound (ineqs : List Ineq) (pairs : List (Nat × Nat)) (env : Nat → ℚ)
    (hineq : ∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (henv : ∀ k < 23, 0 ≤ env k)
    (hchk : checkFarkas ineqs pairs = true) : False := by
  unfold checkFarkas at hchk
  cases pairs with
  | nil => simp at hchk
  | cons p ps =>
    refine checkFarkasGo_sound ineqs ineqs.length rfl (p :: ps) (List.replicate 23 (0, 1))
      (0, 1) false env hineq henv (by simp) ?_ (by norm_num) ?_ (by simp) hchk
    · intro c hc
      rw [List.mem_replicate] at hc
      rw [hc.2]
      norm_num
    · have : ∑ k ∈ Finset.range 23,
          qVal (listGetD (List.replicate 23 (0, 1)) k (0, 1)) * env k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        have hmem : listGetD (List.replicate 23 ((0 : ℤ), (1 : ℕ))) k (0, 1) = (0, 1) :=
          (List.mem_replicate.mp (listGetD_mem _ _ _ (by simpa using hk))).2
        rw [hmem]; simp [qVal]
      rw [this]
      simp [qVal]

/- ### Section 2: Interval Lookup and Node Valuation Soundness -/

lemma xBps_pos : xBps.all (fun q => decide (0 < q.1 ∧ 0 < q.2)) = true := by decide +kernel
lemma yBps_pos : yBps.all (fun q => decide (0 < q.1 ∧ 0 < q.2)) = true := by decide +kernel
lemma allNodes_len : allNodes.length = 21 := by decide +kernel
lemma allNodes_sum_le_5 :
    allNodes.all (fun ij => decide (ij.1 + ij.2 ≤ 5)) = true := by decide +kernel
lemma allNodes_nodeIdx :
    (List.range 21).all (fun k => nodeIdx (listGetD allNodes k (0, 0)) == k + 2) = true := by
  decide +kernel

lemma nodeIdx_lt23 {ij : Nat × Nat} (h : ij.1 + ij.2 ≤ 5) : nodeIdx ij < 23 := by
  dsimp only [nodeIdx]
  have h1 : (ij.1 + ij.2) * (ij.1 + ij.2 + 1) ≤ 30 := by
    have : ij.1 + ij.2 ≤ 5 := h
    nlinarith
  have h2 : (ij.1 + ij.2) * (ij.1 + ij.2 + 1) / 2 ≤ 15 := by omega
  omega

lemma nodeIdx_ge2 (ij : Nat × Nat) : 2 ≤ nodeIdx ij := by
  dsimp only [nodeIdx]; omega

lemma checkChainGo_mem (l : List Erdos1062Closure.QRat) (lo hi : Erdos1062Closure.QRat)
    (hpos : ∀ q ∈ lo :: l, 0 < q.2) (hhi : 0 < hi.2)
    (hc : checkChainGo hi lo l = true) (x : ℚ) (hlo : qVal lo < x) (hx : x ≤ qVal hi) :
    ∃ i < l.length, qVal (listGetD (lo :: l) i (0, 1)) < x ∧
      x ≤ qVal (listGetD (lo :: l) (i + 1) (0, 1)) := by
  induction l generalizing lo with
  | nil =>
    simp only [checkChainGo] at hc
    rw [qEq_iff (hpos lo List.mem_cons_self) hhi] at hc
    linarith
  | cons y ys ih =>
    simp only [checkChainGo, Bool.and_eq_true] at hc
    have hy_pos : 0 < y.2 := hpos y (List.mem_cons_of_mem lo List.mem_cons_self)
    rw [qLt_iff (hpos lo List.mem_cons_self) hy_pos] at hc
    by_cases hxy : x ≤ qVal y
    · exact ⟨0, by simp, hlo, hxy⟩
    · have hlt : qVal y < x := lt_of_not_ge hxy
      obtain ⟨i, hi_lt, h1, h2⟩ :=
        ih y (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hys
          · exact hy_pos
          · exact hpos q (List.mem_cons_of_mem lo (List.mem_cons_of_mem y hys))) hc.2 hlt
      exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi_lt, h1, h2⟩

lemma checkChain_mem (l : List Erdos1062Closure.QRat) (lo hi : Erdos1062Closure.QRat)
    (hpos : ∀ q ∈ l, 0 < q.2) (hlo_pos : 0 < lo.2) (hhi_pos : 0 < hi.2)
    (hc : checkChain l lo hi = true) (x : ℚ) (hlo : qVal lo < x) (hx : x ≤ qVal hi) :
    ∃ i < l.length - 1, qVal (listGetD l i (0, 1)) < x ∧
      x ≤ qVal (listGetD l (i + 1) (0, 1)) := by
  cases l with
  | nil => simp [checkChain] at hc
  | cons a t =>
    simp only [checkChain, Bool.and_eq_true] at hc
    have ha_pos : 0 < a.2 := hpos a List.mem_cons_self
    rw [qEq_iff ha_pos hlo_pos] at hc
    exact checkChainGo_mem t a hi hpos hhi_pos hc.2 x (by rw [hc.1]; exact hlo) hx

lemma pow4Z_pos (a : ℤ) : 0 < (pow4Z a).1 ∧ 0 < (pow4Z a).2 := by
  unfold pow4Z
  split_ifs with h
  · exact ⟨by positivity, by norm_num⟩
  · exact ⟨by norm_num, by positivity⟩

lemma pow4Z_val (a : ℤ) : qVal (pow4Z a) = (4 : ℚ) ^ a := by
  unfold pow4Z qVal
  split_ifs with h
  · have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg h
    simp only [Nat.cast_one, div_one]
    push_cast
    rw [← zpow_natCast (4 : ℚ) a.toNat, ha]
  · have ha : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    simp only [Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast (4 : ℚ) (-a).toNat, ha, zpow_neg, one_div, inv_inv]

lemma pow3Z_pos (b : ℤ) : 0 < (pow3Z b).1 ∧ 0 < (pow3Z b).2 := by
  unfold pow3Z
  split_ifs with h
  · exact ⟨by positivity, by norm_num⟩
  · exact ⟨by norm_num, by positivity⟩

lemma pow3Z_val (b : ℤ) : qVal (pow3Z b) = (3 : ℚ) ^ b := by
  unfold pow3Z qVal
  split_ifs with h
  · have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg h
    simp only [Nat.cast_one, div_one]
    push_cast
    rw [← zpow_natCast (3 : ℚ) b.toNat, hb]
  · have hb : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
    simp only [Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast (3 : ℚ) (-b).toNat, hb, zpow_neg, one_div, inv_inv]

lemma vNode_pos (ij : Nat × Nat) : 0 < (vNode ij).1 ∧ 0 < (vNode ij).2 :=
  ⟨by unfold vNode; norm_num, by unfold vNode; positivity⟩

lemma vNode_val (ij : Nat × Nat) :
    qVal (vNode ij) = 1 / ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2) := by
  simp [vNode, qVal]

lemma log_eq_of_rat_bounds {b : ℕ} (hb : 1 < b) {q : ℚ} (hq : 1 ≤ q) {k : ℕ}
    (hlo : (b : ℚ) ^ k ≤ q) (hhi : q < (b : ℚ) ^ (k + 1)) :
    Nat.log b ⌊q⌋₊ = k := by
  have hq0 : 0 ≤ q := by linarith
  have hfl_pos : 0 < ⌊q⌋₊ := Nat.floor_pos.mpr hq
  rw [Nat.log_eq_iff (Or.inr ⟨hb, hfl_pos.ne'⟩)]
  refine ⟨(Nat.le_floor_iff hq0).mpr (by exact_mod_cast hlo),
    Nat.floor_lt hq0 |>.mpr (by exact_mod_cast hhi)⟩

lemma zpow_add_eq {r : ℚ} (hr : r ≠ 0) (k : ℕ) (a : ℤ) (h : 0 ≤ (k : ℤ) + a) :
    (r ^ ((k : ℤ) + a).toNat : ℚ) = r ^ k * r ^ a := by
  rw [← zpow_natCast r ((k : ℤ) + a).toNat, Int.toNat_of_nonneg h, zpow_add₀ hr, zpow_natCast]

lemma checkXIntNode_sound {xl xr : Erdos1062Closure.QRat} {ij : Nat × Nat} {i4 : Info4}
    {u : ℚ} {k4 : ℕ}
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hu_pos : 0 < u) (hu_ij : 10 ≤ u * qVal (vNode ij))
    (hchk : checkXIntNode (toNRat xl) (toNRat xr) ij i4 = true) :
    let u_ij := u * qVal (vNode ij)
    0 ≤ (k4 : ℤ) + i4.a4 ∧
    Nat.log 4 ⌊u_ij⌋₊ = ((k4 : ℤ) + i4.a4).toNat ∧
    i4.p4 = Erdos1062Lower.aStarParity u_ij ∧
    0 ≤ (k4 : ℤ) + i4.a4p ∧
    Nat.log 4 ⌊5 * u_ij⌋₊ = ((k4 : ℤ) + i4.a4p).toNat ∧
    (i4.q4 = true ↔ 5 * u_ij < (5 / 4 : ℚ) * (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊)) := by
  intro u_ij
  simp only [checkXIntNode, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1a, hc1b⟩, hc2⟩, ⟨hc3a, hc3b⟩⟩, hc4⟩
  set v : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
  have hv_pos : 0 < v.2 := by simp [v]
  have hv_val : nVal v = qVal (vNode ij) := by simp [v, vNode, nVal, qVal]
  set p4l := toNRat (pow4Z (i4.a4 + 1))
  set p4r := toNRat (pow4Z i4.a4)
  have hp4l_1 : 0 < p4l.1 := by
    have := (pow4Z_pos (i4.a4 + 1)).1; dsimp [p4l, toNRat]; omega
  have hp4l_2 : 0 < p4l.2 := (pow4Z_pos (i4.a4 + 1)).2
  have hp4r_1 : 0 < p4r.1 := by
    have := (pow4Z_pos i4.a4).1; dsimp [p4r, toNRat]; omega
  have hp4r_2 : 0 < p4r.2 := (pow4Z_pos i4.a4).2
  have hp4l_val : nVal (p4l.2, p4l.1) = (4 : ℚ) ^ (-(i4.a4 + 1)) := by
    have h1 := toNRat_val (pow4Z_pos (i4.a4 + 1)).1.le
    rw [pow4Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have hp4r_val : nVal (p4r.2, p4r.1) = (4 : ℚ) ^ (-i4.a4) := by
    have h1 := toNRat_val (pow4Z_pos i4.a4).1.le
    rw [pow4Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have hxl_val : nVal (toNRat xl) = qVal xl := toNRat_val hxl_p.1.le
  have hxr_val : nVal (toNRat xr) = qVal xr := toNRat_val hxr_p.1.le
  rw [nLe_iff (nMul_pos hv_pos hp4l_1) hxl_p.2, nMul_val hv_pos hp4l_1, hv_val, hp4l_val,
    hxl_val] at hc1a
  rw [nLe_iff hxr_p.2 (nMul_pos hv_pos hp4r_1), nMul_val hv_pos hp4r_1, hv_val, hp4r_val,
    hxr_val] at hc1b
  have h4k_pos : (0 : ℚ) < (4 : ℚ) ^ k4 := by positivity
  have hlo4 : (4 : ℚ) ^ ((k4 : ℤ) + i4.a4) ≤ u_ij := by
    have h1 : (4 ^ k4 : ℚ) / u ≤ qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4) := le_trans hx_hi hc1b
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : (4 ^ k4 : ℚ) ≤ u_ij * (4 : ℚ) ^ (-i4.a4) := by
      have := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc (4 ^ k4 : ℚ) = (4 ^ k4 : ℚ) / u * u := by field_simp
        _ ≤ qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4) * u := this
        _ = u_ij * (4 : ℚ) ^ (-i4.a4) := by simp only [u_ij]; ring
    rw [zpow_neg] at h2
    have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ i4.a4 := by positivity
    calc (4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4
        ≤ (u_ij * ((4 : ℚ) ^ i4.a4)⁻¹) * (4 : ℚ) ^ i4.a4 :=
          mul_le_mul_of_nonneg_right h2 h4a_pos.le
      _ = u_ij := by field_simp
  have hhi4 : u_ij < (4 : ℚ) ^ ((k4 : ℤ) + i4.a4 + 1) := by
    have h1 : qVal (vNode ij) * (4 : ℚ) ^ (-(i4.a4 + 1)) < (4 ^ k4 : ℚ) / u :=
      lt_of_le_of_lt hc1a hx_lo
    rw [show (k4 : ℤ) + i4.a4 + 1 = (k4 : ℤ) + (i4.a4 + 1) by ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : u_ij * (4 : ℚ) ^ (-(i4.a4 + 1)) < (4 ^ k4 : ℚ) := by
      have := mul_lt_mul_of_pos_right h1 hu_pos
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc u_ij * (4 : ℚ) ^ (-(i4.a4 + 1))
          = qVal (vNode ij) * (4 : ℚ) ^ (-(i4.a4 + 1)) * u := by simp only [u_ij]; ring
        _ < (4 ^ k4 : ℚ) / u * u := this
        _ = (4 ^ k4 : ℚ) := by field_simp
    rw [zpow_neg] at h2
    have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ (i4.a4 + 1) := by positivity
    calc u_ij = (u_ij * ((4 : ℚ) ^ (i4.a4 + 1))⁻¹) * (4 : ℚ) ^ (i4.a4 + 1) := by field_simp
      _ < (4 : ℚ) ^ k4 * (4 : ℚ) ^ (i4.a4 + 1) := mul_lt_mul_of_pos_right h2 h4a_pos
  have ha4_nn : 0 ≤ (k4 : ℤ) + i4.a4 := by
    by_contra hneg
    have hle_neg1 : (k4 : ℤ) + i4.a4 + 1 ≤ 0 := by omega
    have hpow_le : (4 : ℚ) ^ ((k4 : ℤ) + i4.a4 + 1) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hle_neg1
    linarith
  have hlog4 : Nat.log 4 ⌊u_ij⌋₊ = ((k4 : ℤ) + i4.a4).toNat := by
    refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
    · rw [Nat.cast_ofNat, ← zpow_natCast (4 : ℚ), Int.toNat_of_nonneg ha4_nn]; exact hlo4
    · rw [Nat.cast_ofNat, ← zpow_natCast (4 : ℚ), Nat.cast_add, Nat.cast_one,
        Int.toNat_of_nonneg ha4_nn]; exact hhi4
  -- Now c2: i4.p4 = aStarParity u_ij
  have hp4_eq : i4.p4 = Erdos1062Lower.aStarParity u_ij := by
    set halfP4 : NRat := (2 * p4r.1, p4r.2)
    have hhp4_1 : 0 < halfP4.1 := by simp [halfP4]; omega
    have hhp4_2 : 0 < halfP4.2 := hp4r_2
    have hhp4_val : nVal (halfP4.2, halfP4.1) = (4 : ℚ) ^ (-i4.a4) / 2 := by
      have h1 := toNRat_val (pow4Z_pos i4.a4).1.le
      rw [pow4Z_val] at h1
      change (p4r.1 : ℚ) / p4r.2 = (4 : ℚ) ^ i4.a4 at h1
      simp only [halfP4, nVal]
      have h10 : (p4r.1 : ℚ) ≠ 0 := by exact_mod_cast hp4r_1.ne'
      have h20 : (p4r.2 : ℚ) ≠ 0 := by exact_mod_cast hp4r_2.ne'
      rw [zpow_neg, ← h1]
      push_cast; field_simp
    have hnot1 : ¬ u_ij < 1 := not_lt.mpr (by linarith)
    have hfl_pos : 0 < ⌊u_ij⌋₊ := Nat.floor_pos.mpr (by linarith)
    have h2pow : (2 : ℚ) ^ (2 * ((k4 : ℤ) + i4.a4).toNat) = (4 : ℚ) ^ ((k4 : ℤ) + i4.a4) := by
      rw [← zpow_natCast (2 : ℚ), Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg ha4_nn,
        zpow_mul, show (2 : ℚ) ^ (2 : ℤ) = 4 by norm_num]
    cases hp4 : i4.p4
    · rw [hp4] at hc2
      change nLe (nMul v (halfP4.2, halfP4.1)) (toNRat xl) = true at hc2
      rw [nLe_iff (nMul_pos hv_pos hhp4_1) hxl_p.2, nMul_val hv_pos hhp4_1, hv_val, hhp4_val,
        hxl_val] at hc2
      have hlt_half : u_ij < 2 * (4 : ℚ) ^ ((k4 : ℤ) + i4.a4) := by
        have h1 : qVal (vNode ij) * ((4 : ℚ) ^ (-i4.a4) / 2) < (4 ^ k4 : ℚ) / u :=
          lt_of_le_of_lt hc2 hx_lo
        have h2 : u_ij * ((4 : ℚ) ^ (-i4.a4) / 2) < (4 : ℚ) ^ k4 := by
          have := mul_lt_mul_of_pos_right h1 hu_pos
          have hu_ne : u ≠ 0 := hu_pos.ne'
          calc u_ij * ((4 : ℚ) ^ (-i4.a4) / 2)
              = qVal (vNode ij) * ((4 : ℚ) ^ (-i4.a4) / 2) * u := by simp only [u_ij]; ring
            _ < (4 ^ k4 : ℚ) / u * u := this
            _ = (4 : ℚ) ^ k4 := by field_simp
        rw [zpow_neg] at h2
        have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ i4.a4 := by positivity
        rw [zpow_add₀ (by norm_num), zpow_natCast]
        calc u_ij = (u_ij * (((4 : ℚ) ^ i4.a4)⁻¹ / 2)) * (2 * (4 : ℚ) ^ i4.a4) := by field_simp
          _ < (4 : ℚ) ^ k4 * (2 * (4 : ℚ) ^ i4.a4) := by nlinarith
          _ = 2 * ((4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4) := by ring
      have hlog2 : Nat.log 2 ⌊u_ij⌋₊ = 2 * ((k4 : ℤ) + i4.a4).toNat := by
        refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
        · rw [Nat.cast_ofNat, h2pow]; exact hlo4
        · rw [Nat.cast_ofNat, pow_succ', h2pow]; exact hlt_half
      simp [Erdos1062Lower.aStarParity, hnot1, hlog2]
    · rw [hp4] at hc2
      change nLe (toNRat xr) (nMul v (halfP4.2, halfP4.1)) = true at hc2
      rw [nLe_iff hxr_p.2 (nMul_pos hv_pos hhp4_1), nMul_val hv_pos hhp4_1, hv_val, hhp4_val,
        hxr_val] at hc2
      have hge_half : 2 * (4 : ℚ) ^ ((k4 : ℤ) + i4.a4) ≤ u_ij := by
        have h1 : (4 ^ k4 : ℚ) / u ≤ qVal (vNode ij) * ((4 : ℚ) ^ (-i4.a4) / 2) :=
          le_trans hx_hi hc2
        have h2 : (4 : ℚ) ^ k4 ≤ u_ij * ((4 : ℚ) ^ (-i4.a4) / 2) := by
          have := mul_le_mul_of_nonneg_right h1 hu_pos.le
          have hu_ne : u ≠ 0 := hu_pos.ne'
          calc (4 : ℚ) ^ k4 = (4 ^ k4 : ℚ) / u * u := by field_simp
            _ ≤ qVal (vNode ij) * ((4 : ℚ) ^ (-i4.a4) / 2) * u := this
            _ = u_ij * ((4 : ℚ) ^ (-i4.a4) / 2) := by simp only [u_ij]; ring
        rw [zpow_neg] at h2
        have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ i4.a4 := by positivity
        rw [zpow_add₀ (by norm_num), zpow_natCast]
        calc 2 * ((4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4)
            ≤ 2 * (u_ij * (((4 : ℚ) ^ i4.a4)⁻¹ / 2)) * (4 : ℚ) ^ i4.a4 := by nlinarith
          _ = u_ij := by field_simp
      have hlog2 : Nat.log 2 ⌊u_ij⌋₊ = 2 * ((k4 : ℤ) + i4.a4).toNat + 1 := by
        refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
        · rw [Nat.cast_ofNat, pow_succ', h2pow]; exact hge_half
        · rw [Nat.cast_ofNat, pow_succ', pow_succ', h2pow]
          have h4p1 : (4 : ℚ) ^ ((k4 : ℤ) + i4.a4 + 1) = 4 * (4 : ℚ) ^ ((k4 : ℤ) + i4.a4) := by
            rw [zpow_add₀ (by norm_num), zpow_one]; ring
          linarith
      simp [Erdos1062Lower.aStarParity, hnot1, hlog2]
  -- Now c3 and c4:
  set p4pl := toNRat (pow4Z (i4.a4p + 1))
  set p4pr := toNRat (pow4Z i4.a4p)
  have hp4pl_1 : 0 < p4pl.1 := by
    have := (pow4Z_pos (i4.a4p + 1)).1; dsimp [p4pl, toNRat]; omega
  have hp4pr_1 : 0 < p4pr.1 := by
    have := (pow4Z_pos i4.a4p).1; dsimp [p4pr, toNRat]; omega
  have hp4pl_val : nVal (p4pl.2, p4pl.1) = (4 : ℚ) ^ (-(i4.a4p + 1)) := by
    have h1 := toNRat_val (pow4Z_pos (i4.a4p + 1)).1.le
    rw [pow4Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have hp4pr_val : nVal (p4pr.2, p4pr.1) = (4 : ℚ) ^ (-i4.a4p) := by
    have h1 := toNRat_val (pow4Z_pos i4.a4p).1.le
    rw [pow4Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  set v5 : NRat := (5 * v.1, v.2)
  set v4 : NRat := (4 * v.1, v.2)
  have hv5_pos : 0 < v5.2 := hv_pos
  have hv4_pos : 0 < v4.2 := hv_pos
  have hv5_val : nVal v5 = 5 * qVal (vNode ij) := by
    rw [← hv_val]; simp only [v5, nVal, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hv4_val : nVal v4 = 4 * qVal (vNode ij) := by
    rw [← hv_val]; simp only [v4, nVal, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [nLe_iff (nMul_pos hv5_pos hp4pl_1) hxl_p.2, nMul_val hv5_pos hp4pl_1, hv5_val, hp4pl_val,
    hxl_val] at hc3a
  rw [nLe_iff hxr_p.2 (nMul_pos hv5_pos hp4pr_1), nMul_val hv5_pos hp4pr_1, hv5_val, hp4pr_val,
    hxr_val] at hc3b
  have hlo4p : (4 : ℚ) ^ ((k4 : ℤ) + i4.a4p) ≤ 5 * u_ij := by
    have h1 : (4 ^ k4 : ℚ) / u ≤ 5 * qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4p) := le_trans hx_hi hc3b
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : (4 ^ k4 : ℚ) ≤ 5 * u_ij * (4 : ℚ) ^ (-i4.a4p) := by
      have := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc (4 ^ k4 : ℚ) = (4 ^ k4 : ℚ) / u * u := by field_simp
        _ ≤ 5 * qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4p) * u := this
        _ = 5 * u_ij * (4 : ℚ) ^ (-i4.a4p) := by simp only [u_ij]; ring
    rw [zpow_neg] at h2
    have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ i4.a4p := by positivity
    calc (4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p
        ≤ (5 * u_ij * ((4 : ℚ) ^ i4.a4p)⁻¹) * (4 : ℚ) ^ i4.a4p :=
          mul_le_mul_of_nonneg_right h2 h4a_pos.le
      _ = 5 * u_ij := by field_simp
  have hhi4p : 5 * u_ij < (4 : ℚ) ^ ((k4 : ℤ) + i4.a4p + 1) := by
    have h1 : 5 * qVal (vNode ij) * (4 : ℚ) ^ (-(i4.a4p + 1)) < (4 ^ k4 : ℚ) / u :=
      lt_of_le_of_lt hc3a hx_lo
    rw [show (k4 : ℤ) + i4.a4p + 1 = (k4 : ℤ) + (i4.a4p + 1) by ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : 5 * u_ij * (4 : ℚ) ^ (-(i4.a4p + 1)) < (4 ^ k4 : ℚ) := by
      have := mul_lt_mul_of_pos_right h1 hu_pos
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc 5 * u_ij * (4 : ℚ) ^ (-(i4.a4p + 1))
          = 5 * qVal (vNode ij) * (4 : ℚ) ^ (-(i4.a4p + 1)) * u := by simp only [u_ij]; ring
        _ < (4 ^ k4 : ℚ) / u * u := this
        _ = (4 : ℚ) ^ k4 := by field_simp
    rw [zpow_neg] at h2
    have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ (i4.a4p + 1) := by positivity
    calc 5 * u_ij = (5 * u_ij * ((4 : ℚ) ^ (i4.a4p + 1))⁻¹) * (4 : ℚ) ^ (i4.a4p + 1) := by
          field_simp
      _ < (4 : ℚ) ^ k4 * (4 : ℚ) ^ (i4.a4p + 1) := mul_lt_mul_of_pos_right h2 h4a_pos
  have ha4p_nn : 0 ≤ (k4 : ℤ) + i4.a4p := by
    by_contra hneg
    have hle_neg1 : (k4 : ℤ) + i4.a4p + 1 ≤ 0 := by omega
    have hpow_le : (4 : ℚ) ^ ((k4 : ℤ) + i4.a4p + 1) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hle_neg1
    linarith
  have hlog4p : Nat.log 4 ⌊5 * u_ij⌋₊ = ((k4 : ℤ) + i4.a4p).toNat := by
    refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
    · rw [Nat.cast_ofNat, ← zpow_natCast (4 : ℚ), Int.toNat_of_nonneg ha4p_nn]; exact hlo4p
    · rw [Nat.cast_ofNat, ← zpow_natCast (4 : ℚ), Nat.cast_add, Nat.cast_one,
        Int.toNat_of_nonneg ha4p_nn]; exact hhi4p
  refine ⟨ha4_nn, hlog4, hp4_eq, ha4p_nn, hlog4p, ?_⟩
  rw [hlog4p, zpow_add_eq (by norm_num) k4 i4.a4p ha4p_nn]
  cases hq4 : i4.q4
  · rw [hq4] at hc4
    change nLe (toNRat xr) (nMul v4 (p4pr.2, p4pr.1)) = true at hc4
    rw [nLe_iff hxr_p.2 (nMul_pos hv4_pos hp4pr_1), nMul_val hv4_pos hp4pr_1, hv4_val, hp4pr_val,
      hxr_val] at hc4
    have h1 : (4 ^ k4 : ℚ) / u ≤ 4 * qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4p) := le_trans hx_hi hc4
    have h2 : (4 : ℚ) ^ k4 ≤ 4 * u_ij * (4 : ℚ) ^ (-i4.a4p) := by
      have := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc (4 : ℚ) ^ k4 = (4 ^ k4 : ℚ) / u * u := by field_simp
        _ ≤ 4 * qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4p) * u := this
        _ = 4 * u_ij * (4 : ℚ) ^ (-i4.a4p) := by simp only [u_ij]; ring
    rw [zpow_neg] at h2
    have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ i4.a4p := by positivity
    have hge : (5 / 4 : ℚ) * ((4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p) ≤ 5 * u_ij := by
      have h3 : (4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p ≤ 4 * u_ij := by
        calc (4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p
            ≤ (4 * u_ij * ((4 : ℚ) ^ i4.a4p)⁻¹) * (4 : ℚ) ^ i4.a4p :=
              mul_le_mul_of_nonneg_right h2 h4a_pos.le
          _ = 4 * u_ij := by field_simp
      linarith
    simp only [Bool.false_eq_true, false_iff, not_lt]
    exact hge
  · rw [hq4] at hc4
    change nLe (nMul v4 (p4pr.2, p4pr.1)) (toNRat xl) = true at hc4
    rw [nLe_iff (nMul_pos hv4_pos hp4pr_1) hxl_p.2, nMul_val hv4_pos hp4pr_1, hv4_val, hp4pr_val,
      hxl_val] at hc4
    have h1 : 4 * qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4p) < (4 ^ k4 : ℚ) / u :=
      lt_of_le_of_lt hc4 hx_lo
    have h2 : 4 * u_ij * (4 : ℚ) ^ (-i4.a4p) < (4 : ℚ) ^ k4 := by
      have := mul_lt_mul_of_pos_right h1 hu_pos
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc 4 * u_ij * (4 : ℚ) ^ (-i4.a4p)
          = 4 * qVal (vNode ij) * (4 : ℚ) ^ (-i4.a4p) * u := by simp only [u_ij]; ring
        _ < (4 ^ k4 : ℚ) / u * u := this
        _ = (4 : ℚ) ^ k4 := by field_simp
    rw [zpow_neg] at h2
    have h4a_pos : (0 : ℚ) < (4 : ℚ) ^ i4.a4p := by positivity
    have hlt : 5 * u_ij < (5 / 4 : ℚ) * ((4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p) := by
      have h3 : 4 * u_ij < (4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p := by
        calc 4 * u_ij = (4 * u_ij * ((4 : ℚ) ^ i4.a4p)⁻¹) * (4 : ℚ) ^ i4.a4p := by field_simp
          _ < (4 : ℚ) ^ k4 * (4 : ℚ) ^ i4.a4p := mul_lt_mul_of_pos_right h2 h4a_pos
      linarith
    simp only [true_iff]
    exact hlt

lemma checkYIntNode_sound {yl yr : Erdos1062Closure.QRat} {ij : Nat × Nat} {i3 : Info3}
    {u : ℚ} {k3 : ℕ}
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (hu_pos : 0 < u) (hu_ij : 98 ≤ u * qVal (vNode ij))
    (hchk : checkYIntNode (toNRat yl) (toNRat yr) ij i3 = true) :
    let u_ij := u * qVal (vNode ij)
    0 ≤ (k3 : ℤ) + i3.b3 ∧
    Nat.log 3 ⌊u_ij⌋₊ = ((k3 : ℤ) + i3.b3).toNat ∧
    i3.d3 = decide (2 * (3 : ℚ) ^ (Nat.log 3 ⌊u_ij⌋₊) ≤ u_ij) ∧
    (i3.q3 = true ↔
      let b := Nat.log 3 ⌊(5 * u_ij) / 10⌋₊
      10 * (3 ^ b : ℚ) ≤ 5 * u_ij ∧ 5 * u_ij < 12 * (3 ^ b : ℚ)) := by
  intro u_ij
  simp only [checkYIntNode, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1a, hc1b⟩, hc2⟩, ⟨hc3a, hc3b⟩⟩, hc4⟩
  set v : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
  have hv_pos : 0 < v.2 := by simp [v]
  have hv_val : nVal v = qVal (vNode ij) := by simp [v, vNode, nVal, qVal]
  set p3l := toNRat (pow3Z (i3.b3 + 1))
  set p3r := toNRat (pow3Z i3.b3)
  have hp3l_1 : 0 < p3l.1 := by
    have := (pow3Z_pos (i3.b3 + 1)).1; dsimp [p3l, toNRat]; omega
  have hp3r_1 : 0 < p3r.1 := by
    have := (pow3Z_pos i3.b3).1; dsimp [p3r, toNRat]; omega
  have hp3r_2 : 0 < p3r.2 := (pow3Z_pos i3.b3).2
  have hp3l_val : nVal (p3l.2, p3l.1) = (3 : ℚ) ^ (-(i3.b3 + 1)) := by
    have h1 := toNRat_val (pow3Z_pos (i3.b3 + 1)).1.le
    rw [pow3Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have hp3r_val : nVal (p3r.2, p3r.1) = (3 : ℚ) ^ (-i3.b3) := by
    have h1 := toNRat_val (pow3Z_pos i3.b3).1.le
    rw [pow3Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have hyl_val : nVal (toNRat yl) = qVal yl := toNRat_val hyl_p.1.le
  have hyr_val : nVal (toNRat yr) = qVal yr := toNRat_val hyr_p.1.le
  rw [nLe_iff (nMul_pos hv_pos hp3l_1) hyl_p.2, nMul_val hv_pos hp3l_1, hv_val, hp3l_val,
    hyl_val] at hc1a
  rw [nLe_iff hyr_p.2 (nMul_pos hv_pos hp3r_1), nMul_val hv_pos hp3r_1, hv_val, hp3r_val,
    hyr_val] at hc1b
  have hlo3 : (3 : ℚ) ^ ((k3 : ℤ) + i3.b3) ≤ u_ij := by
    have h1 : (3 ^ k3 : ℚ) / u ≤ qVal (vNode ij) * (3 : ℚ) ^ (-i3.b3) := le_trans hy_hi hc1b
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : (3 ^ k3 : ℚ) ≤ u_ij * (3 : ℚ) ^ (-i3.b3) := by
      have := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc (3 ^ k3 : ℚ) = (3 ^ k3 : ℚ) / u * u := by field_simp
        _ ≤ qVal (vNode ij) * (3 : ℚ) ^ (-i3.b3) * u := this
        _ = u_ij * (3 : ℚ) ^ (-i3.b3) := by simp only [u_ij]; ring
    rw [zpow_neg] at h2
    have h3b_pos : (0 : ℚ) < (3 : ℚ) ^ i3.b3 := by positivity
    calc (3 : ℚ) ^ k3 * (3 : ℚ) ^ i3.b3
        ≤ (u_ij * ((3 : ℚ) ^ i3.b3)⁻¹) * (3 : ℚ) ^ i3.b3 :=
          mul_le_mul_of_nonneg_right h2 h3b_pos.le
      _ = u_ij := by field_simp
  have hhi3 : u_ij < (3 : ℚ) ^ ((k3 : ℤ) + i3.b3 + 1) := by
    have h1 : qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3 + 1)) < (3 ^ k3 : ℚ) / u :=
      lt_of_le_of_lt hc1a hy_lo
    rw [show (k3 : ℤ) + i3.b3 + 1 = (k3 : ℤ) + (i3.b3 + 1) by ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : u_ij * (3 : ℚ) ^ (-(i3.b3 + 1)) < (3 ^ k3 : ℚ) := by
      have := mul_lt_mul_of_pos_right h1 hu_pos
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc u_ij * (3 : ℚ) ^ (-(i3.b3 + 1))
          = qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3 + 1)) * u := by simp only [u_ij]; ring
        _ < (3 ^ k3 : ℚ) / u * u := this
        _ = (3 : ℚ) ^ k3 := by field_simp
    rw [zpow_neg] at h2
    have h3b_pos : (0 : ℚ) < (3 : ℚ) ^ (i3.b3 + 1) := by positivity
    calc u_ij = (u_ij * ((3 : ℚ) ^ (i3.b3 + 1))⁻¹) * (3 : ℚ) ^ (i3.b3 + 1) := by field_simp
      _ < (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3 + 1) := mul_lt_mul_of_pos_right h2 h3b_pos
  have hb3_nn : 0 ≤ (k3 : ℤ) + i3.b3 := by
    by_contra hneg
    have hle_neg1 : (k3 : ℤ) + i3.b3 + 1 ≤ 0 := by omega
    have hpow_le : (3 : ℚ) ^ ((k3 : ℤ) + i3.b3 + 1) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hle_neg1
    linarith
  have hlog3 : Nat.log 3 ⌊u_ij⌋₊ = ((k3 : ℤ) + i3.b3).toNat := by
    refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
    · rw [Nat.cast_ofNat, ← zpow_natCast (3 : ℚ), Int.toNat_of_nonneg hb3_nn]; exact hlo3
    · rw [Nat.cast_ofNat, ← zpow_natCast (3 : ℚ), Nat.cast_add, Nat.cast_one,
        Int.toNat_of_nonneg hb3_nn]; exact hhi3
  have hd3_eq : i3.d3 = decide (2 * (3 : ℚ) ^ (Nat.log 3 ⌊u_ij⌋₊) ≤ u_ij) := by
    set halfP3 : NRat := (2 * p3r.1, p3r.2)
    have hhp3_1 : 0 < halfP3.1 := by simp [halfP3]; omega
    have hhp3_val : nVal (halfP3.2, halfP3.1) = (3 : ℚ) ^ (-i3.b3) / 2 := by
      have h1 := toNRat_val (pow3Z_pos i3.b3).1.le
      rw [pow3Z_val] at h1
      change (p3r.1 : ℚ) / p3r.2 = (3 : ℚ) ^ i3.b3 at h1
      simp only [halfP3, nVal]
      have h10 : (p3r.1 : ℚ) ≠ 0 := by exact_mod_cast hp3r_1.ne'
      have h20 : (p3r.2 : ℚ) ≠ 0 := by exact_mod_cast hp3r_2.ne'
      rw [zpow_neg, ← h1]
      push_cast; field_simp
    rw [hlog3, zpow_add_eq (by norm_num) k3 i3.b3 hb3_nn]
    cases hd3 : i3.d3
    · rw [hd3] at hc2
      change nLe (nMul v (halfP3.2, halfP3.1)) (toNRat yl) = true at hc2
      rw [nLe_iff (nMul_pos hv_pos hhp3_1) hyl_p.2, nMul_val hv_pos hhp3_1, hv_val, hhp3_val,
        hyl_val] at hc2
      have h1 : qVal (vNode ij) * ((3 : ℚ) ^ (-i3.b3) / 2) < (3 ^ k3 : ℚ) / u :=
        lt_of_le_of_lt hc2 hy_lo
      have h2 : u_ij * ((3 : ℚ) ^ (-i3.b3) / 2) < (3 : ℚ) ^ k3 := by
        have := mul_lt_mul_of_pos_right h1 hu_pos
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc u_ij * ((3 : ℚ) ^ (-i3.b3) / 2)
            = qVal (vNode ij) * ((3 : ℚ) ^ (-i3.b3) / 2) * u := by simp only [u_ij]; ring
          _ < (3 ^ k3 : ℚ) / u * u := this
          _ = (3 : ℚ) ^ k3 := by field_simp
      rw [zpow_neg] at h2
      have h3b_pos : (0 : ℚ) < (3 : ℚ) ^ i3.b3 := by positivity
      have hlt_half : u_ij < 2 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ i3.b3) := by
        calc u_ij = (u_ij * (((3 : ℚ) ^ i3.b3)⁻¹ / 2)) * (2 * (3 : ℚ) ^ i3.b3) := by field_simp
          _ < (3 : ℚ) ^ k3 * (2 * (3 : ℚ) ^ i3.b3) := by nlinarith
          _ = 2 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ i3.b3) := by ring
      simp [not_le.mpr hlt_half]
    · rw [hd3] at hc2
      change nLe (toNRat yr) (nMul v (halfP3.2, halfP3.1)) = true at hc2
      rw [nLe_iff hyr_p.2 (nMul_pos hv_pos hhp3_1), nMul_val hv_pos hhp3_1, hv_val, hhp3_val,
        hyr_val] at hc2
      have h1 : (3 ^ k3 : ℚ) / u ≤ qVal (vNode ij) * ((3 : ℚ) ^ (-i3.b3) / 2) :=
        le_trans hy_hi hc2
      have h2 : (3 : ℚ) ^ k3 ≤ u_ij * ((3 : ℚ) ^ (-i3.b3) / 2) := by
        have := mul_le_mul_of_nonneg_right h1 hu_pos.le
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc (3 : ℚ) ^ k3 = (3 ^ k3 : ℚ) / u * u := by field_simp
          _ ≤ qVal (vNode ij) * ((3 : ℚ) ^ (-i3.b3) / 2) * u := this
          _ = u_ij * ((3 : ℚ) ^ (-i3.b3) / 2) := by simp only [u_ij]; ring
      rw [zpow_neg] at h2
      have h3b_pos : (0 : ℚ) < (3 : ℚ) ^ i3.b3 := by positivity
      have hge_half : 2 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ i3.b3) ≤ u_ij := by
        calc 2 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ i3.b3)
            ≤ 2 * (u_ij * (((3 : ℚ) ^ i3.b3)⁻¹ / 2)) * (3 : ℚ) ^ i3.b3 := by nlinarith
          _ = u_ij := by field_simp
      simp [hge_half]
  -- Now c3 and c4:
  set p3pl := toNRat (pow3Z (i3.b3p + 1))
  set p3pr := toNRat (pow3Z i3.b3p)
  have hp3pl_1 : 0 < p3pl.1 := by
    have := (pow3Z_pos (i3.b3p + 1)).1; dsimp [p3pl, toNRat]; omega
  have hp3pr_1 : 0 < p3pr.1 := by
    have := (pow3Z_pos i3.b3p).1; dsimp [p3pr, toNRat]; omega
  have hp3pl_val : nVal (p3pl.2, p3pl.1) = (3 : ℚ) ^ (-(i3.b3p + 1)) := by
    have h1 := toNRat_val (pow3Z_pos (i3.b3p + 1)).1.le
    rw [pow3Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have hp3pr_val : nVal (p3pr.2, p3pr.1) = (3 : ℚ) ^ (-i3.b3p) := by
    have h1 := toNRat_val (pow3Z_pos i3.b3p).1.le
    rw [pow3Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  set v5 : NRat := (5 * v.1, v.2)
  have hv5_pos : 0 < v5.2 := hv_pos
  have hv5_val : nVal v5 = 5 * qVal (vNode ij) := by
    rw [← hv_val]; simp only [v5, nVal, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [nLe_iff (nMul_pos hv5_pos hp3pl_1) hyl_p.2, nMul_val hv5_pos hp3pl_1, hv5_val, hp3pl_val,
    hyl_val] at hc3a
  rw [nLe_iff hyr_p.2 (nMul_pos hv5_pos hp3pr_1), nMul_val hv5_pos hp3pr_1, hv5_val, hp3pr_val,
    hyr_val] at hc3b
  have hlo3p : (3 : ℚ) ^ ((k3 : ℤ) + i3.b3p) ≤ 5 * u_ij := by
    have h1 : (3 ^ k3 : ℚ) / u ≤ 5 * qVal (vNode ij) * (3 : ℚ) ^ (-i3.b3p) := le_trans hy_hi hc3b
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : (3 ^ k3 : ℚ) ≤ 5 * u_ij * (3 : ℚ) ^ (-i3.b3p) := by
      have := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc (3 ^ k3 : ℚ) = (3 ^ k3 : ℚ) / u * u := by field_simp
        _ ≤ 5 * qVal (vNode ij) * (3 : ℚ) ^ (-i3.b3p) * u := this
        _ = 5 * u_ij * (3 : ℚ) ^ (-i3.b3p) := by simp only [u_ij]; ring
    rw [zpow_neg] at h2
    have h3b_pos : (0 : ℚ) < (3 : ℚ) ^ i3.b3p := by positivity
    calc (3 : ℚ) ^ k3 * (3 : ℚ) ^ i3.b3p
        ≤ (5 * u_ij * ((3 : ℚ) ^ i3.b3p)⁻¹) * (3 : ℚ) ^ i3.b3p :=
          mul_le_mul_of_nonneg_right h2 h3b_pos.le
      _ = 5 * u_ij := by field_simp
  have hhi3p : 5 * u_ij < (3 : ℚ) ^ ((k3 : ℤ) + i3.b3p + 1) := by
    have h1 : 5 * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p + 1)) < (3 ^ k3 : ℚ) / u :=
      lt_of_le_of_lt hc3a hy_lo
    rw [show (k3 : ℤ) + i3.b3p + 1 = (k3 : ℤ) + (i3.b3p + 1) by ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    have h2 : 5 * u_ij * (3 : ℚ) ^ (-(i3.b3p + 1)) < (3 ^ k3 : ℚ) := by
      have := mul_lt_mul_of_pos_right h1 hu_pos
      have hu_ne : u ≠ 0 := hu_pos.ne'
      calc 5 * u_ij * (3 : ℚ) ^ (-(i3.b3p + 1))
          = 5 * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p + 1)) * u := by simp only [u_ij]; ring
        _ < (3 ^ k3 : ℚ) / u * u := this
        _ = (3 : ℚ) ^ k3 := by field_simp
    rw [zpow_neg] at h2
    have h3b_pos : (0 : ℚ) < (3 : ℚ) ^ (i3.b3p + 1) := by positivity
    calc 5 * u_ij = (5 * u_ij * ((3 : ℚ) ^ (i3.b3p + 1))⁻¹) * (3 : ℚ) ^ (i3.b3p + 1) := by
          field_simp
      _ < (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p + 1) := mul_lt_mul_of_pos_right h2 h3b_pos
  have hb3p_ge5 : 5 ≤ (k3 : ℤ) + i3.b3p := by
    by_contra hlt5
    have hle5 : (k3 : ℤ) + i3.b3p + 1 ≤ 5 := by omega
    have hpow : (3 : ℚ) ^ ((k3 : ℤ) + i3.b3p + 1) ≤ (3 : ℚ) ^ (5 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hle5
    norm_num at hpow
    linarith
  set b : ℕ := ((k3 : ℤ) + i3.b3p - 2).toNat
  have hb_ge3 : 3 ≤ b := by omega
  have hb_pow : (3 : ℚ) ^ (b + 2) = (3 : ℚ) ^ ((k3 : ℤ) + i3.b3p) := by
    rw [← zpow_natCast (3 : ℚ), Nat.cast_add, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega)]
    ring_nf
  have hb_pow2 : (3 : ℚ) ^ ((k3 : ℤ) + i3.b3p) = 9 * (3 : ℚ) ^ b := by
    rw [← hb_pow, pow_add]; norm_num; ring
  have hb_pow3 : (3 : ℚ) ^ ((k3 : ℤ) + i3.b3p + 1) = 27 * (3 : ℚ) ^ b := by
    rw [zpow_add₀ (by norm_num), zpow_one, hb_pow2]; ring
  set p3m2 := toNRat (pow3Z (i3.b3p - 2))
  have hp3m2_1 : 0 < p3m2.1 := by
    have := (pow3Z_pos (i3.b3p - 2)).1; dsimp [p3m2, toNRat]; omega
  have hp3m2_val : nVal (p3m2.2, p3m2.1) = (3 : ℚ) ^ (-(i3.b3p - 2)) := by
    have h1 := toNRat_val (pow3Z_pos (i3.b3p - 2)).1.le
    rw [pow3Z_val] at h1
    simp only [nVal] at h1 ⊢
    rw [zpow_neg, ← inv_div, ← h1]
  have h12_pos : 0 < (12 * v.2 : ℕ) := by omega
  have h10_pos : 0 < (10 * v.2 : ℕ) := by omega
  have hloThr_val : nVal (nMul (5 * v.1, 12 * v.2) (p3m2.2, p3m2.1)) =
      (5 / 12 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) := by
    rw [nMul_val h12_pos hp3m2_1, hp3m2_val, ← hv_val]
    simp only [nVal, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hhiThr_val : nVal (nMul (5 * v.1, 10 * v.2) (p3m2.2, p3m2.1)) =
      (5 / 10 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) := by
    rw [nMul_val h10_pos hp3m2_1, hp3m2_val, ← hv_val]
    simp only [nVal, Nat.cast_mul, Nat.cast_ofNat]; ring
  have h3b_eq : (3 : ℚ) ^ b = (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2) := by
    rw [← zpow_natCast (3 : ℚ), Int.toNat_of_nonneg (by omega),
      show (k3 : ℤ) + i3.b3p - 2 = (k3 : ℤ) + (i3.b3p - 2) by ring,
      zpow_add₀ (by norm_num), zpow_natCast]
  refine ⟨hb3_nn, hlog3, hd3_eq, ?_⟩
  cases hq3 : i3.q3
  · rw [hq3] at hc4
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, false_iff, not_and, not_lt] at hc4 ⊢
    rcases hc4 with hc4a | hc4b
    · rw [nLe_iff hyr_p.2 (nMul_pos h12_pos hp3m2_1), hyr_val, hloThr_val] at hc4a
      have h1 : (3 ^ k3 : ℚ) / u ≤ (5 / 12 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) :=
        le_trans hy_hi hc4a
      have h2 : 12 * (3 : ℚ) ^ b ≤ 5 * u_ij := by
        have := mul_le_mul_of_nonneg_right h1 hu_pos.le
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have h3 : (3 ^ k3 : ℚ) ≤ (5 / 12 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2)) := by
          calc (3 ^ k3 : ℚ) = (3 ^ k3 : ℚ) / u * u := by field_simp
            _ ≤ (5 / 12 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) * u := this
            _ = (5 / 12 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2)) := by simp only [u_ij]; ring
        rw [zpow_neg] at h3
        have hpos : (0 : ℚ) < (3 : ℚ) ^ (i3.b3p - 2) := by positivity
        rw [h3b_eq]
        calc 12 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2))
            = 12 * (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2) := by ring
          _ ≤ 12 * ((5 / 12 : ℚ) * u_ij * ((3 : ℚ) ^ (i3.b3p - 2))⁻¹) *
              (3 : ℚ) ^ (i3.b3p - 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℚ) ≤ 12)) hpos.le
          _ = 5 * u_ij * (((3 : ℚ) ^ (i3.b3p - 2))⁻¹ * (3 : ℚ) ^ (i3.b3p - 2)) := by ring
          _ = 5 * u_ij := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
      have hlog_b : Nat.log 3 ⌊5 * u_ij / 10⌋₊ = b := by
        refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
        · rw [Nat.cast_ofNat]; linarith
        · rw [hb_pow3] at hhi3p; rw [Nat.cast_ofNat, pow_succ']; linarith
      rw [hlog_b]
      intro _; exact h2
    · rw [nLe_iff (nMul_pos h10_pos hp3m2_1) hyl_p.2, hyl_val, hhiThr_val] at hc4b
      have h1 : (5 / 10 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) < (3 ^ k3 : ℚ) / u :=
        lt_of_le_of_lt hc4b hy_lo
      have h2 : 5 * u_ij < 10 * (3 : ℚ) ^ b := by
        have := mul_lt_mul_of_pos_right h1 hu_pos
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have h3 : (5 / 10 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2)) < (3 ^ k3 : ℚ) := by
          calc (5 / 10 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2))
              = (5 / 10 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) * u := by
                  simp only [u_ij]; ring
            _ < (3 ^ k3 : ℚ) / u * u := this
            _ = (3 : ℚ) ^ k3 := by field_simp
        rw [zpow_neg] at h3
        have hpos : (0 : ℚ) < (3 : ℚ) ^ (i3.b3p - 2) := by positivity
        rw [h3b_eq]
        calc 5 * u_ij
            = 5 * u_ij * (((3 : ℚ) ^ (i3.b3p - 2))⁻¹ * (3 : ℚ) ^ (i3.b3p - 2)) := by
              rw [inv_mul_cancel₀ hpos.ne', mul_one]
          _ = 10 * ((5 / 10 : ℚ) * u_ij * ((3 : ℚ) ^ (i3.b3p - 2))⁻¹) *
              (3 : ℚ) ^ (i3.b3p - 2) := by ring
          _ < 10 * (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2) :=
              mul_lt_mul_of_pos_right
                (mul_lt_mul_of_pos_left h3 (by norm_num : (0 : ℚ) < 10)) hpos
          _ = 10 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2)) := by ring
      have hpow_b : (3 : ℚ) ^ b = 3 * (3 : ℚ) ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hlog_b : Nat.log 3 ⌊5 * u_ij / 10⌋₊ = b - 1 := by
        refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
        · rw [hb_pow2] at hlo3p; rw [Nat.cast_ofNat]; linarith
        · rw [Nat.cast_ofNat, Nat.sub_add_cancel (by omega)]; linarith
      rw [hlog_b]
      intro _
      rw [hb_pow2] at hlo3p
      linarith
  · rw [hq3] at hc4
    simp only [↓reduceIte, Bool.and_eq_true, true_iff] at hc4 ⊢
    rw [nLe_iff (nMul_pos h12_pos hp3m2_1) hyl_p.2, hyl_val, hloThr_val] at hc4
    rw [nLe_iff hyr_p.2 (nMul_pos h10_pos hp3m2_1), hyr_val, hhiThr_val] at hc4
    have hlo_b : 10 * (3 : ℚ) ^ b ≤ 5 * u_ij := by
      have h1 : (3 ^ k3 : ℚ) / u ≤ (5 / 10 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) :=
        le_trans hy_hi hc4.2
      have := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have h2 : (3 ^ k3 : ℚ) ≤ (5 / 10 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2)) := by
        calc (3 ^ k3 : ℚ) = (3 ^ k3 : ℚ) / u * u := by field_simp
          _ ≤ (5 / 10 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) * u := this
          _ = (5 / 10 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2)) := by simp only [u_ij]; ring
      rw [zpow_neg] at h2
      have hpos : (0 : ℚ) < (3 : ℚ) ^ (i3.b3p - 2) := by positivity
      rw [h3b_eq]
      calc 10 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2))
          = 10 * (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2) := by ring
        _ ≤ 10 * ((5 / 10 : ℚ) * u_ij * ((3 : ℚ) ^ (i3.b3p - 2))⁻¹) *
            (3 : ℚ) ^ (i3.b3p - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℚ) ≤ 10)) hpos.le
        _ = 5 * u_ij * (((3 : ℚ) ^ (i3.b3p - 2))⁻¹ * (3 : ℚ) ^ (i3.b3p - 2)) := by ring
        _ = 5 * u_ij := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
    have hhi_b : 5 * u_ij < 12 * (3 : ℚ) ^ b := by
      have h1 : (5 / 12 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) < (3 ^ k3 : ℚ) / u :=
        lt_of_le_of_lt hc4.1 hy_lo
      have := mul_lt_mul_of_pos_right h1 hu_pos
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have h2 : (5 / 12 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2)) < (3 ^ k3 : ℚ) := by
        calc (5 / 12 : ℚ) * u_ij * (3 : ℚ) ^ (-(i3.b3p - 2))
            = (5 / 12 : ℚ) * qVal (vNode ij) * (3 : ℚ) ^ (-(i3.b3p - 2)) * u := by
                simp only [u_ij]; ring
          _ < (3 ^ k3 : ℚ) / u * u := this
          _ = (3 : ℚ) ^ k3 := by field_simp
      rw [zpow_neg] at h2
      have hpos : (0 : ℚ) < (3 : ℚ) ^ (i3.b3p - 2) := by positivity
      rw [h3b_eq]
      calc 5 * u_ij
          = 5 * u_ij * (((3 : ℚ) ^ (i3.b3p - 2))⁻¹ * (3 : ℚ) ^ (i3.b3p - 2)) := by
            rw [inv_mul_cancel₀ hpos.ne', mul_one]
        _ = 12 * ((5 / 12 : ℚ) * u_ij * ((3 : ℚ) ^ (i3.b3p - 2))⁻¹) *
            (3 : ℚ) ^ (i3.b3p - 2) := by ring
        _ < 12 * (3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2) :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 12)) hpos
        _ = 12 * ((3 : ℚ) ^ k3 * (3 : ℚ) ^ (i3.b3p - 2)) := by ring
    have hlog_b : Nat.log 3 ⌊5 * u_ij / 10⌋₊ = b := by
      refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
      · rw [Nat.cast_ofNat]; linarith
      · rw [Nat.cast_ofNat, pow_succ']; linarith
    rw [hlog_b]
    exact ⟨hlo_b, hhi_b⟩

/- ### Section 3: Window Expressions Soundness -/

lemma evalTermBounds_sound (t : Term) (xl xr yl yr : Erdos1062Closure.QRat) (env : Nat → ℚ)
    (ht : termPos t) (hxl : 0 < xl.2) (hxr : 0 < xr.2) (hyl : 0 < yl.2) (hyr : 0 < yr.2)
    (hx : qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) (hy : qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr) :
    let (lo, hi) := evalTermBounds t xl xr yl yr
    0 < lo.2 ∧ 0 < hi.2 ∧ qVal lo ≤ evalTerm env t ∧ evalTerm env t ≤ qVal hi := by
  have hfold : ∀ (l : List (Nat × Erdos1062Closure.QRat))
      (lo0 hi0 : Erdos1062Closure.QRat),
      (∀ p ∈ l, 0 < p.2.2 ∧ (p.1 = 0 ∨ p.1 = 1)) → 0 < lo0.2 → 0 < hi0.2 →
      qVal lo0 ≤ qVal hi0 →
      let res := l.foldl (fun (lo, hi) (k, c) =>
        let (vlo, vhi) := if k == 0 then (xl, xr) else if k == 1 then (yl, yr) else ((0, 1), (0, 1))
        if qLe (0, 1) c then (qAdd lo (qMul c vlo), qAdd hi (qMul c vhi))
        else (qAdd lo (qMul c vhi), qAdd hi (qMul c vlo))) (lo0, hi0)
      0 < res.1.2 ∧ 0 < res.2.2 ∧
      qVal res.1 ≤ qVal lo0 + (l.map (fun (k, c) => qVal c * env k)).sum ∧
      qVal hi0 + (l.map (fun (k, c) => qVal c * env k)).sum ≤ qVal res.2 ∧
      qVal res.1 ≤ qVal res.2 := by
    intro l
    induction l with
    | nil =>
      intro lo0 hi0 _ h1 h2 h12
      exact ⟨h1, h2, by simp, by simp, h12⟩
    | cons p ps ih =>
      intro lo0 hi0 hp h1 h2 h12
      rcases p with ⟨k, c⟩
      have hkc := hp (k, c) List.mem_cons_self
      have hc : 0 < c.2 := hkc.1
      set vp := if k == 0 then (xl, xr) else if k == 1 then (yl, yr) else ((0, 1), (0, 1))
      set vlo := vp.1
      set vhi := vp.2
      have hvlo_pos : 0 < vlo.2 := by
        dsimp [vlo, vp]; split_ifs <;> first | exact hxl | exact hyl | norm_num
      have hvhi_pos : 0 < vhi.2 := by
        dsimp [vhi, vp]; split_ifs <;> first | exact hxr | exact hyr | norm_num
      have hv_bounds : qVal vlo ≤ env k ∧ env k ≤ qVal vhi := by
        dsimp [vlo, vhi, vp]
        rcases hkc.2 with rfl | rfl
        · simpa using hx
        · simpa [show (1 == 0) = false by decide] using hy
      by_cases hsign : qLe (0, 1) c = true
      · rw [qLe_iff (by norm_num) hc, show qVal (0, 1) = 0 by simp [qVal]] at hsign
        have hlo1 : qVal (qAdd lo0 (qMul c vlo)) ≤ qVal lo0 + qVal c * env k := by
          rw [qAdd_val h1 (qMul_pos hc hvlo_pos), qMul_val hc hvlo_pos]
          nlinarith [hv_bounds.1]
        have hhi1 : qVal hi0 + qVal c * env k ≤ qVal (qAdd hi0 (qMul c vhi)) := by
          rw [qAdd_val h2 (qMul_pos hc hvhi_pos), qMul_val hc hvhi_pos]
          nlinarith [hv_bounds.2]
        have h12' : qVal (qAdd lo0 (qMul c vlo)) ≤ qVal (qAdd hi0 (qMul c vhi)) := by
          linarith
        have hih := ih (qAdd lo0 (qMul c vlo)) (qAdd hi0 (qMul c vhi))
          (fun z hz => hp z (List.mem_cons_of_mem _ hz))
          (qAdd_pos h1 (qMul_pos hc hvlo_pos)) (qAdd_pos h2 (qMul_pos hc hvhi_pos)) h12'
        have heq_if : (if qLe (0, 1) c then (qAdd lo0 (qMul c vlo), qAdd hi0 (qMul c vhi))
            else (qAdd lo0 (qMul c vhi), qAdd hi0 (qMul c vlo))) =
            (qAdd lo0 (qMul c vlo), qAdd hi0 (qMul c vhi)) :=
          ite_eq_left ((qLe_iff (by norm_num) hc).mpr (by simpa [qVal] using hsign))
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [heq_if]
        refine ⟨hih.1, hih.2.1, ?_, ?_, hih.2.2.2.2⟩
        · linarith [hih.2.2.1]
        · linarith [hih.2.2.2.1]
      · have hsign' : qVal c < 0 := by
          by_contra hle
          exact hsign ((qLe_iff (by norm_num) hc).mpr (by simpa [qVal] using not_lt.mp hle))
        have hlo1 : qVal (qAdd lo0 (qMul c vhi)) ≤ qVal lo0 + qVal c * env k := by
          rw [qAdd_val h1 (qMul_pos hc hvhi_pos), qMul_val hc hvhi_pos]
          nlinarith [hv_bounds.2]
        have hhi1 : qVal hi0 + qVal c * env k ≤ qVal (qAdd hi0 (qMul c vlo)) := by
          rw [qAdd_val h2 (qMul_pos hc hvlo_pos), qMul_val hc hvlo_pos]
          nlinarith [hv_bounds.1]
        have h12' : qVal (qAdd lo0 (qMul c vhi)) ≤ qVal (qAdd hi0 (qMul c vlo)) := by
          linarith
        have hih := ih (qAdd lo0 (qMul c vhi)) (qAdd hi0 (qMul c vlo))
          (fun z hz => hp z (List.mem_cons_of_mem _ hz))
          (qAdd_pos h1 (qMul_pos hc hvhi_pos)) (qAdd_pos h2 (qMul_pos hc hvlo_pos)) h12'
        have heq_if : (if qLe (0, 1) c then (qAdd lo0 (qMul c vlo), qAdd hi0 (qMul c vhi))
            else (qAdd lo0 (qMul c vhi), qAdd hi0 (qMul c vlo))) =
            (qAdd lo0 (qMul c vhi), qAdd hi0 (qMul c vlo)) := ite_eq_right hsign
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [heq_if]
        refine ⟨hih.1, hih.2.1, ?_, ?_, hih.2.2.2.2⟩
        · linarith [hih.2.2.1]
        · linarith [hih.2.2.2.1]
  have hres := hfold t.1 t.2 t.2 ht.1 ht.2 ht.2 le_rfl
  exact ⟨hres.1, hres.2.1, by simpa [evalTerm, add_comm] using hres.2.2.1,
    by simpa [evalTerm, add_comm] using hres.2.2.2.1⟩

lemma cmpPossible_of_evalTerm {a b : Term} {strict : Bool}
    {xl xr yl yr : Erdos1062Closure.QRat} {env : Nat → ℚ}
    (ha : termPos a) (hb : termPos b)
    (hxl : 0 < xl.2) (hxr : 0 < xr.2) (hyl : 0 < yl.2) (hyr : 0 < yr.2)
    (hx : qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) (hy : qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr)
    (hcmp : if strict then evalTerm env a < evalTerm env b
            else evalTerm env a ≤ evalTerm env b) :
    cmpPossible a b strict xl xr yl yr = true := by
  have ha_b := evalTermBounds_sound a xl xr yl yr env ha hxl hxr hyl hyr hx hy
  have hb_b := evalTermBounds_sound b xl xr yl yr env hb hxl hxr hyl hyr hx hy
  unfold cmpPossible
  dsimp only at ha_b hb_b ⊢
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    rw [qLe_iff ha_b.1 hb_b.2.1]
    linarith [ha_b.2.2.1, hb_b.2.2.2]
  · simp only [↓reduceIte] at hcmp ⊢
    rw [qLt_iff ha_b.1 hb_b.2.1]
    linarith [ha_b.2.2.1, hb_b.2.2.2]


def termNonneg (t : Term) : Prop :=
  (∀ p ∈ t.1, 0 ≤ p.2.1 ∧ 0 < p.2.2) ∧ 0 ≤ t.2.1 ∧ 0 < t.2.2

lemma evalTermBoundsN_sound (t : Term) (xl xr yl yr : Erdos1062Closure.QRat) (env : Nat → ℚ)
    (ht : termNonneg t) (hsmall : t.1.length ≤ 1)
    (hconst0 : t.1 ≠ [] → t.2.1 = 0 ∧ ∀ p ∈ t.1, p.1 = 0 ∨ p.1 = 1)
    (hxl_p : 0 ≤ xl.1 ∧ 0 < xl.2) (hxr_p : 0 ≤ xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 ≤ yl.1 ∧ 0 < yl.2) (hyr_p : 0 ≤ yr.1 ∧ 0 < yr.2)
    (hx : qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) (hy : qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr) :
    let res := evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
    0 < res.1.2 ∧ 0 < res.2.2 ∧ nVal res.1 ≤ evalTerm env t ∧ evalTerm env t ≤ nVal res.2 := by
  cases h1 : t.1 with
  | nil =>
    simp only [evalTermBoundsN, h1]
    have ht2 := ht.2
    refine ⟨ht2.2, ht2.2, ?_, ?_⟩ <;>
      simp [evalTerm, h1, toNRat_val ht2.1]
  | cons p ps =>
    cases ps with
    | nil =>
      rcases p with ⟨k, c⟩
      simp only [evalTermBoundsN, h1]
      have hc := ht.1 (k, c) (by simp [h1])
      have hne : t.1 ≠ [] := by simp [h1]
      have ⟨ht20, hks⟩ := hconst0 hne
      have hk01 := hks (k, c) (by simp [h1])
      have hc_val : nVal (toNRat c) = qVal c := toNRat_val hc.1
      have hc_nn : 0 ≤ qVal c := div_nonneg (by exact_mod_cast hc.1) (by exact_mod_cast hc.2.le)
      have hev : evalTerm env t = qVal c * env k := by
        simp [evalTerm, h1, qVal, ht20]
      rcases hk01 with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
        have hp1 := nMul_pos (toNRat_pos hc.2) (toNRat_pos hxl_p.2)
        have hp2 := nMul_pos (toNRat_pos hc.2) (toNRat_pos hxr_p.2)
        refine ⟨hp1, hp2, ?_, ?_⟩
        · rw [hev, nMul_val (toNRat_pos hc.2) (toNRat_pos hxl_p.2), hc_val, toNRat_val hxl_p.1]
          exact mul_le_mul_of_nonneg_left hx.1 hc_nn
        · rw [hev, nMul_val (toNRat_pos hc.2) (toNRat_pos hxr_p.2), hc_val, toNRat_val hxr_p.1]
          exact mul_le_mul_of_nonneg_left hx.2 hc_nn
      · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte]
        have hp1 := nMul_pos (toNRat_pos hc.2) (toNRat_pos hyl_p.2)
        have hp2 := nMul_pos (toNRat_pos hc.2) (toNRat_pos hyr_p.2)
        refine ⟨hp1, hp2, ?_, ?_⟩
        · rw [hev, nMul_val (toNRat_pos hc.2) (toNRat_pos hyl_p.2), hc_val, toNRat_val hyl_p.1]
          exact mul_le_mul_of_nonneg_left hy.1 hc_nn
        · rw [hev, nMul_val (toNRat_pos hc.2) (toNRat_pos hyr_p.2), hc_val, toNRat_val hyr_p.1]
          exact mul_le_mul_of_nonneg_left hy.2 hc_nn
    | cons _ _ => simp [h1] at hsmall

def winValid (w : List Ineq × List Term × Term × Bool) : Prop :=
  (∀ iq ∈ w.1, ineqPos iq ∧ ineqVarsLt23 iq) ∧
  (∀ t ∈ w.2.1, termNonneg t ∧ t.1.length ≤ 1 ∧
    (t.1 ≠ [] → t.2.1 = 0 ∧ ∀ p ∈ t.1, p.1 = 0 ∨ p.1 = 1)) ∧
  (termNonneg w.2.2.1 ∧ w.2.2.1.1.length ≤ 1 ∧
    (w.2.2.1.1 ≠ [] → w.2.2.1.2.1 = 0 ∧ ∀ p ∈ w.2.2.1.1, p.1 = 0 ∨ p.1 = 1)) ∧
  w.2.2.2 = true

lemma preWin_pos_bounds (pw : PreWin) (xl xr yl yr : Erdos1062Closure.QRat) (env : Nat → ℚ)
    (hw : winValid (pw.bIneqs, pw.loTerms, pw.hiTerm, pw.hiStrict))
    (hpw : pw = precomputeWin xl xr yl yr (pw.bIneqs, pw.loTerms, pw.hiTerm, pw.hiStrict))
    (hxl_p : 0 ≤ xl.1 ∧ 0 < xl.2) (hxr_p : 0 ≤ xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 ≤ yl.1 ∧ 0 < yl.2) (hyr_p : 0 ≤ yr.1 ∧ 0 < yr.2)
    (hx : qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) (hy : qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr) :
    0 < pw.loMin.2 ∧ 0 < pw.loMax.2 ∧ 0 < pw.hiLo.2 ∧ 0 < pw.hiHi.2 ∧
    (∀ z' : ℚ, 0 ≤ z' → (∀ t ∈ pw.loTerms, evalTerm env t ≤ z') → nVal pw.loMin ≤ z') ∧
    (∀ t ∈ pw.loTerms, evalTerm env t ≤ nVal pw.loMax) ∧
    (nVal pw.hiLo ≤ evalTerm env pw.hiTerm ∧ evalTerm env pw.hiTerm ≤ nVal pw.hiHi) := by
  have hfold_loMin : ∀ (ts : List Term) (m0 : NRat),
      (∀ t ∈ ts, termNonneg t ∧ t.1.length ≤ 1 ∧
        (t.1 ≠ [] → t.2.1 = 0 ∧ ∀ p ∈ t.1, p.1 = 0 ∨ p.1 = 1)) →
      0 < m0.2 →
      let lbs := ts.map (fun lt =>
        evalTermBoundsN lt (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr))
      let res := lbs.foldl (fun m (l, _) => nMax m l) m0
      0 < res.2 ∧ (∀ z' : ℚ, nVal m0 ≤ z' → (∀ t ∈ ts, evalTerm env t ≤ z') → nVal res ≤ z') := by
    intro ts
    induction ts with
    | nil =>
      intro m0 _ hm0
      exact ⟨hm0, fun z' hz _ => hz⟩
    | cons t rest ih =>
      intro m0 hts hm0
      have ht := hts t List.mem_cons_self
      have hb := evalTermBoundsN_sound t xl xr yl yr env ht.1 ht.2.1 ht.2.2
        hxl_p hxr_p hyl_p hyr_p hx hy
      have hm1 := nMax_pos hm0 hb.1
      have hih := ih (nMax m0 (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1)
        (fun z hz => hts z (List.mem_cons_of_mem _ hz)) hm1
      refine ⟨hih.1, ?_⟩
      intro z' hz' hts'
      apply hih.2 z'
      · rw [nMax_val hm0 hb.1]
        exact max_le hz' (le_trans hb.2.2.1 (hts' t List.mem_cons_self))
      · intro u hu
        exact hts' u (List.mem_cons_of_mem _ hu)
  have hfold_loMax : ∀ (ts : List Term) (m0 : NRat),
      (∀ t ∈ ts, termNonneg t ∧ t.1.length ≤ 1 ∧
        (t.1 ≠ [] → t.2.1 = 0 ∧ ∀ p ∈ t.1, p.1 = 0 ∨ p.1 = 1)) →
      0 < m0.2 →
      let lbs := ts.map (fun lt =>
        evalTermBoundsN lt (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr))
      let res := lbs.foldl (fun m (_, h) => nMax m h) m0
      0 < res.2 ∧ nVal m0 ≤ nVal res ∧ ∀ t ∈ ts, evalTerm env t ≤ nVal res := by
    intro ts
    induction ts with
    | nil =>
      intro m0 _ hm0
      exact ⟨hm0, le_rfl, fun _ h => by simp at h⟩
    | cons t rest ih =>
      intro m0 hts hm0
      have ht := hts t List.mem_cons_self
      have hb := evalTermBoundsN_sound t xl xr yl yr env ht.1 ht.2.1 ht.2.2
        hxl_p hxr_p hyl_p hyr_p hx hy
      have hm1 := nMax_pos hm0 hb.2.1
      have hih := ih (nMax m0 (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2)
        (fun z hz => hts z (List.mem_cons_of_mem _ hz)) hm1
      have hm_le : nVal m0 ≤ nVal (nMax m0 (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl)
          (toNRat yr)).2) := by
        rw [nMax_val hm0 hb.2.1]; exact le_max_left _ _
      have ht_le : evalTerm env t ≤ nVal (nMax m0 (evalTermBoundsN t (toNRat xl) (toNRat xr)
          (toNRat yl) (toNRat yr)).2) := by
        rw [nMax_val hm0 hb.2.1]; exact le_trans hb.2.2.2 (le_max_right _ _)
      refine ⟨hih.1, le_trans hm_le hih.2.1, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact le_trans ht_le hih.2.1
      · exact hih.2.2 u hu'
  have h1 := hfold_loMin pw.loTerms (0, 1) hw.2.1 (by norm_num)
  have h2 := hfold_loMax pw.loTerms (0, 1) hw.2.1 (by norm_num)
  have hhi := evalTermBoundsN_sound pw.hiTerm xl xr yl yr env hw.2.2.1.1 hw.2.2.1.2.1
    hw.2.2.1.2.2 hxl_p hxr_p hyl_p hyr_p hx hy
  have hloMin_eq : pw.loMin = (pw.loTerms.map (fun lt => evalTermBoundsN lt (toNRat xl)
      (toNRat xr) (toNRat yl) (toNRat yr))).foldl (fun m (l, _) => nMax m l) (0, 1) := by
    have := congrArg PreWin.loMin hpw; simpa [precomputeWin] using this
  have hloMax_eq : pw.loMax = (pw.loTerms.map (fun lt => evalTermBoundsN lt (toNRat xl)
      (toNRat xr) (toNRat yl) (toNRat yr))).foldl (fun m (_, h) => nMax m h) (0, 1) := by
    have := congrArg PreWin.loMax hpw; simpa [precomputeWin] using this
  have hhiLo_eq : pw.hiLo = (evalTermBoundsN pw.hiTerm (toNRat xl) (toNRat xr) (toNRat yl)
      (toNRat yr)).1 := by
    have := congrArg PreWin.hiLo hpw; simpa [precomputeWin] using this
  have hhiHi_eq : pw.hiHi = (evalTermBoundsN pw.hiTerm (toNRat xl) (toNRat xr) (toNRat yl)
      (toNRat yr)).2 := by
    have := congrArg PreWin.hiHi hpw; simpa [precomputeWin] using this
  rw [hloMin_eq, hloMax_eq, hhiLo_eq, hhiHi_eq]
  refine ⟨h1.1, h2.1, hhi.1, hhi.2.1, ?_, h2.2.2, hhi.2.2⟩
  intro z' hz' hts'
  exact h1.2 z' (by simpa [nVal] using hz') hts'

lemma preWin_loMin_lt (pw : PreWin) (xl xr yl yr : Erdos1062Closure.QRat) (env : Nat → ℚ)
    (hpw : pw = precomputeWin xl xr yl yr (pw.bIneqs, pw.loTerms, pw.hiTerm, pw.hiStrict))
    (hstrict_t : ∀ t ∈ pw.loTerms, ∃ k c, t = ([(k, c)], (0, 1)) ∧ (k = 0 ∨ k = 1) ∧
      0 < c.1 ∧ 0 < c.2)
    (hxl_p : 0 ≤ xl.1 ∧ 0 < xl.2) (hyl_p : 0 ≤ yl.1 ∧ 0 < yl.2)
    (hx : qVal xl < env 0) (hy : qVal yl < env 1)
    (z' : ℚ) (hz' : 0 < z') (hts' : ∀ t ∈ pw.loTerms, evalTerm env t ≤ z') :
    nVal pw.loMin < z' := by
  have hfold : ∀ (ts : List Term) (m0 : NRat),
      (∀ t ∈ ts, ∃ k c, t = ([(k, c)], (0, 1)) ∧ (k = 0 ∨ k = 1) ∧ 0 < c.1 ∧ 0 < c.2) →
      0 < m0.2 → nVal m0 < z' → (∀ t ∈ ts, evalTerm env t ≤ z') →
      let lbs := ts.map (fun lt =>
        evalTermBoundsN lt (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr))
      let res := lbs.foldl (fun m (l, _) => nMax m l) m0
      nVal res < z' := by
    intro ts
    induction ts with
    | nil => intro m0 _ _ hm0 _; exact hm0
    | cons t rest ih =>
      intro m0 hts hm0 hm_lt hts_z
      rcases hts t List.mem_cons_self with ⟨k, c, rfl, hk01, hc1, hc2⟩
      have hc_pos : 0 < qVal c := div_pos (by exact_mod_cast hc1) (by exact_mod_cast hc2)
      have ht_le := hts_z ([(k, c)], (0, 1)) List.mem_cons_self
      have hlt_eval : nVal (evalTermBoundsN ([(k, c)], (0, 1)) (toNRat xl) (toNRat xr)
          (toNRat yl) (toNRat yr)).1 < evalTerm env ([(k, c)], (0, 1)) := by
        rcases hk01 with rfl | rfl
        · simp only [evalTermBoundsN, evalTerm, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, ↓reduceIte, beq_self_eq_true]
          rw [nMul_val (toNRat_pos hc2) (toNRat_pos hxl_p.2), toNRat_val hc1.le, toNRat_val hxl_p.1]
          simpa [qVal] using mul_lt_mul_of_pos_left hx hc_pos
        · simp only [evalTermBoundsN, evalTerm, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, show (1 == 0) = false by decide, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte]
          rw [nMul_val (toNRat_pos hc2) (toNRat_pos hyl_p.2), toNRat_val hc1.le, toNRat_val hyl_p.1]
          simpa [qVal] using mul_lt_mul_of_pos_left hy hc_pos
      have hm1_pos : 0 < (evalTermBoundsN ([(k, c)], (0, 1)) (toNRat xl) (toNRat xr)
          (toNRat yl) (toNRat yr)).1.2 := by
        rcases hk01 with rfl | rfl
        · simp [evalTermBoundsN]; exact nMul_pos (toNRat_pos hc2) (toNRat_pos hxl_p.2)
        · simp [evalTermBoundsN]; exact nMul_pos (toNRat_pos hc2) (toNRat_pos hyl_p.2)
      have hm1_lt : nVal (nMax m0 (evalTermBoundsN ([(k, c)], (0, 1)) (toNRat xl) (toNRat xr)
          (toNRat yl) (toNRat yr)).1) < z' := by
        rw [nMax_val hm0 hm1_pos]
        exact max_lt hm_lt (lt_of_lt_of_le hlt_eval ht_le)
      exact ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu))
        (nMax_pos hm0 hm1_pos) hm1_lt (fun u hu => hts_z u (List.mem_cons_of_mem _ hu))
  have hloMin_eq : pw.loMin = (pw.loTerms.map (fun lt => evalTermBoundsN lt (toNRat xl)
      (toNRat xr) (toNRat yl) (toNRat yr))).foldl (fun m (l, _) => nMax m l) (0, 1) := by
    have := congrArg PreWin.loMin hpw; simpa [precomputeWin] using this
  rw [hloMin_eq]
  exact hfold pw.loTerms (0, 1) hstrict_t (by norm_num) (by simpa [nVal] using hz') hts'

lemma qMul_pos_both {a b : Erdos1062Closure.QRat}
    (ha : 0 < a.1 ∧ 0 < a.2) (hb : 0 < b.1 ∧ 0 < b.2) :
    0 < (qMul a b).1 ∧ 0 < (qMul a b).2 := by
  have hd : 0 < (qMul a b).2 := qMul_pos ha.2 hb.2
  have hq : 0 < qVal (qMul a b) := by
    rw [qMul_val ha.2 hb.2]
    exact mul_pos (div_pos (by exact_mod_cast ha.1) (by exact_mod_cast ha.2))
      (div_pos (by exact_mod_cast hb.1) (by exact_mod_cast hb.2))
  unfold qVal at hq
  rw [div_pos_iff_of_pos_right (by exact_mod_cast hd)] at hq
  exact ⟨by exact_mod_cast hq, hd⟩

lemma windowExprs_valid (ij : Nat × Nat) (p epsRoot : Bool)
    (info4 : List Info4) (info3 : List Info3) (xl xr yl yr : Erdos1062Closure.QRat) :
    ∀ w ∈ windowExprs ij p epsRoot info4 info3 xl xr yl yr, winValid w := by
  unfold windowExprs
  dsimp only
  set k := nodeIdx ij - 2
  set i4 := listGetD info4 k ⟨0, false, 0, false⟩
  set i3 := listGetD info3 k ⟨0, false, 0, false⟩
  set scale : Erdos1062Closure.QRat := if p then (2, 1) else (1, 1)
  have hscale_p : 0 < scale.1 ∧ 0 < scale.2 := by
    dsimp [scale]; split_ifs <;> norm_num
  set c4 := qMul scale (pow4Z i4.a4)
  set c3 := qMul scale (pow3Z i3.b3)
  have hc4_s : 0 < c4.1 ∧ 0 < c4.2 := qMul_pos_both hscale_p (pow4Z_pos i4.a4)
  have hc3_s : 0 < c3.1 ∧ 0 < c3.2 := qMul_pos_both hscale_p (pow3Z_pos i3.b3)
  have hc4_p : 0 ≤ c4.1 ∧ 0 < c4.2 := ⟨hc4_s.1.le, hc4_s.2⟩
  have hc3_p : 0 ≤ c3.1 ∧ 0 < c3.2 := ⟨hc3_s.1.le, hc3_s.2⟩
  have hmk_term : ∀ (idx : Nat) (c : Erdos1062Closure.QRat),
      idx = 0 ∨ idx = 1 → 0 ≤ c.1 ∧ 0 < c.2 →
      termNonneg ([(idx, c)], (0, 1)) ∧
      ([(idx, c)] : List (Nat × Erdos1062Closure.QRat)).length ≤ 1 ∧
        (([(idx, c)] : List (Nat × Erdos1062Closure.QRat)) ≠ [] →
          ((0, 1) : Erdos1062Closure.QRat).1 = 0 ∧ ∀ q ∈ [(idx, c)], q.1 = 0 ∨ q.1 = 1) := by
    intro idx c hidx hc
    refine ⟨⟨by simp [hc], by norm_num⟩, by simp, fun _ => ⟨rfl, by simp [hidx]⟩⟩
  have hc4u_s := qMul_pos_both (a := (4, 1)) (by norm_num) hc4_s
  have hc3u_s := qMul_pos_both (a := (3, 1)) (by norm_num) hc3_s
  have hc4d_s := qMul_pos_both (a := (1, 4)) (by norm_num) hc4_s
  have hc3d_s := qMul_pos_both (a := (1, 3)) (by norm_num) hc3_s
  have hc4u : 0 ≤ (qMul (4, 1) c4).1 ∧ 0 < (qMul (4, 1) c4).2 := ⟨hc4u_s.1.le, hc4u_s.2⟩
  have hc3u : 0 ≤ (qMul (3, 1) c3).1 ∧ 0 < (qMul (3, 1) c3).2 := ⟨hc3u_s.1.le, hc3u_s.2⟩
  have hc4d : 0 ≤ (qMul (1, 4) c4).1 ∧ 0 < (qMul (1, 4) c4).2 := ⟨hc4d_s.1.le, hc4d_s.2⟩
  have hc3d : 0 ≤ (qMul (1, 3) c3).1 ∧ 0 < (qMul (1, 3) c3).2 := ⟨hc3d_s.1.le, hc3d_s.2⟩
  have hmk_iq : ∀ (i1 i2 : Nat) (a1 a2 : Erdos1062Closure.QRat) (st : Bool),
      i1 < 23 → i2 < 23 → 0 < a1.2 → 0 < a2.2 →
      ineqPos ⟨[(i1, a1), (i2, qNeg a2)], (0, 1), st⟩ ∧
        ineqVarsLt23 ⟨[(i1, a1), (i2, qNeg a2)], (0, 1), st⟩ := by
    intro i1 i2 a1 a2 st hi1 hi2 ha1 ha2
    refine ⟨⟨by simp [ha1, qNeg_pos ha2], by norm_num⟩, by simp [ineqVarsLt23, hi1, hi2]⟩
  set d1 : Int := if i4.p4 && i3.d3 then 1 else 0
  set d2 : Int := if (if ij.1 == 0 then epsRoot else true) && i4.q4 && i3.q3 then 1 else 0
  set effDelta : Int := if p then d1 - d2 - 1 else d1 - d2
  change ∀ w ∈ (if effDelta == 0 then _ else if effDelta == 1 then _
      else if effDelta == -1 then _ else if effDelta == -2 then _ else []), winValid w
  intro w hw
  by_cases h0 : (effDelta == 0) = true
  · rw [ite_eq_left h0] at hw
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨by simp [hmk_iq 0 1 _ _ false (by norm_num) (by norm_num) hc4u.2 hc3u.2], ?_, ?_, rfl⟩
      · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
        · exact hmk_term 0 c4 (Or.inl rfl) hc4_p
        · simp at ht'; subst ht'; exact hmk_term 1 c3 (Or.inr rfl) hc3_p
      · exact hmk_term 0 (qMul (4, 1) c4) (Or.inl rfl) hc4u
    · refine ⟨by simp [hmk_iq 1 0 _ _ true (by norm_num) (by norm_num) hc3u.2 hc4u.2], ?_, ?_, rfl⟩
      · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
        · exact hmk_term 0 c4 (Or.inl rfl) hc4_p
        · simp at ht'; subst ht'; exact hmk_term 1 c3 (Or.inr rfl) hc3_p
      · exact hmk_term 1 (qMul (3, 1) c3) (Or.inr rfl) hc3u
  · rw [ite_eq_right h0] at hw
    by_cases h1 : (effDelta == 1) = true
    · rw [ite_eq_left h1] at hw
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · refine ⟨by simp [hmk_iq 0 1 _ _ true (by norm_num) (by norm_num) hc4u.2 hc3u.2],
          ?_, ?_, rfl⟩
        · intro t ht; simp at ht; subst ht; exact hmk_term 0 (qMul (4, 1) c4) (Or.inl rfl) hc4u
        · exact hmk_term 1 (qMul (3, 1) c3) (Or.inr rfl) hc3u
      · refine ⟨by simp [hmk_iq 1 0 _ _ true (by norm_num) (by norm_num) hc3u.2 hc4u.2],
          ?_, ?_, rfl⟩
        · intro t ht; simp at ht; subst ht; exact hmk_term 1 (qMul (3, 1) c3) (Or.inr rfl) hc3u
        · exact hmk_term 0 (qMul (4, 1) c4) (Or.inl rfl) hc4u
    · rw [ite_eq_right h1] at hw
      by_cases hm1 : (effDelta == -1) = true
      · rw [ite_eq_left hm1] at hw
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
        rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · refine ⟨by simp [hmk_iq 0 1 _ _ true (by norm_num) (by norm_num) hc4_p.2 hc3_p.2],
            ?_, ?_, rfl⟩
          · intro t ht; simp at ht; subst ht; exact hmk_term 0 c4 (Or.inl rfl) hc4_p
          · exact hmk_term 1 c3 (Or.inr rfl) hc3_p
        · refine ⟨by simp [hmk_iq 1 0 _ _ true (by norm_num) (by norm_num) hc3_p.2 hc4_p.2],
            ?_, ?_, rfl⟩
          · intro t ht; simp at ht; subst ht; exact hmk_term 1 c3 (Or.inr rfl) hc3_p
          · exact hmk_term 0 c4 (Or.inl rfl) hc4_p
      · rw [ite_eq_right hm1] at hw
        by_cases hm2 : (effDelta == -2) = true
        · rw [ite_eq_left hm2] at hw
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · refine ⟨by simp [hmk_iq 0 1 _ _ false (by norm_num) (by norm_num) hc4_p.2 hc3_p.2],
              ?_, ?_, rfl⟩
            · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
              · exact hmk_term 0 (qMul (1, 4) c4) (Or.inl rfl) hc4d
              · simp at ht'; subst ht'; exact hmk_term 1 (qMul (1, 3) c3) (Or.inr rfl) hc3d
            · exact hmk_term 0 c4 (Or.inl rfl) hc4_p
          · refine ⟨by simp [hmk_iq 1 0 _ _ true (by norm_num) (by norm_num) hc3_p.2 hc4_p.2],
              ?_, ?_, rfl⟩
            · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
              · exact hmk_term 0 (qMul (1, 4) c4) (Or.inl rfl) hc4d
              · simp at ht'; subst ht'; exact hmk_term 1 (qMul (1, 3) c3) (Or.inr rfl) hc3d
            · exact hmk_term 1 c3 (Or.inr rfl) hc3_p
        · rw [ite_eq_right hm2] at hw; simp at hw

lemma windowExprs_loTerms_strict (ij : Nat × Nat) (p epsRoot : Bool)
    (info4 : List Info4) (info3 : List Info3) (xl xr yl yr : Erdos1062Closure.QRat) :
    ∀ w ∈ windowExprs ij p epsRoot info4 info3 xl xr yl yr,
      ∀ t ∈ w.2.1, ∃ k c, t = ([(k, c)], (0, 1)) ∧ (k = 0 ∨ k = 1) ∧ 0 < c.1 ∧ 0 < c.2 := by
  unfold windowExprs
  dsimp only
  set k := nodeIdx ij - 2
  set i4 := listGetD info4 k ⟨0, false, 0, false⟩
  set i3 := listGetD info3 k ⟨0, false, 0, false⟩
  set scale : Erdos1062Closure.QRat := if p then (2, 1) else (1, 1)
  have hscale_p : 0 < scale.1 ∧ 0 < scale.2 := by
    dsimp [scale]; split_ifs <;> norm_num
  set c4 := qMul scale (pow4Z i4.a4)
  set c3 := qMul scale (pow3Z i3.b3)
  have hc4_p : 0 < c4.1 ∧ 0 < c4.2 := qMul_pos_both hscale_p (pow4Z_pos i4.a4)
  have hc3_p : 0 < c3.1 ∧ 0 < c3.2 := qMul_pos_both hscale_p (pow3Z_pos i3.b3)
  have hc4u : 0 < (qMul (4, 1) c4).1 ∧ 0 < (qMul (4, 1) c4).2 :=
    qMul_pos_both (by norm_num) hc4_p
  have hc3u : 0 < (qMul (3, 1) c3).1 ∧ 0 < (qMul (3, 1) c3).2 :=
    qMul_pos_both (by norm_num) hc3_p
  have hc4d : 0 < (qMul (1, 4) c4).1 ∧ 0 < (qMul (1, 4) c4).2 :=
    qMul_pos_both (by norm_num) hc4_p
  have hc3d : 0 < (qMul (1, 3) c3).1 ∧ 0 < (qMul (1, 3) c3).2 :=
    qMul_pos_both (by norm_num) hc3_p
  set d1 : Int := if i4.p4 && i3.d3 then 1 else 0
  set d2 : Int := if (if ij.1 == 0 then epsRoot else true) && i4.q4 && i3.q3 then 1 else 0
  set effDelta : Int := if p then d1 - d2 - 1 else d1 - d2
  intro w hw
  change w ∈ (if effDelta == 0 then _ else if effDelta == 1 then _
      else if effDelta == -1 then _ else if effDelta == -2 then _ else []) at hw
  by_cases h0 : (effDelta == 0) = true
  · rw [ite_eq_left h0] at hw
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro t ht
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨0, c4, rfl, Or.inl rfl, hc4_p⟩
      · simp at ht'; subst ht'; exact ⟨1, c3, rfl, Or.inr rfl, hc3_p⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨0, c4, rfl, Or.inl rfl, hc4_p⟩
      · simp at ht'; subst ht'; exact ⟨1, c3, rfl, Or.inr rfl, hc3_p⟩
  · rw [ite_eq_right h0] at hw
    by_cases h1 : (effDelta == 1) = true
    · rw [ite_eq_left h1] at hw
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro t ht <;> simp at ht <;> subst ht
      · exact ⟨0, qMul (4, 1) c4, rfl, Or.inl rfl, hc4u⟩
      · exact ⟨1, qMul (3, 1) c3, rfl, Or.inr rfl, hc3u⟩
    · rw [ite_eq_right h1] at hw
      by_cases hm1 : (effDelta == -1) = true
      · rw [ite_eq_left hm1] at hw
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
        rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro t ht <;> simp at ht <;> subst ht
        · exact ⟨0, c4, rfl, Or.inl rfl, hc4_p⟩
        · exact ⟨1, c3, rfl, Or.inr rfl, hc3_p⟩
      · rw [ite_eq_right hm1] at hw
        by_cases hm2 : (effDelta == -2) = true
        · rw [ite_eq_left hm2] at hw
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro t ht <;>
              rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨0, qMul (1, 4) c4, rfl, Or.inl rfl, hc4d⟩
          · simp at ht'; subst ht'; exact ⟨1, qMul (1, 3) c3, rfl, Or.inr rfl, hc3d⟩
          · exact ⟨0, qMul (1, 4) c4, rfl, Or.inl rfl, hc4d⟩
          · simp at ht'; subst ht'; exact ⟨1, qMul (1, 3) c3, rfl, Or.inr rfl, hc3d⟩
        · rw [ite_eq_right hm2] at hw; simp at hw

lemma hp_eq_bounds {p : Bool} {z u_ij : ℚ} {k4 b4 : ℕ} (hk4 : 1 ≤ k4) (hb4 : 1 ≤ b4)
    (hz_le : z ≤ u_ij) (h4 : (4 : ℚ) ^ k4 ≤ u_ij ∧ u_ij < (4 : ℚ) ^ (k4 + 1))
    (h3 : (3 : ℚ) ^ b4 ≤ u_ij ∧ u_ij < (3 : ℚ) ^ (b4 + 1)) (hz_34 : 3 / 4 * u_ij ≤ z) :
    let scale : ℚ := if p then 2 else 1
    let z' := z / scale
    0 ≤ z' ∧ 1 ≤ z' ∧ Nat.log 4 ⌊z'⌋₊ ≤ k4 ∧ Nat.log 3 ⌊z'⌋₊ ≤ b4 ∧
    k4 - 1 ≤ Nat.log 4 ⌊z'⌋₊ ∧ b4 - 1 ≤ Nat.log 3 ⌊z'⌋₊ := by
  intro scale z'
  have hu_ge4 : (4 : ℚ) ≤ u_ij := by
    have : (4 : ℚ) ^ 1 ≤ (4 : ℚ) ^ k4 := pow_le_pow_right₀ (by norm_num) hk4
    linarith [h4.1]
  have hz'_ge : 3 / 8 * u_ij ≤ z' := by
    dsimp [z', scale]; split_ifs <;> linarith
  have hz'_le : z' ≤ u_ij := by
    dsimp [z', scale]; split_ifs <;> linarith
  have hz'_ge1 : 1 ≤ z' := by linarith
  have hlog4_le : Nat.log 4 ⌊z'⌋₊ ≤ k4 := by
    by_contra hgt
    have hge : k4 + 1 ≤ Nat.log 4 ⌊z'⌋₊ := by omega
    have hpow : (4 : ℚ) ^ (k4 + 1) ≤ z' := by
      have h1 : 4 ^ (k4 + 1) ≤ ⌊z'⌋₊ :=
        Nat.le_trans (Nat.pow_le_pow_right (by norm_num) hge)
          (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hz'_ge1).ne')
      exact_mod_cast (Nat.le_floor_iff (by linarith)).mp h1
    linarith [h4.2]
  have hlog3_le : Nat.log 3 ⌊z'⌋₊ ≤ b4 := by
    by_contra hgt
    have hge : b4 + 1 ≤ Nat.log 3 ⌊z'⌋₊ := by omega
    have hpow : (3 : ℚ) ^ (b4 + 1) ≤ z' := by
      have h1 : 3 ^ (b4 + 1) ≤ ⌊z'⌋₊ :=
        Nat.le_trans (Nat.pow_le_pow_right (by norm_num) hge)
          (Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hz'_ge1).ne')
      exact_mod_cast (Nat.le_floor_iff (by linarith)).mp h1
    linarith [h3.2]
  have hlog4_ge : k4 - 1 ≤ Nat.log 4 ⌊z'⌋₊ := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz'_ge1).ne').mpr ?_
    refine (Nat.le_floor_iff (by linarith)).mpr ?_
    have hpow : (4 : ℚ) ^ k4 = 4 * (4 : ℚ) ^ (k4 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk4]
    exact_mod_cast (by linarith [h4.1] : (4 : ℚ) ^ (k4 - 1) ≤ z')
  have hlog3_ge : b4 - 1 ≤ Nat.log 3 ⌊z'⌋₊ := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz'_ge1).ne').mpr ?_
    refine (Nat.le_floor_iff (by linarith)).mpr ?_
    have hpow : (3 : ℚ) ^ b4 = 3 * (3 : ℚ) ^ (b4 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hb4]
    exact_mod_cast (by linarith [h3.1] : (3 : ℚ) ^ (b4 - 1) ≤ z')
  exact ⟨by linarith, hz'_ge1, hlog4_le, hlog3_le, hlog4_ge, hlog3_ge⟩

lemma pow4_ne_pow3 {j b : ℕ} (hj : 1 ≤ j) : (4 : ℚ) ^ j ≠ (3 : ℚ) ^ b := by
  intro h
  have hnat : 4 ^ j = 3 ^ b := by exact_mod_cast h
  have h2 : 2 ∣ 4 ^ j := dvd_pow (by norm_num) (by omega)
  rw [hnat] at h2
  have h23 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  norm_num at h23

private lemma windowExprs_sound_part3
    {ij : Nat × Nat} {p epsRoot : Bool} {info4 : List Info4} {info3 : List Info3}
    {xl xr yl yr : Erdos1062Closure.QRat} {u : ℚ} {env : Nat → ℚ}
    {j0 b0 : ℕ} {effDelta : Int} {c4 c3 : Erdos1062Closure.QRat}
    (hu_pos : 0 < u) (hu_ij : 98 ≤ u * qVal (vNode ij))
    (hj0_ge1 : 1 ≤ j0) (hb0_ge1 : 1 ≤ b0)
    (hj0_bds : (4 : ℚ) ^ j0 ≤ u * qVal (vNode ij) ∧ u * qVal (vNode ij) < (4 : ℚ) ^ (j0 + 1))
    (hb0_bds : (3 : ℚ) ^ b0 ≤ u * qVal (vNode ij) ∧ u * qVal (vNode ij) < (3 : ℚ) ^ (b0 + 1))
    (heff_mem : effDelta = 0 ∨ effDelta = 1 ∨ effDelta = -1 ∨ effDelta = -2)
    (hc4_pos : 0 < c4.2) (hc3_pos : 0 < c3.2)
    (ht4_v : ∀ env' : Nat → ℚ, env' 0 = env 0 →
      evalTerm env' ([(0, c4)], (0, 1)) = (if p then (2 : ℚ) else 1) * (4 : ℚ) ^ j0 / u)
    (ht3_v : ∀ env' : Nat → ℚ, env' 1 = env 1 →
      evalTerm env' ([(1, c3)], (0, 1)) = (if p then (2 : ℚ) else 1) * (3 : ℚ) ^ b0 / u)
    (ht4Up_v : ∀ env' : Nat → ℚ, env' 0 = env 0 →
      evalTerm env' ([(0, qMul (4, 1) c4)], (0, 1)) =
        (if p then (2 : ℚ) else 1) * (4 : ℚ) ^ (j0 + 1) / u)
    (ht3Up_v : ∀ env' : Nat → ℚ, env' 1 = env 1 →
      evalTerm env' ([(1, qMul (3, 1) c3)], (0, 1)) =
        (if p then (2 : ℚ) else 1) * (3 : ℚ) ^ (b0 + 1) / u)
    (hp_iff : ∀ z : ℚ, 3 / 4 * (u * qVal (vNode ij)) ≤ z →
      (Erdos1062Lower.hp p z =
          Erdos1062Lower.kEps (if ij.1 == 0 then epsRoot else true) (u * qVal (vNode ij)) ↔
        ((Nat.log 4 ⌊z / (if p then (2 : ℚ) else 1)⌋₊ : ℤ) +
          (Nat.log 3 ⌊z / (if p then (2 : ℚ) else 1)⌋₊ : ℤ) =
          (j0 : ℤ) + (b0 : ℤ) + effDelta)))
    (hws_def : windowExprs ij p epsRoot info4 info3 xl xr yl yr =
      (if effDelta == 0 then
        (if cmpPossible ([(0, qMul (4, 1) c4)], (0, 1)) ([(1, qMul (3, 1) c3)], (0, 1)) false
            xl xr yl yr then
          [([⟨[(0, qMul (4, 1) c4), (1, qNeg (qMul (3, 1) c3))], (0, 1), false⟩],
            [([(0, c4)], (0, 1)), ([(1, c3)], (0, 1))], ([(0, qMul (4, 1) c4)], (0, 1)), true)]
        else []) ++
        (if cmpPossible ([(1, qMul (3, 1) c3)], (0, 1)) ([(0, qMul (4, 1) c4)], (0, 1)) true
            xl xr yl yr then
          [([⟨[(1, qMul (3, 1) c3), (0, qNeg (qMul (4, 1) c4))], (0, 1), true⟩],
            [([(0, c4)], (0, 1)), ([(1, c3)], (0, 1))], ([(1, qMul (3, 1) c3)], (0, 1)), true)]
        else [])
      else if effDelta == 1 then
        (if cmpPossible ([(0, qMul (4, 1) c4)], (0, 1)) ([(1, qMul (3, 1) c3)], (0, 1)) true
            xl xr yl yr then
          [([⟨[(0, qMul (4, 1) c4), (1, qNeg (qMul (3, 1) c3))], (0, 1), true⟩],
            [([(0, qMul (4, 1) c4)], (0, 1))], ([(1, qMul (3, 1) c3)], (0, 1)), true)] else []) ++
        (if cmpPossible ([(1, qMul (3, 1) c3)], (0, 1)) ([(0, qMul (4, 1) c4)], (0, 1)) true
            xl xr yl yr then
          [([⟨[(1, qMul (3, 1) c3), (0, qNeg (qMul (4, 1) c4))], (0, 1), true⟩],
            [([(1, qMul (3, 1) c3)], (0, 1))], ([(0, qMul (4, 1) c4)], (0, 1)), true)] else [])
      else if effDelta == -1 then
        (if cmpPossible ([(0, c4)], (0, 1)) ([(1, c3)], (0, 1)) true xl xr yl yr then
          [([⟨[(0, c4), (1, qNeg c3)], (0, 1), true⟩],
            [([(0, c4)], (0, 1))], ([(1, c3)], (0, 1)), true)] else []) ++
        (if cmpPossible ([(1, c3)], (0, 1)) ([(0, c4)], (0, 1)) true xl xr yl yr then
          [([⟨[(1, c3), (0, qNeg c4)], (0, 1), true⟩],
            [([(1, c3)], (0, 1))], ([(0, c4)], (0, 1)), true)] else [])
      else if effDelta == -2 then
        (if cmpPossible ([(0, c4)], (0, 1)) ([(1, c3)], (0, 1)) false xl xr yl yr then
          [([⟨[(0, c4), (1, qNeg c3)], (0, 1), false⟩],
            [([(0, qMul (1, 4) c4)], (0, 1)), ([(1, qMul (1, 3) c3)], (0, 1))],
            ([(0, c4)], (0, 1)), true)] else []) ++
        (if cmpPossible ([(1, c3)], (0, 1)) ([(0, c4)], (0, 1)) true xl xr yl yr then
          [([⟨[(1, c3), (0, qNeg c4)], (0, 1), true⟩],
            [([(0, qMul (1, 4) c4)], (0, 1)), ([(1, qMul (1, 3) c3)], (0, 1))],
            ([(1, c3)], (0, 1)), true)] else [])
      else [])) :
    ∀ w ∈ windowExprs ij p epsRoot info4 info3 xl xr yl yr,
      (∀ iq ∈ w.1, evalIneq env iq) →
      ∀ (s5 s7 : Bool × ℚ),
        Erdos1062Lower.tryParity (if ij.1 == 0 then epsRoot else true)
          (u * qVal (vNode ij)) s5 s7 p = none →
        ∃ t ∈ lowerTermsFor ij p s5.1 s7.1 w.2.1,
          ∀ env' : Nat → ℚ, env' 0 = env 0 → env' 1 = env 1 →
            env' (nodeIdx (ij.1 + 1, ij.2)) = s5.2 / u →
            env' (nodeIdx (ij.1, ij.2 + 1)) = s7.2 / u →
            qVal (vNode ij) < evalTerm env' t ∨
              evalTerm env' w.2.2.1 ≤ evalTerm env' t := by
  set u_ij : ℚ := u * qVal (vNode ij)
  set epsNu : Bool := if ij.1 == 0 then epsRoot else true
  set scale : ℚ := if p then 2 else 1
  have hscale_pos : 0 < scale := by dsimp [scale]; split_ifs <;> norm_num
  have hq01 : qVal (0, 1) = 0 := by simp [qVal]
  set t4 : Term := ([(0, c4)], (0, 1))
  set t3 : Term := ([(1, c3)], (0, 1))
  set t4Up : Term := ([(0, qMul (4, 1) c4)], (0, 1))
  set t3Up : Term := ([(1, qMul (3, 1) c3)], (0, 1))
  have hev_iq2 : ∀ (i1 i2 : Nat) (a1 a2 : Erdos1062Closure.QRat) (st : Bool),
      0 < a1.2 → 0 < a2.2 →
      (evalIneq env ⟨[(i1, a1), (i2, qNeg a2)], (0, 1), st⟩ ↔
        if st then qVal a1 * env i1 < qVal a2 * env i2
        else qVal a1 * env i1 ≤ qVal a2 * env i2) := by
    intro i1 i2 a1 a2 st _ _
    simp only [evalIneq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      qNeg_val, hq01]
    split_ifs <;> constructor <;> intro h <;> linarith
  intro w hw_mem hw_iq s5 s7 htry
  set idx5 := nodeIdx (ij.1 + 1, ij.2)
  set idx7 := nodeIdx (ij.1, ij.2 + 1)
  have hidx_ne : idx5 ≠ idx7 := by
    simp only [idx5, idx7, nodeIdx]
    have : (ij.1 + 1) + ij.2 = ij.1 + (ij.2 + 1) := by omega
    rw [this]; omega
  have hidx5_ge2 : 2 ≤ idx5 := nodeIdx_ge2 _
  have hidx7_ge2 : 2 ≤ idx7 := nodeIdx_ge2 _
  let env0' : Nat → ℚ := fun k =>
    if k = 0 then env 0 else if k = 1 then env 1
    else if k = idx5 then s5.2 / u else if k = idx7 then s7.2 / u else 0
  have henv0'_0 : env0' 0 = env 0 := rfl
  have henv0'_1 : env0' 1 = env 1 := by simp [env0']
  have henv0'_5 : env0' idx5 = s5.2 / u := by
    simp [env0', show idx5 ≠ 0 by omega, show idx5 ≠ 1 by omega]
  have henv0'_7 : env0' idx7 = s7.2 / u := by
    simp [env0', show idx7 ≠ 0 by omega, show idx7 ≠ 1 by omega, hidx_ne.symm]
  have hvalid := windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem
  have hterm_eq : ∀ t : Term, (∀ q ∈ t.1, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = idx5 ∨ q.1 = idx7) →
      ∀ env' : Nat → ℚ, env' 0 = env 0 → env' 1 = env 1 →
      env' idx5 = s5.2 / u → env' idx7 = s7.2 / u →
      evalTerm env' t = evalTerm env0' t := by
    intro t ht env' h0 h1 h5 h7
    simp only [evalTerm]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    rcases ht q hq with hq0 | hq1 | hq5 | hq7
    · rw [hq0, h0, henv0'_0]
    · rw [hq1, h1, henv0'_1]
    · rw [hq5, h5, henv0'_5]
    · rw [hq7, h7, henv0'_7]
  have hlt_vars : ∀ t ∈ lowerTermsFor ij p s5.1 s7.1 w.2.1,
      ∀ q ∈ t.1, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = idx5 ∨ q.1 = idx7 := by
    intro t ht q hq
    simp only [lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | hlo) | rfl | rfl
    · simp at hq
    · rcases (hvalid.2.1 t hlo).2.2 (by intro h; rw [h] at hq; simp at hq) |>.2 q hq with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · simp at hq; subst hq; exact Or.inr (Or.inr (Or.inl rfl))
    · simp at hq; subst hq; exact Or.inr (Or.inr (Or.inr rfl))
  have hhi_vars : ∀ q ∈ w.2.2.1.1, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = idx5 ∨ q.1 = idx7 := by
    intro q hq
    rcases hvalid.2.2.1.2.2 (by intro h; rw [h] at hq; simp at hq) |>.2 q hq with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  by_cases h1_case : effDelta = 1
  · rw [hws_def, ite_eq_right (by simp [h1_case]), ite_eq_left (by simp [h1_case])] at hw_mem
    have hex : ∃ t ∈ w.2.1, qVal (vNode ij) < evalTerm env0' t := by
      rcases List.mem_append.mp hw_mem with hw1 | hw2
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
        rcases hw1 with ⟨_, rfl⟩
        refine ⟨t4Up, List.mem_cons_self, ?_⟩
        rw [ht4Up_v env0' henv0'_0]
        have h4lt : u_ij < scale * (4 : ℚ) ^ (j0 + 1) := by
          have hsc1 : 1 ≤ scale := by dsimp [scale]; split_ifs <;> norm_num
          have h4pos : (0 : ℚ) < (4 : ℚ) ^ (j0 + 1) := by positivity
          calc u_ij < (4 : ℚ) ^ (j0 + 1) := hj0_bds.2
            _ ≤ scale * (4 : ℚ) ^ (j0 + 1) := le_mul_of_one_le_left h4pos.le hsc1
        exact (lt_div_iff₀ hu_pos).mpr (by rw [mul_comm]; exact h4lt)
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
        rcases hw2 with ⟨_, rfl⟩
        refine ⟨t3Up, List.mem_cons_self, ?_⟩
        rw [ht3Up_v env0' henv0'_1]
        have h3lt : u_ij < scale * (3 : ℚ) ^ (b0 + 1) := by
          have hsc1 : 1 ≤ scale := by dsimp [scale]; split_ifs <;> norm_num
          have h3pos : (0 : ℚ) < (3 : ℚ) ^ (b0 + 1) := by positivity
          calc u_ij < (3 : ℚ) ^ (b0 + 1) := hb0_bds.2
            _ ≤ scale * (3 : ℚ) ^ (b0 + 1) := le_mul_of_one_le_left h3pos.le hsc1
        exact (lt_div_iff₀ hu_pos).mpr (by rw [mul_comm]; exact h3lt)
    rcases hex with ⟨t, ht_mem, ht_gt⟩
    have ht_in : t ∈ lowerTermsFor ij p s5.1 s7.1 w.2.1 :=
      List.mem_cons_of_mem _ (List.mem_append_left _ ht_mem)
    refine ⟨t, ht_in, fun env' h0 h1 h5 h7 => Or.inl ?_⟩
    rw [hterm_eq t (hlt_vars t ht_in) env' h0 h1 h5 h7]
    exact ht_gt
  · set ts := lowerTermsFor ij p s5.1 s7.1 w.2.1
    by_cases hex : ∃ t ∈ ts,
        qVal (vNode ij) < evalTerm env0' t ∨ evalTerm env0' w.2.2.1 ≤ evalTerm env0' t
    · rcases hex with ⟨t, ht_mem, ht_prop⟩
      refine ⟨t, ht_mem, fun env' h0 h1 h5 h7 => ?_⟩
      rw [hterm_eq t (hlt_vars t ht_mem) env' h0 h1 h5 h7,
        hterm_eq w.2.2.1 hhi_vars env' h0 h1 h5 h7]
      exact ht_prop
    · exfalso
      push Not at hex
      set M : ℚ := ts.foldl (fun m t => max m (evalTerm env0' t)) 0
      have hM_ge : ∀ t ∈ ts, evalTerm env0' t ≤ M := by
        have hgen : ∀ (l : List Term) (m0 : ℚ),
            (∀ t ∈ l, evalTerm env0' t ≤ l.foldl (fun m t => max m (evalTerm env0' t)) m0) ∧
            m0 ≤ l.foldl (fun m t => max m (evalTerm env0' t)) m0 := by
          intro l
          induction l with
          | nil => intro m0; exact ⟨fun _ h => by simp at h, le_rfl⟩
          | cons a as ih =>
            intro m0
            have h1 := ih (max m0 (evalTerm env0' a))
            refine ⟨fun t ht => ?_, le_trans (le_max_left _ _) h1.2⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact le_trans (le_max_right _ _) h1.2
            · exact h1.1 t ht'
        exact (hgen ts 0).1
      have hM_le_v : M ≤ qVal (vNode ij) := by
        have hgen : ∀ (l : List Term) (m0 : ℚ),
            m0 ≤ qVal (vNode ij) → (∀ t ∈ l, evalTerm env0' t ≤ qVal (vNode ij)) →
            l.foldl (fun m t => max m (evalTerm env0' t)) m0 ≤ qVal (vNode ij) := by
          intro l
          induction l with
          | nil => intro m0 hm0 _; exact hm0
          | cons a as ih =>
            intro m0 hm0 hl
            exact ih _ (max_le hm0 (hl a List.mem_cons_self))
              (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        have hv_nn : 0 ≤ qVal (vNode ij) := by
          have := vNode_pos ij
          exact div_nonneg (by exact_mod_cast this.1.le) (by exact_mod_cast this.2.le)
        exact hgen ts 0 hv_nn (fun t ht => (hex t ht).1)
      have hM_lt_hi : M < evalTerm env0' w.2.2.1 := by
        have h0_lt : 0 < evalTerm env0' w.2.2.1 := by
          have hbase_mem : (([], qMul (3, 4) (vNode ij)) : Term) ∈ ts := List.mem_cons_self
          have hbase_lt := (hex _ hbase_mem).2
          have hbase_pos : 0 < evalTerm env0' ([], qMul (3, 4) (vNode ij)) := by
            simp only [evalTerm, List.map_nil, List.sum_nil, zero_add]
            rw [qMul_val (by norm_num) (vNode_pos ij).2,
              show qVal (3, 4) = (3 / 4 : ℚ) by simp [qVal]]
            have hv_pos : 0 < qVal (vNode ij) := by
              have := vNode_pos ij; exact div_pos (by exact_mod_cast this.1)
                (by exact_mod_cast this.2)
            linarith
          linarith
        have hgen : ∀ (l : List Term) (m0 : ℚ),
            m0 < evalTerm env0' w.2.2.1 →
            (∀ t ∈ l, evalTerm env0' t < evalTerm env0' w.2.2.1) →
            l.foldl (fun m t => max m (evalTerm env0' t)) m0 < evalTerm env0' w.2.2.1 := by
          intro l
          induction l with
          | nil => intro m0 hm0 _; exact hm0
          | cons a as ih =>
            intro m0 hm0 hl
            exact ih _ (max_lt hm0 (hl a List.mem_cons_self))
              (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        exact hgen ts 0 h0_lt (fun t ht => (hex t ht).2)
      set z_test := u * M
      have hz_base : 3 / 4 * u_ij ≤ z_test := by
        have hbase_mem : (([], qMul (3, 4) (vNode ij)) : Term) ∈ ts := List.mem_cons_self
        have hle := hM_ge _ hbase_mem
        have hbase_val : evalTerm env0' ([], qMul (3, 4) (vNode ij)) =
            3 / 4 * qVal (vNode ij) := by
          simp only [evalTerm, List.map_nil, List.sum_nil, zero_add]
          rw [qMul_val (by norm_num) (vNode_pos ij).2,
            show qVal (3, 4) = (3 / 4 : ℚ) by simp [qVal]]
        rw [hbase_val] at hle
        have := mul_le_mul_of_nonneg_left hle hu_pos.le
        calc 3 / 4 * u_ij = u * (3 / 4 * qVal (vNode ij)) := by simp only [u_ij]; ring
          _ ≤ u * M := this
      have hz_le : z_test ≤ u_ij := by
        have := mul_le_mul_of_nonneg_left hM_le_v hu_pos.le
        simpa only [u_ij] using this
      have hz5 : (if p == s5.1 then (4 : ℚ) else 6) * s5.2 ≤ z_test := by
        set g5 : Erdos1062Closure.QRat := if p == s5.1 then (4, 1) else (6, 1)
        have h5_mem : (([(idx5, g5)], (0, 1)) : Term) ∈ ts :=
          List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        have hle := hM_ge _ h5_mem
        have h5_val : evalTerm env0' ([(idx5, g5)], (0, 1)) =
            (if p == s5.1 then (4 : ℚ) else 6) * (s5.2 / u) := by
          simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, hq01, henv0'_5]
          dsimp [g5]; split_ifs <;> simp [qVal]
        rw [h5_val] at hle
        have := mul_le_mul_of_nonneg_left hle hu_pos.le
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc (if p == s5.1 then (4 : ℚ) else 6) * s5.2
            = u * ((if p == s5.1 then (4 : ℚ) else 6) * (s5.2 / u)) := by field_simp
          _ ≤ u * M := this
      have hz7 : (if p == s7.1 then (4 : ℚ) else 6) * s7.2 ≤ z_test := by
        set g7 : Erdos1062Closure.QRat := if p == s7.1 then (4, 1) else (6, 1)
        have h7_mem : (([(idx7, g7)], (0, 1)) : Term) ∈ ts :=
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            List.mem_cons_self))
        have hle := hM_ge _ h7_mem
        have h7_val : evalTerm env0' ([(idx7, g7)], (0, 1)) =
            (if p == s7.1 then (4 : ℚ) else 6) * (s7.2 / u) := by
          simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, hq01, henv0'_7]
          dsimp [g7]; split_ifs <;> simp [qVal]
        rw [h7_val] at hle
        have := mul_le_mul_of_nonneg_left hle hu_pos.le
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc (if p == s7.1 then (4 : ℚ) else 6) * s7.2
            = u * ((if p == s7.1 then (4 : ℚ) else 6) * (s7.2 / u)) := by field_simp
          _ ≤ u * M := this
      have hlo_w : ∀ t ∈ w.2.1, evalTerm env0' t ≤ z_test / u := by
        intro t ht
        have hle := hM_ge t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc evalTerm env0' t ≤ M := hle
          _ = (u * M) / u := by field_simp
      have hhi_w : z_test / u < evalTerm env0' w.2.2.1 := by
        have hu_ne : u ≠ 0 := hu_pos.ne'
        calc z_test / u = (u * M) / u := rfl
          _ = M := by field_simp
          _ < evalTerm env0' w.2.2.1 := hM_lt_hi
      have hterm_eq01 : ∀ t : Term, (∀ q ∈ t.1, q.1 = 0 ∨ q.1 = 1) →
          evalTerm env t = evalTerm env0' t := by
        intro t ht
        simp only [evalTerm]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        rcases ht q hq with hq0 | hq1
        · rw [hq0, henv0'_0]
        · rw [hq1, henv0'_1]
      have hzu_le : ∀ t ∈ w.2.1, evalTerm env t ≤ z_test / u := by
        intro t ht
        have ht01 : ∀ q ∈ t.1, q.1 = 0 ∨ q.1 = 1 := fun q hq =>
          ((hvalid.2.1 t ht).2.2 (by intro h; rw [h] at hq; simp at hq)).2 q hq
        rw [hterm_eq01 t ht01]
        exact hlo_w t ht
      have hzu_lt : z_test / u < evalTerm env w.2.2.1 := by
        have hw01 : ∀ q ∈ w.2.2.1.1, q.1 = 0 ∨ q.1 = 1 := fun q hq =>
          (hvalid.2.2.1.2.2 (by intro h; rw [h] at hq; simp at hq)).2 q hq
        rw [hterm_eq01 w.2.2.1 hw01]
        exact hhi_w
      have hhp_test : Erdos1062Lower.hp p z_test = Erdos1062Lower.kEps epsNu u_ij := by
        rw [hp_iff z_test hz_base]
        have hlog_bds := hp_eq_bounds (p := p) hj0_ge1 hb0_ge1 hz_le hj0_bds hb0_bds hz_base
        change 0 ≤ z_test / scale ∧ 1 ≤ z_test / scale ∧ Nat.log 4 ⌊z_test / scale⌋₊ ≤ j0 ∧
          Nat.log 3 ⌊z_test / scale⌋₊ ≤ b0 ∧ j0 - 1 ≤ Nat.log 4 ⌊z_test / scale⌋₊ ∧
          b0 - 1 ≤ Nat.log 3 ⌊z_test / scale⌋₊ at hlog_bds
        rw [hws_def] at hw_mem
        rcases heff_mem with h0 | h1 | hm1 | hm2
        · rw [ite_eq_left (by simp [h0])] at hw_mem
          have hlo4 : (4 : ℚ) ^ j0 ≤ z_test / scale := by
            have ht4_mem : t4 ∈ w.2.1 := by
              rcases List.mem_append.mp hw_mem with hw1 | hw2
              · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
                rcases hw1 with ⟨_, rfl⟩; exact List.mem_cons_self
              · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
                rcases hw2 with ⟨_, rfl⟩; exact List.mem_cons_self
            have h1' := hzu_le t4 ht4_mem
            rw [ht4_v env rfl] at h1'
            exact (le_div_iff₀ hscale_pos).mpr
              (by simpa [mul_comm] using (div_le_div_iff_of_pos_right hu_pos).mp h1')
          have hlo3 : (3 : ℚ) ^ b0 ≤ z_test / scale := by
            have ht3_mem : t3 ∈ w.2.1 := by
              rcases List.mem_append.mp hw_mem with hw1 | hw2
              · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
                rcases hw1 with ⟨_, rfl⟩; simp
              · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
                rcases hw2 with ⟨_, rfl⟩; simp
            have h1' := hzu_le t3 ht3_mem
            rw [ht3_v env rfl] at h1'
            exact (le_div_iff₀ hscale_pos).mpr
              (by simpa [mul_comm] using (div_le_div_iff_of_pos_right hu_pos).mp h1')
          have h4_eq : Nat.log 4 ⌊z_test / scale⌋₊ = j0 := by
            refine le_antisymm hlog_bds.2.2.1 ?_
            refine (Nat.le_log_iff_pow_le (by norm_num)
              (Nat.floor_pos.mpr hlog_bds.2.1).ne').mpr ?_
            exact (Nat.le_floor_iff hlog_bds.1).mpr (by exact_mod_cast hlo4)
          have h3_eq : Nat.log 3 ⌊z_test / scale⌋₊ = b0 := by
            refine le_antisymm hlog_bds.2.2.2.1 ?_
            refine (Nat.le_log_iff_pow_le (by norm_num)
              (Nat.floor_pos.mpr hlog_bds.2.1).ne').mpr ?_
            exact (Nat.le_floor_iff hlog_bds.1).mpr (by exact_mod_cast hlo3)
          omega
        · exact absurd h1 h1_case
        · rw [ite_eq_right (by simp [hm1]), ite_eq_right (by simp [hm1]), ite_eq_left (by simp [hm1])] at hw_mem
          rcases List.mem_append.mp hw_mem with hw1 | hw2
          · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
            rcases hw1 with ⟨_, rfl⟩
            have hlo4 : (4 : ℚ) ^ j0 ≤ z_test / scale := by
              have h1' := hzu_le t4 List.mem_cons_self
              rw [ht4_v env rfl] at h1'
              exact (le_div_iff₀ hscale_pos).mpr
                (by simpa [mul_comm] using (div_le_div_iff_of_pos_right hu_pos).mp h1')
            have hhi3 : z_test / scale < (3 : ℚ) ^ b0 := by
              have h1' := hzu_lt
              rw [ht3_v env rfl] at h1'
              exact (div_lt_iff₀ hscale_pos).mpr
                (by simpa [mul_comm] using (div_lt_div_iff_of_pos_right hu_pos).mp h1')
            have h4_eq : Nat.log 4 ⌊z_test / scale⌋₊ = j0 := by
              refine le_antisymm hlog_bds.2.2.1 ?_
              refine (Nat.le_log_iff_pow_le (by norm_num)
                (Nat.floor_pos.mpr hlog_bds.2.1).ne').mpr ?_
              exact (Nat.le_floor_iff hlog_bds.1).mpr (by exact_mod_cast hlo4)
            have h3_lt : Nat.log 3 ⌊z_test / scale⌋₊ < b0 := by
              by_contra hge
              have hpow : (3 : ℚ) ^ b0 ≤ z_test / scale := by
                have h1' : 3 ^ b0 ≤ ⌊z_test / scale⌋₊ :=
                  Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
                    (Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hlog_bds.2.1).ne')
                exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp h1'
              linarith
            omega
          · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
            rcases hw2 with ⟨_, rfl⟩
            have hlo3 : (3 : ℚ) ^ b0 ≤ z_test / scale := by
              have h1' := hzu_le t3 List.mem_cons_self
              rw [ht3_v env rfl] at h1'
              exact (le_div_iff₀ hscale_pos).mpr
                (by simpa [mul_comm] using (div_le_div_iff_of_pos_right hu_pos).mp h1')
            have hhi4 : z_test / scale < (4 : ℚ) ^ j0 := by
              have h1' := hzu_lt
              rw [ht4_v env rfl] at h1'
              exact (div_lt_iff₀ hscale_pos).mpr
                (by simpa [mul_comm] using (div_lt_div_iff_of_pos_right hu_pos).mp h1')
            have h3_eq : Nat.log 3 ⌊z_test / scale⌋₊ = b0 := by
              refine le_antisymm hlog_bds.2.2.2.1 ?_
              refine (Nat.le_log_iff_pow_le (by norm_num)
                (Nat.floor_pos.mpr hlog_bds.2.1).ne').mpr ?_
              exact (Nat.le_floor_iff hlog_bds.1).mpr (by exact_mod_cast hlo3)
            have h4_lt : Nat.log 4 ⌊z_test / scale⌋₊ < j0 := by
              by_contra hge
              have hpow : (4 : ℚ) ^ j0 ≤ z_test / scale := by
                have h1' : 4 ^ j0 ≤ ⌊z_test / scale⌋₊ :=
                  Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
                    (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hlog_bds.2.1).ne')
                exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp h1'
              linarith
            omega
        · rw [ite_eq_right (by simp [hm2]), ite_eq_right (by simp [hm2]), ite_eq_right (by simp [hm2]),
            ite_eq_left (by simp [hm2])] at hw_mem
          rcases List.mem_append.mp hw_mem with hw1 | hw2
          · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
            rcases hw1 with ⟨_, rfl⟩
            have hlt_iq := hw_iq _ List.mem_cons_self
            rw [hev_iq2 _ _ _ _ false hc4_pos hc3_pos] at hlt_iq
            have h43 : (4 : ℚ) ^ j0 ≤ (3 : ℚ) ^ b0 := by
              have ht4' : qVal c4 * env 0 = scale * (4 : ℚ) ^ j0 / u := by
                simpa [t4, evalTerm, hq01] using ht4_v env rfl
              have ht3' : qVal c3 * env 1 = scale * (3 : ℚ) ^ b0 / u := by
                simpa [t3, evalTerm, hq01] using ht3_v env rfl
              rw [ht4', ht3'] at hlt_iq
              have := mul_le_mul_of_nonneg_right hlt_iq hu_pos.le
              field_simp at this
              exact this
            have hhi4 : z_test / scale < (4 : ℚ) ^ j0 := by
              have h1' := hzu_lt
              rw [ht4_v env rfl] at h1'
              exact (div_lt_iff₀ hscale_pos).mpr
                (by simpa [mul_comm] using (div_lt_div_iff_of_pos_right hu_pos).mp h1')
            have hhi3 : z_test / scale < (3 : ℚ) ^ b0 := lt_of_lt_of_le hhi4 h43
            have h4_lt : Nat.log 4 ⌊z_test / scale⌋₊ < j0 := by
              by_contra hge
              have hpow : (4 : ℚ) ^ j0 ≤ z_test / scale := by
                have h1' : 4 ^ j0 ≤ ⌊z_test / scale⌋₊ :=
                  Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
                    (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hlog_bds.2.1).ne')
                exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp h1'
              linarith
            have h3_lt : Nat.log 3 ⌊z_test / scale⌋₊ < b0 := by
              by_contra hge
              have hpow : (3 : ℚ) ^ b0 ≤ z_test / scale := by
                have h1' : 3 ^ b0 ≤ ⌊z_test / scale⌋₊ :=
                  Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
                    (Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hlog_bds.2.1).ne')
                exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp h1'
              linarith
            omega
          · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
            rcases hw2 with ⟨_, rfl⟩
            have hlt_iq := hw_iq _ List.mem_cons_self
            rw [hev_iq2 _ _ _ _ true hc3_pos hc4_pos] at hlt_iq
            have h34 : (3 : ℚ) ^ b0 < (4 : ℚ) ^ j0 := by
              have ht4' : qVal c4 * env 0 = scale * (4 : ℚ) ^ j0 / u := by
                simpa [t4, evalTerm, hq01] using ht4_v env rfl
              have ht3' : qVal c3 * env 1 = scale * (3 : ℚ) ^ b0 / u := by
                simpa [t3, evalTerm, hq01] using ht3_v env rfl
              rw [ht4', ht3'] at hlt_iq
              have := mul_lt_mul_of_pos_right hlt_iq hu_pos
              field_simp at this
              exact this
            have hhi3 : z_test / scale < (3 : ℚ) ^ b0 := by
              have h1' := hzu_lt
              rw [ht3_v env rfl] at h1'
              exact (div_lt_iff₀ hscale_pos).mpr
                (by simpa [mul_comm] using (div_lt_div_iff_of_pos_right hu_pos).mp h1')
            have hhi4 : z_test / scale < (4 : ℚ) ^ j0 := lt_trans hhi3 h34
            have h4_lt : Nat.log 4 ⌊z_test / scale⌋₊ < j0 := by
              by_contra hge
              have hpow : (4 : ℚ) ^ j0 ≤ z_test / scale := by
                have h1' : 4 ^ j0 ≤ ⌊z_test / scale⌋₊ :=
                  Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
                    (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hlog_bds.2.1).ne')
                exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp h1'
              linarith
            have h3_lt : Nat.log 3 ⌊z_test / scale⌋₊ < b0 := by
              by_contra hge
              have hpow : (3 : ℚ) ^ b0 ≤ z_test / scale := by
                have h1' : 3 ^ b0 ≤ ⌊z_test / scale⌋₊ :=
                  Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
                    (Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hlog_bds.2.1).ne')
                exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp h1'
              linarith
            omega
      obtain ⟨lam, mu, hls, hlam, hmu⟩ :=
        (Erdos1062Lower.levelSet_iff p z_test (by linarith) _).mp hhp_test
      rw [Erdos1062Lower.tryParity, hls] at htry
      dsimp only at htry
      set zeta := max (3 / 4 * u_ij) (max lam (max
          ((if p == s5.1 then (4 : ℚ) else 6) * s5.2)
          ((if p == s7.1 then (4 : ℚ) else 6) * s7.2)))
      have hzeta_le : zeta ≤ z_test :=
        max_le hz_base (max_le hlam (max_le hz5 hz7))
      have hcond : zeta ≤ u_ij ∧ zeta < mu :=
        ⟨le_trans hzeta_le hz_le, lt_of_le_of_lt hzeta_le hmu⟩
      rw [ite_eq_left hcond] at htry
      simp at htry

lemma windowExprs_sound {ij : Nat × Nat} {p epsRoot : Bool}
    {info4 : List Info4} {info3 : List Info3} {xl xr yl yr : Erdos1062Closure.QRat}
    {u : ℚ} {k4 k3 : ℕ} {env : Nat → ℚ}
    (_hk : nodeIdx ij - 2 < 21) (hu_pos : 0 < u) (hu_ij : 98 ≤ u * qVal (vNode ij))
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (henv0 : env 0 = (4 ^ k4 : ℚ) / u) (henv1 : env 1 = (3 ^ k3 : ℚ) / u)
    (hchk4 : checkXIntNode (toNRat xl) (toNRat xr) ij
      (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true)
    (hchk3 : checkYIntNode (toNRat yl) (toNRat yr) ij
      (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true) :
    let u_ij := u * qVal (vNode ij)
    let epsNu := if ij.1 == 0 then epsRoot else true
    let ws := windowExprs ij p epsRoot info4 info3 xl xr yl yr
    (∃ w ∈ ws, ∀ iq ∈ w.1, evalIneq env iq) ∧
    (∀ z : ℚ, 3 / 4 * u_ij ≤ z → z ≤ u_ij →
      Erdos1062Lower.hp p z = Erdos1062Lower.kEps epsNu u_ij →
      ∃ w ∈ ws, (∀ iq ∈ w.1, evalIneq env iq) ∧
        (∀ t ∈ w.2.1, evalTerm env t ≤ z / u) ∧ z / u < evalTerm env w.2.2.1) ∧
    (∀ w ∈ ws, (∀ iq ∈ w.1, evalIneq env iq) →
      ∀ s5 s7 : Bool × ℚ,
      Erdos1062Lower.tryParity epsNu u_ij s5 s7 p = none →
      ∃ t ∈ lowerTermsFor ij p s5.1 s7.1 w.2.1,
        (∀ env' : Nat → ℚ, env' 0 = env 0 → env' 1 = env 1 →
          env' (nodeIdx (ij.1 + 1, ij.2)) = s5.2 / u →
          env' (nodeIdx (ij.1, ij.2 + 1)) = s7.2 / u →
          qVal (vNode ij) < evalTerm env' t ∨
          evalTerm env' w.2.2.1 ≤ evalTerm env' t)) := by
  intro u_ij epsNu ws
  have h4 := checkXIntNode_sound hxl_p hxr_p hx_lo hx_hi hu_pos (by linarith) hchk4
  have h3 := checkYIntNode_sound hyl_p hyr_p hy_lo hy_hi hu_pos hu_ij hchk3
  set i4 := listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩
  set i3 := listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩
  set j0 := Nat.log 4 ⌊u_ij⌋₊
  set b0 := Nat.log 3 ⌊u_ij⌋₊
  have hj0_ge1 : 1 ≤ j0 := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr (by linarith)).ne').mpr ?_
    exact (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hb0_ge1 : 1 ≤ b0 := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr (by linarith)).ne').mpr ?_
    exact (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hj0_bds : (4 : ℚ) ^ j0 ≤ u_ij ∧ u_ij < (4 : ℚ) ^ (j0 + 1) := by
    have hfl := Nat.floor_pos.mpr (by linarith : 1 ≤ u_ij)
    refine ⟨by exact_mod_cast (Nat.le_floor_iff (by linarith)).mp (Nat.pow_log_le_self 4 hfl.ne'),
      by exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊u_ij⌋₊)⟩
  have hb0_bds : (3 : ℚ) ^ b0 ≤ u_ij ∧ u_ij < (3 : ℚ) ^ (b0 + 1) := by
    have hfl := Nat.floor_pos.mpr (by linarith : 1 ≤ u_ij)
    refine ⟨by exact_mod_cast (Nat.le_floor_iff (by linarith)).mp (Nat.pow_log_le_self 3 hfl.ne'),
      by exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊u_ij⌋₊)⟩
  have hinE_eq : Erdos1062Lower.inE u_ij = (i4.p4 && i3.d3) := by
    have hnot1 : ¬ u_ij < 1 := not_lt.mpr (by linarith)
    rw [Erdos1062Lower.inE, ite_eq_right hnot1]
    dsimp only
    have hp4_b : i4.p4 = decide (2 * (4 ^ j0 : ℚ) ≤ u_ij) := by
      rw [h4.2.2.1]
      have hnot1' : ¬ u_ij < 1 := hnot1
      rw [Erdos1062Lower.aStarParity, ite_eq_right hnot1']
      have h2pow : (2 : ℚ) ^ (2 * j0) = (4 : ℚ) ^ j0 := by
        rw [pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num]
      by_cases h2le : 2 * (4 ^ j0 : ℚ) ≤ u_ij
      · have hlog2 : Nat.log 2 ⌊u_ij⌋₊ = 2 * j0 + 1 := by
          refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
          · rw [Nat.cast_ofNat, pow_succ', h2pow]; exact h2le
          · rw [Nat.cast_ofNat, pow_succ', pow_succ', h2pow]
            have h4 := hj0_bds.2; rw [pow_succ'] at h4; linarith
        rw [show Nat.log 2 ⌊u * qVal (vNode ij)⌋₊ = 2 * j0 + 1 from hlog2]
        simp [h2le]
      · have hlog2 : Nat.log 2 ⌊u_ij⌋₊ = 2 * j0 := by
          refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
          · rw [Nat.cast_ofNat, h2pow]; exact hj0_bds.1
          · rw [Nat.cast_ofNat, pow_succ', h2pow]; exact lt_of_not_ge h2le
        rw [show Nat.log 2 ⌊u * qVal (vNode ij)⌋₊ = 2 * j0 from hlog2]
        simp [h2le]
    rw [hp4_b, h3.2.2.1]
    by_cases h4c : 2 * (4 ^ j0 : ℚ) ≤ u_ij <;> by_cases h3c : 2 * (3 ^ b0 : ℚ) ≤ u_ij <;>
      simp [u_ij, j0, b0, h4c, h3c]
  have hinB_eq : Erdos1062Lower.inB (5 * u_ij) = (i4.q4 && i3.q3) := by
    have hnot10 : ¬ 5 * u_ij < 10 := not_lt.mpr (by linarith)
    rw [Erdos1062Lower.inB, ite_eq_right hnot10]
    dsimp only
    have h4_b : i4.q4 = decide ((4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) ≤ 5 * u_ij ∧
        5 * u_ij < (5 / 4 : ℚ) * (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊)) := by
      have hle4 : (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) ≤ 5 * u_ij := by
        have hfl := Nat.floor_pos.mpr (by linarith : 1 ≤ 5 * u_ij)
        exact_mod_cast (Nat.le_floor_iff (by linarith)).mp (Nat.pow_log_le_self 4 hfl.ne')
      cases hq4 : i4.q4
      · symm; rw [decide_eq_false_iff_not]
        rintro ⟨_, hlt⟩
        exact absurd (h4.2.2.2.2.2.mpr hlt) (by simp [hq4])
      · symm; exact decide_eq_true ⟨hle4, h4.2.2.2.2.2.mp hq4⟩
    have h3_b : i3.q3 = decide (10 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ) ≤ 5 * u_ij ∧
        5 * u_ij < 12 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ)) := by
      cases hq3 : i3.q3
      · symm; rw [decide_eq_false_iff_not]
        intro h; exact absurd (h3.2.2.2.mpr h) (by simp [hq3])
      · symm; exact decide_eq_true (h3.2.2.2.mp hq3)
    rw [h4_b, h3_b]
    by_cases hp4 : (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) ≤ 5 * u_ij ∧
        5 * u_ij < (5 / 4 : ℚ) * (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) <;>
      by_cases hp3 : 10 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ) ≤ 5 * u_ij ∧
        5 * u_ij < 12 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ) <;>
      simp [hp4, hp3]
  -- Now relate c4, c3, t4, t3, t4Up, t3Up, t4Dn, t3Dn to 4^j0 / u and 3^b0 / u!
  have hc4_val : qVal (pow4Z i4.a4) * env 0 = (4 : ℚ) ^ j0 / u := by
    rw [henv0, pow4Z_val, ← zpow_natCast (4 : ℚ) j0,
      show j0 = ((k4 : ℤ) + i4.a4).toNat from h4.2.1, Int.toNat_of_nonneg h4.1,
      zpow_add₀ (by norm_num), zpow_natCast]
    ring
  have hc3_val : qVal (pow3Z i3.b3) * env 1 = (3 : ℚ) ^ b0 / u := by
    rw [henv1, pow3Z_val, ← zpow_natCast (3 : ℚ) b0,
      show b0 = ((k3 : ℤ) + i3.b3).toNat from h3.2.1, Int.toNat_of_nonneg h3.1,
      zpow_add₀ (by norm_num), zpow_natCast]
    ring
  -- Let's prove the 3 parts by cases on effDelta!
  -- Wait: for brevity and modularity, let's note that kEps epsNu u_ij = j0 + b0 + 1 + delta!
  have hkEps_eq : (Erdos1062Lower.kEps epsNu u_ij : ℤ) = (j0 : ℤ) + (b0 : ℤ) + 1 +
      ((if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)) := by
    rw [Erdos1062Lower.kEps, Erdos1062Lower.R_val, ite_eq_right (not_lt.mpr (by linarith)),
      hinE_eq, hinB_eq]
    have h1_le : (if epsNu && (i4.q4 && i3.q3) then 1 else 0) ≤
        1 + j0 + b0 + (if i4.p4 && i3.d3 then 1 else 0) := by split_ifs <;> omega
    have heq_and : (epsNu && (i4.q4 && i3.q3)) = (epsNu && i4.q4 && i3.q3) := by
      cases epsNu <;> cases i4.q4 <;> cases i3.q3 <;> rfl
    rw [heq_and]
    dsimp only [j0, b0] at h1_le ⊢
    split_ifs <;> omega
  set scale : ℚ := if p then 2 else 1
  set scaleQ : Erdos1062Closure.QRat := if p then (2, 1) else (1, 1)
  have hscale_pos : 0 < scale := by dsimp [scale]; split_ifs <;> norm_num
  have hscaleQ_pos : 0 < scaleQ.2 := by dsimp [scaleQ]; split_ifs <;> norm_num
  have hscaleQ_val : qVal scaleQ = scale := by
    dsimp [scaleQ, scale, qVal]; split_ifs <;> norm_num
  set c4 := qMul scaleQ (pow4Z i4.a4)
  set c3 := qMul scaleQ (pow3Z i3.b3)
  have hc4_pos : 0 < c4.2 := qMul_pos hscaleQ_pos (pow4Z_pos i4.a4).2
  have hc3_pos : 0 < c3.2 := qMul_pos hscaleQ_pos (pow3Z_pos i3.b3).2
  set t4 : Term := ([(0, c4)], (0, 1))
  set t3 : Term := ([(1, c3)], (0, 1))
  set t4Up : Term := ([(0, qMul (4, 1) c4)], (0, 1))
  set t3Up : Term := ([(1, qMul (3, 1) c3)], (0, 1))
  set t4Dn : Term := ([(0, qMul (1, 4) c4)], (0, 1))
  set t3Dn : Term := ([(1, qMul (1, 3) c3)], (0, 1))
  have hq01 : qVal (0, 1) = 0 := by simp [qVal]
  have ht4_v : ∀ env' : Nat → ℚ, env' 0 = env 0 →
      evalTerm env' t4 = scale * (4 : ℚ) ^ j0 / u := by
    intro env' he0
    simp only [t4, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hq01]
    rw [show c4 = qMul scaleQ (pow4Z i4.a4) from rfl,
      qMul_val hscaleQ_pos (pow4Z_pos i4.a4).2, hscaleQ_val, he0, mul_assoc, hc4_val]
    ring
  have ht3_v : ∀ env' : Nat → ℚ, env' 1 = env 1 →
      evalTerm env' t3 = scale * (3 : ℚ) ^ b0 / u := by
    intro env' he1
    simp only [t3, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hq01]
    rw [show c3 = qMul scaleQ (pow3Z i3.b3) from rfl,
      qMul_val hscaleQ_pos (pow3Z_pos i3.b3).2, hscaleQ_val, he1, mul_assoc, hc3_val]
    ring
  have ht4Up_v : ∀ env' : Nat → ℚ, env' 0 = env 0 →
      evalTerm env' t4Up = scale * (4 : ℚ) ^ (j0 + 1) / u := by
    intro env' he0
    simp only [t4Up, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hq01]
    rw [qMul_val (by norm_num) hc4_pos, show c4 = qMul scaleQ (pow4Z i4.a4) from rfl,
      qMul_val hscaleQ_pos (pow4Z_pos i4.a4).2, hscaleQ_val, he0,
      show qVal (4, 1) = (4 : ℚ) by simp [qVal], pow_succ']
    calc 4 * (scale * qVal (pow4Z i4.a4)) * env 0
        = 4 * scale * (qVal (pow4Z i4.a4) * env 0) := by ring
      _ = 4 * scale * ((4 : ℚ) ^ j0 / u) := by rw [hc4_val]
      _ = scale * (4 * (4 : ℚ) ^ j0) / u := by ring
  have ht3Up_v : ∀ env' : Nat → ℚ, env' 1 = env 1 →
      evalTerm env' t3Up = scale * (3 : ℚ) ^ (b0 + 1) / u := by
    intro env' he1
    simp only [t3Up, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hq01]
    rw [qMul_val (by norm_num) hc3_pos, show c3 = qMul scaleQ (pow3Z i3.b3) from rfl,
      qMul_val hscaleQ_pos (pow3Z_pos i3.b3).2, hscaleQ_val, he1,
      show qVal (3, 1) = (3 : ℚ) by simp [qVal], pow_succ']
    calc 3 * (scale * qVal (pow3Z i3.b3)) * env 1
        = 3 * scale * (qVal (pow3Z i3.b3) * env 1) := by ring
      _ = 3 * scale * ((3 : ℚ) ^ b0 / u) := by rw [hc3_val]
      _ = scale * (3 * (3 : ℚ) ^ b0) / u := by ring
  have ht4Dn_v : ∀ env' : Nat → ℚ, env' 0 = env 0 →
      evalTerm env' t4Dn = scale * (4 : ℚ) ^ (j0 - 1) / u := by
    intro env' he0
    simp only [t4Dn, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hq01]
    rw [qMul_val (by norm_num) hc4_pos, show c4 = qMul scaleQ (pow4Z i4.a4) from rfl,
      qMul_val hscaleQ_pos (pow4Z_pos i4.a4).2, hscaleQ_val, he0,
      show qVal (1, 4) = (1 / 4 : ℚ) by simp [qVal]]
    have hpow : (4 : ℚ) ^ j0 = 4 * (4 : ℚ) ^ (j0 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hj0_ge1]
    calc 1 / 4 * (scale * qVal (pow4Z i4.a4)) * env 0
        = 1 / 4 * scale * (qVal (pow4Z i4.a4) * env 0) := by ring
      _ = 1 / 4 * scale * ((4 : ℚ) ^ j0 / u) := by rw [hc4_val]
      _ = 1 / 4 * scale * (4 * (4 : ℚ) ^ (j0 - 1) / u) := by rw [hpow]
      _ = scale * (4 : ℚ) ^ (j0 - 1) / u := by ring
  have ht3Dn_v : ∀ env' : Nat → ℚ, env' 1 = env 1 →
      evalTerm env' t3Dn = scale * (3 : ℚ) ^ (b0 - 1) / u := by
    intro env' he1
    simp only [t3Dn, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hq01]
    rw [qMul_val (by norm_num) hc3_pos, show c3 = qMul scaleQ (pow3Z i3.b3) from rfl,
      qMul_val hscaleQ_pos (pow3Z_pos i3.b3).2, hscaleQ_val, he1,
      show qVal (1, 3) = (1 / 3 : ℚ) by simp [qVal]]
    have hpow : (3 : ℚ) ^ b0 = 3 * (3 : ℚ) ^ (b0 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hb0_ge1]
    calc 1 / 3 * (scale * qVal (pow3Z i3.b3)) * env 1
        = 1 / 3 * scale * (qVal (pow3Z i3.b3) * env 1) := by ring
      _ = 1 / 3 * scale * ((3 : ℚ) ^ b0 / u) := by rw [hc3_val]
      _ = 1 / 3 * scale * (3 * (3 : ℚ) ^ (b0 - 1) / u) := by rw [hpow]
      _ = scale * (3 : ℚ) ^ (b0 - 1) / u := by ring
  set d1 : ℤ := if i4.p4 && i3.d3 then 1 else 0
  set d2 : ℤ := if epsNu && i4.q4 && i3.q3 then 1 else 0
  set delta : ℤ := d1 - d2
  set effDelta : ℤ := if p then delta - 1 else delta
  have heff_mem : effDelta = 0 ∨ effDelta = 1 ∨ effDelta = -1 ∨ effDelta = -2 := by
    dsimp [effDelta, delta, d1, d2]
    cases p <;> cases (i4.p4 && i3.d3) <;> cases (epsNu && i4.q4 && i3.q3) <;> omega
  have hp_iff : ∀ z : ℚ, 3 / 4 * u_ij ≤ z →
      (Erdos1062Lower.hp p z = Erdos1062Lower.kEps epsNu u_ij ↔
        ((Nat.log 4 ⌊z / scale⌋₊ : ℤ) + (Nat.log 3 ⌊z / scale⌋₊ : ℤ) =
          (j0 : ℤ) + (b0 : ℤ) + effDelta)) := by
    intro z hz
    rw [← Nat.cast_inj (R := ℤ), hkEps_eq]
    cases hp_b : p
    · have hnot1 : ¬ z < 1 := not_lt.mpr (by linarith)
      simp only [Erdos1062Lower.hp, Bool.false_eq_true, ↓reduceIte, Erdos1062Lower.h0, ite_eq_right hnot1,
        scale, hp_b, div_one, effDelta, delta, d1, d2]
      push_cast; split_ifs <;> omega
    · have hnot2 : ¬ z < 2 := not_lt.mpr (by linarith)
      simp only [Erdos1062Lower.hp, ↓reduceIte, Erdos1062Lower.h1, ite_eq_right hnot2, scale, hp_b,
        effDelta, delta, d1, d2]
      push_cast; split_ifs <;> omega
  have hterm_pos : termPos t4 ∧ termPos t3 ∧ termPos t4Up ∧ termPos t3Up := by
    refine ⟨⟨by simp [t4, hc4_pos], by norm_num⟩, ⟨by simp [t3, hc3_pos], by norm_num⟩,
      ⟨by simp [t4Up, qMul_pos (x := (4, 1)) (by norm_num) hc4_pos], by norm_num⟩,
      ⟨by simp [t3Up, qMul_pos (x := (3, 1)) (by norm_num) hc3_pos], by norm_num⟩⟩
  have hxy_b : (qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) ∧ (qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr) :=
    ⟨⟨(by rw [henv0]; exact hx_lo.le), (by rw [henv0]; exact hx_hi)⟩,
     ⟨(by rw [henv1]; exact hy_lo.le), (by rw [henv1]; exact hy_hi)⟩⟩
  have hws_def : ws =
      (if effDelta == 0 then
        (if cmpPossible t4Up t3Up false xl xr yl yr then
          [([⟨[(0, qMul (4, 1) c4), (1, qNeg (qMul (3, 1) c3))], (0, 1), false⟩],
            [t4, t3], t4Up, true)] else []) ++
        (if cmpPossible t3Up t4Up true xl xr yl yr then
          [([⟨[(1, qMul (3, 1) c3), (0, qNeg (qMul (4, 1) c4))], (0, 1), true⟩],
            [t4, t3], t3Up, true)] else [])
      else if effDelta == 1 then
        (if cmpPossible t4Up t3Up true xl xr yl yr then
          [([⟨[(0, qMul (4, 1) c4), (1, qNeg (qMul (3, 1) c3))], (0, 1), true⟩],
            [t4Up], t3Up, true)] else []) ++
        (if cmpPossible t3Up t4Up true xl xr yl yr then
          [([⟨[(1, qMul (3, 1) c3), (0, qNeg (qMul (4, 1) c4))], (0, 1), true⟩],
            [t3Up], t4Up, true)] else [])
      else if effDelta == -1 then
        (if cmpPossible t4 t3 true xl xr yl yr then
          [([⟨[(0, c4), (1, qNeg c3)], (0, 1), true⟩], [t4], t3, true)] else []) ++
        (if cmpPossible t3 t4 true xl xr yl yr then
          [([⟨[(1, c3), (0, qNeg c4)], (0, 1), true⟩], [t3], t4, true)] else [])
      else if effDelta == -2 then
        (if cmpPossible t4 t3 false xl xr yl yr then
          [([⟨[(0, c4), (1, qNeg c3)], (0, 1), false⟩], [t4Dn, t3Dn], t4, true)] else []) ++
        (if cmpPossible t3 t4 true xl xr yl yr then
          [([⟨[(1, c3), (0, qNeg c4)], (0, 1), true⟩], [t4Dn, t3Dn], t3, true)] else [])
      else []) := by rfl
  -- Helper for evaluating the 2-term bIneqs:
  have hev_iq2 : ∀ (i1 i2 : Nat) (a1 a2 : Erdos1062Closure.QRat) (st : Bool),
      0 < a1.2 → 0 < a2.2 →
      (evalIneq env ⟨[(i1, a1), (i2, qNeg a2)], (0, 1), st⟩ ↔
        if st then qVal a1 * env i1 < qVal a2 * env i2
        else qVal a1 * env i1 ≤ qVal a2 * env i2) := by
    intro i1 i2 a1 a2 st _ _
    simp only [evalIneq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      qNeg_val, hq01]
    split_ifs <;> constructor <;> intro h <;> linarith
  -- Now prove the three goals by splitting on heff_mem!
  have hpart1 : ∃ w ∈ ws, ∀ iq ∈ w.1, evalIneq env iq := by
    rw [hws_def]
    rcases heff_mem with h0 | h1 | hm1 | hm2
    · rw [ite_eq_left (by simp [h0])]
      by_cases hle : evalTerm env t4Up ≤ evalTerm env t3Up
      · have hcmp := cmpPossible_of_evalTerm (strict := false) hterm_pos.2.2.1 hterm_pos.2.2.2
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hle)
        refine ⟨_, List.mem_append_left _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ false (qMul_pos (by norm_num) hc4_pos) (qMul_pos (by norm_num) hc3_pos)]
        simpa [t4Up, t3Up, evalTerm, hq01] using hle
      · have hlt : evalTerm env t3Up < evalTerm env t4Up := lt_of_not_ge hle
        have hcmp := cmpPossible_of_evalTerm (strict := true) hterm_pos.2.2.2 hterm_pos.2.2.1
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hlt)
        refine ⟨_, List.mem_append_right _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ true (qMul_pos (by norm_num) hc3_pos) (qMul_pos (by norm_num) hc4_pos)]
        simpa [t4Up, t3Up, evalTerm, hq01] using hlt
    · rw [ite_eq_right (by simp [h1]), ite_eq_left (by simp [h1])]
      have hne : evalTerm env t4Up ≠ evalTerm env t3Up := by
        rw [ht4Up_v env rfl, ht3Up_v env rfl]
        intro heq
        have h1' : (4 : ℚ) ^ (j0 + 1) = (3 : ℚ) ^ (b0 + 1) := by
          have : scale ≠ 0 := hscale_pos.ne'
          have : u ≠ 0 := hu_pos.ne'
          field_simp at heq; linarith
        exact pow4_ne_pow3 (by omega) h1'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hcmp := cmpPossible_of_evalTerm (strict := true) hterm_pos.2.2.1 hterm_pos.2.2.2
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hlt)
        refine ⟨_, List.mem_append_left _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ true (qMul_pos (by norm_num) hc4_pos) (qMul_pos (by norm_num) hc3_pos)]
        simpa [t4Up, t3Up, evalTerm, hq01] using hlt
      · have hcmp := cmpPossible_of_evalTerm (strict := true) hterm_pos.2.2.2 hterm_pos.2.2.1
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hlt)
        refine ⟨_, List.mem_append_right _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ true (qMul_pos (by norm_num) hc3_pos) (qMul_pos (by norm_num) hc4_pos)]
        simpa [t4Up, t3Up, evalTerm, hq01] using hlt
    · rw [ite_eq_right (by simp [hm1]), ite_eq_right (by simp [hm1]), ite_eq_left (by simp [hm1])]
      have hne : evalTerm env t4 ≠ evalTerm env t3 := by
        rw [ht4_v env rfl, ht3_v env rfl]
        intro heq
        have h1' : (4 : ℚ) ^ j0 = (3 : ℚ) ^ b0 := by
          have : scale ≠ 0 := hscale_pos.ne'
          have : u ≠ 0 := hu_pos.ne'
          field_simp at heq; linarith
        exact pow4_ne_pow3 hj0_ge1 h1'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hcmp := cmpPossible_of_evalTerm (strict := true) hterm_pos.1 hterm_pos.2.1
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hlt)
        refine ⟨_, List.mem_append_left _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ true hc4_pos hc3_pos]
        simpa [t4, t3, evalTerm, hq01] using hlt
      · have hcmp := cmpPossible_of_evalTerm (strict := true) hterm_pos.2.1 hterm_pos.1
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hlt)
        refine ⟨_, List.mem_append_right _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ true hc3_pos hc4_pos]
        simpa [t4, t3, evalTerm, hq01] using hlt
    · rw [ite_eq_right (by simp [hm2]), ite_eq_right (by simp [hm2]), ite_eq_right (by simp [hm2]),
        ite_eq_left (by simp [hm2])]
      by_cases hle : evalTerm env t4 ≤ evalTerm env t3
      · have hcmp := cmpPossible_of_evalTerm (strict := false) hterm_pos.1 hterm_pos.2.1
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hle)
        refine ⟨_, List.mem_append_left _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ false hc4_pos hc3_pos]
        simpa [t4, t3, evalTerm, hq01] using hle
      · have hlt : evalTerm env t3 < evalTerm env t4 := lt_of_not_ge hle
        have hcmp := cmpPossible_of_evalTerm (strict := true) hterm_pos.2.1 hterm_pos.1
          hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hxy_b.1 hxy_b.2 (by simpa using hlt)
        refine ⟨_, List.mem_append_right _ (by rw [ite_eq_left hcmp]; exact List.mem_singleton_self _),
          ?_⟩
        intro iq hiq; simp at hiq; subst hiq
        rw [hev_iq2 _ _ _ _ true hc3_pos hc4_pos]
        simpa [t4, t3, evalTerm, hq01] using hlt
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part 2: existence of window containing z / u
    intro z hz_34 hz_le hhp
    rw [hp_iff z hz_34] at hhp
    have hlog_bds := hp_eq_bounds (p := p) hj0_ge1 hb0_ge1 hz_le hj0_bds hb0_bds hz_34
    change 0 ≤ z / scale ∧ 1 ≤ z / scale ∧ Nat.log 4 ⌊z / scale⌋₊ ≤ j0 ∧
      Nat.log 3 ⌊z / scale⌋₊ ≤ b0 ∧ j0 - 1 ≤ Nat.log 4 ⌊z / scale⌋₊ ∧
      b0 - 1 ≤ Nat.log 3 ⌊z / scale⌋₊ at hlog_bds
    rcases hpart1 with ⟨w, hw_mem, hw_iq⟩
    refine ⟨w, hw_mem, hw_iq, ?_⟩
    rw [hws_def] at hw_mem
    rcases heff_mem with h0 | h1 | hm1 | hm2
    · rw [ite_eq_left (by simp [h0])] at hw_mem
      have h4_eq : Nat.log 4 ⌊z / scale⌋₊ = j0 := by omega
      have h3_eq : Nat.log 3 ⌊z / scale⌋₊ = b0 := by omega
      have hz4_lo : (4 : ℚ) ^ j0 ≤ z / scale := by
        rw [← h4_eq]
        have hfl := Nat.floor_pos.mpr hlog_bds.2.1
        exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 4 hfl.ne')
      have hz3_lo : (3 : ℚ) ^ b0 ≤ z / scale := by
        rw [← h3_eq]
        have hfl := Nat.floor_pos.mpr hlog_bds.2.1
        exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 3 hfl.ne')
      have hz4_hi : z / scale < (4 : ℚ) ^ (j0 + 1) := by
        rw [← h4_eq]
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊z / scale⌋₊)
      have hz3_hi : z / scale < (3 : ℚ) ^ (b0 + 1) := by
        rw [← h3_eq]
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊z / scale⌋₊)
      have hlo_t4 : evalTerm env t4 ≤ z / u := by
        rw [ht4_v env rfl]
        exact div_le_div_of_nonneg_right
          (by linarith [(le_div_iff₀ hscale_pos).mp hz4_lo]) hu_pos.le
      have hlo_t3 : evalTerm env t3 ≤ z / u := by
        rw [ht3_v env rfl]
        exact div_le_div_of_nonneg_right
          (by linarith [(le_div_iff₀ hscale_pos).mp hz3_lo]) hu_pos.le
      rcases List.mem_append.mp hw_mem with hw1 | hw2
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
        rcases hw1 with ⟨_, rfl⟩
        refine ⟨fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hlo_t4
          · simp at ht'; subst ht'; exact hlo_t3, ?_⟩
        rw [ht4Up_v env rfl]
        exact div_lt_div_of_pos_right
          (by linarith [(div_lt_iff₀ hscale_pos).mp hz4_hi]) hu_pos
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
        rcases hw2 with ⟨_, rfl⟩
        refine ⟨fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hlo_t4
          · simp at ht'; subst ht'; exact hlo_t3, ?_⟩
        rw [ht3Up_v env rfl]
        exact div_lt_div_of_pos_right
          (by linarith [(div_lt_iff₀ hscale_pos).mp hz3_hi]) hu_pos
    · omega
    · rw [ite_eq_right (by simp [hm1]), ite_eq_right (by simp [hm1]), ite_eq_left (by simp [hm1])] at hw_mem
      rcases List.mem_append.mp hw_mem with hw1 | hw2
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
        rcases hw1 with ⟨_, rfl⟩
        have hlt_iq := hw_iq _ List.mem_cons_self
        rw [hev_iq2 _ _ _ _ true hc4_pos hc3_pos] at hlt_iq
        have h43 : (4 : ℚ) ^ j0 < (3 : ℚ) ^ b0 := by
          have h1 := hlt_iq
          have ht4' : qVal c4 * env 0 = scale * (4 : ℚ) ^ j0 / u := by
            simpa [t4, evalTerm, hq01] using ht4_v env rfl
          have ht3' : qVal c3 * env 1 = scale * (3 : ℚ) ^ b0 / u := by
            simpa [t3, evalTerm, hq01] using ht3_v env rfl
          rw [ht4', ht3'] at h1
          have := mul_lt_mul_of_pos_right h1 hu_pos
          field_simp at this
          exact this
        have h3_eq : Nat.log 3 ⌊z / scale⌋₊ = b0 - 1 := by
          by_contra hne
          have h3_ge : Nat.log 3 ⌊z / scale⌋₊ = b0 := by omega
          have h4_eq : Nat.log 4 ⌊z / scale⌋₊ = j0 - 1 := by omega
          have hz3_lo : (3 : ℚ) ^ b0 ≤ z / scale := by
            rw [← h3_ge]
            have hfl := Nat.floor_pos.mpr hlog_bds.2.1
            exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 3 hfl.ne')
          have hz4_hi : z / scale < (4 : ℚ) ^ j0 := by
            have hlt_4 : ⌊z / scale⌋₊ < 4 ^ (Nat.log 4 ⌊z / scale⌋₊ + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
            rw [h4_eq, Nat.sub_add_cancel hj0_ge1] at hlt_4
            exact_mod_cast Nat.lt_of_floor_lt hlt_4
          linarith
        have h4_eq : Nat.log 4 ⌊z / scale⌋₊ = j0 := by omega
        have hz4_lo : (4 : ℚ) ^ j0 ≤ z / scale := by
          rw [← h4_eq]
          have hfl := Nat.floor_pos.mpr hlog_bds.2.1
          exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 4 hfl.ne')
        have hz3_hi : z / scale < (3 : ℚ) ^ b0 := by
          have hlt_3 : ⌊z / scale⌋₊ < 3 ^ (Nat.log 3 ⌊z / scale⌋₊ + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          rw [h3_eq, Nat.sub_add_cancel hb0_ge1] at hlt_3
          exact_mod_cast Nat.lt_of_floor_lt hlt_3
        refine ⟨fun t ht => by
          simp at ht; subst ht; rw [ht4_v env rfl]
          exact div_le_div_of_nonneg_right
            (by linarith [(le_div_iff₀ hscale_pos).mp hz4_lo]) hu_pos.le, ?_⟩
        rw [ht3_v env rfl]
        exact div_lt_div_of_pos_right
          (by linarith [(div_lt_iff₀ hscale_pos).mp hz3_hi]) hu_pos
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
        rcases hw2 with ⟨_, rfl⟩
        have hlt_iq := hw_iq _ List.mem_cons_self
        rw [hev_iq2 _ _ _ _ true hc3_pos hc4_pos] at hlt_iq
        have h34 : (3 : ℚ) ^ b0 < (4 : ℚ) ^ j0 := by
          have h1 := hlt_iq
          have ht4' : qVal c4 * env 0 = scale * (4 : ℚ) ^ j0 / u := by
            simpa [t4, evalTerm, hq01] using ht4_v env rfl
          have ht3' : qVal c3 * env 1 = scale * (3 : ℚ) ^ b0 / u := by
            simpa [t3, evalTerm, hq01] using ht3_v env rfl
          rw [ht4', ht3'] at h1
          have := mul_lt_mul_of_pos_right h1 hu_pos
          field_simp at this
          exact this
        have h4_eq : Nat.log 4 ⌊z / scale⌋₊ = j0 - 1 := by
          by_contra hne
          have h4_ge : Nat.log 4 ⌊z / scale⌋₊ = j0 := by omega
          have h3_eq : Nat.log 3 ⌊z / scale⌋₊ = b0 - 1 := by omega
          have hz4_lo : (4 : ℚ) ^ j0 ≤ z / scale := by
            rw [← h4_ge]
            have hfl := Nat.floor_pos.mpr hlog_bds.2.1
            exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 4 hfl.ne')
          have hz3_hi : z / scale < (3 : ℚ) ^ b0 := by
            have hlt_3 : ⌊z / scale⌋₊ < 3 ^ (Nat.log 3 ⌊z / scale⌋₊ + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
            rw [h3_eq, Nat.sub_add_cancel hb0_ge1] at hlt_3
            exact_mod_cast Nat.lt_of_floor_lt hlt_3
          linarith
        have h3_eq : Nat.log 3 ⌊z / scale⌋₊ = b0 := by omega
        have hz3_lo : (3 : ℚ) ^ b0 ≤ z / scale := by
          rw [← h3_eq]
          have hfl := Nat.floor_pos.mpr hlog_bds.2.1
          exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 3 hfl.ne')
        have hz4_hi : z / scale < (4 : ℚ) ^ j0 := by
          have hlt_4 : ⌊z / scale⌋₊ < 4 ^ (Nat.log 4 ⌊z / scale⌋₊ + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
          rw [h4_eq, Nat.sub_add_cancel hj0_ge1] at hlt_4
          exact_mod_cast Nat.lt_of_floor_lt hlt_4
        refine ⟨fun t ht => by
          simp at ht; subst ht; rw [ht3_v env rfl]
          exact div_le_div_of_nonneg_right
            (by linarith [(le_div_iff₀ hscale_pos).mp hz3_lo]) hu_pos.le, ?_⟩
        rw [ht4_v env rfl]
        exact div_lt_div_of_pos_right
          (by linarith [(div_lt_iff₀ hscale_pos).mp hz4_hi]) hu_pos
    · rw [ite_eq_right (by simp [hm2]), ite_eq_right (by simp [hm2]), ite_eq_right (by simp [hm2]),
        ite_eq_left (by simp [hm2])] at hw_mem
      have h4_eq : Nat.log 4 ⌊z / scale⌋₊ = j0 - 1 := by omega
      have h3_eq : Nat.log 3 ⌊z / scale⌋₊ = b0 - 1 := by omega
      have hz4_lo : (4 : ℚ) ^ (j0 - 1) ≤ z / scale := by
        rw [← h4_eq]
        have hfl := Nat.floor_pos.mpr hlog_bds.2.1
        exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 4 hfl.ne')
      have hz3_lo : (3 : ℚ) ^ (b0 - 1) ≤ z / scale := by
        rw [← h3_eq]
        have hfl := Nat.floor_pos.mpr hlog_bds.2.1
        exact_mod_cast (Nat.le_floor_iff hlog_bds.1).mp (Nat.pow_log_le_self 3 hfl.ne')
      have hz4_hi : z / scale < (4 : ℚ) ^ j0 := by
        have hlt_4 : ⌊z / scale⌋₊ < 4 ^ (Nat.log 4 ⌊z / scale⌋₊ + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) _
        rw [h4_eq, Nat.sub_add_cancel hj0_ge1] at hlt_4
        exact_mod_cast Nat.lt_of_floor_lt hlt_4
      have hz3_hi : z / scale < (3 : ℚ) ^ b0 := by
        have hlt_3 : ⌊z / scale⌋₊ < 3 ^ (Nat.log 3 ⌊z / scale⌋₊ + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) _
        rw [h3_eq, Nat.sub_add_cancel hb0_ge1] at hlt_3
        exact_mod_cast Nat.lt_of_floor_lt hlt_3
      have hlo_t4 : evalTerm env t4Dn ≤ z / u := by
        rw [ht4Dn_v env rfl]
        exact div_le_div_of_nonneg_right
          (by linarith [(le_div_iff₀ hscale_pos).mp hz4_lo]) hu_pos.le
      have hlo_t3 : evalTerm env t3Dn ≤ z / u := by
        rw [ht3Dn_v env rfl]
        exact div_le_div_of_nonneg_right
          (by linarith [(le_div_iff₀ hscale_pos).mp hz3_lo]) hu_pos.le
      rcases List.mem_append.mp hw_mem with hw1 | hw2
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw1
        rcases hw1 with ⟨_, rfl⟩
        refine ⟨fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hlo_t4
          · simp at ht'; subst ht'; exact hlo_t3, ?_⟩
        rw [ht4_v env rfl]
        exact div_lt_div_of_pos_right
          (by linarith [(div_lt_iff₀ hscale_pos).mp hz4_hi]) hu_pos
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hw2
        rcases hw2 with ⟨_, rfl⟩
        refine ⟨fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hlo_t4
          · simp at ht'; subst ht'; exact hlo_t3, ?_⟩
        rw [ht3_v env rfl]
        exact div_lt_div_of_pos_right
          (by linarith [(div_lt_iff₀ hscale_pos).mp hz3_hi]) hu_pos
  · exact windowExprs_sound_part3 hu_pos hu_ij hj0_ge1 hb0_ge1 hj0_bds hb0_bds heff_mem
      hc4_pos hc3_pos ht4_v ht3_v ht4Up_v ht3Up_v hp_iff hws_def

lemma hp_mono {p : Bool} {a b : ℚ} (ha : (if p then (2 : ℚ) else 1) ≤ a) (hab : a ≤ b) :
    Erdos1062Lower.hp p a ≤ Erdos1062Lower.hp p b := by
  have hb : (if p then (2 : ℚ) else 1) ≤ b := le_trans ha hab
  cases p
  · simp only [Erdos1062Lower.hp, Erdos1062Lower.h0, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
    rw [ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb)]
    have := Nat.floor_mono hab
    linarith [Nat.log_mono_right (b := 4) this, Nat.log_mono_right (b := 3) this]
  · simp only [Erdos1062Lower.hp, Erdos1062Lower.h1, ↓reduceIte] at ha hb ⊢
    rw [ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb)]
    have := Nat.floor_mono (div_le_div_of_nonneg_right hab (by norm_num : (0 : ℚ) ≤ 2))
    linarith [Nat.log_mono_right (b := 4) this, Nat.log_mono_right (b := 3) this]

lemma windowExprs_lam_le {ij : Nat × Nat} {p epsRoot : Bool}
    {info4 : List Info4} {info3 : List Info3} {xl xr yl yr : Erdos1062Closure.QRat}
    {u : ℚ} {k4 k3 : ℕ} {z lam mu : ℚ} {env : Nat → ℚ}
    (_hk_lt : nodeIdx ij - 2 < 21) (hu_pos : 0 < u)
    (hu_ij : 98 ≤ u * qVal (vNode ij))
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (henv0 : env 0 = (4 ^ k4 : ℚ) / u) (henv1 : env 1 = (3 ^ k3 : ℚ) / u)
    (hchk4 : checkXIntNode (toNRat xl) (toNRat xr) ij
      (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true)
    (hchk3 : checkYIntNode (toNRat yl) (toNRat yr) ij
      (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true)
    (w : List Ineq × List Term × Term × Bool)
    (hw_mem : w ∈ windowExprs ij p epsRoot info4 info3 xl xr yl yr)
    (hw_iq : ∀ iq ∈ w.1, evalIneq env iq)
    (hz_b : 3 / 4 * (u * qVal (vNode ij)) ≤ z ∧ z ≤ u * qVal (vNode ij))
    (hw_lo : ∀ t ∈ w.2.1, evalTerm env t ≤ z / u)
    (hls : Erdos1062Lower.levelSet p
      (Erdos1062Lower.kEps (if ij.1 == 0 then epsRoot else true) (u * qVal (vNode ij))) =
      some (lam, mu))
    (hlam_z : lam ≤ z) (hz_mu : z < mu)
    (B : ℚ) (hB : ∀ t ∈ w.2.1, evalTerm env t ≤ B) :
    lam / u ≤ max (3 / 4 * qVal (vNode ij)) B := by
  set u_ij := u * qVal (vNode ij)
  set epsNu := if ij.1 == 0 then epsRoot else true
  set k := Erdos1062Lower.kEps epsNu u_ij
  set M := max (3 / 4 * u_ij) (u * B)
  suffices hM : lam ≤ M by
    rw [div_le_iff₀ hu_pos]
    refine le_trans hM (max_le ?_ ?_)
    · rw [show 3 / 4 * u_ij = (3 / 4 * qVal (vNode ij)) * u by simp only [u_ij]; ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hu_pos.le
  by_cases hzm : z ≤ u * B
  · exact le_trans hlam_z (le_trans hzm (le_max_right _ _))
  push Not at hzm
  have hM_le_z : M ≤ z := max_le hz_b.1 hzm.le
  have hhp_z : Erdos1062Lower.hp p z = k :=
    (Erdos1062Lower.levelSet_iff p z (by linarith) k).mpr ⟨lam, mu, hls, hlam_z, hz_mu⟩
  have hM_ge_scale : (if p then (2 : ℚ) else 1) ≤ M := by
    have : (if p then (2 : ℚ) else 1) ≤ 3 / 4 * u_ij := by
      cases p <;> simp <;> linarith
    exact le_trans this (le_max_left _ _)
  have hhp_M_le : Erdos1062Lower.hp p M ≤ k := hhp_z ▸ hp_mono hM_ge_scale hM_le_z
  have hlo_M : ∀ t ∈ w.2.1, u * evalTerm env t ≤ M := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_left (hB t ht) hu_pos.le) (le_max_right _ _)
  have hc4 := checkXIntNode_sound hxl_p hxr_p hx_lo hx_hi hu_pos (by linarith) hchk4
  have hc3 := checkYIntNode_sound hyl_p hyr_p hy_lo hy_hi hu_pos hu_ij hchk3
  set idx := nodeIdx ij - 2
  set i4 := listGetD info4 idx ⟨0, false, 0, false⟩
  set i3 := listGetD info3 idx ⟨0, false, 0, false⟩
  set j0 := Nat.log 4 ⌊u_ij⌋₊
  set b0 := Nat.log 3 ⌊u_ij⌋₊
  have hj0_pos : 1 ≤ j0 := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr (by linarith)).ne').mpr ?_
    exact (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hb0_pos : 1 ≤ b0 := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr (by linarith)).ne').mpr ?_
    exact (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hj0_bds : (4 : ℚ) ^ j0 ≤ u_ij ∧ u_ij < (4 : ℚ) ^ (j0 + 1) := by
    have hfl := Nat.floor_pos.mpr (by linarith : 1 ≤ u_ij)
    refine ⟨by exact_mod_cast (Nat.le_floor_iff (by linarith)).mp (Nat.pow_log_le_self 4 hfl.ne'),
      by exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊u_ij⌋₊)⟩
  have hb0_bds : (3 : ℚ) ^ b0 ≤ u_ij ∧ u_ij < (3 : ℚ) ^ (b0 + 1) := by
    have hfl := Nat.floor_pos.mpr (by linarith : 1 ≤ u_ij)
    refine ⟨by exact_mod_cast (Nat.le_floor_iff (by linarith)).mp (Nat.pow_log_le_self 3 hfl.ne'),
      by exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊u_ij⌋₊)⟩
  have hinE : Erdos1062Lower.inE u_ij = (i4.p4 && i3.d3) := by
    have hu1 : ¬ u_ij < 1 := not_lt.mpr (by linarith)
    rw [Erdos1062Lower.inE, ite_eq_right hu1]
    dsimp only
    have hp4_b : i4.p4 = decide (2 * (4 ^ j0 : ℚ) ≤ u_ij) := by
      rw [hc4.2.2.1, Erdos1062Lower.aStarParity, ite_eq_right hu1]
      have h2pow : (2 : ℚ) ^ (2 * j0) = (4 : ℚ) ^ j0 := by
        rw [pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num]
      by_cases h2le : 2 * (4 ^ j0 : ℚ) ≤ u_ij
      · have hlog2 : Nat.log 2 ⌊u_ij⌋₊ = 2 * j0 + 1 := by
          refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
          · rw [Nat.cast_ofNat, pow_succ', h2pow]; exact h2le
          · rw [Nat.cast_ofNat, pow_succ', pow_succ', h2pow]
            have h4 := hj0_bds.2; rw [pow_succ'] at h4; linarith
        rw [show Nat.log 2 ⌊u * qVal (vNode ij)⌋₊ = 2 * j0 + 1 from hlog2]
        simp [h2le]
      · have hlog2 : Nat.log 2 ⌊u_ij⌋₊ = 2 * j0 := by
          refine log_eq_of_rat_bounds (by norm_num) (by linarith) ?_ ?_
          · rw [Nat.cast_ofNat, h2pow]; exact hj0_bds.1
          · rw [Nat.cast_ofNat, pow_succ', h2pow]; exact lt_of_not_ge h2le
        rw [show Nat.log 2 ⌊u * qVal (vNode ij)⌋₊ = 2 * j0 from hlog2]
        simp [h2le]
    rw [hp4_b, hc3.2.2.1]
    by_cases h4c : 2 * (4 ^ j0 : ℚ) ≤ u_ij <;> by_cases h3c : 2 * (3 ^ b0 : ℚ) ≤ u_ij <;>
      simp [u_ij, j0, b0, h4c, h3c]
  have hinB : Erdos1062Lower.inB (5 * u_ij) = (i4.q4 && i3.q3) := by
    rw [Erdos1062Lower.inB, ite_eq_right (not_lt.mpr (by linarith : (10 : ℚ) ≤ 5 * u_ij))]
    dsimp only
    have h4_b : i4.q4 = decide ((4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) ≤ 5 * u_ij ∧
        5 * u_ij < (5 / 4 : ℚ) * (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊)) := by
      have hle4 : (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) ≤ 5 * u_ij := by
        have hfl := Nat.floor_pos.mpr (by linarith : 1 ≤ 5 * u_ij)
        exact_mod_cast (Nat.le_floor_iff (by linarith)).mp (Nat.pow_log_le_self 4 hfl.ne')
      cases hq4 : i4.q4
      · symm; rw [decide_eq_false_iff_not]
        rintro ⟨_, hlt⟩
        exact absurd (hc4.2.2.2.2.2.mpr hlt) (by simp [hq4])
      · symm; exact decide_eq_true ⟨hle4, hc4.2.2.2.2.2.mp hq4⟩
    have h3_b : i3.q3 = decide (10 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ) ≤ 5 * u_ij ∧
        5 * u_ij < 12 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ)) := by
      cases hq3 : i3.q3
      · symm; rw [decide_eq_false_iff_not]
        intro h; exact absurd (hc3.2.2.2.mpr h) (by simp [hq3])
      · symm; exact decide_eq_true (hc3.2.2.2.mp hq3)
    rw [h4_b, h3_b]
    by_cases hp4 : (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) ≤ 5 * u_ij ∧
        5 * u_ij < (5 / 4 : ℚ) * (4 : ℚ) ^ (Nat.log 4 ⌊5 * u_ij⌋₊) <;>
      by_cases hp3 : 10 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ) ≤ 5 * u_ij ∧
        5 * u_ij < 12 * (3 ^ Nat.log 3 ⌊5 * u_ij / 10⌋₊ : ℚ) <;>
      simp [hp4, hp3]
  have hk_eq : (k : ℤ) = (j0 : ℤ) + (b0 : ℤ) + (if p then 2 else 1) +
      ((if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0) -
        if p then 1 else 0) := by
    rw [show k = Erdos1062Lower.kEps epsNu u_ij from rfl, Erdos1062Lower.kEps,
      Erdos1062Lower.R_val, ite_eq_right (not_lt.mpr (by linarith)), hinE, hinB]
    have h1_le : (if epsNu && (i4.q4 && i3.q3) then 1 else 0) ≤
        1 + j0 + b0 + (if i4.p4 && i3.d3 then 1 else 0) := by split_ifs <;> omega
    have heq_and : (epsNu && (i4.q4 && i3.q3)) = (epsNu && i4.q4 && i3.q3) := by
      cases epsNu <;> cases i4.q4 <;> cases i3.q3 <;> rfl
    rw [heq_and]
    cases p <;> split_ifs <;> omega
  have hc4_val : qVal (pow4Z i4.a4) * env 0 = (4 : ℚ) ^ j0 / u := by
    rw [henv0, pow4Z_val, ← zpow_natCast (4 : ℚ) j0,
      show j0 = ((k4 : ℤ) + i4.a4).toNat from hc4.2.1, Int.toNat_of_nonneg hc4.1,
      zpow_add₀ (by norm_num), zpow_natCast]
    ring
  have hc3_val : qVal (pow3Z i3.b3) * env 1 = (3 : ℚ) ^ b0 / u := by
    rw [henv1, pow3Z_val, ← zpow_natCast (3 : ℚ) b0,
      show b0 = ((k3 : ℤ) + i3.b3).toNat from hc3.2.1, Int.toNat_of_nonneg hc3.1,
      zpow_add₀ (by norm_num), zpow_natCast]
    ring
  set scale : ℚ := if p then 2 else 1
  have hscale_pos : 0 < scale := by dsimp [scale]; split_ifs <;> norm_num
  have hM_nn : 0 ≤ M / scale :=
    div_nonneg (by linarith [le_max_left (3 / 4 * u_ij) (u * B)]) hscale_pos.le
  have hhp_M_ge : k ≤ Erdos1062Lower.hp p M := by
    have h4m1 : (4 : ℚ) ^ (j0 - 1) ≤ M / scale := by
      have hdiv4 : (4 : ℚ) ^ j0 = 4 * (4 : ℚ) ^ (j0 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj0_pos]
      have hle_u : (4 : ℚ) ^ (j0 - 1) ≤ 3 / 4 * u_ij / scale := by
        dsimp [scale]; split_ifs <;> linarith [hj0_bds.1]
      exact le_trans hle_u (div_le_div_of_nonneg_right (le_max_left _ _) hscale_pos.le)
    have h3m1 : (3 : ℚ) ^ (b0 - 1) ≤ M / scale := by
      have hdiv3 : (3 : ℚ) ^ b0 = 3 * (3 : ℚ) ^ (b0 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb0_pos]
      have hle_u : (3 : ℚ) ^ (b0 - 1) ≤ 3 / 4 * u_ij / scale := by
        dsimp [scale]; split_ifs <;> linarith [hb0_bds.1]
      exact le_trans hle_u (div_le_div_of_nonneg_right (le_max_left _ _) hscale_pos.le)
    have hlog4_m1 : j0 - 1 ≤ Nat.log 4 ⌊M / scale⌋₊ := by
      have : 4 ^ (j0 - 1) ≤ ⌊M / scale⌋₊ := (Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h4m1)
      have h := Nat.log_mono_right (b := 4) this
      rwa [Nat.log_pow (by norm_num)] at h
    have hlog3_m1 : b0 - 1 ≤ Nat.log 3 ⌊M / scale⌋₊ := by
      have : 3 ^ (b0 - 1) ≤ ⌊M / scale⌋₊ := (Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h3m1)
      have h := Nat.log_mono_right (b := 3) this
      rwa [Nat.log_pow (by norm_num)] at h
    have hhp_eq : Erdos1062Lower.hp p M = Nat.log 4 ⌊M / scale⌋₊ + Nat.log 3 ⌊M / scale⌋₊ +
        (if p then 2 else 1) := by
      cases hp_b : p
      · dsimp only [scale] at hM_ge_scale; rw [hp_b] at hM_ge_scale
        simp [Erdos1062Lower.hp, Erdos1062Lower.h0, scale, hp_b,
          show ¬ M < 1 by simp at hM_ge_scale; linarith]
      · dsimp only [scale] at hM_ge_scale; rw [hp_b] at hM_ge_scale
        simp [Erdos1062Lower.hp, Erdos1062Lower.h1, scale, hp_b,
          show ¬ M < 2 by simp at hM_ge_scale; linarith]
    rw [hhp_eq]
    unfold windowExprs at hw_mem
    dsimp only at hw_mem
    set d1 : Int := if i4.p4 && i3.d3 then 1 else 0
    set d2 : Int := if (if ij.1 == 0 then epsRoot else true) && i4.q4 && i3.q3 then 1 else 0
    set effDelta : Int := if p then d1 - d2 - 1 else d1 - d2
    have heff : ((if i4.p4 && i3.d3 then (1 : Int) else 0) -
        (if epsNu && i4.q4 && i3.q3 then 1 else 0) - if p then 1 else 0) = effDelta := by
      dsimp [effDelta, d1, d2, epsNu]; split_ifs <;> omega
    rw [heff] at hk_eq
    have hsc_pos : 0 < (if p then ((2 : ℤ), (1 : ℕ)) else ((1 : ℤ), (1 : ℕ))).2 := by
      split_ifs <;> norm_num
    have hsc_val : qVal (if p then (2, 1) else (1, 1)) = scale := by
      dsimp [scale]; split_ifs <;> simp [qVal]
    have hq01 : qVal (0, 1) = 0 := by simp [qVal]
    have h4_eq :
        u * evalTerm env ([(0, qMul (if p then (2, 1) else (1, 1)) (pow4Z i4.a4))], (0, 1)) =
        scale * (4 : ℚ) ^ j0 := by
      simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hq01]
      rw [qMul_val hsc_pos (pow4Z_pos i4.a4).2, hsc_val, mul_assoc, hc4_val]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      field_simp
    have h3_eq :
        u * evalTerm env ([(1, qMul (if p then (2, 1) else (1, 1)) (pow3Z i3.b3))], (0, 1)) =
        scale * (3 : ℚ) ^ b0 := by
      simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hq01]
      rw [qMul_val hsc_pos (pow3Z_pos i3.b3).2, hsc_val, mul_assoc, hc3_val]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      field_simp
    change w ∈ (if effDelta == 0 then _ else if effDelta == 1 then _
        else if effDelta == -1 then _ else if effDelta == -2 then _ else []) at hw_mem
    by_cases h0 : (effDelta == 0) = true
    · rw [ite_eq_left h0] at hw_mem
      rw [beq_iff_eq.mp h0] at hk_eq
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw_mem
      have h4_M : (4 : ℚ) ^ j0 ≤ M / scale := by
        rw [le_div_iff₀ hscale_pos, mul_comm, ← h4_eq]
        rcases hw_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hlo_M _ List.mem_cons_self
      have h3_M : (3 : ℚ) ^ b0 ≤ M / scale := by
        rw [le_div_iff₀ hscale_pos, mul_comm, ← h3_eq]
        rcases hw_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact hlo_M _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hlog4 :=
        Nat.log_mono_right (b := 4) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h4_M))
      have hlog3 :=
        Nat.log_mono_right (b := 3) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h3_M))
      rw [Nat.log_pow (by norm_num)] at hlog4
      rw [Nat.log_pow (by norm_num)] at hlog3
      cases p <;> simp at hk_eq ⊢ <;> omega
    · rw [ite_eq_right h0] at hw_mem
      by_cases h1 : (effDelta == 1) = true
      · rw [ite_eq_left h1] at hw_mem
        rw [beq_iff_eq.mp h1] at hk_eq
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw_mem
        rcases hw_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have h4up : u * evalTerm env ([(0, qMul (4, 1)
              (qMul (if p then (2, 1) else (1, 1)) (pow4Z i4.a4)))], (0, 1)) =
              scale * (4 : ℚ) ^ (j0 + 1) := by
            simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hq01]
            rw [qMul_val (by norm_num) (qMul_pos hsc_pos (pow4Z_pos i4.a4).2),
              qMul_val hsc_pos (pow4Z_pos i4.a4).2, hsc_val,
              show qVal (4, 1) = 4 by simp [qVal]]
            have hu_ne : u ≠ 0 := hu_pos.ne'
            calc u * (4 * (scale * qVal (pow4Z i4.a4)) * env 0)
                = u * (4 * scale * (qVal (pow4Z i4.a4) * env 0)) := by ring
              _ = u * (4 * scale * ((4 : ℚ) ^ j0 / u)) := by rw [hc4_val]
              _ = scale * (4 : ℚ) ^ (j0 + 1) := by rw [pow_succ]; field_simp
          have h4_M : (4 : ℚ) ^ (j0 + 1) ≤ M / scale := by
            rw [le_div_iff₀ hscale_pos, mul_comm, ← h4up]
            exact hlo_M _ List.mem_cons_self
          have h3_M : (3 : ℚ) ^ b0 ≤ M / scale := by linarith [hb0_bds.1, hj0_bds.2]
          have hlog4 :=
            Nat.log_mono_right (b := 4) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h4_M))
          have hlog3 :=
            Nat.log_mono_right (b := 3) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h3_M))
          rw [Nat.log_pow (by norm_num)] at hlog4
          rw [Nat.log_pow (by norm_num)] at hlog3
          cases p <;> simp at hk_eq ⊢ <;> omega
        · have h3up : u * evalTerm env ([(1, qMul (3, 1)
              (qMul (if p then (2, 1) else (1, 1)) (pow3Z i3.b3)))], (0, 1)) =
              scale * (3 : ℚ) ^ (b0 + 1) := by
            simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hq01]
            rw [qMul_val (by norm_num) (qMul_pos hsc_pos (pow3Z_pos i3.b3).2),
              qMul_val hsc_pos (pow3Z_pos i3.b3).2, hsc_val,
              show qVal (3, 1) = 3 by simp [qVal]]
            have hu_ne : u ≠ 0 := hu_pos.ne'
            calc u * (3 * (scale * qVal (pow3Z i3.b3)) * env 1)
                = u * (3 * scale * (qVal (pow3Z i3.b3) * env 1)) := by ring
              _ = u * (3 * scale * ((3 : ℚ) ^ b0 / u)) := by rw [hc3_val]
              _ = scale * (3 : ℚ) ^ (b0 + 1) := by rw [pow_succ]; field_simp
          have h3_M : (3 : ℚ) ^ (b0 + 1) ≤ M / scale := by
            rw [le_div_iff₀ hscale_pos, mul_comm, ← h3up]
            exact hlo_M _ List.mem_cons_self
          have h4_M : (4 : ℚ) ^ j0 ≤ M / scale := by linarith [hj0_bds.1, hb0_bds.2]
          have hlog3 :=
            Nat.log_mono_right (b := 3) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h3_M))
          have hlog4 :=
            Nat.log_mono_right (b := 4) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h4_M))
          rw [Nat.log_pow (by norm_num)] at hlog3
          rw [Nat.log_pow (by norm_num)] at hlog4
          cases p <;> simp at hk_eq ⊢ <;> omega
      · rw [ite_eq_right h1] at hw_mem
        by_cases hm1 : (effDelta == -1) = true
        · rw [ite_eq_left hm1] at hw_mem
          rw [beq_iff_eq.mp hm1] at hk_eq
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hw_mem
          rcases hw_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · have h4_M : (4 : ℚ) ^ j0 ≤ M / scale := by
              rw [le_div_iff₀ hscale_pos, mul_comm, ← h4_eq]
              exact hlo_M _ List.mem_cons_self
            have hlog4 :=
              Nat.log_mono_right (b := 4) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h4_M))
            rw [Nat.log_pow (by norm_num)] at hlog4
            cases p <;> simp at hk_eq ⊢ <;> omega
          · have h3_M : (3 : ℚ) ^ b0 ≤ M / scale := by
              rw [le_div_iff₀ hscale_pos, mul_comm, ← h3_eq]
              exact hlo_M _ List.mem_cons_self
            have hlog3 :=
              Nat.log_mono_right (b := 3) ((Nat.le_floor_iff hM_nn).mpr (by exact_mod_cast h3_M))
            rw [Nat.log_pow (by norm_num)] at hlog3
            cases p <;> simp at hk_eq ⊢ <;> omega
        · rw [ite_eq_right hm1] at hw_mem
          by_cases hm2 : (effDelta == -2) = true
          · rw [ite_eq_left hm2] at hw_mem
            rw [beq_iff_eq.mp hm2] at hk_eq
            cases p <;> simp at hk_eq ⊢ <;> omega
          · rw [ite_eq_right hm2] at hw_mem; simp at hw_mem
  have hhp_M_eq : Erdos1062Lower.hp p M = k := le_antisymm hhp_M_le hhp_M_ge
  obtain ⟨lam', mu', hls', hlam', _⟩ :=
    (Erdos1062Lower.levelSet_iff p M (by linarith [hM_ge_scale]) k).mp hhp_M_eq
  rw [hls] at hls'
  simp only [Option.some.injEq, Prod.mk.injEq] at hls'
  rw [hls'.1]
  exact hlam'


end Erdos1062LowerBridge
