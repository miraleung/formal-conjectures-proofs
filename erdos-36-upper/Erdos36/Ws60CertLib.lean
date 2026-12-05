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
# Kernel-Verified Kronecker Certificate Checker for Erdős Problem 36

This module provides a pure Lean 4 kernel-verifiable checker (`checkCert` / `checkCert64`)
using Kronecker polynomial packing into big natural numbers (GMP-accelerated `Nat.mul`,
`Nat.div`, and `Nat.mod` inside Lean's kernel). This reduces cross-correlation verification
from $O(m^2)$ kernel reduction steps to $O(m)$ kernel steps plus a single `Nat.mul`,
verified purely inside Lean's kernel with only standard foundations.
-/

@[expose] public section

namespace Erdos36.Ws60CertLib

/-- Tail-recursive list reversal. -/
def revAux : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | x :: xs, acc => revAux xs (x :: acc)

/-- Tail-recursive Horner evaluation of a list in base `B` (big-endian). -/
def polyEvalRev (B : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => polyEvalRev B xs (acc * B + x)

/-- Tail-recursive Horner evaluation of `(D - x)` for `x ∈ xs` in base `B` (big-endian). -/
def polyEvalSubRev (B D : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => polyEvalSubRev B D xs (acc * B + (D - x))

/-- Tail-recursive checker verifying `2 * ((n / B ^ t) % B) ≤ C_num` for all `t < steps`. -/
def checkDigits (B C_num : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, n =>
    if Nat.ble (2 * (n % B)) C_num then
      checkDigits B C_num steps (n / B)
    else
      false

/-- Single tail-recursive pass checking `∀ x ∈ a, x ≤ D`, length, and sum. -/
def checkMetaLoop (D : ℕ) : List ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | [], len, sum => (true, len, sum)
  | x :: xs, len, sum =>
    if Nat.ble x D then
      checkMetaLoop D xs (len + 1) (sum + x)
    else
      (false, len, sum)

/-- Full certificate checker using Kronecker packing in base `B`. -/
def checkCert (a : List ℕ) (m D C_num B : ℕ) : Bool :=
  let (okLe, len, sum) := checkMetaLoop D a 0 0
  if okLe && Nat.beq len m && Nat.beq (2 * sum) (m * D) && Nat.blt (m * D * D) B then
    let P := polyEvalRev B (revAux a []) 0
    let Q := polyEvalSubRev B D a 0
    checkDigits B C_num (2 * m - 1) (P * Q)
  else
    false

/-- Convenience wrapper with word-aligned base `B = 2 ^ 64` (valid whenever `m * D * D < 2 ^ 64`). -/
def checkCert64 (a : List ℕ) (m D C_num : ℕ) : Bool :=
  checkCert a m D C_num 18446744073709551616

/-- The target discrete overlap sum for shift `k : ℤ`. -/
def overlapSum (a : List ℕ) (m D : ℕ) (k : ℤ) : ℕ :=
  ∑ i : Fin m,
    if _ : 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
      a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
    else 0

private lemma revAux_eq (l acc : List ℕ) : revAux l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => simp [revAux]
  | cons x xs ih =>
    simp [revAux, ih]

private lemma checkMetaLoop_spec (D : ℕ) (l : List ℕ) (len sum : ℕ)
    (h : (checkMetaLoop D l len sum).1 = true) :
    (∀ x ∈ l, x ≤ D) ∧
    (checkMetaLoop D l len sum).2.1 = len + l.length ∧
    (checkMetaLoop D l len sum).2.2 = sum + l.sum := by
  induction l generalizing len sum with
  | nil =>
    simp [checkMetaLoop]
  | cons x xs ih =>
    simp only [checkMetaLoop] at h ⊢
    cases hx : Nat.ble x D
    · simp [hx] at h
    · simp only [hx, ↓reduceIte] at h ⊢
      have hxle : x ≤ D := Nat.le_of_ble_eq_true hx
      obtain ⟨hxs, hlen, hsum⟩ := ih (len + 1) (sum + x) h
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxle
        · exact hxs y hy'
      · rw [hlen, List.length_cons]
        omega
      · rw [hsum, List.sum_cons]
        omega

private lemma sum_fin_getD_eq_list_sum (a : List ℕ) (m : ℕ) (hm : a.length = m) :
    ∑ i : Fin m, a.getD i.val 0 = a.sum := by
  subst hm
  have hget : ∀ i : Fin a.length, a.getD i.val 0 = a[i] := fun i => by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  simp_rw [hget]
  exact Fin.sum_univ_getElem a

private lemma polyEvalRev_eq (B : ℕ) (l : List ℕ) (acc : ℕ) :
    polyEvalRev B l acc =
      acc * B ^ l.length + ∑ i : Fin l.length, l[i.val] * B ^ (l.length - 1 - i.val) := by
  induction l generalizing acc with
  | nil =>
    simp [polyEvalRev]
  | cons x xs ih =>
    simp only [polyEvalRev, ih, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_sub_cancel, Nat.sub_zero]
    have hsub : ∀ i : Fin xs.length, xs.length - (i.val + 1) = xs.length - 1 - i.val := by
      intro i; omega
    simp_rw [hsub]
    ring

private lemma polyEvalSubRev_eq_polyEvalRev (B D : ℕ) (l : List ℕ) (acc : ℕ) :
    polyEvalSubRev B D l acc = polyEvalRev B (l.map (D - ·)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [polyEvalSubRev, polyEvalRev, ih]

private lemma polyEvalRev_reverse_eq (B : ℕ) (a : List ℕ) (m : ℕ) (hm : a.length = m) :
    polyEvalRev B (revAux a []) 0 = ∑ i : Fin m, a.getD i.val 0 * B ^ i.val := by
  subst hm
  rw [revAux_eq, List.append_nil, polyEvalRev_eq, zero_mul, zero_add]
  refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr List.length_reverse)) _ _ ?_
  intro i
  simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev,
    List.length_reverse]
  have hilt : i.val < a.length := by simpa using i.isLt
  have hi : a.length - (i.val + 1) < a.length := by omega
  have h1 : a.reverse[i.val] = a[a.length - 1 - i.val]'(by omega) := List.getElem_reverse i.isLt
  have h2 : a.getD (a.length - (i.val + 1)) 0 = a[a.length - (i.val + 1)]'hi := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [h1, h2]
  congr 1
  · congr 1
    omega
  · congr 1
    omega

private lemma polyEvalSubRev_eq_sum (B D : ℕ) (a : List ℕ) (m : ℕ) (hm : a.length = m) :
    polyEvalSubRev B D a 0 = ∑ j : Fin m, (D - a.getD j.val 0) * B ^ (m - 1 - j.val) := by
  subst hm
  rw [polyEvalSubRev_eq_polyEvalRev, polyEvalRev_eq, zero_mul, zero_add]
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ ?_
  intro j
  simp only [finCongr_apply, Fin.val_cast, List.length_map, List.getElem_map]
  have hj : j.val < a.length := by simpa using j.isLt
  have hget : a.getD j.val 0 = a[j.val]'hj := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hget]

private lemma checkDigits_spec (B C_num : ℕ) :
    ∀ (steps n : ℕ), checkDigits B C_num steps n = true →
    ∀ t < steps, 2 * ((n / B ^ t) % B) ≤ C_num := by
  intro steps
  induction steps with
  | zero =>
    intro _ _ t ht
    omega
  | succ s ih =>
    intro n h t ht
    simp only [checkDigits] at h
    cases h0 : Nat.ble (2 * (n % B)) C_num
    · simp [h0] at h
    · simp only [h0, ↓reduceIte] at h
      cases t with
      | zero =>
        simpa using Nat.le_of_ble_eq_true h0
      | succ t' =>
        have hstep := ih (n / B) h t' (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul]

private lemma sum_mul_pow_div_mod (B : ℕ) (hB : 0 < B) :
    ∀ (L : ℕ) (f : ℕ → ℕ), (∀ s < L, f s < B) →
    ∀ t < L, (∑ s ∈ Finset.range L, f s * B ^ s) / B ^ t % B = f t := by
  intro L
  induction L with
  | zero =>
    intro _ _ t ht
    omega
  | succ L ih =>
    intro f hf t ht
    have hsplit :
        ∑ s ∈ Finset.range (L + 1), f s * B ^ s =
          f 0 + B * ∑ s ∈ Finset.range L, f (s + 1) * B ^ s := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_succ']
      ring
    rw [hsplit]
    have hf0 : f 0 < B := hf 0 (Nat.zero_lt_succ L)
    cases t with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
    | succ t' =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt hf0, zero_add]
      exact ih (fun s => f (s + 1)) (fun s hs => hf (s + 1) (by omega)) t' (by omega)

private lemma prod_eq_sum_overlapSum (a : List ℕ) (m D B : ℕ) (hm : a.length = m) (hm1 : 0 < m) :
    polyEvalRev B (revAux a []) 0 * polyEvalSubRev B D a 0 =
      ∑ t ∈ Finset.range (2 * m - 1), overlapSum a m D ((m - 1 : ℤ) - t) * B ^ t := by
  rw [polyEvalRev_reverse_eq B a m hm, polyEvalSubRev_eq_sum B D a m hm]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm :
      ∀ (i j : Fin m),
        a.getD i.val 0 * B ^ i.val * ((D - a.getD j.val 0) * B ^ (m - 1 - j.val)) =
          ∑ t ∈ Finset.range (2 * m - 1),
            (if i.val + (m - 1 - j.val) = t then
              a.getD i.val 0 * (D - a.getD j.val 0)
            else 0) * B ^ t := by
    intro i j
    have hlt : i.val + (m - 1 - j.val) ∈ Finset.range (2 * m - 1) := by
      rw [Finset.mem_range]
      omega
    have hpow : a.getD i.val 0 * B ^ i.val * ((D - a.getD j.val 0) * B ^ (m - 1 - j.val)) =
        a.getD i.val 0 * (D - a.getD j.val 0) * B ^ (i.val + (m - 1 - j.val)) := by
      rw [pow_add]; ring
    rw [hpow]
    have hite :
        ∑ t ∈ Finset.range (2 * m - 1),
            (if i.val + (m - 1 - j.val) = t then
              a.getD i.val 0 * (D - a.getD j.val 0)
            else 0) * B ^ t =
          ∑ t ∈ Finset.range (2 * m - 1),
            if i.val + (m - 1 - j.val) = t then
              a.getD i.val 0 * (D - a.getD j.val 0) * B ^ t
            else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [hite, Finset.sum_ite_eq (Finset.range (2 * m - 1)) (i.val + (m - 1 - j.val))
      (fun t => a.getD i.val 0 * (D - a.getD j.val 0) * B ^ t), ite_eq_left hlt]
  simp_rw [hterm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := Finset.range (2 * m - 1))]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  simp_rw [← Finset.sum_mul]
  congr 1
  rw [overlapSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ (i : ℤ) + ((m - 1 : ℤ) - t) ∧ (i : ℤ) + ((m - 1 : ℤ) - t) < m
  · rw [dite_eq_left h]
    let j0 : Fin m := ⟨((i : ℤ) + ((m - 1 : ℤ) - t)).toNat, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have heq : i.val + (m - 1 - j0.val) = t := by
        dsimp [j0]
        omega
      simp [heq, j0]
    · intro j _ hne
      have hne' : i.val + (m - 1 - j.val) ≠ t := by
        intro heq
        apply hne
        ext
        dsimp [j0]
        omega
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ j0) hmem
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i.val + (m - 1 - j.val) ≠ t := by omega
    simp [hne]

private lemma overlapSum_le (a : List ℕ) (m D : ℕ) (k : ℤ)
    (hle : ∀ i : Fin m, a.getD i.val 0 ≤ D) :
    overlapSum a m D k ≤ m * D * D := by
  rw [overlapSum]
  calc
    ∑ i : Fin m,
        (if _ : 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
          a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
        else 0)
      ≤ ∑ _i : Fin m, D * D := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact Nat.mul_le_mul (hle i) (Nat.sub_le D _)
        · exact Nat.zero_le _
    _ = m * (D * D) := by simp
    _ = m * D * D := by ring

/-- Master soundness theorem for `checkCert`: a single kernel-checked `checkCert a m D C_num B = true`
implies all four Erdős Problem 36 certificate conditions. -/
theorem checkCert_sound (a : List ℕ) (m D C_num B : ℕ)
    (h : checkCert a m D C_num B = true) :
    a.length = m ∧
    (∀ i : Fin m, a.getD i.val 0 ≤ D) ∧
    2 * (∑ i : Fin m, a.getD i.val 0) = m * D ∧
    (∀ k : ℤ, -(m : ℤ) < k → k < (m : ℤ) →
      2 * ∑ i : Fin m,
        (if _ : 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
          a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
        else 0) ≤ C_num) := by
  unfold checkCert at h
  set res := checkMetaLoop D a 0 0 with hres
  rcases hres_eq : res with ⟨okLe, len, sum⟩
  rw [hres_eq] at h
  dsimp only at h
  cases hcond : (okLe && Nat.beq len m && Nat.beq (2 * sum) (m * D) && Nat.blt (m * D * D) B)
  · simp [hcond] at h
  · simp only [hcond, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hcond
    rcases hcond with ⟨⟨⟨hokLe, hlenEq⟩, hsumEq⟩, hBlt⟩
    have hres1 : (checkMetaLoop D a 0 0).1 = true := by
      rw [← hres, hres_eq]; exact hokLe
    obtain ⟨hallLe, hlenVal, hsumVal⟩ := checkMetaLoop_spec D a 0 0 hres1
    rw [← hres, hres_eq] at hlenVal hsumVal
    dsimp only at hlenVal hsumVal
    have hlen : a.length = m := by
      have : len = m := Nat.eq_of_beq_eq_true hlenEq
      omega
    have hle : ∀ i : Fin m, a.getD i.val 0 ≤ D := by
      intro i
      have hi : i.val < a.length := hlen ▸ i.isLt
      have hget : a.getD i.val 0 = a[i.val]'hi := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget]
      exact hallLe _ (List.getElem_mem hi)
    have hsum : 2 * (∑ i : Fin m, a.getD i.val 0) = m * D := by
      rw [sum_fin_getD_eq_list_sum a m hlen]
      have : 2 * sum = m * D := Nat.eq_of_beq_eq_true hsumEq
      omega
    have hBgt : m * D * D < B := Nat.le_of_ble_eq_true hBlt
    refine ⟨hlen, hle, hsum, ?_⟩
    intro k hk1 hk2
    have hm1 : 0 < m := by omega
    have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hBgt
    let t : ℕ := ((m - 1 : ℤ) - k).toNat
    have ht_lt : t < 2 * m - 1 := by
      dsimp [t]
      omega
    have hk_eq : (m - 1 : ℤ) - t = k := by
      dsimp [t]
      omega
    have hdig := checkDigits_spec B C_num (2 * m - 1)
      (polyEvalRev B (revAux a []) 0 * polyEvalSubRev B D a 0) h t ht_lt
    rw [prod_eq_sum_overlapSum a m D B hlen hm1] at hdig
    have hlt_all : ∀ s < 2 * m - 1, overlapSum a m D ((m - 1 : ℤ) - s) < B :=
      fun s _ => lt_of_le_of_lt (overlapSum_le a m D _ hle) hBgt
    rw [sum_mul_pow_div_mod B hBpos (2 * m - 1) _ hlt_all t ht_lt, hk_eq] at hdig
    exact hdig

/-- Specialized soundness theorem for `checkCert64` (base `B = 2 ^ 64`). -/
theorem checkCert64_sound (a : List ℕ) (m D C_num : ℕ)
    (h : checkCert64 a m D C_num = true) :
    a.length = m ∧
    (∀ i : Fin m, a.getD i.val 0 ≤ D) ∧
    2 * (∑ i : Fin m, a.getD i.val 0) = m * D ∧
    (∀ k : ℤ, -(m : ℤ) < k → k < (m : ℤ) →
      2 * ∑ i : Fin m,
        (if _ : 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
          a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
        else 0) ≤ C_num) :=
  checkCert_sound a m D C_num 18446744073709551616 h

/-- Projection: length condition from `checkCert64`. -/
theorem checkCert64_length (a : List ℕ) (m D C_num : ℕ)
    (h : checkCert64 a m D C_num = true) : a.length = m :=
  (checkCert64_sound a m D C_num h).1

/-- Projection: pointwise upper bound `≤ D` from `checkCert64`. -/
theorem checkCert64_le (a : List ℕ) (m D C_num : ℕ)
    (h : checkCert64 a m D C_num = true) : ∀ i : Fin m, a.getD i.val 0 ≤ D :=
  (checkCert64_sound a m D C_num h).2.1

/-- Projection: balance equation `2 * ∑ a = m * D` from `checkCert64`. -/
theorem checkCert64_sum (a : List ℕ) (m D C_num : ℕ)
    (h : checkCert64 a m D C_num = true) :
    2 * (∑ i : Fin m, a.getD i.val 0) = m * D :=
  (checkCert64_sound a m D C_num h).2.2.1

/-- Projection: discrete overlap bound for all `-(m : ℤ) < k < m` from `checkCert64`. -/
theorem checkCert64_overlap (a : List ℕ) (m D C_num : ℕ)
    (h : checkCert64 a m D C_num = true) :
    ∀ k : ℤ, -(m : ℤ) < k → k < (m : ℤ) →
      2 * ∑ i : Fin m,
        (if _ : 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
          a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
        else 0) ≤ C_num :=
  (checkCert64_sound a m D C_num h).2.2.2

/-- Non-dependent `if` (`ite`) variant of `checkCert_overlap`. -/
theorem checkCert_overlap_ite (a : List ℕ) (m D C_num B : ℕ)
    (h : checkCert a m D C_num B = true) :
    ∀ k : ℤ, -(m : ℤ) < k → k < (m : ℤ) →
      2 * ∑ i : Fin m,
        (if 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
          a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
        else 0) ≤ C_num := by
  intro k hk1 hk2
  simpa only [dite_eq_ite] using (checkCert_sound a m D C_num B h).2.2.2 k hk1 hk2

/-- Non-dependent `if` (`ite`) variant of `checkCert64_overlap`. -/
theorem checkCert64_overlap_ite (a : List ℕ) (m D C_num : ℕ)
    (h : checkCert64 a m D C_num = true) :
    ∀ k : ℤ, -(m : ℤ) < k → k < (m : ℤ) →
      2 * ∑ i : Fin m,
        (if 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < m then
          a.getD i.val 0 * (D - a.getD ((i : ℤ) + k).toNat 0)
        else 0) ≤ C_num :=
  checkCert_overlap_ite a m D C_num 18446744073709551616 h

end Erdos36.Ws60CertLib
