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
public import Erdos1062.Ws43.Erdos1062LowerBridge1

/-!
# Erdős Problem 1062 — Lower Bound Bridge (Part 2: Fast Refutation & DFS Soundness)
-/


@[expose] public section

namespace Erdos1062LowerBridge

set_option Elab.async false

open Erdos1062Closure

/- ### Section 4: `fastRefute21c` and `checkDfs` Soundness -/

lemma fullOrder_nodup : fullOrder.Nodup := by decide +kernel
lemma fullOrder_sorted : fullOrder.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) := by
  decide +kernel
lemma fullOrder_sum_range :
    fullOrder.all (fun ij => 1 ≤ ij.1 + ij.2 && ij.1 + ij.2 ≤ 5) = true := by decide +kernel
lemma fullOrder_children :
    (fullOrder.all fun ij =>
      if ij.1 + ij.2 < 5 then
        fullOrder.contains (ij.1 + 1, ij.2) && fullOrder.contains (ij.1, ij.2 + 1)
      else true) = true := by decide +kernel
lemma fullOrder_sub_allNodes :
    fullOrder.all (fun ij => allNodes.contains ij && (ij != (0, 0))) = true := by decide +kernel
lemma allNodes_nodeIdx_inj :
    (allNodes.all fun a => allNodes.all fun b => !(nodeIdx a == nodeIdx b) || a == b) = true := by
  decide +kernel

lemma mem_allNodes_of_mem_fullOrder {ij : Nat × Nat} (h : ij ∈ fullOrder) : ij ∈ allNodes := by
  simpa using (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp fullOrder_sub_allNodes ij h)).1

lemma mem_children_of_mem_fullOrder {ij : Nat × Nat} (h : ij ∈ fullOrder)
    (hlt : ij.1 + ij.2 < 5) :
    (ij.1 + 1, ij.2) ∈ fullOrder ∧ (ij.1, ij.2 + 1) ∈ fullOrder := by
  have hm := List.all_eq_true.mp fullOrder_children ij h
  simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hm
  exact ⟨by simpa using hm.1, by simpa using hm.2⟩

lemma nodeIdx_inj_of_mem_allNodes {a b : Nat × Nat} (ha : a ∈ allNodes) (hb : b ∈ allNodes)
    (h : nodeIdx a = nodeIdx b) : a = b := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp allNodes_nodeIdx_inj a ha) b hb
  simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  exact h1

lemma nodeIdx_lt23_of_mem {ij : Nat × Nat} (h : ij ∈ allNodes) : nodeIdx ij < 23 :=
  nodeIdx_lt23 (by simpa using List.all_eq_true.mp allNodes_sum_le_5 ij h)

lemma nVal_nonneg (x : NRat) : 0 ≤ nVal x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma max_div_of_nonneg {a b c : ℚ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

lemma nMax_scale_pos {a b : NRat} {c d : Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (nMax (c * a.1, a.2) (d * b.1, b.2)).2 :=
  nMax_pos (x := (c * a.1, a.2)) (y := (d * b.1, b.2)) ha hb

lemma nMax_scale_val {a b : NRat} {c d : Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    nVal (nMax (c * a.1, a.2) (d * b.1, b.2)) = max ((c : ℚ) * nVal a) ((d : ℚ) * nVal b) := by
  rw [nMax_val (x := (c * a.1, a.2)) (y := (d * b.1, b.2)) ha hb]
  simp [nVal, mul_div_assoc]

lemma find_fullOrder_nodeIdx {ij : Nat × Nat} (hij : ij ∈ fullOrder) :
    fullOrder.find? (fun x => nodeIdx x == nodeIdx ij) = some ij := by
  have hall : ∀ x ∈ fullOrder, (nodeIdx x == nodeIdx ij) = true → x = ij := by
    intro x hx hbeq
    simp only [beq_iff_eq] at hbeq
    exact nodeIdx_inj_of_mem_allNodes (mem_allNodes_of_mem_fullOrder hx)
      (mem_allNodes_of_mem_fullOrder hij) hbeq
  have hgen : ∀ l : List (Nat × Nat), ij ∈ l →
      (∀ x ∈ l, (nodeIdx x == nodeIdx ij) = true → x = ij) →
      l.find? (fun x => nodeIdx x == nodeIdx ij) = some ij := by
    intro l
    induction l with
    | nil => intro hm; simp at hm
    | cons a rest ih =>
      intro hm ha_inj
      simp only [List.find?]
      by_cases hbeq : (nodeIdx a == nodeIdx ij) = true
      · rw [hbeq, ha_inj a List.mem_cons_self hbeq]
      · have hnot : (nodeIdx a == nodeIdx ij) = false := Bool.eq_false_iff.mpr hbeq
        rw [hnot]
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp at hnot
        · exact ih hm' (fun x hx => ha_inj x (List.mem_cons_of_mem _ hx))
  exact hgen fullOrder hij hall

lemma listGetD_flatMap2 {α β : Type} (l : List α) (f0 f1 : α → List β) (k : Nat) (b : Bool)
    (hk : k < l.length) :
    listGetD (l.flatMap fun a => [f0 a, f1 a]) (2 * k + if b then 1 else 0) [] =
      if b then f1 (listGetD l k l[0]) else f0 (listGetD l k l[0]) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => cases b <;> simp [listGetD]
    | succ k' =>
      have hk' : k' < as.length := by simpa using hk
      have hidx : 2 * (k' + 1) + (if b then 1 else 0) = (2 * k' + if b then 1 else 0) + 2 := by
        cases b <;> omega
      rw [hidx]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, listGetD]
      rw [ih k' hk', listGetD_eq_getElem as k' _ hk', listGetD_eq_getElem as k' _ hk']

lemma evalP_foldl_spec (ws : List PreWin) (fLo fHi : PreWin → NRat) (fCond : PreWin → Bool)
    (hpos : ∀ pw ∈ ws, 0 < (fLo pw).2 ∧ 0 < (fHi pw).2)
    (z : ℚ) (acc : Bool × NRat × NRat) (h1 : 0 < acc.2.1.2) (h2 : 0 < acc.2.2.2) :
    let res := ws.foldl (fun (ok, zlo, zhi) pw =>
      if fCond pw then (ok, zlo, zhi)
      else (true, nMin zlo (fLo pw), nMax zhi (fHi pw))) acc
    0 < res.2.1.2 ∧ 0 < res.2.2.2 ∧
    nVal res.2.1 ≤ nVal acc.2.1 ∧ nVal acc.2.2 ≤ nVal res.2.2 ∧
    (acc.1 = true → res.1 = true) ∧
    (∀ pw ∈ ws, fCond pw = false → nVal (fLo pw) ≤ z → z ≤ nVal (fHi pw) →
      res.1 = true ∧ nVal res.2.1 ≤ z ∧ z ≤ nVal res.2.2) := by
  induction ws generalizing acc with
  | nil =>
    refine ⟨h1, h2, le_rfl, le_rfl, fun h => h, fun _ hm => by simp at hm⟩
  | cons pw pws ih =>
    have hp := hpos pw List.mem_cons_self
    set acc' := if fCond pw then acc else (true, nMin acc.2.1 (fLo pw), nMax acc.2.2 (fHi pw))
    have h1' : 0 < acc'.2.1.2 := by
      dsimp [acc']; split_ifs <;> [exact h1; exact nMin_pos h1 hp.1]
    have h2' : 0 < acc'.2.2.2 := by
      dsimp [acc']; split_ifs <;> [exact h2; exact nMax_pos h2 hp.2]
    have hle1 : nVal acc'.2.1 ≤ nVal acc.2.1 := by
      dsimp [acc']; split_ifs
      · exact le_rfl
      · rw [nMin_val h1 hp.1]; exact min_le_left _ _
    have hle2 : nVal acc.2.2 ≤ nVal acc'.2.2 := by
      dsimp [acc']; split_ifs
      · exact le_rfl
      · rw [nMax_val h2 hp.2]; exact le_max_left _ _
    have ht' : acc.1 = true → acc'.1 = true := by
      intro h; dsimp [acc']; split_ifs <;> [exact h; rfl]
    have hih := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) acc' h1' h2'
    refine ⟨hih.1, hih.2.1, le_trans hih.2.2.1 hle1, le_trans hle2 hih.2.2.2.1,
      fun h => hih.2.2.2.2.1 (ht' h), fun pw' hmem hfc hlo hhi => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hacc1 : acc'.1 = true := by dsimp [acc']; rw [hfc]; rfl
      have hacc_lo : nVal acc'.2.1 ≤ z := by
        dsimp [acc']; rw [hfc, ite_eq_right (by decide), nMin_val h1 hp.1]
        exact le_trans (min_le_right _ _) hlo
      have hacc_hi : z ≤ nVal acc'.2.2 := by
        dsimp [acc']; rw [hfc, ite_eq_right (by decide), nMax_val h2 hp.2]
        exact le_trans hhi (le_max_right _ _)
      exact ⟨hih.2.2.2.2.1 hacc1, le_trans hih.2.2.1 hacc_lo, le_trans hacc_hi hih.2.2.2.1⟩
    · exact hih.2.2.2.2.2 pw' hmem' hfc hlo hhi

lemma wsPref_foldl_spec (ws : List PreWin) (fLb _fUb fHiB : PreWin → NRat) (fOk : PreWin → Bool)
    (hpos : ∀ pw ∈ ws, 0 < (fLb pw).2 ∧ 0 < (fHiB pw).2)
    (z : ℚ) (acc : Bool × NRat × NRat) (h1 : 0 < acc.2.1.2) (h2 : 0 < acc.2.2.2) :
    let res := ws.foldl (fun (aok, zlo, zhi) pw =>
      (aok && fOk pw, nMin zlo (fLb pw), nMax zhi (fHiB pw))) acc
    0 < res.2.1.2 ∧ 0 < res.2.2.2 ∧
    (res.1 = true → acc.1 = true ∧ ∀ pw ∈ ws, fOk pw = true) ∧
    nVal res.2.1 ≤ nVal acc.2.1 ∧ nVal acc.2.2 ≤ nVal res.2.2 ∧
    (∀ pw ∈ ws, nVal (fLb pw) ≤ z → z ≤ nVal (fHiB pw) →
      nVal res.2.1 ≤ z ∧ z ≤ nVal res.2.2) := by
  induction ws generalizing acc with
  | nil =>
    refine ⟨h1, h2, fun h => ⟨h, fun _ hm => by simp at hm⟩, le_rfl, le_rfl,
      fun _ hm => by simp at hm⟩
  | cons pw pws ih =>
    have hp := hpos pw List.mem_cons_self
    set acc' := (acc.1 && fOk pw, nMin acc.2.1 (fLb pw), nMax acc.2.2 (fHiB pw))
    have h1' : 0 < acc'.2.1.2 := nMin_pos h1 hp.1
    have h2' : 0 < acc'.2.2.2 := nMax_pos h2 hp.2
    have hih := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) acc' h1' h2'
    have hle1 : nVal acc'.2.1 ≤ nVal acc.2.1 := by
      dsimp [acc']; rw [nMin_val h1 hp.1]; exact min_le_left _ _
    have hle2 : nVal acc.2.2 ≤ nVal acc'.2.2 := by
      dsimp [acc']; rw [nMax_val h2 hp.2]; exact le_max_left _ _
    refine ⟨hih.1, hih.2.1, fun h => ?_, le_trans hih.2.2.2.1 hle1, le_trans hle2 hih.2.2.2.2.1,
      fun pw' hmem hlo hhi => ?_⟩
    · have hih_ok := hih.2.2.1 h
      have hand := Bool.and_eq_true _ _ |>.mp hih_ok.1
      refine ⟨hand.1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hand.2
      · exact hih_ok.2 q hq'
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hacc_lo : nVal acc'.2.1 ≤ z := by
          dsimp [acc']; rw [nMin_val h1 hp.1]; exact le_trans (min_le_right _ _) hlo
        have hacc_hi : z ≤ nVal acc'.2.2 := by
          dsimp [acc']; rw [nMax_val h2 hp.2]; exact le_trans hhi (le_max_right _ _)
        exact ⟨le_trans hih.2.2.2.1 hacc_lo, le_trans hacc_hi hih.2.2.2.2.1⟩
      · exact hih.2.2.2.2.2 pw' hmem' hlo hhi

lemma evalP_foldl_lo_le (ws : List PreWin) (fLo fHi : PreWin → NRat) (fCond : PreWin → Bool)
    (hpos : ∀ pw ∈ ws, 0 < (fLo pw).2 ∧ 0 < (fHi pw).2)
    (acc : Bool × NRat × NRat) (h1 : 0 < acc.2.1.2) (h2 : 0 < acc.2.2.2) :
    let res := ws.foldl (fun (ok, zlo, zhi) pw =>
      if fCond pw then (ok, zlo, zhi)
      else (true, nMin zlo (fLo pw), nMax zhi (fHi pw))) acc
    ∀ pw ∈ ws, fCond pw = false → nVal res.2.1 ≤ nVal (fLo pw) := by
  dsimp only
  induction ws generalizing acc with
  | nil => intro _ hm; simp at hm
  | cons pw pws ih =>
    have hp := hpos pw List.mem_cons_self
    set acc' := if fCond pw then acc else (true, nMin acc.2.1 (fLo pw), nMax acc.2.2 (fHi pw))
    have h1' : 0 < acc'.2.1.2 := by
      dsimp [acc']; split_ifs <;> [exact h1; exact nMin_pos h1 hp.1]
    have h2' : 0 < acc'.2.2.2 := by
      dsimp [acc']; split_ifs <;> [exact h2; exact nMax_pos h2 hp.2]
    have hspec := evalP_foldl_spec pws fLo fHi fCond
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) 0 acc' h1' h2'
    intro pw' hmem hfc
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hacc_lo : nVal acc'.2.1 ≤ nVal (fLo pw') := by
        dsimp [acc']; rw [hfc, ite_eq_right (by decide), nMin_val h1 hp.1]; exact min_le_right _ _
      exact le_trans hspec.2.2.1 hacc_lo
    · exact ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) acc' h1' h2' pw' hmem' hfc

lemma wsPref_foldl_lo_le (ws : List PreWin) (fLb fUb fHiB : PreWin → NRat) (fOk : PreWin → Bool)
    (hpos : ∀ pw ∈ ws, 0 < (fLb pw).2 ∧ 0 < (fHiB pw).2)
    (acc : Bool × NRat × NRat) (h1 : 0 < acc.2.1.2) (h2 : 0 < acc.2.2.2) :
    let res := ws.foldl (fun (aok, zlo, zhi) pw =>
      (aok && fOk pw, nMin zlo (fLb pw), nMax zhi (fHiB pw))) acc
    ∀ pw ∈ ws, nVal res.2.1 ≤ nVal (fLb pw) := by
  dsimp only
  induction ws generalizing acc with
  | nil => intro _ hm; simp at hm
  | cons pw pws ih =>
    have hp := hpos pw List.mem_cons_self
    set acc' := (acc.1 && fOk pw, nMin acc.2.1 (fLb pw), nMax acc.2.2 (fHiB pw))
    have h1' : 0 < acc'.2.1.2 := nMin_pos h1 hp.1
    have h2' : 0 < acc'.2.2.2 := nMax_pos h2 hp.2
    have hspec := wsPref_foldl_spec pws fLb fUb fHiB fOk
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) 0 acc' h1' h2'
    intro pw' hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hacc_lo : nVal acc'.2.1 ≤ nVal (fLb pw') := by
        dsimp [acc']; rw [nMin_val h1 hp.1]; exact min_le_right _ _
      exact le_trans hspec.2.2.2.1 hacc_lo
    · exact ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) acc' h1' h2' pw' hmem'

def GoodLo (z q : ℚ) : Prop :=
  q < z ∨ ∃ m n : ℕ, 3 ∣ m ∧ ¬ 3 ∣ n ∧ q = (m : ℚ) / n

lemma goodLo_of_le {z q' q : ℚ} (h1 : q' ≤ q) (h2 : q ≤ z) (hg : GoodLo z q) :
    GoodLo z q' := by
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · exact Or.inl (lt_of_lt_of_le hlt h2)
  · exact hg

lemma goodLo_max {z q1 q2 : ℚ} (h1 : GoodLo z q1) (h2 : GoodLo z q2) :
    GoodLo z (max q1 q2) := by
  rcases max_choice q1 q2 with h | h <;> rw [h]
  · exact h1
  · exact h2

lemma not_three_dvd_pow_five_seven (a b : ℕ) : ¬ 3 ∣ 5 ^ a * 7 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h5 | h7
  · exact absurd ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h5)) (by decide)
  · exact absurd ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h7)) (by decide)

lemma not_three_dvd_four_five_seven (a b : ℕ) : ¬ 3 ∣ 4 * (5 ^ a * 7 ^ b) := by
  intro h
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h4 | h57
  · exact absurd h4 (by decide)
  · exact not_three_dvd_pow_five_seven a b h57

lemma goodLo_baseVn (ij : ℕ × ℕ) (z : ℚ) :
    GoodLo z (nVal (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))) :=
  Or.inr ⟨3, 4 * (5 ^ ij.1 * 7 ^ ij.2), dvd_refl 3,
    not_three_dvd_four_five_seven ij.1 ij.2, by simp [nVal]⟩

lemma goodLo_mul_nat {g : ℕ} (hg : 0 < g) {zc z q : ℚ}
    (hgc : GoodLo zc q) (hch : (g : ℚ) * zc ≤ z) : GoodLo z ((g : ℚ) * q) := by
  rcases hgc with hlt | ⟨m, n, hm, hn, rfl⟩
  · exact Or.inl (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by exact_mod_cast hg)) hch)
  · exact Or.inr ⟨g * m, n, dvd_mul_of_dvd_right hm g, hn, by push_cast; ring⟩

lemma lt_vn_of_goodLo {ij : ℕ × ℕ} {z q : ℚ}
    (hqz : q ≤ z) (hzv : z ≤ nVal (1, 5 ^ ij.1 * 7 ^ ij.2)) (hg : GoodLo z q) :
    q < nVal (1, 5 ^ ij.1 * 7 ^ ij.2) := by
  rcases hg with hlt | ⟨m, n, hm, hn, rfl⟩
  · exact lt_of_lt_of_le hlt hzv
  · refine lt_of_le_of_ne (le_trans hqz hzv) ?_
    intro heq
    have hn0 : n ≠ 0 := fun h0 => hn (h0 ▸ dvd_zero 3)
    have hd0 : 5 ^ ij.1 * 7 ^ ij.2 ≠ 0 := by positivity
    simp only [nVal, Nat.cast_one] at heq
    rw [div_eq_div_iff (by exact_mod_cast hn0) (by exact_mod_cast hd0)] at heq
    have hnat : m * (5 ^ ij.1 * 7 ^ ij.2) = n := by
      exact_mod_cast (by linarith : (m : ℚ) * (5 ^ ij.1 * 7 ^ ij.2 : ℕ) = n)
    exact hn (hnat ▸ dvd_mul_of_dvd_left hm _)

private lemma merge_resF_resT {z : ℚ} {p : Bool} {resF resT : Bool × NRat × NRat}
    (hF : 0 < resF.2.1.2 ∧ 0 < resF.2.2.2 ∧
      (p = false → resF.1 = true ∧ nVal resF.2.1 ≤ z ∧ z ≤ nVal resF.2.2 ∧
        GoodLo z (nVal resF.2.1)))
    (hT : 0 < resT.2.1.2 ∧ 0 < resT.2.2.2 ∧
      (p = true → resT.1 = true ∧ nVal resT.2.1 ≤ z ∧ z ≤ nVal resT.2.2 ∧
        GoodLo z (nVal resT.2.1))) :
    let zlo := if resF.1 && resT.1 then nMin resF.2.1 resT.2.1
      else if resF.1 then resF.2.1 else resT.2.1
    let zhi := if resF.1 && resT.1 then nMax resF.2.2 resT.2.2
      else if resF.1 then resF.2.2 else resT.2.2
    (!resF.1 && !resT.1) = false ∧
    0 < zlo.2 ∧ 0 < zhi.2 ∧
    (p = false → resF.1 = true) ∧ (p = true → resT.1 = true) ∧
    nVal zlo ≤ z ∧ z ≤ nVal zhi ∧ GoodLo z (nVal zlo) := by
  dsimp only
  have h_some : resF.1 = true ∨ resT.1 = true := by
    cases hp : p
    · exact Or.inl (hF.2.2 hp).1
    · exact Or.inr (hT.2.2 hp).1
  refine ⟨by rcases h_some with h | h <;> simp [h],
    by split_ifs <;> [exact nMin_pos hF.1 hT.1; exact hF.1; exact hT.1],
    by split_ifs <;> [exact nMax_pos hF.2.1 hT.2.1; exact hF.2.1; exact hT.2.1],
    fun hp => (hF.2.2 hp).1, fun hp => (hT.2.2 hp).1, ?_, ?_, ?_⟩
  · cases hp : p
    · have hfp := hF.2.2 hp
      split_ifs with hbt hf
      · rw [nMin_val hF.1 hT.1]; exact le_trans (min_le_left _ _) hfp.2.1
      · exact hfp.2.1
      · simp [hfp.1] at hf
    · have htp := hT.2.2 hp
      split_ifs with hbt hf
      · rw [nMin_val hF.1 hT.1]; exact le_trans (min_le_right _ _) htp.2.1
      · simp [htp.1, hf] at hbt
      · exact htp.2.1
  · cases hp : p
    · have hfp := hF.2.2 hp
      split_ifs with hbt hf
      · rw [nMax_val hF.2.1 hT.2.1]; exact le_trans hfp.2.2.1 (le_max_left _ _)
      · exact hfp.2.2.1
      · simp [hfp.1] at hf
    · have htp := hT.2.2 hp
      split_ifs with hbt hf
      · rw [nMax_val hF.2.1 hT.2.1]; exact le_trans htp.2.2.1 (le_max_right _ _)
      · simp [htp.1, hf] at hbt
      · exact htp.2.2.1
  · cases hp : p
    · have hfp := hF.2.2 hp
      split_ifs with hbt hf
      · rw [nMin_val hF.1 hT.1]
        exact goodLo_of_le (min_le_left _ _) hfp.2.1 hfp.2.2.2
      · exact hfp.2.2.2
      · simp [hfp.1] at hf
    · have htp := hT.2.2 hp
      split_ifs with hbt hf
      · rw [nMin_val hF.1 hT.1]
        exact goodLo_of_le (min_le_right _ _) htp.2.1 htp.2.2.2
      · simp [htp.1, hf] at hbt
      · exact htp.2.2.2

lemma fastRefuteProp_sound (epsRoot : Bool) (xl xr yl yr : Erdos1062Closure.QRat)
    (info4 : List Info4) (info3 : List Info3) (u : ℚ) (k4 k3 : ℕ)
    (pOf : Nat × Nat → Bool) (zOf : Nat × Nat → ℚ)
    (hu_pos : 0 < u) (hu_T0 : (Erdos1062Lower.T0 : ℚ) ≤ u)
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (hchk4 : (List.range 21).all (fun k =>
      checkXIntNode (toNRat xl) (toNRat xr) (listGetD allNodes k (0, 0))
        (listGetD info4 k ⟨0, false, 0, false⟩)) = true)
    (hchk3 : (List.range 21).all (fun k =>
      checkYIntNode (toNRat yl) (toNRat yr) (listGetD allNodes k (0, 0))
        (listGetD info3 k ⟨0, false, 0, false⟩)) = true)
    (hnodes : ∀ ij ∈ fullOrder,
      let u_ij := u * qVal (vNode ij)
      let eps_ij := if ij.1 == 0 then epsRoot else true
      (3 / 4 * u_ij ≤ zOf ij ∧ zOf ij ≤ u_ij) ∧
      Erdos1062Lower.hp (pOf ij) (zOf ij) = Erdos1062Lower.kEps eps_ij u_ij ∧
      (ij.1 + ij.2 < 5 →
        (if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2) ≤ zOf ij ∧
        (if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) * zOf (ij.1, ij.2 + 1) ≤ zOf ij) ∧
      (ij.1 + ij.2 < 5 → pOf ij ≠ (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 →
        Erdos1062Lower.tryParity eps_ij u_ij
          (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
          (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1))
          (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 = none) ∧
      (ij.1 + ij.2 < 5 →
        ∃ lam mu, Erdos1062Lower.levelSet (pOf ij) (Erdos1062Lower.kEps eps_ij u_ij) =
            some (lam, mu) ∧ lam ≤ zOf ij ∧ zOf ij < mu ∧
          zOf ij = max (3 / 4 * u_ij) (max lam (max
            ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2))
            ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
              zOf (ij.1, ij.2 + 1))))))
    (hroot : ∀ q : Bool, Erdos1062Lower.tryParity epsRoot u
      (pOf (1, 0), zOf (1, 0)) (pOf (0, 1), zOf (0, 1)) q = none)
    (hfast : fastRefute21c epsRoot xl xr yl yr info4 info3 = true) : False := by
  let env : Nat → ℚ := fun k =>
    if k = 0 then (4 ^ k4 : ℚ) / u
    else if k = 1 then (3 ^ k3 : ℚ) / u
    else match fullOrder.find? (fun ij => nodeIdx ij == k) with
    | some ij => zOf ij / u
    | none => 0
  have henv0 : env 0 = (4 ^ k4 : ℚ) / u := rfl
  have henv1 : env 1 = (3 ^ k3 : ℚ) / u := by simp [env]
  have henv_node : ∀ ij ∈ fullOrder, env (nodeIdx ij) = zOf ij / u := by
    intro ij hij
    have hge2 := nodeIdx_ge2 ij
    simp [env, show nodeIdx ij ≠ 0 by omega, show nodeIdx ij ≠ 1 by omega,
      find_fullOrder_nodeIdx hij]
  have hxy_b : (qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) ∧ (qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr) :=
    ⟨⟨hx_lo.le, hx_hi⟩, ⟨hy_lo.le, hy_hi⟩⟩
  let winMap : List (List PreWin) :=
    allNodes.flatMap fun ij =>
      [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map
         (precomputeWin xl xr yl yr),
       (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map
         (precomputeWin xl xr yl yr)]
  have hwinMap_get : ∀ ij ∈ allNodes, ∀ p : Bool,
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
        (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map
          (precomputeWin xl xr yl yr) := by
    intro ij hij p
    rcases List.mem_iff_getElem.mp hij with ⟨k, hk_lt, hij_eq⟩
    have hk21 : k < 21 := by simpa [allNodes_len] using hk_lt
    have hnidx := List.all_eq_true.mp allNodes_nodeIdx k (List.mem_range.mpr hk21)
    simp only [beq_iff_eq] at hnidx
    have hget : ij = listGetD allNodes k (0, 0) :=
      hij_eq.symm.trans (listGetD_eq_getElem allNodes k (0, 0) hk_lt).symm
    rw [← hget] at hnidx
    have hk_eq : nodeIdx ij - 2 = k := by omega
    rw [hk_eq]
    have hres := listGetD_flatMap2 allNodes
      (fun a => (windowExprs a false epsRoot info4 info3 xl xr yl yr).map
        (precomputeWin xl xr yl yr))
      (fun a => (windowExprs a true epsRoot info4 info3 xl xr yl yr).map
        (precomputeWin xl xr yl yr))
      k p hk_lt
    rw [listGetD_eq_getElem allNodes k _ hk_lt, hij_eq] at hres
    cases p <;> exact hres
  have hnode_chk : ∀ ij ∈ allNodes,
      nodeIdx ij - 2 < 21 ∧
      98 ≤ u * qVal (vNode ij) ∧
      checkXIntNode (toNRat xl) (toNRat xr) ij
        (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true ∧
      checkYIntNode (toNRat yl) (toNRat yr) ij
        (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true := by
    intro ij hij
    rcases List.mem_iff_getElem.mp hij with ⟨k, hk_lt, hij_eq⟩
    have hk21 : k < 21 := by simpa [allNodes_len] using hk_lt
    have hsum := List.all_eq_true.mp allNodes_sum_le_5 ij hij
    simp only [decide_eq_true_eq] at hsum
    have hnidx := List.all_eq_true.mp allNodes_nodeIdx k (List.mem_range.mpr hk21)
    simp only [beq_iff_eq] at hnidx
    have hget : ij = listGetD allNodes k (0, 0) :=
      hij_eq.symm.trans (listGetD_eq_getElem allNodes k (0, 0) hk_lt).symm
    rw [← hget] at hnidx
    have hc4 := List.all_eq_true.mp hchk4 k (List.mem_range.mpr hk21)
    have hc3 := List.all_eq_true.mp hchk3 k (List.mem_range.mpr hk21)
    rw [← hget] at hc4 hc3
    have hden_le : (5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2 ≤ 7 ^ 5 := by
      have h57 : 5 ^ ij.1 * 7 ^ ij.2 ≤ 7 ^ (ij.1 + ij.2) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      have h75 : 7 ^ (ij.1 + ij.2) ≤ 7 ^ 5 :=
        Nat.pow_le_pow_right (by norm_num) hsum
      exact_mod_cast le_trans h57 h75
    have hT0_val : (Erdos1062Lower.T0 : ℚ) = 2 * 7 ^ 7 := by
      simp [Erdos1062Lower.T0]; norm_num
    have hu_ij : 98 ≤ u * qVal (vNode ij) := by
      rw [vNode_val, mul_one_div, le_div_iff₀ (by positivity)]
      have : (98 : ℚ) * ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2) ≤ 98 * 7 ^ 5 := by
        nlinarith
      linarith [hu_T0, hT0_val]
    have hk_eq : nodeIdx ij - 2 = k := by omega
    rw [hk_eq]
    exact ⟨hk21, hu_ij, hc4, hc3⟩
  have hprop : ∀ (order : List (Nat × Nat))
      (st : List (Nat × Bool × Bool × NRat × NRat)),
      (∀ ij ∈ order, ij ∈ fullOrder) → order.Nodup →
      order.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) →
      (∀ ij ∈ fullOrder, ij ∉ order →
        let idx := nodeIdx ij
        match st.find? (fun (k, _) => k == idx) with
        | none => False
        | some (_, f, t, zlo, zhi) =>
          0 < zlo.2 ∧ 0 < zhi.2 ∧
          (pOf ij = false → f = true) ∧ (pOf ij = true → t = true) ∧
          nVal zlo ≤ zOf ij / u ∧ zOf ij / u ≤ nVal zhi) →
      (∀ ij ∈ fullOrder, ij ∉ order →
        match st.find? (fun (k, _) => k == nodeIdx ij) with
        | none => True
        | some (_, _, _, zlo, _) => GoodLo (zOf ij / u) (nVal zlo)) →
      fastRefuteProp info4 winMap order st = true → False := by
    intro order
    induction order with
    | nil =>
      intro st _ _ _ hst _ hfast_nil
      simp only [fastRefuteProp, List.any_eq_true] at hfast_nil
      rcases hfast_nil with ⟨pr, _, hpr⟩
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hpr
      rcases hpr with ⟨hne, hall⟩
      have h00_mem : (0, 0) ∈ allNodes := by decide +kernel
      have h10_mem : (1, 0) ∈ fullOrder := by decide +kernel
      have h01_mem : (0, 1) ∈ fullOrder := by decide +kernel
      have h00_c := hnode_chk (0, 0) h00_mem
      have hws_eq : listGetD winMap (2 * (nodeIdx (0, 0) - 2) + if pr then 1 else 0) [] =
          (windowExprs (0, 0) pr epsRoot info4 info3 xl xr yl yr).map
            (precomputeWin xl xr yl yr) := hwinMap_get (0, 0) h00_mem pr
      have hws0 := windowExprs_sound (ij := (0, 0)) (p := pr) (epsRoot := epsRoot)
        (info4 := info4) (info3 := info3) (xl := xl) (xr := xr) (yl := yl) (yr := yr)
        h00_c.1 hu_pos h00_c.2.1 ⟨hxl_p.1, hxl_p.2⟩ ⟨hxr_p.1, hxr_p.2⟩
        ⟨hyl_p.1, hyl_p.2⟩ ⟨hyr_p.1, hyr_p.2⟩ hx_lo hx_hi hy_lo hy_hi henv0 henv1
        h00_c.2.2.1 h00_c.2.2.2
      rcases hws0.1 with ⟨w, hw_mem, hw_iq⟩
      set pw := precomputeWin xl xr yl yr w
      have hpw_mem : pw ∈ listGetD winMap (2 * (nodeIdx (0, 0) - 2) + if pr then 1 else 0) [] := by
        rw [hws_eq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
      have hpw_ok := hall pw hpw_mem
      have hvalid := windowExprs_valid (0, 0) pr epsRoot info4 info3 xl xr yl yr w hw_mem
      have hpw_b := preWin_pos_bounds pw xl xr yl yr env hvalid rfl
        ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩ ⟨hyr_p.1.le, hyr_p.2⟩
        hxy_b.1 hxy_b.2
      have h5 := hst (1, 0) h10_mem (by simp)
      have h7 := hst (0, 1) h01_mem (by simp)
      dsimp only at h5 h7 hpw_ok
      cases hf5 : st.find? (fun (k, _) => k == nodeIdx (1, 0)) with
      | none => rw [hf5] at h5; exact h5
      | some e5 =>
        rcases e5 with ⟨_, f5, t5, z5l, z5h⟩
        rw [hf5] at h5
        cases hf7 : st.find? (fun (k, _) => k == nodeIdx (0, 1)) with
        | none => rw [hf7] at h7; exact h7
        | some e7 =>
          rcases e7 with ⟨_, f7, t7, z7l, z7h⟩
          rw [hf7] at h7
          rw [hf5, hf7] at hpw_ok
          dsimp only at hpw_ok
          set g5 : Nat := if pr then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          set g7 : Nat := if pr then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          set ub := nMax (nMax (3, 4) pw.loMax)
            (nMax (g5 * z5h.1, z5h.2) (g7 * z7h.1, z7h.2))
          have hub_pos : 0 < ub.2 :=
            nMax_pos (nMax_pos (by norm_num) hpw_b.2.1) (nMax_scale_pos h5.2.1 h7.2.1)
          have hub_le1 : nVal ub ≤ 1 := by
            have := (nLe_iff hub_pos (by norm_num)).mp hpw_ok.1
            simpa [nVal] using this
          have hub_lt_hi : nVal ub < nVal pw.hiLo := by
            have hst_t := hvalid.2.2.2
            have heq_hs : pw.hiStrict = true := hst_t
            rw [heq_hs, ite_eq_left rfl] at hpw_ok
            exact (nLt_iff hub_pos hpw_b.2.2.1).mp hpw_ok.2
          have hfail := hws0.2.2 w hw_mem hw_iq (pOf (1, 0), zOf (1, 0))
            (pOf (0, 1), zOf (0, 1)) (by simpa [vNode, qVal] using hroot pr)
          rcases hfail with ⟨t, ht_mem, ht_prop⟩
          have ht_res := ht_prop env henv0 henv1 (henv_node (1, 0) h10_mem)
            (henv_node (0, 1) h01_mem)
          have ht_le_ub : evalTerm env t ≤ nVal ub := by
            have hub_max : nVal ub = max (max (3 / 4 : ℚ) (nVal pw.loMax))
                (max ((g5 : ℚ) * nVal z5h) ((g7 : ℚ) * nVal z7h)) := by
              dsimp only [ub]
              rw [nMax_val (nMax_pos (by norm_num) hpw_b.2.1) (nMax_scale_pos h5.2.1 h7.2.1),
                nMax_val (by norm_num) hpw_b.2.1, nMax_scale_val h5.2.1 h7.2.1]
              simp [nVal]
            rw [hub_max]
            simp only [lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil,
              or_false] at ht_mem
            rcases ht_mem with (rfl | hlo) | rfl | rfl
            · have : evalTerm env ([], qMul (3, 4) (vNode (0, 0))) = (3 / 4 : ℚ) := by
                simp [evalTerm, vNode, qMul, qVal]
              rw [this]; exact le_trans (le_max_left _ _) (le_max_left _ _)
            · exact le_trans (hpw_b.2.2.2.2.2.1 t hlo)
                (le_trans (le_max_right _ _) (le_max_left _ _))
            · have hg5 : (if pr == pOf (1, 0) then (4 : ℚ) else 6) ≤ g5 := by
                dsimp [g5]
                cases hp5 : pOf (1, 0) <;> cases pr
                · simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp [h5.2.2.1 hp5]
                · simp [h5.2.2.2.1 hp5]
                · simp only [beq_self_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
              have hz5_nn : 0 ≤ zOf (1, 0) / u := by
                have := (hnodes (1, 0) h10_mem).1.1
                have hu10 : 0 ≤ u * qVal (vNode (1, 0)) :=
                  mul_nonneg hu_pos.le (by norm_num [vNode, qVal])
                exact div_nonneg (by linarith) hu_pos.le
              have hev5 : evalTerm env ([(nodeIdx (1, 0),
                  if pr == pOf (1, 0) then (4, 1) else (6, 1))], (0, 1)) =
                  (if pr == pOf (1, 0) then (4 : ℚ) else 6) * (zOf (1, 0) / u) := by
                simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero, henv_node (1, 0) h10_mem]
                split_ifs <;> simp [qVal]
              rw [hev5]
              have hmul := mul_le_mul hg5 h5.2.2.2.2.2 hz5_nn (by positivity)
              exact le_trans hmul (le_trans (le_max_left _ _) (le_max_right _ _))
            · have hg7 : (if pr == pOf (0, 1) then (4 : ℚ) else 6) ≤ g7 := by
                dsimp [g7]
                cases hp7 : pOf (0, 1) <;> cases pr
                · simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp [h7.2.2.1 hp7]
                · simp [h7.2.2.2.1 hp7]
                · simp only [beq_self_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
              have hz7_nn : 0 ≤ zOf (0, 1) / u := by
                have := (hnodes (0, 1) h01_mem).1.1
                have hu01 : 0 ≤ u * qVal (vNode (0, 1)) :=
                  mul_nonneg hu_pos.le (by norm_num [vNode, qVal])
                exact div_nonneg (by linarith) hu_pos.le
              have hev7 : evalTerm env ([(nodeIdx (0, 1),
                  if pr == pOf (0, 1) then (4, 1) else (6, 1))], (0, 1)) =
                  (if pr == pOf (0, 1) then (4 : ℚ) else 6) * (zOf (0, 1) / u) := by
                simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero, henv_node (0, 1) h01_mem]
                split_ifs <;> simp [qVal]
              rw [hev7]
              have hmul := mul_le_mul hg7 h7.2.2.2.2.2 hz7_nn (by positivity)
              exact le_trans hmul (le_trans (le_max_right _ _) (le_max_right _ _))
          have hv00 : qVal (vNode (0, 0)) = 1 := by simp [vNode, qVal]
          rw [hv00] at ht_res
          have hhi_le : nVal pw.hiLo ≤ evalTerm env w.2.2.1 := hpw_b.2.2.2.2.2.2.1
          rcases ht_res with h1 | h2 <;> linarith
    | cons ij rest ih =>
      intro st hsub hnd hpair hst hstG hfast_cons
      have hij_full : ij ∈ fullOrder := hsub ij List.mem_cons_self
      have hij_all : ij ∈ allNodes := by
        have := (Bool.and_eq_true _ _ |>.mp
          (List.all_eq_true.mp fullOrder_sub_allNodes ij hij_full)).1
        simpa using this
      have hrest_sub : ∀ a ∈ rest, a ∈ fullOrder := fun a ha => hsub a (List.mem_cons_of_mem _ ha)
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hij_not_rest : ij ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_pair : rest.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) :=
        (List.pairwise_cons.mp hpair).2
      have hij_c := hnode_chk ij hij_all
      have hij_n := hnodes ij hij_full
      set vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
      set baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
      have hvn_pos : 0 < vn.2 := by positivity
      have hbaseVn_pos : 0 < baseVn.2 := by positivity
      have hvn_val : nVal vn = qVal (vNode ij) := by simp [nVal, vn, vNode, qVal]
      have hbaseVn_val : nVal baseVn = 3 / 4 * qVal (vNode ij) := by
        simp [nVal, baseVn, vNode, qVal]; ring
      have hzu_base : nVal baseVn ≤ zOf ij / u := by
        rw [hbaseVn_val, le_div_iff₀ hu_pos]
        linarith [hij_n.1.1]
      have hzu_vn : zOf ij / u ≤ nVal vn := by
        rw [hvn_val, div_le_iff₀ hu_pos]
        linarith [hij_n.1.2]
      have hst_upd : ∀ (f t : Bool) (zlo zhi : NRat),
          0 < zlo.2 → 0 < zhi.2 →
          (pOf ij = false → f = true) → (pOf ij = true → t = true) →
          nVal zlo ≤ zOf ij / u → zOf ij / u ≤ nVal zhi →
          ∀ a ∈ fullOrder, a ∉ rest →
            match ((nodeIdx ij, (f, t, zlo, zhi)) :: st).find?
                (fun (k, _) => k == nodeIdx a) with
            | none => False
            | some (_, f', t', zlo', zhi') =>
              0 < zlo'.2 ∧ 0 < zhi'.2 ∧
              (pOf a = false → f' = true) ∧ (pOf a = true → t' = true) ∧
              nVal zlo' ≤ zOf a / u ∧ zOf a / u ≤ nVal zhi' := by
        intro f t zlo zhi hlo_p hhi_p hf_p ht_p hlo_le hhi_le a ha_full ha_not_rest
        by_cases ha_eq : a = ij
        · subst ha_eq
          simp [List.find?]
          exact ⟨hlo_p, hhi_p, hf_p, ht_p, hlo_le, hhi_le⟩
        · have ha_not_cons : a ∉ ij :: rest := by
            intro hm; rcases List.mem_cons.mp hm with rfl | hrm <;> contradiction
          have ha_all : a ∈ allNodes := by
            have := (Bool.and_eq_true _ _ |>.mp
              (List.all_eq_true.mp fullOrder_sub_allNodes a ha_full)).1
            simpa using this
          have hne_idx : nodeIdx ij ≠ nodeIdx a := by
            intro heq
            have h1 := List.all_eq_true.mp
              (List.all_eq_true.mp allNodes_nodeIdx_inj ij hij_all) a ha_all
            simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
            exact ha_eq h1.symm
          have hbeq_f : (nodeIdx ij == nodeIdx a) = false := beq_false_of_ne hne_idx
          simp only [List.find?, hbeq_f]
          exact hst a ha_full ha_not_cons
      have hstG_upd : ∀ (f t : Bool) (zlo zhi : NRat),
          GoodLo (zOf ij / u) (nVal zlo) →
          ∀ a ∈ fullOrder, a ∉ rest →
            match ((nodeIdx ij, (f, t, zlo, zhi)) :: st).find?
                (fun (k, _) => k == nodeIdx a) with
            | none => True
            | some (_, _, _, zlo', _) => GoodLo (zOf a / u) (nVal zlo') := by
        intro f t zlo zhi hgood a ha_full ha_not_rest
        by_cases ha_eq : a = ij
        · subst ha_eq; simp [List.find?]; exact hgood
        · have ha_not_cons : a ∉ ij :: rest := by
            intro hm; rcases List.mem_cons.mp hm with rfl | hrm <;> contradiction
          have ha_all : a ∈ allNodes := by
            have := (Bool.and_eq_true _ _ |>.mp
              (List.all_eq_true.mp fullOrder_sub_allNodes a ha_full)).1
            simpa using this
          have hne_idx : nodeIdx ij ≠ nodeIdx a := by
            intro heq
            have h1 := List.all_eq_true.mp
              (List.all_eq_true.mp allNodes_nodeIdx_inj ij hij_all) a ha_all
            simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
            exact ha_eq h1.symm
          have hbeq_f : (nodeIdx ij == nodeIdx a) = false := beq_false_of_ne hne_idx
          simp only [List.find?, hbeq_f]
          exact hstG a ha_full ha_not_cons
      have hwin_ex : ∀ p : Bool, ∃ w ∈ windowExprs ij p epsRoot info4 info3 xl xr yl yr,
          (∀ ineq ∈ w.1, evalIneq env ineq) ∧
          (pOf ij = p →
            (∀ t ∈ w.2.1, evalTerm env t ≤ zOf ij / u) ∧
            (if w.2.2.2 then zOf ij / u < evalTerm env w.2.2.1
             else zOf ij / u ≤ evalTerm env w.2.2.1)) ∧
          (ij.1 + ij.2 < 5 →
            Erdos1062Lower.tryParity (if ij.1 == 0 then epsRoot else true) (u * qVal (vNode ij))
              (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
              (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1)) p = none →
            ∃ t ∈ lowerTermsFor ij p (pOf (ij.1 + 1, ij.2)) (pOf (ij.1, ij.2 + 1)) w.2.1,
              (∀ env' : Nat → ℚ, env' 0 = (4 ^ k4 : ℚ) / u → env' 1 = (3 ^ k3 : ℚ) / u →
                env' (nodeIdx (ij.1 + 1, ij.2)) = zOf (ij.1 + 1, ij.2) / u →
                env' (nodeIdx (ij.1, ij.2 + 1)) = zOf (ij.1, ij.2 + 1) / u →
                qVal (vNode ij) < evalTerm env' t ∨
                evalTerm env' w.2.2.1 ≤ evalTerm env' t)) := by
        intro p
        have hws := windowExprs_sound (ij := ij) (p := p) (epsRoot := epsRoot)
          (info4 := info4) (info3 := info3) (xl := xl) (xr := xr) (yl := yl) (yr := yr)
          hij_c.1 hu_pos hij_c.2.1 ⟨hxl_p.1, hxl_p.2⟩ ⟨hxr_p.1, hxr_p.2⟩
          ⟨hyl_p.1, hyl_p.2⟩ ⟨hyr_p.1, hyr_p.2⟩ hx_lo hx_hi hy_lo hy_hi henv0 henv1
          hij_c.2.2.1 hij_c.2.2.2
        by_cases hp : pOf ij = p
        · rcases hws.2.1 (zOf ij) hij_n.1.1 hij_n.1.2 (hp ▸ hij_n.2.1) with
            ⟨w, hw_mem, hw_iq, hw_lo, hw_hi⟩
          have hst_w : w.2.2.2 = true :=
            (windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem).2.2.2
          refine ⟨w, hw_mem, hw_iq, fun _ => ⟨hw_lo, by rw [hst_w, ite_eq_left rfl]; exact hw_hi⟩,
            fun _ htry => ?_⟩
          rcases hws.2.2 w hw_mem hw_iq (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
            (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1)) htry with ⟨t, ht_mem, ht_prop⟩
          exact ⟨t, ht_mem, fun env' h0 h1 h5' h7' =>
            ht_prop env' (h0.trans henv0.symm) (h1.trans henv1.symm) h5' h7'⟩
        · rcases hws.1 with ⟨w, hw_mem, hw_iq⟩
          refine ⟨w, hw_mem, hw_iq, fun h => absurd h hp, fun _ htry => ?_⟩
          rcases hws.2.2 w hw_mem hw_iq (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
            (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1)) htry with ⟨t, ht_mem, ht_prop⟩
          exact ⟨t, ht_mem, fun env' h0 h1 h5' h7' =>
            ht_prop env' (h0.trans henv0.symm) (h1.trans henv1.symm) h5' h7'⟩
      by_cases hsum5 : ij.1 + ij.2 = 5
      · simp only [fastRefuteProp, hsum5, beq_self_eq_true, ↓reduceIte] at hfast_cons
        have hleaf_res : ∀ p : Bool,
            let res := (listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []).foldl
              (fun (ok, zlo, zhi) pw =>
                let loMin := nMax baseVn pw.loMin
                let hiB := nMin vn pw.hiHi
                if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
                else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
            0 < res.2.1.2 ∧ 0 < res.2.2.2 ∧
            (pOf ij = p →
              res.1 = true ∧ nVal res.2.1 ≤ zOf ij / u ∧ zOf ij / u ≤ nVal res.2.2 ∧
              GoodLo (zOf ij / u) (nVal res.2.1)) := by
          intro p
          set ws := listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
          have hws_eq : ws = (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map
              (precomputeWin xl xr yl yr) := hwinMap_get ij hij_all p
          have hpos : ∀ pw ∈ ws, 0 < (nMax baseVn pw.loMin).2 ∧ 0 < (nMin vn pw.hiHi).2 := by
            intro pw hpw
            rw [hws_eq, List.mem_map] at hpw
            rcases hpw with ⟨w, hw_mem, rfl⟩
            have hv := windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem
            have hb := preWin_pos_bounds (precomputeWin xl xr yl yr w) xl xr yl yr env hv rfl
              ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
              ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
            exact ⟨nMax_pos hbaseVn_pos hb.1, nMin_pos hvn_pos hb.2.2.2.1⟩
          have hspec := evalP_foldl_spec ws (fun pw => nMax baseVn pw.loMin)
            (fun pw => nMin vn pw.hiHi)
            (fun pw => if pw.hiStrict then nLe (nMin vn pw.hiHi) (nMax baseVn pw.loMin)
                       else nLt (nMin vn pw.hiHi) (nMax baseVn pw.loMin))
            hpos (zOf ij / u) (false, vn, (0, 1)) hvn_pos (by norm_num)
          refine ⟨hspec.1, hspec.2.1, fun hp => ?_⟩
          rcases hwin_ex p with ⟨w, hw_mem, _, hw_b, _⟩
          have hwb := hw_b hp
          set pw := precomputeWin xl xr yl yr w
          have hpw_mem : pw ∈ ws := by rw [hws_eq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
          have hv := windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem
          have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
            ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
            ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
          have hzu_nn : 0 ≤ zOf ij / u := le_trans (nVal_nonneg _) hzu_base
          have hlo_lt_z : nVal pw.loMin < zOf ij / u :=
            preWin_loMin_lt pw xl xr yl yr env rfl
              (windowExprs_loTerms_strict ij p epsRoot info4 info3 xl xr yl yr w hw_mem)
              ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩ hx_lo hy_lo (zOf ij / u)
              (lt_of_lt_of_le (by rw [hbaseVn_val, vNode_val]; positivity) hzu_base) hwb.1
          have hlo_le : nVal (nMax baseVn pw.loMin) ≤ zOf ij / u := by
            rw [nMax_val hbaseVn_pos hb.1]
            exact max_le hzu_base hlo_lt_z.le
          have hhi_le : zOf ij / u ≤ nVal (nMin vn pw.hiHi) := by
            rw [nMin_val hvn_pos hb.2.2.2.1]
            have hst_w : w.2.2.2 = true := hv.2.2.2
            have hlt_w := hwb.2
            rw [hst_w, ite_eq_left rfl] at hlt_w
            exact le_min hzu_vn (le_trans hlt_w.le hb.2.2.2.2.2.2.2)
          have hfc : (if pw.hiStrict then nLe (nMin vn pw.hiHi) (nMax baseVn pw.loMin)
              else nLt (nMin vn pw.hiHi) (nMax baseVn pw.loMin)) = false := by
            have hst_pw : pw.hiStrict = true := hv.2.2.2
            rw [hst_pw, ite_eq_left rfl]
            have hbase_lt_vn : nVal baseVn < nVal vn := by
              rw [hbaseVn_val, hvn_val]
              have hv_pos : 0 < qVal (vNode ij) := by rw [vNode_val]; positivity
              linarith
            have hlt_vn : nVal (nMax baseVn pw.loMin) < nVal vn := by
              rw [nMax_val hbaseVn_pos hb.1]
              exact max_lt hbase_lt_vn (lt_of_lt_of_le hlo_lt_z hzu_vn)
            have hlt_hi : nVal (nMax baseVn pw.loMin) < nVal pw.hiHi := by
              have hst_w : w.2.2.2 = true := hv.2.2.2
              have hlt_w := hwb.2
              rw [hst_w, ite_eq_left rfl] at hlt_w
              have hzu_hi : zOf ij / u < nVal pw.hiHi :=
                lt_of_lt_of_le hlt_w hb.2.2.2.2.2.2.2
              exact lt_of_le_of_lt hlo_le hzu_hi
            have hlt_min : nVal (nMax baseVn pw.loMin) < nVal (nMin vn pw.hiHi) := by
              rw [nMin_val hvn_pos hb.2.2.2.1]; exact lt_min hlt_vn hlt_hi
            by_contra hneg
            simp only [Bool.not_eq_false] at hneg
            have := (nLe_iff (nMin_pos hvn_pos hb.2.2.2.1) (nMax_pos hbaseVn_pos hb.1)).mp hneg
            linarith
          have hres := hspec.2.2.2.2.2 pw hpw_mem hfc hlo_le hhi_le
          have hlo_bound := evalP_foldl_lo_le ws (fun pw => nMax baseVn pw.loMin)
            (fun pw => nMin vn pw.hiHi)
            (fun pw => if pw.hiStrict then nLe (nMin vn pw.hiHi) (nMax baseVn pw.loMin)
                       else nLt (nMin vn pw.hiHi) (nMax baseVn pw.loMin))
            hpos (false, vn, (0, 1)) hvn_pos (by norm_num) pw hpw_mem hfc
          have hlo_good : GoodLo (zOf ij / u) (nVal (nMax baseVn pw.loMin)) := by
            rw [nMax_val hbaseVn_pos hb.1]
            exact goodLo_max (goodLo_baseVn ij _) (Or.inl hlo_lt_z)
          exact ⟨hres.1, hres.2.1, hres.2.2, goodLo_of_le hlo_bound hlo_le hlo_good⟩
        have hF := hleaf_res false
        have hT := hleaf_res true
        set resF := (listGetD winMap (2 * (nodeIdx ij - 2) + if false then 1 else 0) []).foldl
          (fun (ok, zlo, zhi) pw =>
            let loMin := nMax baseVn pw.loMin
            let hiB := nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
            else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
        set resT := (listGetD winMap (2 * (nodeIdx ij - 2) + if true then 1 else 0) []).foldl
          (fun (ok, zlo, zhi) pw =>
            let loMin := nMax baseVn pw.loMin
            let hiB := nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
            else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
        have hm := merge_resF_resT hF hT
        change (if !resF.1 && !resT.1 then true else _) = true at hfast_cons
        rw [hm.1, ite_eq_right (by decide)] at hfast_cons
        exact ih ((nodeIdx ij, (resF.1, resT.1,
            if resF.1 && resT.1 then nMin resF.2.1 resT.2.1
            else if resF.1 then resF.2.1 else resT.2.1,
            if resF.1 && resT.1 then nMax resF.2.2 resT.2.2
            else if resF.1 then resF.2.2 else resT.2.2)) :: st) hrest_sub hrest_nd hrest_pair
          (hst_upd resF.1 resT.1 _ _ hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
            hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1)
          (hstG_upd resF.1 resT.1 _ _ hm.2.2.2.2.2.2.2) hfast_cons
      · have hsum_lt : ij.1 + ij.2 < 5 := by
          have := (Bool.and_eq_true _ _ |>.mp
            (List.all_eq_true.mp fullOrder_sum_range ij hij_full)).2
          simp only [decide_eq_true_eq] at this; omega
        have hch_mem := List.all_eq_true.mp fullOrder_children ij hij_full
        simp only [hsum_lt, ↓reduceIte, Bool.and_eq_true] at hch_mem
        have hc5_full : (ij.1 + 1, ij.2) ∈ fullOrder := by simpa using hch_mem.1
        have hc7_full : (ij.1, ij.2 + 1) ∈ fullOrder := by simpa using hch_mem.2
        have hc5_not : (ij.1 + 1, ij.2) ∉ ij :: rest := by
          intro hm
          rcases List.mem_cons.mp hm with heq | hrm
          · have := congrArg Prod.fst heq; dsimp at this; omega
          · have := (List.pairwise_cons.mp hpair).1 (ij.1 + 1, ij.2) hrm
            omega
        have hc7_not : (ij.1, ij.2 + 1) ∉ ij :: rest := by
          intro hm
          rcases List.mem_cons.mp hm with heq | hrm
          · have := congrArg Prod.snd heq; dsimp at this; omega
          · have := (List.pairwise_cons.mp hpair).1 (ij.1, ij.2 + 1) hrm
            omega
        have h5 := hst (ij.1 + 1, ij.2) hc5_full hc5_not
        have h7 := hst (ij.1, ij.2 + 1) hc7_full hc7_not
        have h5G := hstG (ij.1 + 1, ij.2) hc5_full hc5_not
        have h7G := hstG (ij.1, ij.2 + 1) hc7_full hc7_not
        have h5_ch := hij_n.2.2.1 hsum_lt |>.1
        have h7_ch := hij_n.2.2.1 hsum_lt |>.2
        simp only [fastRefuteProp, show (ij.1 + ij.2 == 5) = false by
          simp [beq_false_of_ne hsum5], Bool.false_eq_true, ↓reduceIte] at hfast_cons
        dsimp only at hfast_cons h5 h7 h5G h7G
        cases hf5 : st.find? (fun (k, _) => k == nodeIdx (ij.1 + 1, ij.2)) with
        | none => rw [hf5] at h5; exact h5
        | some e5 =>
          rcases e5 with ⟨_, f5, t5, z5l, z5h⟩
          rw [hf5] at h5 h5G
          cases hf7 : st.find? (fun (k, _) => k == nodeIdx (ij.1, ij.2 + 1)) with
          | none => rw [hf7] at h7; exact h7
          | some e7 =>
            rcases e7 with ⟨_, f7, t7, z7l, z7h⟩
            rw [hf7] at h7 h7G
            rw [hf5, hf7] at hfast_cons
            dsimp only at hfast_cons
            set i4 := listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩
            set pPref := i4.p4
            set wsPref := listGetD winMap (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []
            have hwsPref_eq : wsPref = (windowExprs ij pPref epsRoot info4 info3 xl xr yl yr).map
                (precomputeWin xl xr yl yr) := hwinMap_get ij hij_all pPref
            have hgnx_b : ∀ (p : Bool),
                let gn5 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                let gx5 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                let gn7 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                let gx7 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                (gn5 : ℚ) * nVal z5l ≤ (if p == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
                  (zOf (ij.1 + 1, ij.2) / u) ∧
                (if p == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
                  (zOf (ij.1 + 1, ij.2) / u) ≤ (gx5 : ℚ) * nVal z5h ∧
                (gn7 : ℚ) * nVal z7l ≤ (if p == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
                  (zOf (ij.1, ij.2 + 1) / u) ∧
                (if p == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
                  (zOf (ij.1, ij.2 + 1) / u) ≤ (gx7 : ℚ) * nVal z7h := by
              intro p
              have hz5_nn : 0 ≤ zOf (ij.1 + 1, ij.2) / u :=
                le_trans (nVal_nonneg _) h5.2.2.2.2.1
              have hz7_nn : 0 ≤ zOf (ij.1, ij.2 + 1) / u :=
                le_trans (nVal_nonneg _) h7.2.2.2.2.1
              have hgn5 : ((if p then (if t5 then 4 else 6)
                  else (if f5 then 4 else 6) : Nat) : ℚ) ≤
                  (if p == pOf (ij.1 + 1, ij.2) then 4 else 6) := by
                cases hp5 : pOf (ij.1 + 1, ij.2) <;> cases p
                · simp [h5.2.2.1 hp5]
                · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp [h5.2.2.2.1 hp5]
              have hgx5 : (if p == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) ≤
                  ((if p then (if f5 then 6 else 4) else (if t5 then 6 else 4) : Nat) : ℚ) := by
                cases hp5 : pOf (ij.1 + 1, ij.2) <;> cases p
                · simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp [h5.2.2.1 hp5]
                · simp [h5.2.2.2.1 hp5]
                · simp only [beq_self_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
              have hgn7 : ((if p then (if t7 then 4 else 6)
                  else (if f7 then 4 else 6) : Nat) : ℚ) ≤
                  (if p == pOf (ij.1, ij.2 + 1) then 4 else 6) := by
                cases hp7 : pOf (ij.1, ij.2 + 1) <;> cases p
                · simp [h7.2.2.1 hp7]
                · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp [h7.2.2.2.1 hp7]
              have hgx7 : (if p == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) ≤
                  ((if p then (if f7 then 6 else 4) else (if t7 then 6 else 4) : Nat) : ℚ) := by
                cases hp7 : pOf (ij.1, ij.2 + 1) <;> cases p
                · simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
                · simp [h7.2.2.1 hp7]
                · simp [h7.2.2.2.1 hp7]
                · simp only [beq_self_eq_true, ↓reduceIte]
                  split_ifs <;> norm_num
              refine ⟨mul_le_mul hgn5 h5.2.2.2.2.1 (nVal_nonneg _) (by positivity),
                mul_le_mul hgx5 h5.2.2.2.2.2 hz5_nn (by positivity),
                mul_le_mul hgn7 h7.2.2.2.2.1 (nVal_nonneg _) (by positivity),
                mul_le_mul hgx7 h7.2.2.2.2.2 hz7_nn (by positivity)⟩
            have hlb_ub_pos : ∀ (p : Bool) (pw : PreWin),
                pw ∈ listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] →
                let gn5 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                let gx5 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                let gn7 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                let gx7 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                let lb := nMax (nMax baseVn pw.loMin)
                  (nMax (gn5 * z5l.1, z5l.2) (gn7 * z7l.1, z7l.2))
                let ub := nMax (nMax baseVn pw.loMax)
                  (nMax (gx5 * z5h.1, z5h.2) (gx7 * z7h.1, z7h.2))
                0 < lb.2 ∧ 0 < ub.2 ∧ 0 < (nMin vn (nMin pw.hiHi ub)).2 ∧
                0 < (nMin (nMin vn pw.hiHi) ub).2 := by
              intro p pw hpw
              have hweq := hwinMap_get ij hij_all p
              rw [hweq, List.mem_map] at hpw
              rcases hpw with ⟨w, hw_mem, rfl⟩
              have hv := windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem
              have hb := preWin_pos_bounds (precomputeWin xl xr yl yr w) xl xr yl yr env hv rfl
                ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
              dsimp only
              exact ⟨nMax_pos (nMax_pos hbaseVn_pos hb.1) (nMax_pos h5.1 h7.1),
                nMax_pos (nMax_pos hbaseVn_pos hb.2.1) (nMax_pos h5.2.1 h7.2.1),
                nMin_pos hvn_pos (nMin_pos hb.2.2.2.1
                  (nMax_pos (nMax_pos hbaseVn_pos hb.2.1) (nMax_pos h5.2.1 h7.2.1))),
                nMin_pos (nMin_pos hvn_pos hb.2.2.2.1)
                  (nMax_pos (nMax_pos hbaseVn_pos hb.2.1) (nMax_pos h5.2.1 h7.2.1))⟩
            have hzu_le_ub : ∀ (p : Bool) (hp : pOf ij = p)
                (w : List Ineq × List Term × Term × Bool),
                w ∈ windowExprs ij p epsRoot info4 info3 xl xr yl yr →
                (∀ iq ∈ w.1, evalIneq env iq) →
                (∀ t ∈ w.2.1, evalTerm env t ≤ zOf ij / u) →
                let gx5 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                let gx7 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                zOf ij / u ≤ nVal (nMax (nMax baseVn (precomputeWin xl xr yl yr w).loMax)
                  (nMax (gx5 * z5h.1, z5h.2) (gx7 * z7h.1, z7h.2))) := by
              intro p hp w hw_mem hw_iq hw_lo
              set pw := precomputeWin xl xr yl yr w
              have hv := windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem
              have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
                ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
              have hweq := hwinMap_get ij hij_all p
              have hpw_mem :
                  pw ∈ listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] := by
                rw [hweq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
              have hubp := (hlb_ub_pos p pw hpw_mem).2.1
              dsimp only
              rw [nMax_val (nMax_pos hbaseVn_pos hb.2.1) (nMax_scale_pos h5.2.1 h7.2.1),
                nMax_val hbaseVn_pos hb.2.1, nMax_scale_val h5.2.1 h7.2.1]
              rcases hij_n.2.2.2.2 hsum_lt with ⟨lam, mu, hls, hlam_z, hz_mu, hz_eq⟩
              rw [hp] at hls hz_eq
              have hlam_le := windowExprs_lam_le hij_c.1 hu_pos hij_c.2.1
                hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi henv0 henv1
                hij_c.2.2.1 hij_c.2.2.2 w hw_mem hw_iq hij_n.1 hw_lo hls hlam_z hz_mu
                (nVal pw.loMax) hb.2.2.2.2.2.1
              rw [hz_eq, max_div_of_nonneg hu_pos.le, max_div_of_nonneg hu_pos.le,
                max_div_of_nonneg hu_pos.le]
              have hgnx := hgnx_b p
              have hbase_eq : u * qVal (vNode ij) * (3 / 4) / u = nVal baseVn := by
                rw [hbaseVn_val]; field_simp
              have h34_eq : 3 / 4 * (u * qVal (vNode ij)) / u = nVal baseVn := by
                rw [hbaseVn_val]; field_simp
              rw [h34_eq]
              refine max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                (max_le (le_trans hlam_le ?_) (max_le ?_ ?_))
              · rw [← hbaseVn_val]; exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                  (le_trans (le_max_right _ _) (le_max_left _ _))
              · rw [mul_div_assoc]
                exact le_trans hgnx.2.1 (le_trans (le_max_left _ _) (le_max_right _ _))
              · rw [mul_div_assoc]
                exact le_trans hgnx.2.2.2 (le_trans (le_max_right _ _) (le_max_right _ _))
            set g5n : Nat := if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
            set g5x : Nat := if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
            set g7n : Nat := if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
            set g7x : Nat := if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
            set prefRes := wsPref.foldl (fun (aok, zlo, zhi) pw =>
              let lb := nMax (nMax baseVn pw.loMin)
                (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2))
              let ub := nMax (nMax baseVn pw.loMax)
                (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
              let ok1 := nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
              (aok && ok1, nMin zlo lb, nMax zhi (nMin vn (nMin pw.hiHi ub))))
              (!wsPref.isEmpty, vn, (0, 1))
            have hpref_spec := wsPref_foldl_spec wsPref
              (fun pw => nMax (nMax baseVn pw.loMin)
                (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2)))
              (fun pw => nMax (nMax baseVn pw.loMax)
                (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2)))
              (fun pw => nMin vn (nMin pw.hiHi (nMax (nMax baseVn pw.loMax)
                (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2)))))
              (fun pw =>
                let ub := nMax (nMax baseVn pw.loMax)
                  (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
                nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo))
              (fun pw hpw => ⟨(hlb_ub_pos pPref pw hpw).1, (hlb_ub_pos pPref pw hpw).2.2.1⟩)
              (zOf ij / u) (!wsPref.isEmpty, vn, (0, 1)) hvn_pos (by norm_num)
            by_cases hallOk : prefRes.1 = true
            · change (if prefRes.1 then _ else _) = true at hfast_cons
              rw [hallOk, ite_eq_left rfl] at hfast_cons
              have hpref_all := hpref_spec.2.2.1 hallOk
              have hp_eq_pref : pOf ij = pPref := by
                by_contra hne
                have htry := hij_n.2.2.2.1 hsum_lt hne
                rcases hwin_ex pPref with ⟨w, hw_mem, _, _, hfail⟩
                rcases hfail hsum_lt htry with ⟨t, ht_mem, ht_res⟩
                set pw := precomputeWin xl xr yl yr w
                have hpw_mem : pw ∈ wsPref := by
                  rw [hwsPref_eq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
                have hv := windowExprs_valid ij pPref epsRoot info4 info3 xl xr yl yr w hw_mem
                have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
                  ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                  ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
                have hok1 := hpref_all.2 pw hpw_mem
                dsimp only at hok1
                simp only [Bool.and_eq_true] at hok1
                set ub := nMax (nMax baseVn pw.loMax)
                  (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
                have hub_pos := (hlb_ub_pos pPref pw hpw_mem).2.1
                have hub_le_vn : nVal ub ≤ nVal vn := (nLe_iff hub_pos hvn_pos).mp hok1.1
                have hub_lt_hi : nVal ub < nVal pw.hiLo := by
                  have hst_pw : pw.hiStrict = true := hv.2.2.2
                  rw [hst_pw, ite_eq_left rfl] at hok1
                  exact (nLt_iff hub_pos hb.2.2.1).mp hok1.2
                have ht_le_ub : evalTerm env t ≤ nVal ub := by
                  have hub_max : nVal ub = max (max (nVal baseVn) (nVal pw.loMax))
                      (max ((g5x : ℚ) * nVal z5h) ((g7x : ℚ) * nVal z7h)) := by
                    dsimp only [ub]
                    rw [nMax_val (nMax_pos hbaseVn_pos hb.2.1) (nMax_scale_pos h5.2.1 h7.2.1),
                      nMax_val hbaseVn_pos hb.2.1, nMax_scale_val h5.2.1 h7.2.1]
                  rw [hub_max]
                  simp only [lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil,
                    or_false] at ht_mem
                  rcases ht_mem with (rfl | hlo) | rfl | rfl
                  · have : evalTerm env ([], qMul (3, 4) (vNode ij)) = nVal baseVn := by
                      rw [hbaseVn_val]; simp [evalTerm, qMul, qVal, vNode]; ring
                    rw [this]; exact le_trans (le_max_left _ _) (le_max_left _ _)
                  · exact le_trans (hb.2.2.2.2.2.1 t hlo)
                      (le_trans (le_max_right _ _) (le_max_left _ _))
                  · have hev5 : evalTerm env ([(nodeIdx (ij.1 + 1, ij.2),
                        if pPref == pOf (ij.1 + 1, ij.2) then (4, 1) else (6, 1))], (0, 1)) =
                        (if pPref == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
                          (zOf (ij.1 + 1, ij.2) / u) := by
                      simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons,
                        List.sum_nil, add_zero, henv_node (ij.1 + 1, ij.2) hc5_full]
                      split_ifs <;> simp [qVal]
                    rw [hev5]
                    exact le_trans (hgnx_b pPref).2.1
                      (le_trans (le_max_left _ _) (le_max_right _ _))
                  · have hev7 : evalTerm env ([(nodeIdx (ij.1, ij.2 + 1),
                        if pPref == pOf (ij.1, ij.2 + 1) then (4, 1) else (6, 1))], (0, 1)) =
                        (if pPref == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
                          (zOf (ij.1, ij.2 + 1) / u) := by
                      simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons,
                        List.sum_nil, add_zero, henv_node (ij.1, ij.2 + 1) hc7_full]
                      split_ifs <;> simp [qVal]
                    rw [hev7]
                    exact le_trans (hgnx_b pPref).2.2.2
                      (le_trans (le_max_right _ _) (le_max_right _ _))
                have ht_res' := ht_res env henv0 henv1 (henv_node _ hc5_full) (henv_node _ hc7_full)
                rw [← hvn_val] at ht_res'
                rcases ht_res' with hlt_v | hge_hi
                · linarith
                · have := hb.2.2.2.2.2.2.1
                  change nVal pw.hiLo ≤ evalTerm env w.2.2.1 at this
                  linarith
              rcases hwin_ex pPref with ⟨w, hw_mem, hw_iq, hw_b, _⟩
              have hwb := hw_b hp_eq_pref
              set pw := precomputeWin xl xr yl yr w
              have hpw_mem : pw ∈ wsPref := by
                rw [hwsPref_eq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
              have hv := windowExprs_valid ij pPref epsRoot info4 info3 xl xr yl yr w hw_mem
              have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
                ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
              have hzu_nn : 0 ≤ zOf ij / u := le_trans (nVal_nonneg _) hzu_base
              have hgnx := hgnx_b pPref
              have hlb_le : nVal (nMax (nMax baseVn pw.loMin)
                  (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2))) ≤ zOf ij / u := by
                rw [nMax_val (nMax_pos hbaseVn_pos hb.1) (nMax_scale_pos h5.1 h7.1),
                  nMax_val hbaseVn_pos hb.1, nMax_scale_val h5.1 h7.1]
                refine max_le (max_le hzu_base (hb.2.2.2.2.1 _ hzu_nn hwb.1)) (max_le ?_ ?_)
                · have h5d := div_le_div_of_nonneg_right (hp_eq_pref ▸ h5_ch) hu_pos.le
                  rw [mul_div_assoc] at h5d
                  exact le_trans hgnx.1 h5d
                · have h7d := div_le_div_of_nonneg_right (hp_eq_pref ▸ h7_ch) hu_pos.le
                  rw [mul_div_assoc] at h7d
                  exact le_trans hgnx.2.2.1 h7d
              have hhi_le : zOf ij / u ≤ nVal (nMin vn (nMin pw.hiHi
                  (nMax (nMax baseVn pw.loMax)
                    (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))))) := by
                have hubp := (hlb_ub_pos pPref pw hpw_mem).2.1
                rw [nMin_val hvn_pos (nMin_pos hb.2.2.2.1 hubp), nMin_val hb.2.2.2.1 hubp]
                have hst_w : w.2.2.2 = true := hv.2.2.2
                have hlt_w := hwb.2
                rw [hst_w, ite_eq_left rfl] at hlt_w
                have hzu_hi : zOf ij / u ≤ nVal pw.hiHi := le_trans hlt_w.le hb.2.2.2.2.2.2.2
                have hzu_ub : zOf ij / u ≤ nVal (nMax (nMax baseVn pw.loMax)
                    (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))) :=
                  hzu_le_ub pPref hp_eq_pref w hw_mem hw_iq hwb.1
                exact le_min hzu_vn (le_min hzu_hi hzu_ub)
              have hz_b := hpref_spec.2.2.2.2.2 pw hpw_mem hlb_le hhi_le
              have hpref_lo := wsPref_foldl_lo_le wsPref
                (fun pw => nMax (nMax baseVn pw.loMin)
                  (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2)))
                (fun pw => nMax (nMax baseVn pw.loMax)
                  (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2)))
                (fun pw => nMin vn (nMin pw.hiHi (nMax (nMax baseVn pw.loMax)
                  (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2)))))
                (fun pw =>
                  let ub := nMax (nMax baseVn pw.loMax)
                    (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
                  nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo))
                (fun pw hpw => ⟨(hlb_ub_pos pPref pw hpw).1, (hlb_ub_pos pPref pw hpw).2.2.1⟩)
                (!wsPref.isEmpty, vn, (0, 1)) hvn_pos (by norm_num) pw hpw_mem
              have hlb_good : GoodLo (zOf ij / u)
                  (nVal (nMax (nMax baseVn pw.loMin)
                    (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2)))) := by
                rw [nMax_val (nMax_pos hbaseVn_pos hb.1) (nMax_scale_pos h5.1 h7.1),
                  nMax_val hbaseVn_pos hb.1, nMax_scale_val h5.1 h7.1]
                have hlo_lt_z : nVal pw.loMin < zOf ij / u :=
                  preWin_loMin_lt pw xl xr yl yr env rfl
                    (windowExprs_loTerms_strict ij pPref epsRoot info4 info3 xl xr yl yr w hw_mem)
                    ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩ hx_lo hy_lo (zOf ij / u)
                    (lt_of_lt_of_le (by rw [hbaseVn_val, vNode_val]; positivity) hzu_base) hwb.1
                have hg5_pos : 0 < g5n := by dsimp [g5n]; split_ifs <;> norm_num
                have hg7_pos : 0 < g7n := by dsimp [g7n]; split_ifs <;> norm_num
                have hz5_nn : 0 ≤ zOf (ij.1 + 1, ij.2) / u :=
                  le_trans (nVal_nonneg _) h5.2.2.2.2.1
                have hz7_nn : 0 ≤ zOf (ij.1, ij.2 + 1) / u :=
                  le_trans (nVal_nonneg _) h7.2.2.2.2.1
                have hgn5_le : (g5n : ℚ) ≤ if pPref == pOf (ij.1 + 1, ij.2) then 4 else 6 := by
                  dsimp [g5n]
                  cases hp5 : pOf (ij.1 + 1, ij.2) <;> cases pPref
                  · simp [h5.2.2.1 hp5]
                  · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> norm_num
                  · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> norm_num
                  · simp [h5.2.2.2.1 hp5]
                have hgn7_le : (g7n : ℚ) ≤ if pPref == pOf (ij.1, ij.2 + 1) then 4 else 6 := by
                  dsimp [g7n]
                  cases hp7 : pOf (ij.1, ij.2 + 1) <;> cases pPref
                  · simp [h7.2.2.1 hp7]
                  · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> norm_num
                  · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> norm_num
                  · simp [h7.2.2.2.1 hp7]
                have h5_ch' : (g5n : ℚ) * (zOf (ij.1 + 1, ij.2) / u) ≤ zOf ij / u := by
                  have h5d := div_le_div_of_nonneg_right (hp_eq_pref ▸ h5_ch) hu_pos.le
                  rw [mul_div_assoc] at h5d
                  exact le_trans (mul_le_mul_of_nonneg_right hgn5_le hz5_nn) h5d
                have h7_ch' : (g7n : ℚ) * (zOf (ij.1, ij.2 + 1) / u) ≤ zOf ij / u := by
                  have h7d := div_le_div_of_nonneg_right (hp_eq_pref ▸ h7_ch) hu_pos.le
                  rw [mul_div_assoc] at h7d
                  exact le_trans (mul_le_mul_of_nonneg_right hgn7_le hz7_nn) h7d
                exact goodLo_max (goodLo_max (goodLo_baseVn ij _) (Or.inl hlo_lt_z))
                  (goodLo_max (goodLo_mul_nat hg5_pos h5G h5_ch')
                    (goodLo_mul_nat hg7_pos h7G h7_ch'))
              have hpref_good : GoodLo (zOf ij / u) (nVal prefRes.2.1) :=
                goodLo_of_le hpref_lo hlb_le hlb_good
              have hf_p : pOf ij = false → (if pPref then false else true) = true := by
                intro hpf; rw [hp_eq_pref] at hpf; simp [hpf]
              have ht_p : pOf ij = true → (if pPref then true else false) = true := by
                intro hpt; rw [hp_eq_pref] at hpt; simp [hpt]
              have hite : (if pPref then (false, true, prefRes.2.1, prefRes.2.2)
                  else (true, false, prefRes.2.1, prefRes.2.2)) =
                  (if pPref then false else true, if pPref then true else false,
                    prefRes.2.1, prefRes.2.2) := by cases pPref <;> rfl
              rw [hite] at hfast_cons
              exact ih ((nodeIdx ij, (if pPref then false else true,
                  if pPref then true else false, prefRes.2.1, prefRes.2.2)) :: st)
                hrest_sub hrest_nd hrest_pair
                (hst_upd _ _ prefRes.2.1 prefRes.2.2 hpref_spec.1 hpref_spec.2.1 hf_p ht_p
                  hz_b.1 hz_b.2)
                (hstG_upd _ _ prefRes.2.1 prefRes.2.2 hpref_good) hfast_cons
            · change (if prefRes.1 then _ else _) = true at hfast_cons
              have hallOk_f : prefRes.1 = false := Bool.eq_false_iff.mpr hallOk
              rw [hallOk_f, ite_eq_right (by decide)] at hfast_cons
              have hnode_res : ∀ p : Bool,
                  let g5n2 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                  let g5x2 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                  let g7n2 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                  let g7x2 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                  let res := (listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []).foldl
                    (fun (ok, zlo, zhi) pw =>
                      let lb := nMax (nMax baseVn pw.loMin)
                        (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
                      let ub := nMax (nMax baseVn pw.loMax)
                        (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
                      let hiB := nMin vn pw.hiHi
                      if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
                      else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
                  0 < res.2.1.2 ∧ 0 < res.2.2.2 ∧
                  (pOf ij = p → res.1 = true ∧ nVal res.2.1 ≤ zOf ij / u ∧
                    zOf ij / u ≤ nVal res.2.2 ∧ GoodLo (zOf ij / u) (nVal res.2.1)) := by
                intro p
                set g5n2 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                set g5x2 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                set g7n2 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                set g7x2 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                set ws := listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
                have hws_eq : ws = (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map
                    (precomputeWin xl xr yl yr) := hwinMap_get ij hij_all p
                have hspec := evalP_foldl_spec ws
                  (fun pw => nMax (nMax baseVn pw.loMin)
                    (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2)))
                  (fun pw => nMin (nMin vn pw.hiHi) (nMax (nMax baseVn pw.loMax)
                    (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))))
                  (fun pw =>
                    let lb := nMax (nMax baseVn pw.loMin)
                      (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
                    if pw.hiStrict then nLe (nMin vn pw.hiHi) lb else nLt (nMin vn pw.hiHi) lb)
                  (fun pw hpw => ⟨(hlb_ub_pos p pw hpw).1, (hlb_ub_pos p pw hpw).2.2.2⟩)
                  (zOf ij / u) (false, vn, (0, 1)) hvn_pos (by norm_num)
                refine ⟨hspec.1, hspec.2.1, fun hp => ?_⟩
                rcases hwin_ex p with ⟨w, hw_mem, hw_iq, hw_b, _⟩
                have hwb := hw_b hp
                set pw := precomputeWin xl xr yl yr w
                have hpw_mem : pw ∈ ws := by
                  rw [hws_eq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
                have hv := windowExprs_valid ij p epsRoot info4 info3 xl xr yl yr w hw_mem
                have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
                  ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                  ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
                have hzu_nn : 0 ≤ zOf ij / u := le_trans (nVal_nonneg _) hzu_base
                have hgnx := hgnx_b p
                set lb := nMax (nMax baseVn pw.loMin)
                  (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
                have hlb_p := (hlb_ub_pos p pw hpw_mem).1
                have hlb_le : nVal lb ≤ zOf ij / u := by
                  dsimp only [lb]
                  rw [nMax_val (nMax_pos hbaseVn_pos hb.1) (nMax_scale_pos h5.1 h7.1),
                    nMax_val hbaseVn_pos hb.1, nMax_scale_val h5.1 h7.1]
                  refine max_le (max_le hzu_base (hb.2.2.2.2.1 _ hzu_nn hwb.1)) (max_le ?_ ?_)
                  · have h5d := div_le_div_of_nonneg_right (hp ▸ h5_ch) hu_pos.le
                    rw [mul_div_assoc] at h5d
                    exact le_trans hgnx.1 h5d
                  · have h7d := div_le_div_of_nonneg_right (hp ▸ h7_ch) hu_pos.le
                    rw [mul_div_assoc] at h7d
                    exact le_trans hgnx.2.2.1 h7d
                have hlb_good : GoodLo (zOf ij / u) (nVal lb) := by
                  dsimp only [lb]
                  rw [nMax_val (nMax_pos hbaseVn_pos hb.1) (nMax_scale_pos h5.1 h7.1),
                    nMax_val hbaseVn_pos hb.1, nMax_scale_val h5.1 h7.1]
                  have hlo_lt_z : nVal pw.loMin < zOf ij / u :=
                    preWin_loMin_lt pw xl xr yl yr env rfl
                      (windowExprs_loTerms_strict ij p epsRoot info4 info3 xl xr yl yr w hw_mem)
                      ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩ hx_lo hy_lo (zOf ij / u)
                      (lt_of_lt_of_le (by rw [hbaseVn_val, vNode_val]; positivity) hzu_base) hwb.1
                  have hg5_pos : 0 < g5n2 := by dsimp [g5n2]; split_ifs <;> norm_num
                  have hg7_pos : 0 < g7n2 := by dsimp [g7n2]; split_ifs <;> norm_num
                  have hz5_nn : 0 ≤ zOf (ij.1 + 1, ij.2) / u :=
                    le_trans (nVal_nonneg _) h5.2.2.2.2.1
                  have hz7_nn : 0 ≤ zOf (ij.1, ij.2 + 1) / u :=
                    le_trans (nVal_nonneg _) h7.2.2.2.2.1
                  have hgn5_le : (g5n2 : ℚ) ≤ if p == pOf (ij.1 + 1, ij.2) then 4 else 6 := by
                    dsimp [g5n2]
                    cases hp5 : pOf (ij.1 + 1, ij.2) <;> cases p
                    · simp [h5.2.2.1 hp5]
                    · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                      split_ifs <;> norm_num
                    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      split_ifs <;> norm_num
                    · simp [h5.2.2.2.1 hp5]
                  have hgn7_le : (g7n2 : ℚ) ≤ if p == pOf (ij.1, ij.2 + 1) then 4 else 6 := by
                    dsimp [g7n2]
                    cases hp7 : pOf (ij.1, ij.2 + 1) <;> cases p
                    · simp [h7.2.2.1 hp7]
                    · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
                      split_ifs <;> norm_num
                    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      split_ifs <;> norm_num
                    · simp [h7.2.2.2.1 hp7]
                  have h5_ch' : (g5n2 : ℚ) * (zOf (ij.1 + 1, ij.2) / u) ≤ zOf ij / u := by
                    have h5d := div_le_div_of_nonneg_right (hp ▸ h5_ch) hu_pos.le
                    rw [mul_div_assoc] at h5d
                    exact le_trans (mul_le_mul_of_nonneg_right hgn5_le hz5_nn) h5d
                  have h7_ch' : (g7n2 : ℚ) * (zOf (ij.1, ij.2 + 1) / u) ≤ zOf ij / u := by
                    have h7d := div_le_div_of_nonneg_right (hp ▸ h7_ch) hu_pos.le
                    rw [mul_div_assoc] at h7d
                    exact le_trans (mul_le_mul_of_nonneg_right hgn7_le hz7_nn) h7d
                  exact goodLo_max (goodLo_max (goodLo_baseVn ij _) (Or.inl hlo_lt_z))
                    (goodLo_max (goodLo_mul_nat hg5_pos h5G h5_ch')
                      (goodLo_mul_nat hg7_pos h7G h7_ch'))
                have hst_w : w.2.2.2 = true := hv.2.2.2
                have hlt_w := hwb.2
                rw [hst_w, ite_eq_left rfl] at hlt_w
                have hzu_hi : zOf ij / u < nVal pw.hiHi :=
                  lt_of_lt_of_le hlt_w hb.2.2.2.2.2.2.2
                have hhi_le : zOf ij / u ≤ nVal (nMin (nMin vn pw.hiHi)
                    (nMax (nMax baseVn pw.loMax)
                      (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2)))) := by
                  have hubp := (hlb_ub_pos p pw hpw_mem).2.1
                  rw [nMin_val (nMin_pos hvn_pos hb.2.2.2.1) hubp, nMin_val hvn_pos hb.2.2.2.1]
                  exact le_min (le_min hzu_vn hzu_hi.le) (hzu_le_ub p hp w hw_mem hw_iq hwb.1)
                have hfc : (if pw.hiStrict then nLe (nMin vn pw.hiHi) lb
                    else nLt (nMin vn pw.hiHi) lb) = false := by
                  have hst_pw : pw.hiStrict = true := hv.2.2.2
                  rw [hst_pw, ite_eq_left rfl]
                  have hlt_vn : nVal lb < nVal vn := lt_vn_of_goodLo hlb_le hzu_vn hlb_good
                  have hlt_hi : nVal lb < nVal pw.hiHi := lt_of_le_of_lt hlb_le hzu_hi
                  have hlt_min : nVal lb < nVal (nMin vn pw.hiHi) := by
                    rw [nMin_val hvn_pos hb.2.2.2.1]; exact lt_min hlt_vn hlt_hi
                  by_contra hneg
                  simp only [Bool.not_eq_false] at hneg
                  have := (nLe_iff (nMin_pos hvn_pos hb.2.2.2.1) hlb_p).mp hneg
                  linarith
                have hres := hspec.2.2.2.2.2 pw hpw_mem hfc hlb_le hhi_le
                have hlo_bound := evalP_foldl_lo_le ws
                  (fun pw => nMax (nMax baseVn pw.loMin)
                    (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2)))
                  (fun pw => nMin (nMin vn pw.hiHi) (nMax (nMax baseVn pw.loMax)
                    (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))))
                  (fun pw =>
                    let lb := nMax (nMax baseVn pw.loMin)
                      (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
                    if pw.hiStrict then nLe (nMin vn pw.hiHi) lb else nLt (nMin vn pw.hiHi) lb)
                  (fun pw hpw => ⟨(hlb_ub_pos p pw hpw).1, (hlb_ub_pos p pw hpw).2.2.2⟩)
                  (false, vn, (0, 1)) hvn_pos (by norm_num) pw hpw_mem hfc
                exact ⟨hres.1, hres.2.1, hres.2.2, goodLo_of_le hlo_bound hlb_le hlb_good⟩
              have hF := hnode_res false
              have hT := hnode_res true
              set resF := (listGetD winMap (2 * (nodeIdx ij - 2) + if false then 1 else 0) []).foldl
                (fun (ok, zlo, zhi) pw =>
                  let g5n2 : Nat := if false then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                  let g5x2 : Nat := if false then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                  let g7n2 : Nat := if false then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                  let g7x2 : Nat := if false then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                  let lb := nMax (nMax baseVn pw.loMin)
                    (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
                  let ub := nMax (nMax baseVn pw.loMax)
                    (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
                  let hiB := nMin vn pw.hiHi
                  if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
                  else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
              set resT := (listGetD winMap (2 * (nodeIdx ij - 2) + if true then 1 else 0) []).foldl
                (fun (ok, zlo, zhi) pw =>
                  let g5n2 : Nat := if true then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                  let g5x2 : Nat := if true then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                  let g7n2 : Nat := if true then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                  let g7x2 : Nat := if true then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                  let lb := nMax (nMax baseVn pw.loMin)
                    (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
                  let ub := nMax (nMax baseVn pw.loMax)
                    (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
                  let hiB := nMin vn pw.hiHi
                  if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
                  else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
              have hm := merge_resF_resT hF hT
              change (if !resF.1 && !resT.1 then true else _) = true at hfast_cons
              rw [hm.1, ite_eq_right (by decide)] at hfast_cons
              exact ih ((nodeIdx ij, (resF.1, resT.1,
                  if resF.1 && resT.1 then nMin resF.2.1 resT.2.1
                  else if resF.1 then resF.2.1 else resT.2.1,
                  if resF.1 && resT.1 then nMax resF.2.2 resT.2.2
                  else if resF.1 then resF.2.2 else resT.2.2)) :: st)
                hrest_sub hrest_nd hrest_pair
                (hst_upd resF.1 resT.1 _ _ hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
                  hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1)
                (hstG_upd resF.1 resT.1 _ _ hm.2.2.2.2.2.2.2)
                hfast_cons
  exact hprop fullOrder [] (fun _ h => h) fullOrder_nodup fullOrder_sorted
    (fun _ h1 h2 => absurd h1 h2) (fun _ h1 h2 => absurd h1 h2) hfast

/- ### Section 5: `checkTree` and `checkDfs` Soundness -/

def termValid23 (t : Term) : Prop :=
  (∀ p ∈ t.1, 0 < p.2.2 ∧ p.1 < 23) ∧ 0 < t.2.2

lemma revAppend_mem {α : Type} (l base : List α) (x : α) :
    x ∈ revAppend l base ↔ x ∈ l ∨ x ∈ base := by
  induction l generalizing base with
  | nil => simp [revAppend]
  | cons a as ih =>
    simp only [revAppend, ih, List.mem_cons]
    tauto

lemma sum_map_neg_coeffs (env : Nat → ℚ) (cs : List (Nat × QRat)) :
    ((cs.map (fun (k, c) => (k, qNeg c))).map (fun (k, c) => qVal c * env k)).sum =
      -((cs.map (fun (k, c) => qVal c * env k)).sum) := by
  induction cs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, qNeg_val]
    ring

lemma sum_map_append_coeffs (env : Nat → ℚ) (c1 c2 : List (Nat × QRat)) :
    ((c1 ++ c2).map (fun (k, c) => qVal c * env k)).sum =
      (c1.map (fun (k, c) => qVal c * env k)).sum +
        (c2.map (fun (k, c) => qVal c * env k)).sum := by
  simp only [List.map_append, List.sum_append]

lemma addGeTerm_valid (ineqs : List Ineq) (varIdx : Nat) (t : Term) (env : Nat → ℚ)
    (hv : varIdx < 23) (ht : termValid23 t)
    (hineq : ∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (hle : evalTerm env t ≤ env varIdx) :
    ∀ iq ∈ addGeTerm ineqs varIdx t, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
  intro iq hiq
  simp only [addGeTerm, List.mem_cons] at hiq
  rcases hiq with rfl | hiq'
  · refine ⟨⟨fun p hp => ?_, ht.2⟩, fun p hp => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp1 | rfl
      · exact (ht.1 p hp1).1
      · norm_num
    · simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp1 | rfl
      · exact (ht.1 p hp1).2
      · exact hv
    · simp only [evalIneq, Bool.false_eq_true, ↓reduceIte, sum_map_append_coeffs,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qNeg_val]
      have hm1 : qVal (-1, 1) = -1 := by simp [qVal]
      rw [hm1]
      simp only [evalTerm] at hle
      linarith
  · exact hineq iq hiq'

lemma addLeTerm_valid (ineqs : List Ineq) (varIdx : Nat) (t : Term) (env : Nat → ℚ)
    (hv : varIdx < 23) (ht : termValid23 t)
    (hineq : ∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (hle : env varIdx ≤ evalTerm env t) :
    ∀ iq ∈ addLeTerm ineqs varIdx t, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
  intro iq hiq
  simp only [addLeTerm, List.mem_cons] at hiq
  rcases hiq with rfl | hiq'
  · refine ⟨⟨fun p hp => ?_, ht.2⟩, fun p hp => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨p0, hp0, rfl⟩ | rfl
      · exact (ht.1 p0 hp0).1
      · norm_num
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨p0, hp0, rfl⟩ | rfl
      · exact (ht.1 p0 hp0).2
      · exact hv
    · simp only [evalIneq, Bool.false_eq_true, ↓reduceIte, sum_map_append_coeffs,
        sum_map_neg_coeffs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 : qVal (1, 1) = 1 := by simp [qVal]
      rw [h1]
      simp only [evalTerm] at hle
      linarith
  · exact hineq iq hiq'

lemma addWindowUpper_valid (ineqs : List Ineq) (varIdx : Nat) (v : QRat)
    (hiTerm : Term) (hiStrict : Bool) (env : Nat → ℚ)
    (hv : varIdx < 23) (hvp : 0 < v.2) (ht : termValid23 hiTerm)
    (hineq : ∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (hv_le : env varIdx ≤ qVal v)
    (hhi : if hiStrict then env varIdx < evalTerm env hiTerm
           else env varIdx ≤ evalTerm env hiTerm) :
    ∀ iq ∈ addWindowUpper ineqs varIdx v hiTerm hiStrict,
      ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
  intro iq hiq
  simp only [addWindowUpper, List.mem_cons] at hiq
  rcases hiq with rfl | rfl | hiq'
  · refine ⟨⟨fun p hp => ?_, ht.2⟩, fun p hp => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨p0, hp0, rfl⟩ | rfl
      · exact (ht.1 p0 hp0).1
      · norm_num
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨p0, hp0, rfl⟩ | rfl
      · exact (ht.1 p0 hp0).2
      · exact hv
    · simp only [evalIneq, sum_map_append_coeffs, sum_map_neg_coeffs,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 : qVal (1, 1) = 1 := by simp [qVal]
      rw [h1]
      cases hiStrict <;> simp [evalTerm] at hhi ⊢ <;> linarith
  · refine ⟨⟨fun p hp => by simp at hp; rcases hp with rfl; norm_num, hvp⟩,
      fun p hp => by simp at hp; rcases hp with rfl; exact hv, ?_⟩
    simpa [evalIneq, qVal] using hv_le
  · exact hineq iq hiq'

lemma failIneqFirst_valid (t : Term) (v : QRat) (env : Nat → ℚ)
    (ht : termValid23 t) (hvp : 0 < v.2) (hlt : qVal v < evalTerm env t) :
    ineqPos (failIneqFirst t v) ∧ ineqVarsLt23 (failIneqFirst t v) ∧
      evalIneq env (failIneqFirst t v) := by
  refine ⟨⟨fun p hp => ?_, qSub_pos ht.2 hvp⟩, fun p hp => ?_, ?_⟩
  · simp only [failIneqFirst, List.mem_map] at hp
    rcases hp with ⟨p0, hp0, rfl⟩
    exact (ht.1 p0 hp0).1
  · simp only [failIneqFirst, List.mem_map] at hp
    rcases hp with ⟨p0, hp0, rfl⟩
    exact (ht.1 p0 hp0).2
  · simp only [failIneqFirst, evalIneq, ↓reduceIte, sum_map_neg_coeffs, qSub_val ht.2 hvp]
    simp only [evalTerm] at hlt
    linarith

lemma failIneqSecond_valid (t hiTerm : Term) (hiStrict : Bool) (env : Nat → ℚ)
    (ht : termValid23 t) (hhi : termValid23 hiTerm)
    (hfail : if hiStrict then evalTerm env hiTerm ≤ evalTerm env t
             else evalTerm env hiTerm < evalTerm env t) :
    ineqPos (failIneqSecond t hiTerm hiStrict) ∧
      ineqVarsLt23 (failIneqSecond t hiTerm hiStrict) ∧
      evalIneq env (failIneqSecond t hiTerm hiStrict) := by
  refine ⟨⟨fun p hp => ?_, qSub_pos ht.2 hhi.2⟩, fun p hp => ?_, ?_⟩
  · simp only [failIneqSecond, List.mem_append, List.mem_map] at hp
    rcases hp with hp1 | ⟨p0, hp0, rfl⟩
    · exact (hhi.1 p hp1).1
    · exact (ht.1 p0 hp0).1
  · simp only [failIneqSecond, List.mem_append, List.mem_map] at hp
    rcases hp with hp1 | ⟨p0, hp0, rfl⟩
    · exact (hhi.1 p hp1).2
    · exact (ht.1 p0 hp0).2
  · simp only [failIneqSecond, evalIneq, sum_map_append_coeffs, sum_map_neg_coeffs,
      qSub_val ht.2 hhi.2]
    cases hiStrict <;> simp [evalTerm] at hfail ⊢ <;> linarith

lemma checkTree_sound (env : Nat → ℚ) (henv : ∀ k < 23, 0 ≤ env k)
    (tr : TaggedTree) (ineqs : List Ineq) (imax : List ((Nat × Nat) × List Term))
    (hineq : ∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (himax : ∀ p ∈ imax, p.1 ∈ allNodes ∧
      ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t)
    (hchk : checkTree tr ineqs imax = true) : False := by
  induction tr using TaggedTree.recOn
    (motive_2 := fun chs => ∀ (ts : List Term) (ineqs : List Ineq)
      (zIdx : Nat) (rem : List ((Nat × Nat) × List Term)),
      zIdx < 23 →
      (∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
      (∀ p ∈ rem, p.1 ∈ allNodes ∧
        ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t) →
      (∃ t ∈ ts, termValid23 t ∧ env zIdx ≤ evalTerm env t) →
      checkTreeList chs ts ineqs zIdx rem = true → False)
    generalizing ineqs imax with
  | early _ _ => simp [checkTree] at hchk
  | leaf pairs =>
    exact checkFarkas_sound ineqs pairs env hineq henv hchk
  | split pos children ih_ch =>
    simp only [checkTree] at hchk
    cases hget : imax[pos]? with
    | none => rw [hget] at hchk; simp at hchk
    | some p =>
      rw [hget] at hchk
      have hp_mem : p ∈ imax := List.mem_of_getElem? hget
      rcases himax p hp_mem with ⟨hp_all, hp_ex⟩
      have hrem : ∀ q ∈ imax.take pos ++ imax.drop (pos + 1), q.1 ∈ allNodes ∧
          ∃ t ∈ q.2, termValid23 t ∧ env (nodeIdx q.1) ≤ evalTerm env t := by
        intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq1 | hq2
        · exact himax q (List.mem_of_mem_take hq1)
        · exact himax q (List.mem_of_mem_drop hq2)
      exact ih_ch p.2 ineqs (nodeIdx p.1) (imax.take pos ++ imax.drop (pos + 1))
        (nodeIdx_lt23_of_mem hp_all) hineq hrem hp_ex hchk
  | nil =>
    rename_i ts _ _ _ _ _ _ hts hchk
    rcases hts with ⟨_, ht_mem, _⟩
    cases ts with
    | nil => simp at ht_mem
    | cons _ _ => simp [checkTreeList] at hchk
  | cons ch chs ih_ch ih_chs =>
    rename_i ts ineqs zIdx rem hzIdx hineq hrem hts hchk
    rcases hts with ⟨t0, ht0_mem, ht0_v, ht0_le⟩
    cases ts with
    | nil => simp at ht0_mem
    | cons t ts' =>
      simp only [checkTreeList, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp ht0_mem with rfl | ht0_mem'
      · exact ih_ch (addLeTerm ineqs zIdx t0) rem
          (addLeTerm_valid ineqs zIdx t0 env hzIdx ht0_v hineq ht0_le) hrem hchk.1
      · exact ih_chs ts' ineqs zIdx rem hzIdx hineq hrem
          ⟨t0, ht0_mem', ht0_v, ht0_le⟩ hchk.2

lemma foldl_prop_of_mem {α β : Type} (l : List β) (step : α → β → α) (Q : α → Prop)
    (hpres : ∀ a b, Q a → Q (step a b)) (b0 : β) (hb0 : b0 ∈ l)
    (hset : ∀ a, Q (step a b0)) (init : α) :
    Q (l.foldl step init) := by
  induction l generalizing init with
  | nil => simp at hb0
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb0 with rfl | hb'
    · have h1 := hset init
      clear hset ih hb0
      generalize step init b0 = acc at h1 ⊢
      induction as generalizing acc with
      | nil => exact h1
      | cons c cs ihc => exact ihc (step acc c) (hpres acc c h1)
    · exact ih hb' (step init a)

lemma foldl_option_none {α β : Type} (l : List β) (g : Option α → β → Option α)
    (hnone : ∀ y, g none y = none) :
    l.foldl g none = none := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, hnone a, ih]

lemma foldl_option_eq_none_of_mem {α β : Type} (l : List β) (g : Option α → β → Option α)
    (hnone : ∀ y, g none y = none) (b : β) (hb : b ∈ l)
    (hb_none : ∀ x, g (some x) b = none) (init : Option α) :
    l.foldl g init = none := by
  induction l generalizing init with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · cases init with
      | none => rw [hnone b]; exact foldl_option_none as g hnone
      | some x => rw [hb_none x]; exact foldl_option_none as g hnone
    · exact ih hb' (g init a)

lemma winValid_termValid23 {w : List Ineq × List Term × Term × Bool} (hw : winValid w) :
    (∀ iq ∈ w.1, ineqPos iq ∧ ineqVarsLt23 iq) ∧
    (∀ t ∈ w.2.1, termValid23 t) ∧ termValid23 w.2.2.1 := by
  refine ⟨hw.1, fun t ht => ?_, ?_⟩
  · have h := hw.2.1 t ht
    refine ⟨fun p hp => ⟨(h.1.1 p hp).2, ?_⟩, h.1.2.2⟩
    have hne : t.1 ≠ [] := List.ne_nil_of_mem hp
    rcases (h.2.2 hne).2 p hp with h0 | h1 <;> omega
  · have h := hw.2.2.1
    refine ⟨fun p hp => ⟨(h.1.1 p hp).2, ?_⟩, h.1.2.2⟩
    have hne : w.2.2.1.1 ≠ [] := List.ne_nil_of_mem hp
    rcases (h.2.2 hne).2 p hp with h0 | h1 <;> omega

lemma lowerTermsFor_valid (ij : Nat × Nat) (p p5 p7 : Bool) (loTerms : List Term)
    (hc5 : (ij.1 + 1, ij.2) ∈ allNodes) (hc7 : (ij.1, ij.2 + 1) ∈ allNodes)
    (hlo : ∀ t ∈ loTerms, termValid23 t) :
    ∀ t ∈ lowerTermsFor ij p p5 p7 loTerms, termValid23 t := by
  intro t ht
  simp only [lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | hmem) | rfl | rfl
  · refine ⟨fun q hq => by simp at hq, qMul_pos (by norm_num) (vNode_pos ij).2⟩
  · exact hlo t hmem
  · refine ⟨fun q hq => ?_, by norm_num⟩
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨by split_ifs <;> norm_num, nodeIdx_lt23_of_mem hc5⟩
  · refine ⟨fun q hq => ?_, by norm_num⟩
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨by split_ifs <;> norm_num, nodeIdx_lt23_of_mem hc7⟩

lemma fullOrder_leaves_count :
    (fullOrder.filter (fun ij => ij.1 + ij.2 == 5)).length = 6 := by decide +kernel

lemma getNB_eq_find {nodeBounds : List (Nat × NRat × NRat)} {k : Nat}
    {lo hi : NRat} (hf : nodeBounds.find? (fun (idx, _) => idx == k) = some (k, lo, hi)) :
    getNB nodeBounds k = (lo, hi) := by
  simp [getNB, hf]

lemma evalChildBound_spec {nodeBounds : List (Nat × NRat × NRat)} {k g : Nat}
    {lo hi : NRat} {x : ℚ} (hg : 0 < g)
    (hf : nodeBounds.find? (fun (idx, _) => idx == k) = some (k, lo, hi))
    (hlo_p : 0 < lo.2) (hhi_p : 0 < hi.2) (hx_lo : nVal lo ≤ x) (hx_hi : x ≤ nVal hi) :
    let (l, h) := evalChildBound nodeBounds k g
    0 < l.2 ∧ 0 < h.2 ∧ nVal l ≤ (g : ℚ) * x ∧ (g : ℚ) * x ≤ nVal h := by
  simp only [evalChildBound, getNB_eq_find hf]
  refine ⟨hlo_p, hhi_p, ?_, ?_⟩
  · simp only [nVal, Nat.cast_mul]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx_lo (by positivity)
  · simp only [nVal, Nat.cast_mul]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx_hi (by positivity)

lemma foldl_option_bool_eq_none_of_mem {α β : Type} (l : List β)
    (g : Option α × Bool → β → Option α × Bool)
    (hnone : ∀ y cf, (g (none, cf) y).1 = none) (b : β) (hb : b ∈ l)
    (hb_none : ∀ x cf, (g (some x, cf) b).1 = none) (init : Option α × Bool) :
    (l.foldl g init).1 = none := by
  induction l generalizing init with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · have h1 : (g init b).1 = none := by
        rcases init with ⟨o, cf⟩
        cases o with
        | none => exact hnone b cf
        | some x => exact hb_none x cf
      clear hb_none ih hb
      generalize g init b = acc at h1 ⊢
      induction as generalizing acc with
      | nil => exact h1
      | cons c cs ihc =>
        simp only [List.foldl_cons]
        apply ihc
        rcases acc with ⟨o, cf⟩
        cases o with
        | none => exact hnone c cf
        | some _ => simp at h1
    · exact ih hb' (g init a)

lemma foldl_option_bool_snd_true_of_mem {α β : Type} (l : List β)
    (g : Option α × Bool → β → Option α × Bool)
    (hpres : ∀ p y, p.2 = true → (g p y).2 = true) (b : β) (hb : b ∈ l)
    (hb_true : ∀ o cf, (g (o, cf) b).2 = true) (init : Option α × Bool) :
    (l.foldl g init).2 = true := by
  induction l generalizing init with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · have h1 : (g init b).2 = true := by
        rcases init with ⟨o, cf⟩; exact hb_true o cf
      clear hb_true ih hb
      generalize g init b = acc at h1 ⊢
      induction as generalizing acc with
      | nil => exact h1
      | cons c cs ihc =>
        simp only [List.foldl_cons]
        exact ihc (g acc c) (hpres acc c h1)
    · exact ih hb' (g init a)

private lemma mem_cond_append2 {α : Type} {l : List α} {x y z : α} {b1 b2 : Bool}
    (hx : x ∈ l) :
    x ∈ (let a1 := if b1 then l ++ [y] else l; if b2 then a1 ++ [z] else a1) := by
  cases b1 <;> cases b2 <;> simp [hx]

private lemma ite_false_eq {α : Type} {c : Bool} {a b : α} (hc : c = false) :
    (if c = true then a else b) = b := by
  rw [hc]; rfl

private lemma ite_pair_snd_true {α : Type} {c : Bool} {a b : α} {cf b1 b2 : Bool}
    (hcf : cf = true) :
    (if c = true then (a, true) else (b, cf || b1 || b2)).2 = true := by
  cases c <;> simp [hcf]

private lemma ite_pair_snd_of_or2 {α : Type} {c : Bool} {a b : α} {cf b1 b2 : Bool}
    (h : b1 = true ∨ b2 = true) :
    (if c = true then (a, true) else (b, cf || b1 || b2)).2 = true := by
  cases c <;> rcases h with h | h <;> simp [h]

private lemma checkDfs_nil_sound (epsRoot : Bool) (xl xr yl yr : Erdos1062Closure.QRat)
    (info4 : List Info4) (info3 : List Info3)
    (u : ℚ) (k4 k3 : ℕ) (pOf : Nat × Nat → Bool) (zOf : Nat × Nat → ℚ)
    (env : Nat → ℚ) (winMap : List (List PreWin))
    (hu_pos : 0 < u)
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (henv0 : env 0 = (4 ^ k4 : ℚ) / u) (henv1 : env 1 = (3 ^ k3 : ℚ) / u)
    (henv_node : ∀ ij ∈ fullOrder, env (nodeIdx ij) = zOf ij / u)
    (henv_nn : ∀ k < 23, 0 ≤ env k)
    (hxy_b : (qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) ∧ (qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr))
    (hwinMap_get : ∀ ij ∈ allNodes, ∀ p : Bool,
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
        (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr))
    (hnode_chk : ∀ ij ∈ allNodes,
      nodeIdx ij - 2 < 21 ∧ 98 ≤ u * qVal (vNode ij) ∧
      checkXIntNode (toNRat xl) (toNRat xr) ij
        (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true ∧
      checkYIntNode (toNRat yl) (toNRat yr) ij
        (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true)
    (hroot : ∀ q : Bool, Erdos1062Lower.tryParity epsRoot u
      (pOf (1, 0), zOf (1, 0)) (pOf (0, 1), zOf (0, 1)) q = none)
    (idx remLeaves : Nat) (curActs : List LazyIneq)
    (piMap : List ((Nat × Nat) × Bool)) (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term)) (ts : List TaggedTree)
    (hineq : ∀ iq ∈ evalLazyIneqs curActs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (hnb : ∀ ij ∈ fullOrder, ij ∉ ([] : List (Nat × Nat)) →
      getPiMap piMap ij = pOf ij ∧
      match nodeBounds.find? (fun (k, _) => k == nodeIdx ij) with
      | none => False
      | some (_, lo, hi) => 0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij / u ∧ zOf ij / u ≤ nVal hi)
    (himax : ∀ p ∈ imax, p.1 ∈ allNodes ∧
      ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t)
    (hne : checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
      info4 winMap idx remLeaves [] curActs piMap nodeBounds imax ts ≠ none) : False := by
  unfold checkDfsGo at hne
  dsimp only at hne
  split at hne
  · rename_i res hhe
    split at hhe
    · split_ifs at hhe with hc
      simp only [Bool.and_eq_true] at hc
      exact checkFarkas_sound (evalLazyIneqs curActs) _ env hineq henv_nn hc.2
    · simp at hhe
  have h10_full : (1, 0) ∈ fullOrder := by decide +kernel
  have h01_full : (0, 1) ∈ fullOrder := by decide +kernel
  have h10_not : (1, 0) ∉ ([] : List (Nat × Nat)) := by simp
  have h01_not : (0, 1) ∉ ([] : List (Nat × Nat)) := by simp
  have h5 := hnb (1, 0) h10_full h10_not
  have h7 := hnb (0, 1) h01_full h01_not
  dsimp only at h5 h7
  cases hf5 : nodeBounds.find? (fun (k, _) => k == nodeIdx (1, 0)) with
  | none => rw [hf5] at h5; exact h5.2
  | some e5 =>
    rcases e5 with ⟨k5, z5l, z5h⟩
    have hk5 : k5 = nodeIdx (1, 0) := by
      have := List.find?_some hf5; simpa using this
    subst hk5
    rw [hf5] at h5
    cases hf7 : nodeBounds.find? (fun (k, _) => k == nodeIdx (0, 1)) with
    | none => rw [hf7] at h7; exact h7.2
    | some e7 =>
      rcases e7 with ⟨k7, z7l, z7h⟩
      have hk7 : k7 = nodeIdx (0, 1) := by
        have := List.find?_some hf7; simpa using this
      subst hk7
      rw [hf7] at h7
      have hnb5 : getNB nodeBounds (nodeIdx (1, 0)) = (z5l, z5h) := getNB_eq_find hf5
      have hnb7 : getNB nodeBounds (nodeIdx (0, 1)) = (z7l, z7h) := getNB_eq_find hf7
      have h00_all : (0, 0) ∈ allNodes := by decide +kernel
      have h00_c := hnode_chk (0, 0) h00_all
      have hopt_ex : ∀ pRoot : Bool,
          let wins := listGetD winMap (2 * (nodeIdx (0, 0) - 2) + if pRoot then 1 else 0) []
          let opts := if wins.isEmpty then [[]] else
            wins.foldl (fun acc pw =>
              let tsR := lowerTermsFor (0, 0) pRoot (getPiMap piMap (1, 0))
                (getPiMap piMap (0, 1)) pw.loTerms
              tsR.foldl (fun acc2 t =>
                let tHi : NRat := match t.1 with
                  | [] => (3, 4)
                  | [(k, _)] =>
                    if k == 0 || k == 1 then
                      (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                    else if k == nodeIdx (1, 0) then
                      nMul (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) z5h
                    else
                      nMul (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) z7h
                  | _ => (0, 1)
                let a1 := if nLt (1, 1) tHi then
                    acc2 ++ [pw.bIneqs ++ [failIneqFirst t (1, 1)]]
                  else acc2
                let a2 := if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                    a1 ++ [pw.bIneqs ++ [failIneqSecond t pw.hiTerm pw.hiStrict]]
                  else a1
                a2) acc) []
          ∃ o ∈ opts, ∀ iq ∈ o, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
        intro pRoot
        have hws := windowExprs_sound (ij := (0, 0)) (p := pRoot) (epsRoot := epsRoot)
          (info4 := info4) (info3 := info3) (xl := xl) (xr := xr) (yl := yl) (yr := yr)
          h00_c.1 hu_pos h00_c.2.1 ⟨hxl_p.1, hxl_p.2⟩ ⟨hxr_p.1, hxr_p.2⟩
          ⟨hyl_p.1, hyl_p.2⟩ ⟨hyr_p.1, hyr_p.2⟩ hx_lo hx_hi hy_lo hy_hi henv0 henv1
          h00_c.2.2.1 h00_c.2.2.2
        rcases hws.1 with ⟨w, hw_mem, hw_iq⟩
        set pw := precomputeWin xl xr yl yr w
        have hweq := hwinMap_get (0, 0) h00_all pRoot
        have hpw_mem : pw ∈ listGetD winMap
            (2 * (nodeIdx (0, 0) - 2) + if pRoot then 1 else 0) [] := by
          rw [hweq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
        have hne_empty : (listGetD winMap (2 * (nodeIdx (0, 0) - 2) +
            if pRoot then 1 else 0) []).isEmpty = false := by
          cases hws_l : listGetD winMap (2 * (nodeIdx (0, 0) - 2) +
              if pRoot then 1 else 0) [] with
          | nil => rw [hws_l] at hpw_mem; simp at hpw_mem
          | cons _ _ => rfl
        dsimp only
        rw [hne_empty, ite_eq_right (by decide)]
        have hfail := hws.2.2 w hw_mem hw_iq (pOf (1, 0), zOf (1, 0))
          (pOf (0, 1), zOf (0, 1)) (by simpa [vNode, qVal] using hroot pRoot)
        rcases hfail with ⟨t, ht_mem, ht_prop⟩
        have ht_res := ht_prop env rfl rfl (henv_node (1, 0) h10_full)
          (henv_node (0, 1) h01_full)
        have hv := windowExprs_valid (0, 0) pRoot epsRoot info4 info3 xl xr yl yr w hw_mem
        have hvt := winValid_termValid23 hv
        have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
          ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
          ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
        have ht_mem' : t ∈ lowerTermsFor (0, 0) pRoot (getPiMap piMap (1, 0))
            (getPiMap piMap (0, 1)) pw.loTerms := by
          rw [h5.1, h7.1]; exact ht_mem
        have ht_v : termValid23 t :=
          lowerTermsFor_valid (0, 0) pRoot (getPiMap piMap (1, 0)) (getPiMap piMap (0, 1))
            pw.loTerms (by decide +kernel) (by decide +kernel) hvt.2.1 t ht_mem'
        set tHi : NRat := match t.1 with
          | [] => (3, 4)
          | [(k, _)] =>
            if k == 0 || k == 1 then
              (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
            else if k == nodeIdx (1, 0) then
              nMul (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) z5h
            else
              nMul (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) z7h
          | _ => (0, 1)
        have htHi_b : 0 < tHi.2 ∧ evalTerm env t ≤ nVal tHi := by
          simp only [lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at ht_mem'
          rcases ht_mem' with (rfl | hlo) | rfl | rfl
          · simp [tHi, evalTerm, vNode, qMul, qVal, nVal]
          · have ht_w := hv.2.1 t hlo
            have htb := evalTermBoundsN_sound t xl xr yl yr env ht_w.1 ht_w.2.1 ht_w.2.2
              ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
              ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
            rcases windowExprs_loTerms_strict (0, 0) pRoot epsRoot info4 info3 xl xr yl yr
              w hw_mem t hlo with ⟨k0, c0, rfl, hk01, _⟩
            have hk0 : (k0 == 0 || k0 == 1) = true := by
              rcases hk01 with rfl | rfl <;> rfl
            dsimp only [tHi]; simp only [hk0, ↓reduceIte]
            exact ⟨htb.2.1, htb.2.2.2⟩
          · have hne0 : (nodeIdx (1, 0) == 0 || nodeIdx (1, 0) == 1) = false := by
              decide +kernel
            dsimp [tHi]
            simp only [hne0, Bool.false_eq_true, ↓reduceIte]
            have hc5_p : 0 < (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)).2 := by
              split_ifs <;> norm_num
            have hmul_p := nMul_pos hc5_p h5.2.2.1
            refine ⟨hmul_p, ?_⟩
            rw [nMul_val hc5_p h5.2.2.1]
            simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, henv_node (1, 0) h10_full]
            have hq0 : qVal (0, 1) = 0 := by simp [qVal]
            have hg_eq : nVal (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) =
                (if pRoot == getPiMap piMap (1, 0) then (4 : ℚ) else 6) := by
              split_ifs <;> simp [nVal]
            have hq_eq : qVal (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) =
                (if pRoot == getPiMap piMap (1, 0) then (4 : ℚ) else 6) := by
              split_ifs <;> simp [qVal]
            have hnn : (0 : ℚ) ≤ if pRoot == getPiMap piMap (1, 0) then 4 else 6 := by
              split_ifs <;> norm_num
            rw [hq0, add_zero, hg_eq, hq_eq]
            exact mul_le_mul_of_nonneg_left h5.2.2.2.2 hnn
          · have hne0 : (nodeIdx (0, 1) == 0 || nodeIdx (0, 1) == 1) = false := by
              decide +kernel
            have hne5 : (nodeIdx (0, 1) == nodeIdx (1, 0)) = false := by decide +kernel
            dsimp [tHi]
            simp only [hne0, hne5, Bool.false_eq_true, ↓reduceIte]
            have hc7_p : 0 < (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)).2 := by
              split_ifs <;> norm_num
            have hmul_p := nMul_pos hc7_p h7.2.2.1
            refine ⟨hmul_p, ?_⟩
            rw [nMul_val hc7_p h7.2.2.1]
            simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, henv_node (0, 1) h01_full]
            have hq0 : qVal (0, 1) = 0 := by simp [qVal]
            have hg_eq : nVal (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) =
                (if pRoot == getPiMap piMap (0, 1) then (4 : ℚ) else 6) := by
              split_ifs <;> simp [nVal]
            have hq_eq : qVal (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) =
                (if pRoot == getPiMap piMap (0, 1) then (4 : ℚ) else 6) := by
              split_ifs <;> simp [qVal]
            have hnn : (0 : ℚ) ≤ if pRoot == getPiMap piMap (0, 1) then 4 else 6 := by
              split_ifs <;> norm_num
            rw [hq0, add_zero, hg_eq, hq_eq]
            exact mul_le_mul_of_nonneg_left h7.2.2.2.2 hnn
        have hv00 : qVal (vNode (0, 0)) = 1 := by simp [vNode, qVal]
        have hst_pw : pw.hiStrict = true := hv.2.2.2
        rw [hv00] at ht_res
        have hb_valid : ∀ iq ∈ pw.bIneqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq :=
          fun iq hiq => ⟨(hvt.1 iq hiq).1, (hvt.1 iq hiq).2, hw_iq iq hiq⟩
        let Q : List (List Ineq) → Prop :=
          fun acc => ∃ o ∈ acc, ∀ iq ∈ o, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq
        have hstep2_pres : ∀ (pw' : PreWin) (acc2 : List (List Ineq)) (t' : Term),
            Q acc2 → Q (let tHi' : NRat := match t'.1 with
              | [] => (3, 4)
              | [(k, _)] =>
                if k == 0 || k == 1 then
                  (evalTermBoundsN t' (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                else if k == nodeIdx (1, 0) then
                  nMul (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) z5h
                else
                  nMul (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) z7h
              | _ => (0, 1)
              let a1 := if nLt (1, 1) tHi' then
                  acc2 ++ [pw'.bIneqs ++ [failIneqFirst t' (1, 1)]]
                else acc2
              if (if pw'.hiStrict then nLe pw'.hiLo tHi' else nLt pw'.hiLo tHi') then
                a1 ++ [pw'.bIneqs ++ [failIneqSecond t' pw'.hiTerm pw'.hiStrict]]
              else a1) := by
          intro pw' acc2 t' ⟨o, ho_mem, ho_ok⟩
          exact ⟨o, mem_cond_append2 ho_mem, ho_ok⟩
        have hstep1_pres : ∀ (acc : List (List Ineq)) (pw' : PreWin),
            Q acc → Q ((lowerTermsFor (0, 0) pRoot (getPiMap piMap (1, 0))
              (getPiMap piMap (0, 1)) pw'.loTerms).foldl (fun acc2 t' =>
                let tHi' : NRat := match t'.1 with
                  | [] => (3, 4)
                  | [(k, _)] =>
                    if k == 0 || k == 1 then
                      (evalTermBoundsN t' (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                    else if k == nodeIdx (1, 0) then
                      nMul (if pRoot == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) z5h
                    else
                      nMul (if pRoot == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) z7h
                  | _ => (0, 1)
                let a1 := if nLt (1, 1) tHi' then
                    acc2 ++ [pw'.bIneqs ++ [failIneqFirst t' (1, 1)]]
                  else acc2
                if (if pw'.hiStrict then nLe pw'.hiLo tHi' else nLt pw'.hiLo tHi') then
                  a1 ++ [pw'.bIneqs ++ [failIneqSecond t' pw'.hiTerm pw'.hiStrict]]
                else a1) acc) := by
          intro acc pw' hq
          induction (lowerTermsFor (0, 0) pRoot (getPiMap piMap (1, 0))
              (getPiMap piMap (0, 1)) pw'.loTerms) generalizing acc with
          | nil => exact hq
          | cons t' ts' ih => exact ih _ (hstep2_pres pw' acc t' hq)
        refine foldl_prop_of_mem _ _ Q hstep1_pres pw hpw_mem (fun acc => ?_) []
        refine foldl_prop_of_mem _ _ Q (hstep2_pres pw) t ht_mem' (fun acc2 => ?_) acc
        dsimp only
        rcases ht_res with hlt1 | hge_hi
        · have hnlt : nLt (1, 1) tHi = true :=
            (nLt_iff (by norm_num) htHi_b.1).mpr
              (by simpa [nVal] using lt_of_lt_of_le hlt1 htHi_b.2)
          rw [hnlt, ite_eq_left rfl]
          refine ⟨pw.bIneqs ++ [failIneqFirst t (1, 1)], ?_, fun iq hiq => ?_⟩
          · split_ifs <;> simp
          · rw [List.mem_append, List.mem_singleton] at hiq
            rcases hiq with hiq1 | rfl
            · exact hb_valid iq hiq1
            · exact failIneqFirst_valid t (1, 1) env ht_v (by norm_num)
                (by simpa [qVal] using hlt1)
        · have hle_hi :
              (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) = true := by
            rw [hst_pw, ite_eq_left rfl]
            exact (nLe_iff hb.2.2.1 htHi_b.1).mpr
              (le_trans hb.2.2.2.2.2.2.1 (le_trans hge_hi htHi_b.2))
          rw [hle_hi, ite_eq_left rfl]
          refine ⟨pw.bIneqs ++ [failIneqSecond t pw.hiTerm pw.hiStrict], ?_, fun iq hiq => ?_⟩
          · simp
          · rw [List.mem_append, List.mem_singleton] at hiq
            rcases hiq with hiq1 | rfl
            · exact hb_valid iq hiq1
            · refine failIneqSecond_valid t pw.hiTerm pw.hiStrict env ht_v hvt.2.2 ?_
              rw [hst_pw, ite_eq_left rfl]; exact hge_hi
      rcases hopt_ex false with ⟨o0, ho0_mem, ho0_ok⟩
      rcases hopt_ex true with ⟨o1, ho1_mem, ho1_ok⟩
      dsimp only at ho0_mem ho1_mem
      simp only [hnb5, hnb7] at hne
      set opts0 := if (listGetD winMap (2 * (nodeIdx (0, 0) - 2) +
          if false then 1 else 0) []).isEmpty then [[]] else
        (listGetD winMap (2 * (nodeIdx (0, 0) - 2) + if false then 1 else 0) []).foldl
          (fun acc pw =>
            let tsR := lowerTermsFor (0, 0) false (getPiMap piMap (1, 0))
              (getPiMap piMap (0, 1)) pw.loTerms
            tsR.foldl (fun acc2 t =>
              let tHi : NRat := match t.1 with
                | [] => (3, 4)
                | [(k, _)] =>
                  if k == 0 || k == 1 then
                    (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                  else if k == nodeIdx (1, 0) then
                    nMul (if false == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) z5h
                  else
                    nMul (if false == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) z7h
                | _ => (0, 1)
              let a1 := if nLt (1, 1) tHi then
                  acc2 ++ [pw.bIneqs ++ [failIneqFirst t (1, 1)]]
                else acc2
              if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                a1 ++ [pw.bIneqs ++ [failIneqSecond t pw.hiTerm pw.hiStrict]]
              else a1) acc) []
      set opts1 := if (listGetD winMap (2 * (nodeIdx (0, 0) - 2) +
          if true then 1 else 0) []).isEmpty then [[]] else
        (listGetD winMap (2 * (nodeIdx (0, 0) - 2) + if true then 1 else 0) []).foldl
          (fun acc pw =>
            let tsR := lowerTermsFor (0, 0) true (getPiMap piMap (1, 0))
              (getPiMap piMap (0, 1)) pw.loTerms
            tsR.foldl (fun acc2 t =>
              let tHi : NRat := match t.1 with
                | [] => (3, 4)
                | [(k, _)] =>
                  if k == 0 || k == 1 then
                    (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                  else if k == nodeIdx (1, 0) then
                    nMul (if true == getPiMap piMap (1, 0) then (4, 1) else (6, 1)) z5h
                  else
                    nMul (if true == getPiMap piMap (0, 1) then (4, 1) else (6, 1)) z7h
                | _ => (0, 1)
              let a1 := if nLt (1, 1) tHi then
                  acc2 ++ [pw.bIneqs ++ [failIneqFirst t (1, 1)]]
                else acc2
              if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                a1 ++ [pw.bIneqs ++ [failIneqSecond t pw.hiTerm pw.hiStrict]]
              else a1) acc) []
      change (if opts0.isEmpty || opts1.isEmpty then some ts else
        opts0.foldl (fun st o0' =>
          opts1.foldl (fun st2 o1' =>
            match st2 with
            | some (tr :: rest) =>
              if checkTree tr (revAppend o1' (revAppend o0' (evalLazyIneqs curActs))) imax
                then some rest else none
            | _ => none) st) (some ts)) ≠ none at hne
      have hne0 : opts0.isEmpty = false := by
        cases h0 : opts0 with
        | nil => rw [h0] at ho0_mem; simp at ho0_mem
        | cons _ _ => rfl
      have hne1 : opts1.isEmpty = false := by
        cases h1 : opts1 with
        | nil => rw [h1] at ho1_mem; simp at ho1_mem
        | cons _ _ => rfl
      rw [hne0, hne1, Bool.false_or, ite_eq_right (by decide)] at hne
      apply hne
      refine foldl_option_eq_none_of_mem opts0 _ (fun o0' =>
        foldl_option_none opts1 _ (fun _ => rfl)) o0 ho0_mem (fun x => ?_) (some ts)
      refine foldl_option_eq_none_of_mem opts1 _ (fun _ => rfl) o1 ho1_mem (fun y => ?_)
        (some x)
      cases y with
      | nil => rfl
      | cons tr rest =>
        dsimp only
        split_ifs with hchk
        · have hineq_all : ∀ iq ∈ revAppend o1 (revAppend o0 (evalLazyIneqs curActs)),
              ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
            intro iq hiq
            rw [revAppend_mem] at hiq
            rcases hiq with hiq1 | hiq2
            · exact ho1_ok iq hiq1
            · rw [revAppend_mem] at hiq2
              rcases hiq2 with hiq2a | hiq2b
              · exact ho0_ok iq hiq2a
              · exact hineq iq hiq2b
          exact False.elim (checkTree_sound env henv_nn tr _ imax hineq_all himax hchk)
        · rfl

private lemma checkDfs_leaf_sound (epsRoot : Bool) (xl xr yl yr : Erdos1062Closure.QRat)
    (info4 : List Info4) (info3 : List Info3)
    (u : ℚ) (k4 k3 : ℕ) (pOf : Nat × Nat → Bool) (zOf : Nat × Nat → ℚ)
    (env : Nat → ℚ) (winMap : List (List PreWin))
    (hu_pos : 0 < u)
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (henv0 : env 0 = (4 ^ k4 : ℚ) / u) (henv1 : env 1 = (3 ^ k3 : ℚ) / u)
    (henv_node : ∀ ij ∈ fullOrder, env (nodeIdx ij) = zOf ij / u)
    (henv_nn : ∀ k < 23, 0 ≤ env k)
    (hxy_b : (qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) ∧ (qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr))
    (hwinMap_get : ∀ ij ∈ allNodes, ∀ p : Bool,
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
        (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr))
    (ij : Nat × Nat) (rest : List (Nat × Nat))
    (idx remLeaves : Nat) (curActs : List LazyIneq)
    (piMap : List ((Nat × Nat) × Bool)) (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term)) (ts : List TaggedTree)
    (hleaf : ij.1 + ij.2 = 5)
    (hij_full : ij ∈ fullOrder) (hij_all : ij ∈ allNodes)
    (hc : nodeIdx ij - 2 < 21 ∧ 98 ≤ u * qVal (vNode ij) ∧
      checkXIntNode (toNRat xl) (toNRat xr) ij
        (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true ∧
      checkYIntNode (toNRat yl) (toNRat yr) ij
        (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true)
    (hn : (3 / 4 * (u * qVal (vNode ij)) ≤ zOf ij ∧ zOf ij ≤ u * qVal (vNode ij)) ∧
      Erdos1062Lower.hp (pOf ij) (zOf ij) =
        Erdos1062Lower.kEps (if ij.1 == 0 then epsRoot else true) (u * qVal (vNode ij)))
    (hzIdx_lt : nodeIdx ij < 23) (hv_pos : 0 < (vNode ij).1 ∧ 0 < (vNode ij).2)
    (hv_val : qVal (vNode ij) = 1 / ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2))
    (hrest_ord : ∀ a ∈ rest, a ∈ fullOrder) (hrest_nd : rest.Nodup)
    (hrest_sort : rest.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2))
    (hrem : remLeaves = ((ij :: rest).filter (fun ij => ij.1 + ij.2 == 5)).length)
    (hineq : ∀ iq ∈ evalLazyIneqs curActs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq)
    (hnb : ∀ ij' ∈ fullOrder, ij' ∉ ij :: rest →
      getPiMap piMap ij' = pOf ij' ∧
      match nodeBounds.find? (fun (k, _) => k == nodeIdx ij') with
      | none => False
      | some (_, lo, hi) => 0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij' / u ∧ zOf ij' / u ≤ nVal hi)
    (himax : ∀ p ∈ imax, p.1 ∈ allNodes ∧
      ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t)
    (ih : ∀ (idx remLeaves : Nat) (curActs : List LazyIneq)
      (piMap : List ((Nat × Nat) × Bool)) (nodeBounds : List (Nat × NRat × NRat))
      (imax : List ((Nat × Nat) × List Term)) (ts : List TaggedTree),
      (∀ ij ∈ rest, ij ∈ fullOrder) → rest.Nodup →
      rest.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) →
      remLeaves = (rest.filter (fun ij => ij.1 + ij.2 == 5)).length →
      (∀ iq ∈ evalLazyIneqs curActs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
      (∀ ij' ∈ fullOrder, ij' ∉ rest →
        getPiMap piMap ij' = pOf ij' ∧
        match nodeBounds.find? (fun (k, _) => k == nodeIdx ij') with
        | none => False
        | some (_, lo, hi) =>
          0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij' / u ∧ zOf ij' / u ≤ nVal hi) →
      (∀ p ∈ imax, p.1 ∈ allNodes ∧
        ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t) →
      checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
        info4 winMap idx remLeaves rest curActs piMap nodeBounds imax ts ≠ none → False)
    (hne : checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
      info4 winMap idx remLeaves (ij :: rest) curActs piMap nodeBounds imax ts ≠ none) :
    False := by
  unfold checkDfsGo at hne
  dsimp only at hne
  split at hne
  · rename_i res hhe
    split at hhe
    · split_ifs at hhe with hcf
      simp only [Bool.and_eq_true] at hcf
      exact checkFarkas_sound (evalLazyIneqs curActs) _ env hineq henv_nn hcf.2
    · simp at hhe
  have hrl_eq : remLeaves = (rest.filter (fun x => x.1 + x.2 == 5)).length + 1 := by
    simpa [List.filter_cons, hleaf] using hrem
  set rL := (rest.filter (fun x => x.1 + x.2 == 5)).length
  rw [hrl_eq] at hne
  dsimp only at hne
  have hws := windowExprs_sound (ij := ij) (p := pOf ij) (epsRoot := epsRoot)
    (info4 := info4) (info3 := info3) (xl := xl) (xr := xr) (yl := yl) (yr := yr)
    hc.1 hu_pos hc.2.1 ⟨hxl_p.1, hxl_p.2⟩ ⟨hxr_p.1, hxr_p.2⟩
    ⟨hyl_p.1, hyl_p.2⟩ ⟨hyr_p.1, hyr_p.2⟩ hx_lo hx_hi hy_lo hy_hi henv0 henv1
    hc.2.2.1 hc.2.2.2
  rcases hws.2.1 (zOf ij) hn.1.1 hn.1.2 hn.2 with ⟨w, hw_mem, hw_iq, hw_lo, hw_hi⟩
  set pw := precomputeWin xl xr yl yr w
  have hweq := hwinMap_get ij hij_all (pOf ij)
  have hpw_mem : pw ∈ listGetD winMap
      (2 * (nodeIdx ij - 2) + if pOf ij then 1 else 0) [] := by
    rw [hweq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
  have hv := windowExprs_valid ij (pOf ij) epsRoot info4 info3 xl xr yl yr w hw_mem
  have hvt := winValid_termValid23 hv
  have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
    ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
    ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
  have hlo_lt : nVal pw.loMin < zOf ij / u := by
    apply preWin_loMin_lt pw xl xr yl yr env rfl
    · intro t ht
      exact windowExprs_loTerms_strict ij (pOf ij) epsRoot info4 info3 xl xr yl yr
        w hw_mem t ht
    · exact ⟨hxl_p.1.le, hxl_p.2⟩
    · exact ⟨hyl_p.1.le, hyl_p.2⟩
    · rw [henv0]; exact hx_lo
    · rw [henv1]; exact hy_lo
    · have h1 := hn.1.1
      have : 0 < u * qVal (vNode ij) := mul_pos hu_pos (by rw [hv_val]; positivity)
      exact div_pos (by linarith) hu_pos
    · exact hw_lo
  set vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
  set baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
  have hvn_p : 0 < vn.2 := by simp [vn]
  have hbase_p : 0 < baseVn.2 := by simp [baseVn]
  have hvn_val : nVal vn = qVal (vNode ij) := by simp [vn, nVal, hv_val]
  have hbase_val : nVal baseVn = 3 / 4 * qVal (vNode ij) := by
    simp only [baseVn, nVal, hv_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; ring
  set loB := nMax baseVn pw.loMin
  set hiB := nMin vn pw.hiHi
  have hloB_p : 0 < loB.2 := nMax_pos hbase_p hb.1
  have hhiB_p : 0 < hiB.2 := nMin_pos hvn_p hb.2.2.2.1
  have hloB_val : nVal loB ≤ zOf ij / u := by
    rw [nMax_val hbase_p hb.1, hbase_val]
    refine max_le ?_ hlo_lt.le
    rw [le_div_iff₀ hu_pos]
    have := hn.1.1
    linarith [show 3 / 4 * qVal (vNode ij) * u = 3 / 4 * (u * qVal (vNode ij)) by ring]
  have hzu_le_vn : zOf ij / u ≤ nVal vn := by
    rw [hvn_val, div_le_iff₀ hu_pos]
    have := hn.1.2
    linarith [show qVal (vNode ij) * u = u * qVal (vNode ij) by ring]
  have hhiB_val : zOf ij / u ≤ nVal hiB := by
    rw [nMin_val hvn_p hb.2.2.2.1]
    exact le_min hzu_le_vn (le_trans hw_hi.le hb.2.2.2.2.2.2.2)
  have hfail_false : (if pw.hiStrict then nLe hiB loB else nLt hiB loB) = false := by
    cases hs : pw.hiStrict with
    | false =>
      rw [ite_eq_right (by decide), Bool.eq_false_iff]
      intro hlt
      rw [nLt_iff hhiB_p hloB_p] at hlt
      linarith
    | true =>
      rw [ite_eq_left rfl, Bool.eq_false_iff]
      intro hle
      rw [nLe_iff hhiB_p hloB_p] at hle
      have hlt_hi : zOf ij / u < nVal pw.hiHi := lt_of_lt_of_le hw_hi hb.2.2.2.2.2.2.2
      have hlt_base : nVal baseVn < nVal vn := by
        rw [hbase_val, hvn_val]
        have : 0 < qVal (vNode ij) := by rw [hv_val]; positivity
        linarith
      have hlo_lt_vn : nVal loB < nVal vn := by
        rw [nMax_val hbase_p hb.1]
        exact max_lt hlt_base (lt_of_lt_of_le hlo_lt hzu_le_vn)
      have hlo_lt_hi : nVal loB < nVal pw.hiHi := lt_of_le_of_lt hloB_val hlt_hi
      rw [nMin_val hvn_p hb.2.2.2.1] at hle
      exact absurd (lt_min hlo_lt_vn hlo_lt_hi) (not_lt.mpr hle)
  let act := LazyIneq.leaf pw.bIneqs (nodeIdx ij) (qMul (3, 4) (vNode ij))
    pw.loTerms (vNode ij) pw.hiTerm pw.hiStrict
  have hact_ok : ∀ iq ∈ evalLazyIneqs (act :: curActs),
      ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
    simp only [evalLazyIneqs, act]
    have hb_ok : ∀ iq ∈ revAppend pw.bIneqs (evalLazyIneqs curActs),
        ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
      intro iq hiq
      rw [revAppend_mem] at hiq
      rcases hiq with hiq1 | hiq2
      · exact ⟨(hvt.1 iq hiq1).1, (hvt.1 iq hiq1).2, hw_iq iq hiq1⟩
      · exact hineq iq hiq2
    have hb1_ok : ∀ iq ∈ addGeTerm (revAppend pw.bIneqs (evalLazyIneqs curActs))
        (nodeIdx ij) ([], qMul (3, 4) (vNode ij)),
        ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
      apply addGeTerm_valid _ _ _ env hzIdx_lt
        ⟨fun p hp => by simp at hp, qMul_pos (by norm_num) hv_pos.2⟩ hb_ok
      rw [henv_node ij hij_full]
      simp only [evalTerm, List.map_nil, List.sum_nil, zero_add]
      rw [qMul_val (by norm_num) hv_pos.2, show qVal (3, 4) = 3 / 4 by simp [qVal],
        le_div_iff₀ hu_pos]
      have := hn.1.1
      linarith [show (3 / 4 : ℚ) * qVal (vNode ij) * u = 3 / 4 * (u * qVal (vNode ij)) by ring]
    have hlo_ok : ∀ iq ∈ pw.loTerms.foldl
        (fun ineqs lt => addGeTerm ineqs (nodeIdx ij) lt)
        (addGeTerm (revAppend pw.bIneqs (evalLazyIneqs curActs)) (nodeIdx ij)
          ([], qMul (3, 4) (vNode ij))),
        ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
      have hpres : ∀ (ineqs : List Ineq) (lt : Term),
          (∀ iq ∈ ineqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
          (termValid23 lt ∧ evalTerm env lt ≤ env (nodeIdx ij)) →
          ∀ iq ∈ addGeTerm ineqs (nodeIdx ij) lt,
            ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq :=
        fun ineqs lt hi hlt => addGeTerm_valid ineqs (nodeIdx ij) lt env hzIdx_lt hlt.1 hi hlt.2
      have hfold : ∀ (lts : List Term) (acc : List Ineq),
          (∀ lt ∈ lts, termValid23 lt ∧ evalTerm env lt ≤ env (nodeIdx ij)) →
          (∀ iq ∈ acc, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
          ∀ iq ∈ lts.foldl (fun ineqs lt => addGeTerm ineqs (nodeIdx ij) lt) acc,
            ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
        intro lts
        induction lts with
        | nil => intro acc _ hacc; exact hacc
        | cons lt lts ihl =>
          intro acc hlts hacc
          exact ihl _ (fun lt2 hlt2 => hlts lt2 (List.mem_cons_of_mem _ hlt2))
            (hpres acc lt hacc (hlts lt List.mem_cons_self))
      exact hfold pw.loTerms _ (fun lt hlt =>
        ⟨hvt.2.1 lt hlt, by rw [henv_node ij hij_full]; exact hw_lo lt hlt⟩) hb1_ok
    apply addWindowUpper_valid _ _ _ _ _ env hzIdx_lt hv_pos.2 hvt.2.2 hlo_ok
    · rw [henv_node ij hij_full]; exact hzu_le_vn
    · rw [henv_node ij hij_full]; split_ifs <;> [exact hw_hi; exact hw_hi.le]
  have hnb_next : ∀ ij' ∈ fullOrder, ij' ∉ rest →
      getPiMap ((ij, pOf ij) :: piMap) ij' = pOf ij' ∧
      match (((nodeIdx ij, (loB, hiB)) :: nodeBounds).find?
          (fun (k, _) => k == nodeIdx ij')) with
      | none => False
      | some (_, lo, hi) =>
        0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij' / u ∧ zOf ij' / u ≤ nVal hi := by
    intro ij' hij'_full hij'_not
    by_cases heq : ij' = ij
    · subst heq
      simp only [getPiMap, beq_self_eq_true, List.find?_cons]
      exact ⟨trivial, hloB_p, hhiB_p, hloB_val, hhiB_val⟩
    · have hij'_not_cons : ij' ∉ ij :: rest := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact heq rfl
        · exact hij'_not hmem'
      have hprev := hnb ij' hij'_full hij'_not_cons
      have hne_idx : (nodeIdx ij == nodeIdx ij') = false := by
        rw [beq_eq_false_iff_ne]
        intro hidx
        exact heq (nodeIdx_inj_of_mem_allNodes (mem_allNodes_of_mem_fullOrder hij'_full)
          hij_all hidx.symm)
      have hpi : getPiMap ((ij, pOf ij) :: piMap) ij' = getPiMap piMap ij' := by
        have hne_ij : (ij == ij') = false := beq_false_of_ne (Ne.symm heq)
        simp only [getPiMap, List.find?_cons, hne_ij]
      rw [hpi]
      simp only [List.find?_cons, hne_idx]
      exact hprev
  have hrec_none : ∀ curTs, checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl)
      (toNRat yr) info4 winMap (idx + 1) rL rest (act :: curActs)
      ((ij, pOf ij) :: piMap) ((nodeIdx ij, (loB, hiB)) :: nodeBounds) imax curTs = none := by
    intro curTs
    by_contra hne_rec
    exact ih (idx + 1) rL (act :: curActs) ((ij, pOf ij) :: piMap)
      ((nodeIdx ij, (loB, hiB)) :: nodeBounds) imax curTs
      hrest_ord hrest_nd hrest_sort rfl hact_ok hnb_next himax hne_rec
  apply hne
  refine foldl_option_eq_none_of_mem [false, true] _ (fun p =>
    foldl_option_none (listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [])
      _ (fun _ => rfl)) (pOf ij) (by cases pOf ij <;> simp) (fun x => ?_) (some ts)
  refine foldl_option_eq_none_of_mem
    (listGetD winMap (2 * (nodeIdx ij - 2) + if pOf ij then 1 else 0) []) _
    (fun _ => rfl) pw hpw_mem (fun curTs => ?_) (some x)
  dsimp only
  rw [hfail_false, ite_eq_right (by decide)]
  exact hrec_none curTs

private lemma checkDfs_internal_step_sound (epsRoot : Bool) (xl xr yl yr : Erdos1062Closure.QRat)
    (info4 : List Info4) (info3 : List Info3)
    (u : ℚ) (k4 k3 : ℕ) (pOf : Nat × Nat → Bool) (zOf : Nat × Nat → ℚ)
    (env : Nat → ℚ) (winMap : List (List PreWin))
    (hu_pos : 0 < u)
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (henv0 : env 0 = (4 ^ k4 : ℚ) / u) (henv1 : env 1 = (3 ^ k3 : ℚ) / u)
    (henv_node : ∀ ij ∈ fullOrder, env (nodeIdx ij) = zOf ij / u)
    (hxy_b : (qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) ∧ (qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr))
    (hwinMap_get : ∀ ij ∈ allNodes, ∀ p : Bool,
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
        (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr))
    (ij : Nat × Nat) (rest : List (Nat × Nat))
    (idx : Nat) (piMap : List ((Nat × Nat) × Bool))
    (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term))
    (hlt5 : ij.1 + ij.2 < 5)
    (hij_full : ij ∈ fullOrder) (hij_all : ij ∈ allNodes)
    (hc : nodeIdx ij - 2 < 21 ∧ 98 ≤ u * qVal (vNode ij) ∧
      checkXIntNode (toNRat xl) (toNRat xr) ij
        (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true ∧
      checkYIntNode (toNRat yl) (toNRat yr) ij
        (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true)
    (hn :
      let u_ij := u * qVal (vNode ij)
      let eps_ij := if ij.1 == 0 then epsRoot else true
      (3 / 4 * u_ij ≤ zOf ij ∧ zOf ij ≤ u_ij) ∧
      Erdos1062Lower.hp (pOf ij) (zOf ij) = Erdos1062Lower.kEps eps_ij u_ij ∧
      (ij.1 + ij.2 < 5 →
        (if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2) ≤ zOf ij ∧
        (if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) * zOf (ij.1, ij.2 + 1) ≤ zOf ij) ∧
      (ij.1 + ij.2 < 5 → pOf ij ≠ (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 →
        Erdos1062Lower.tryParity eps_ij u_ij
          (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
          (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1))
          (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 = none) ∧
      (ij.1 + ij.2 < 5 →
        ∃ lam mu, Erdos1062Lower.levelSet (pOf ij) (Erdos1062Lower.kEps eps_ij u_ij) =
            some (lam, mu) ∧ lam ≤ zOf ij ∧ zOf ij < mu ∧
          zOf ij = max (3 / 4 * u_ij) (max lam (max
            ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2))
            ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
              zOf (ij.1, ij.2 + 1))))))
    (hzIdx_lt : nodeIdx ij < 23) (hv_pos : 0 < (vNode ij).1 ∧ 0 < (vNode ij).2)
    (hv_val : qVal (vNode ij) = 1 / ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2))
    (hrest_ord : ∀ a ∈ rest, a ∈ fullOrder) (hrest_nd : rest.Nodup)
    (hrest_sort : rest.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2))
    (hc5_full : (ij.1 + 1, ij.2) ∈ fullOrder) (hc7_full : (ij.1, ij.2 + 1) ∈ fullOrder)
    (hc5_all : (ij.1 + 1, ij.2) ∈ allNodes) (hc7_all : (ij.1, ij.2 + 1) ∈ allNodes)
    (l5_ h5_ l7_ h7_ : NRat)
    (hf5 : nodeBounds.find? (fun (k, _) => k == nodeIdx (ij.1 + 1, ij.2)) =
      some (nodeIdx (ij.1 + 1, ij.2), l5_, h5_))
    (hf7 : nodeBounds.find? (fun (k, _) => k == nodeIdx (ij.1, ij.2 + 1)) =
      some (nodeIdx (ij.1, ij.2 + 1), l7_, h7_))
    (hnb5 : getPiMap piMap (ij.1 + 1, ij.2) = pOf (ij.1 + 1, ij.2) ∧
      0 < l5_.2 ∧ 0 < h5_.2 ∧ nVal l5_ ≤ zOf (ij.1 + 1, ij.2) / u ∧
      zOf (ij.1 + 1, ij.2) / u ≤ nVal h5_)
    (hnb7 : getPiMap piMap (ij.1, ij.2 + 1) = pOf (ij.1, ij.2 + 1) ∧
      0 < l7_.2 ∧ 0 < h7_.2 ∧ nVal l7_ ≤ zOf (ij.1, ij.2 + 1) / u ∧
      zOf (ij.1, ij.2 + 1) / u ≤ nVal h7_)
    (hnb : ∀ ij' ∈ fullOrder, ij' ∉ ij :: rest →
      getPiMap piMap ij' = pOf ij' ∧
      match nodeBounds.find? (fun (k, _) => k == nodeIdx ij') with
      | none => False
      | some (_, lo, hi) => 0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij' / u ∧ zOf ij' / u ≤ nVal hi)
    (himax : ∀ p ∈ imax, p.1 ∈ allNodes ∧
      ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t)
    (hrest_rl0 : (rest.filter (fun ij => ij.1 + ij.2 == 5)).length = 0)
    (ih : ∀ (idx remLeaves : Nat) (curActs : List LazyIneq)
      (piMap : List ((Nat × Nat) × Bool)) (nodeBounds : List (Nat × NRat × NRat))
      (imax : List ((Nat × Nat) × List Term)) (ts : List TaggedTree),
      (∀ ij ∈ rest, ij ∈ fullOrder) → rest.Nodup →
      rest.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) →
      remLeaves = (rest.filter (fun ij => ij.1 + ij.2 == 5)).length →
      (∀ iq ∈ evalLazyIneqs curActs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
      (∀ ij' ∈ fullOrder, ij' ∉ rest →
        getPiMap piMap ij' = pOf ij' ∧
        match nodeBounds.find? (fun (k, _) => k == nodeIdx ij') with
        | none => False
        | some (_, lo, hi) =>
          0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij' / u ∧ zOf ij' / u ≤ nVal hi) →
      (∀ p ∈ imax, p.1 ∈ allNodes ∧
        ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t) →
      checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
        info4 winMap idx remLeaves rest curActs piMap nodeBounds imax ts ≠ none → False)
    (p : Bool) (preActs : List LazyIneq) (hp_eq : p = pOf ij)
    (hpre_ok : ∀ iq ∈ evalLazyIneqs preActs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) :
    let idx5 := nodeIdx (ij.1 + 1, ij.2)
    let idx7 := nodeIdx (ij.1, ij.2 + 1)
    let p5 := getPiMap piMap (ij.1 + 1, ij.2)
    let p7 := getPiMap piMap (ij.1, ij.2 + 1)
    let vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
    let baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
    ∃ pw ∈ listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [],
      let g5 : Nat := if p == p5 then 4 else 6
      let g7 : Nat := if p == p7 then 4 else 6
      let (l5, h5) := evalChildBound nodeBounds idx5 g5
      let (l7, h7) := evalChildBound nodeBounds idx7 g7
      let zLo := nMax (nMax baseVn pw.loMin) (nMax l5 l7)
      let zHi := nMax (nMax baseVn pw.loMax) (nMax h5 h7)
      (nLt vn zLo || (if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo)) = false ∧
      ∀ curTs, checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
        info4 winMap (idx + 1) 0 rest
        (LazyIneq.node pw.bIneqs (nodeIdx ij)
          (lowerTermsFor ij p p5 p7 pw.loTerms) (vNode ij) pw.hiTerm pw.hiStrict :: preActs)
        ((ij, p) :: piMap)
        ((nodeIdx ij, (zLo, nMin zHi (nMin vn pw.hiHi))) :: nodeBounds)
        (imax ++ [(ij, lowerTermsFor ij p p5 p7 pw.loTerms)]) curTs = none := by
  subst hp_eq
  dsimp only
  set idx5 := nodeIdx (ij.1 + 1, ij.2)
  set idx7 := nodeIdx (ij.1, ij.2 + 1)
  set p5 := getPiMap piMap (ij.1 + 1, ij.2)
  set p7 := getPiMap piMap (ij.1, ij.2 + 1)
  set vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
  set baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
  have hvn_p : 0 < vn.2 := by simp [vn]
  have hbase_p : 0 < baseVn.2 := by simp [baseVn]
  have hvn_val : nVal vn = qVal (vNode ij) := by simp [vn, nVal, hv_val]
  have hbase_val : nVal baseVn = 3 / 4 * qVal (vNode ij) := by
    simp only [baseVn, nVal, hv_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; ring
  have hzu_le_vn : zOf ij / u ≤ nVal vn := by
    rw [hvn_val, div_le_iff₀ hu_pos]
    have := hn.1.2
    linarith [show qVal (vNode ij) * u = u * qVal (vNode ij) by ring]
  have hws := windowExprs_sound (ij := ij) (p := pOf ij) (epsRoot := epsRoot)
    (info4 := info4) (info3 := info3) (xl := xl) (xr := xr) (yl := yl) (yr := yr)
    hc.1 hu_pos hc.2.1 ⟨hxl_p.1, hxl_p.2⟩ ⟨hxr_p.1, hxr_p.2⟩
    ⟨hyl_p.1, hyl_p.2⟩ ⟨hyr_p.1, hyr_p.2⟩ hx_lo hx_hi hy_lo hy_hi henv0 henv1
    hc.2.2.1 hc.2.2.2
  rcases hws.2.1 (zOf ij) hn.1.1 hn.1.2 hn.2.1 with ⟨w, hw_mem, hw_iq, hw_lo, hw_hi⟩
  set pw := precomputeWin xl xr yl yr w
  have hweq := hwinMap_get ij hij_all (pOf ij)
  have hpw_mem : pw ∈ listGetD winMap
      (2 * (nodeIdx ij - 2) + if pOf ij then 1 else 0) [] := by
    rw [hweq]; exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
  refine ⟨pw, hpw_mem, ?_⟩
  have hv := windowExprs_valid ij (pOf ij) epsRoot info4 info3 xl xr yl yr w hw_mem
  have hvt := winValid_termValid23 hv
  have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
    ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
    ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
  have hlo_lt : nVal pw.loMin < zOf ij / u := by
    apply preWin_loMin_lt pw xl xr yl yr env rfl
    · intro t ht
      exact windowExprs_loTerms_strict ij (pOf ij) epsRoot info4 info3 xl xr yl yr
        w hw_mem t ht
    · exact ⟨hxl_p.1.le, hxl_p.2⟩
    · exact ⟨hyl_p.1.le, hyl_p.2⟩
    · rw [henv0]; exact hx_lo
    · rw [henv1]; exact hy_lo
    · have h1 := hn.1.1
      have : 0 < u * qVal (vNode ij) := mul_pos hu_pos (by rw [hv_val]; positivity)
      exact div_pos (by linarith) hu_pos
    · exact hw_lo
  set g5 : Nat := if pOf ij == p5 then 4 else 6
  set g7 : Nat := if pOf ij == p7 then 4 else 6
  have hg5_p : 0 < g5 := by dsimp [g5]; split_ifs <;> norm_num
  have hg7_p : 0 < g7 := by dsimp [g7]; split_ifs <;> norm_num
  have hcb5 := evalChildBound_spec hg5_p hf5 hnb5.2.1 hnb5.2.2.1 hnb5.2.2.2.1 hnb5.2.2.2.2
  have hcb7 := evalChildBound_spec hg7_p hf7 hnb7.2.1 hnb7.2.2.1 hnb7.2.2.2.1 hnb7.2.2.2.2
  rcases hcb5 with ⟨hl5_p, hh5_p, hl5_le, hh5_le⟩
  rcases hcb7 with ⟨hl7_p, hh7_p, hl7_le, hh7_le⟩
  set l5 := (evalChildBound nodeBounds idx5 g5).1
  set h5 := (evalChildBound nodeBounds idx5 g5).2
  set l7 := (evalChildBound nodeBounds idx7 g7).1
  set h7 := (evalChildBound nodeBounds idx7 g7).2
  have hl5_p' : 0 < l5.2 := hl5_p
  have hh5_p' : 0 < h5.2 := hh5_p
  have hl7_p' : 0 < l7.2 := hl7_p
  have hh7_p' : 0 < h7.2 := hh7_p
  set zLo := nMax (nMax baseVn pw.loMin) (nMax l5 l7)
  set zHi := nMax (nMax baseVn pw.loMax) (nMax h5 h7)
  have hzLo_p : 0 < zLo.2 := nMax_pos (nMax_pos hbase_p hb.1) (nMax_pos hl5_p' hl7_p')
  have hzHi_p : 0 < zHi.2 := nMax_pos (nMax_pos hbase_p hb.2.1) (nMax_pos hh5_p' hh7_p')
  have hch := hn.2.2.1 hlt5
  have hzLo_val : nVal zLo ≤ zOf ij / u := by
    dsimp only [zLo]
    rw [nMax_val (nMax_pos hbase_p hb.1) (nMax_pos hl5_p' hl7_p'),
      nMax_val hbase_p hb.1, nMax_val hl5_p' hl7_p', hbase_val]
    refine max_le (max_le ?_ hlo_lt.le) (max_le ?_ ?_)
    · rw [le_div_iff₀ hu_pos]; have := hn.1.1
      linarith [show 3 / 4 * qVal (vNode ij) * u = 3 / 4 * (u * qVal (vNode ij)) by ring]
    · refine le_trans hl5_le ?_
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hu_pos]
      have h5c := hch.1; rw [← hnb5.1] at h5c
      dsimp only [g5]
      split_ifs with h <;> simp only [h, ↓reduceIte] at h5c <;>
        norm_num at h5c ⊢ <;> linarith
    · refine le_trans hl7_le ?_
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hu_pos]
      have h7c := hch.2; rw [← hnb7.1] at h7c
      dsimp only [g7]
      split_ifs with h <;> simp only [h, ↓reduceIte] at h7c <;>
        norm_num at h7c ⊢ <;> linarith
  have hzLo_fail : (nLt vn zLo ||
      (if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo)) = false := by
    have h1 : nLt vn zLo = false := by
      rw [Bool.eq_false_iff]; intro hlt
      rw [nLt_iff hvn_p hzLo_p] at hlt; linarith
    have h2 : (if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) = false := by
      cases hs : pw.hiStrict with
      | false =>
        rw [ite_eq_right (by decide), Bool.eq_false_iff]; intro hlt
        rw [nLt_iff hb.2.2.2.1 hzLo_p] at hlt
        have : zOf ij / u ≤ nVal pw.hiHi := le_trans hw_hi.le hb.2.2.2.2.2.2.2
        linarith
      | true =>
        rw [ite_eq_left rfl, Bool.eq_false_iff]; intro hle
        rw [nLe_iff hb.2.2.2.1 hzLo_p] at hle
        have : zOf ij / u < nVal pw.hiHi := lt_of_lt_of_le hw_hi hb.2.2.2.2.2.2.2
        linarith
    simp [h1, h2]
  refine ⟨hzLo_fail, fun curTs => ?_⟩
  rcases hn.2.2.2.2 hlt5 with ⟨lam, mu, hls, hlam_le, hmu_lt, hz_eq⟩
  have hlam_max : lam / u ≤ max (3 / 4 * qVal (vNode ij)) (nVal pw.loMax) :=
    windowExprs_lam_le hc.1 hu_pos hc.2.1 hxl_p hxr_p hyl_p hyr_p
      hx_lo hx_hi hy_lo hy_hi henv0 henv1 hc.2.2.1 hc.2.2.2
      w hw_mem hw_iq hn.1 hw_lo hls hlam_le hmu_lt (nVal pw.loMax) hb.2.2.2.2.2.1
  have hzHi_val : zOf ij / u ≤ nVal zHi := by
    dsimp only [zHi]
    rw [nMax_val (nMax_pos hbase_p hb.2.1) (nMax_pos hh5_p' hh7_p'),
      nMax_val hbase_p hb.2.1, nMax_val hh5_p' hh7_p', hbase_val]
    rw [hz_eq, div_le_iff₀ hu_pos]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have : 3 / 4 * (u * qVal (vNode ij)) = 3 / 4 * qVal (vNode ij) * u := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hu_pos.le
    · exact (div_le_iff₀ hu_pos).mp (le_trans hlam_max (le_max_left _ _))
    · have hh5' : ((g5 : ℚ) * zOf (ij.1 + 1, ij.2)) / u ≤ nVal h5 := by
        rw [← mul_div_assoc']; exact hh5_le
      have h1 : (g5 : ℚ) * zOf (ij.1 + 1, ij.2) ≤
          max (max (3 / 4 * qVal (vNode ij)) (nVal pw.loMax)) (max (nVal h5) (nVal h7)) * u :=
        (div_le_iff₀ hu_pos).mp (le_trans hh5' (le_trans (le_max_left _ _) (le_max_right _ _)))
      rw [← hnb5.1]
      dsimp only [g5] at h1 ⊢
      split_ifs with h <;> simp only [h, ↓reduceIte] at h1 <;>
        norm_num at h1 ⊢ <;> linarith
    · have hh7' : ((g7 : ℚ) * zOf (ij.1, ij.2 + 1)) / u ≤ nVal h7 := by
        rw [← mul_div_assoc']; exact hh7_le
      have h1 : (g7 : ℚ) * zOf (ij.1, ij.2 + 1) ≤
          max (max (3 / 4 * qVal (vNode ij)) (nVal pw.loMax)) (max (nVal h5) (nVal h7)) * u :=
        (div_le_iff₀ hu_pos).mp (le_trans hh7' (le_trans (le_max_right _ _) (le_max_right _ _)))
      rw [← hnb7.1]
      dsimp only [g7] at h1 ⊢
      split_ifs with h <;> simp only [h, ↓reduceIte] at h1 <;>
        norm_num at h1 ⊢ <;> linarith
  set zHiB := nMin zHi (nMin vn pw.hiHi)
  have hzHiB_p : 0 < zHiB.2 := nMin_pos hzHi_p (nMin_pos hvn_p hb.2.2.2.1)
  have hzHiB_val : zOf ij / u ≤ nVal zHiB := by
    rw [nMin_val hzHi_p (nMin_pos hvn_p hb.2.2.2.1), nMin_val hvn_p hb.2.2.2.1]
    exact le_min hzHi_val (le_min hzu_le_vn (le_trans hw_hi.le hb.2.2.2.2.2.2.2))
  set terms := lowerTermsFor ij (pOf ij) p5 p7 pw.loTerms
  have hterms_v : ∀ t ∈ terms, termValid23 t :=
    lowerTermsFor_valid ij (pOf ij) p5 p7 pw.loTerms hc5_all hc7_all hvt.2.1
  have hterms_le : ∀ t ∈ terms, evalTerm env t ≤ env (nodeIdx ij) := by
    intro t ht
    rw [henv_node ij hij_full]
    simp only [terms, lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at ht
    rcases ht with (rfl | hmem) | rfl | rfl
    · simp only [evalTerm, List.map_nil, List.sum_nil, zero_add]
      rw [qMul_val (by norm_num) hv_pos.2, show qVal (3, 4) = 3 / 4 by simp [qVal],
        le_div_iff₀ hu_pos]
      have := hn.1.1
      linarith [show (3 / 4 : ℚ) * qVal (vNode ij) * u = 3 / 4 * (u * qVal (vNode ij)) by ring]
    · exact hw_lo t hmem
    · simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, henv_node _ hc5_full]
      have hq0 : qVal (0, 1) = 0 := by simp [qVal]
      have hq46 : qVal (if pOf ij == p5 then (4, 1) else (6, 1)) =
          if pOf ij == p5 then (4 : ℚ) else 6 := by split_ifs <;> simp [qVal]
      rw [hq0, add_zero, hq46, ← mul_div_assoc, div_le_div_iff_of_pos_right hu_pos]
      simp only [p5, hnb5.1]
      exact hch.1
    · simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, henv_node _ hc7_full]
      have hq0 : qVal (0, 1) = 0 := by simp [qVal]
      have hq46 : qVal (if pOf ij == p7 then (4, 1) else (6, 1)) =
          if pOf ij == p7 then (4 : ℚ) else 6 := by split_ifs <;> simp [qVal]
      rw [hq0, add_zero, hq46, ← mul_div_assoc, div_le_div_iff_of_pos_right hu_pos]
      simp only [p7, hnb7.1]
      exact hch.2
  have hact_ok : ∀ iq ∈ evalLazyIneqs (LazyIneq.node pw.bIneqs (nodeIdx ij)
      terms (vNode ij) pw.hiTerm pw.hiStrict :: preActs),
      ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
    simp only [evalLazyIneqs]
    have hb_ok : ∀ iq ∈ revAppend pw.bIneqs (evalLazyIneqs preActs),
        ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
      intro iq hiq
      rw [revAppend_mem] at hiq
      rcases hiq with hiq1 | hiq2
      · exact ⟨(hvt.1 iq hiq1).1, (hvt.1 iq hiq1).2, hw_iq iq hiq1⟩
      · exact hpre_ok iq hiq2
    have hterms_ok : ∀ iq ∈ terms.foldl
        (fun ineqs t => addGeTerm ineqs (nodeIdx ij) t)
        (revAppend pw.bIneqs (evalLazyIneqs preActs)),
        ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
      have hfold : ∀ (ts0 : List Term) (acc : List Ineq),
          (∀ t ∈ ts0, termValid23 t ∧ evalTerm env t ≤ env (nodeIdx ij)) →
          (∀ iq ∈ acc, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
          ∀ iq ∈ ts0.foldl (fun ineqs t => addGeTerm ineqs (nodeIdx ij) t) acc,
            ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
        intro ts0
        induction ts0 with
        | nil => intro acc _ hacc; exact hacc
        | cons t ts ihl =>
          intro acc hts hacc
          exact ihl _ (fun t2 ht2 => hts t2 (List.mem_cons_of_mem _ ht2))
            (addGeTerm_valid acc (nodeIdx ij) t env hzIdx_lt
              (hts t List.mem_cons_self).1 hacc (hts t List.mem_cons_self).2)
      exact hfold terms _ (fun t ht => ⟨hterms_v t ht, hterms_le t ht⟩) hb_ok
    apply addWindowUpper_valid _ _ _ _ _ env hzIdx_lt hv_pos.2 hvt.2.2 hterms_ok
    · rw [henv_node ij hij_full]; exact hzu_le_vn
    · rw [henv_node ij hij_full]; split_ifs <;> [exact hw_hi; exact hw_hi.le]
  have himax_new : ∃ t ∈ terms, termValid23 t ∧ env (nodeIdx ij) ≤ evalTerm env t := by
    rw [henv_node ij hij_full]
    have hmax_cases : zOf ij = 3 / 4 * (u * qVal (vNode ij)) ∨ zOf ij = lam ∨
        zOf ij = (if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
          zOf (ij.1 + 1, ij.2) ∨
        zOf ij = (if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
          zOf (ij.1, ij.2 + 1) := by
      rcases max_cases (3 / 4 * (u * qVal (vNode ij)))
        (max lam (max ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
            zOf (ij.1 + 1, ij.2))
          ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
            zOf (ij.1, ij.2 + 1)))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (hz_eq.trans h)
      · rcases max_cases lam (max
          ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2))
          ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
            zOf (ij.1, ij.2 + 1))) with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inl (hz_eq.trans (h.trans h2)))
        · rcases max_cases
            ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2))
            ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
              zOf (ij.1, ij.2 + 1)) with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact Or.inr (Or.inr (Or.inl (hz_eq.trans (h.trans (h2.trans h3)))))
          · exact Or.inr (Or.inr (Or.inr (hz_eq.trans (h.trans (h2.trans h3)))))
    have hbase_eval : evalTerm env ([], qMul (3, 4) (vNode ij)) = 3 / 4 * qVal (vNode ij) := by
      simp only [evalTerm, List.map_nil, List.sum_nil, zero_add]
      rw [qMul_val (by norm_num) hv_pos.2]
      simp [qVal]
    rcases hmax_cases with hcase | hcase | hcase | hcase
    · refine ⟨([], qMul (3, 4) (vNode ij)), ?_, hterms_v _ ?_, ?_⟩
      · simp [terms, lowerTermsFor]
      · simp [terms, lowerTermsFor]
      · rw [hcase, hbase_eval, div_le_iff₀ hu_pos]; ring_nf; exact le_rfl
    · set B := pw.loTerms.foldl (fun m t => max m (evalTerm env t)) (0 : ℚ)
      have hB_le : ∀ t ∈ pw.loTerms, evalTerm env t ≤ B := by
        intro t ht
        have hpres : ∀ (m : ℚ) (t' : Term), evalTerm env t ≤ m →
            evalTerm env t ≤ max m (evalTerm env t') := fun m _ hm => le_max_of_le_left hm
        exact foldl_prop_of_mem pw.loTerms _ (fun m => evalTerm env t ≤ m)
          hpres t ht (fun m => le_max_right _ _) 0
      have hlam_B := windowExprs_lam_le hc.1 hu_pos hc.2.1 hxl_p hxr_p hyl_p hyr_p
        hx_lo hx_hi hy_lo hy_hi henv0 henv1 hc.2.2.1 hc.2.2.2
        w hw_mem hw_iq hn.1 hw_lo hls hlam_le hmu_lt B hB_le
      by_cases hle34 : lam / u ≤ 3 / 4 * qVal (vNode ij)
      · refine ⟨([], qMul (3, 4) (vNode ij)), ?_, hterms_v _ ?_, ?_⟩
        · simp [terms, lowerTermsFor]
        · simp [terms, lowerTermsFor]
        · rw [hcase, hbase_eval]; exact hle34
      · have hlam_le_B : lam / u ≤ B := by
          rcases max_cases (3 / 4 * qVal (vNode ij)) B with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm] at hlam_B; exact absurd hlam_B hle34
          · rw [hm] at hlam_B; exact hlam_B
        have hB_pos : 0 < B := by
          have h34 : 0 < 3 / 4 * qVal (vNode ij) :=
            mul_pos (by norm_num) (by rw [hv_val]; positivity)
          linarith
        have hB_mem : ∃ t ∈ pw.loTerms, B = evalTerm env t := by
          have haux : ∀ (ts : List Term) (m : ℚ),
              (∃ t ∈ ts, ts.foldl (fun a t => max a (evalTerm env t)) m = evalTerm env t) ∨
              ts.foldl (fun a t => max a (evalTerm env t)) m = m := by
            intro ts
            induction ts with
            | nil => intro m; exact Or.inr rfl
            | cons t1 ts1 ih1 =>
              intro m
              simp only [List.foldl_cons]
              rcases ih1 (max m (evalTerm env t1)) with ⟨t2, ht2, heq2⟩ | heq
              · exact Or.inl ⟨t2, List.mem_cons_of_mem _ ht2, heq2⟩
              · rcases max_cases m (evalTerm env t1) with ⟨hm1, _⟩ | ⟨hm1, _⟩
                · exact Or.inr (heq.trans hm1)
                · exact Or.inl ⟨t1, List.mem_cons_self, heq.trans hm1⟩
          rcases haux pw.loTerms 0 with h1 | h0
          · exact h1
          · exact absurd h0 hB_pos.ne'
        rcases hB_mem with ⟨t, ht_mem, ht_eq⟩
        have ht_in : t ∈ terms := by simp [terms, lowerTermsFor, ht_mem]
        exact ⟨t, ht_in, hterms_v t ht_in, by rw [hcase, ← ht_eq]; exact hlam_le_B⟩
    · refine ⟨([(idx5, if pOf ij == p5 then (4, 1) else (6, 1))], (0, 1)), ?_, hterms_v _ ?_, ?_⟩
      · simp [terms, lowerTermsFor, idx5]
      · simp [terms, lowerTermsFor, idx5]
      · simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, idx5, henv_node _ hc5_full]
        rw [hcase, ← hnb5.1]
        split_ifs <;> simp [qVal] <;> ring_nf <;> exact le_rfl
    · refine ⟨([(idx7, if pOf ij == p7 then (4, 1) else (6, 1))], (0, 1)), ?_, hterms_v _ ?_, ?_⟩
      · simp [terms, lowerTermsFor, idx7]
      · simp [terms, lowerTermsFor, idx7]
      · simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, idx7, henv_node _ hc7_full]
        rw [hcase, ← hnb7.1]
        split_ifs <;> simp [qVal] <;> ring_nf <;> exact le_rfl
  have hnb_next : ∀ ij' ∈ fullOrder, ij' ∉ rest →
      getPiMap ((ij, pOf ij) :: piMap) ij' = pOf ij' ∧
      match (((nodeIdx ij, (zLo, zHiB)) :: nodeBounds).find?
          (fun (k, _) => k == nodeIdx ij')) with
      | none => False
      | some (_, lo, hi) =>
        0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij' / u ∧ zOf ij' / u ≤ nVal hi := by
    intro ij' hij'_full hij'_not
    by_cases heq : ij' = ij
    · subst heq
      simp only [getPiMap, beq_self_eq_true, List.find?_cons]
      exact ⟨trivial, hzLo_p, hzHiB_p, hzLo_val, hzHiB_val⟩
    · have hij'_not_cons : ij' ∉ ij :: rest := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact heq rfl
        · exact hij'_not hmem'
      have hprev := hnb ij' hij'_full hij'_not_cons
      have hne_idx : (nodeIdx ij == nodeIdx ij') = false := by
        rw [beq_eq_false_iff_ne]
        intro hidx
        exact heq (nodeIdx_inj_of_mem_allNodes
          (mem_allNodes_of_mem_fullOrder hij'_full) hij_all hidx.symm)
      have hpi : getPiMap ((ij, pOf ij) :: piMap) ij' = getPiMap piMap ij' := by
        have hne_ij : (ij == ij') = false := beq_false_of_ne (Ne.symm heq)
        simp only [getPiMap, List.find?_cons, hne_ij]
      rw [hpi]
      simp only [List.find?_cons, hne_idx]
      exact hprev
  have himax_next : ∀ p0 ∈ imax ++ [(ij, terms)], p0.1 ∈ allNodes ∧
      ∃ t ∈ p0.2, termValid23 t ∧ env (nodeIdx p0.1) ≤ evalTerm env t := by
    intro p0 hp0
    rw [List.mem_append, List.mem_singleton] at hp0
    rcases hp0 with hp0_old | rfl
    · exact himax p0 hp0_old
    · exact ⟨hij_all, himax_new⟩
  by_contra hne_rec
  exact ih (idx + 1) 0
    (LazyIneq.node pw.bIneqs (nodeIdx ij) terms (vNode ij) pw.hiTerm pw.hiStrict :: preActs)
    ((ij, pOf ij) :: piMap)
    ((nodeIdx ij, (zLo, zHiB)) :: nodeBounds)
    (imax ++ [(ij, terms)]) curTs
    hrest_ord hrest_nd hrest_sort hrest_rl0.symm hact_ok hnb_next himax_next hne_rec

lemma checkDfs_sound (epsRoot : Bool) (xl xr yl yr : Erdos1062Closure.QRat)
    (info4 : List Info4) (info3 : List Info3) (trees : List TaggedTree)
    (u : ℚ) (k4 k3 : ℕ) (pOf : Nat × Nat → Bool) (zOf : Nat × Nat → ℚ)
    (hu_pos : 0 < u) (hu_T0 : (Erdos1062Lower.T0 : ℚ) ≤ u)
    (hxl_p : 0 < xl.1 ∧ 0 < xl.2) (hxr_p : 0 < xr.1 ∧ 0 < xr.2)
    (hyl_p : 0 < yl.1 ∧ 0 < yl.2) (hyr_p : 0 < yr.1 ∧ 0 < yr.2)
    (hx_lo : qVal xl < (4 ^ k4 : ℚ) / u) (hx_hi : (4 ^ k4 : ℚ) / u ≤ qVal xr)
    (hy_lo : qVal yl < (3 ^ k3 : ℚ) / u) (hy_hi : (3 ^ k3 : ℚ) / u ≤ qVal yr)
    (hchk4 : (List.range 21).all (fun k =>
      checkXIntNode (toNRat xl) (toNRat xr) (listGetD allNodes k (0, 0))
        (listGetD info4 k ⟨0, false, 0, false⟩)) = true)
    (hchk3 : (List.range 21).all (fun k =>
      checkYIntNode (toNRat yl) (toNRat yr) (listGetD allNodes k (0, 0))
        (listGetD info3 k ⟨0, false, 0, false⟩)) = true)
    (hnodes : ∀ ij ∈ fullOrder,
      let u_ij := u * qVal (vNode ij)
      let eps_ij := if ij.1 == 0 then epsRoot else true
      (3 / 4 * u_ij ≤ zOf ij ∧ zOf ij ≤ u_ij) ∧
      Erdos1062Lower.hp (pOf ij) (zOf ij) = Erdos1062Lower.kEps eps_ij u_ij ∧
      (ij.1 + ij.2 < 5 →
        (if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2) ≤ zOf ij ∧
        (if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) * zOf (ij.1, ij.2 + 1) ≤ zOf ij) ∧
      (ij.1 + ij.2 < 5 → pOf ij ≠ (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 →
        Erdos1062Lower.tryParity eps_ij u_ij
          (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
          (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1))
          (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 = none) ∧
      (ij.1 + ij.2 < 5 →
        ∃ lam mu, Erdos1062Lower.levelSet (pOf ij) (Erdos1062Lower.kEps eps_ij u_ij) =
            some (lam, mu) ∧ lam ≤ zOf ij ∧ zOf ij < mu ∧
          zOf ij = max (3 / 4 * u_ij) (max lam (max
            ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) * zOf (ij.1 + 1, ij.2))
            ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
              zOf (ij.1, ij.2 + 1))))))
    (hroot : ∀ q : Bool, Erdos1062Lower.tryParity epsRoot u
      (pOf (1, 0), zOf (1, 0)) (pOf (0, 1), zOf (0, 1)) q = none)
    (hdfs : checkDfs epsRoot xl xr yl yr info4 info3 trees = true) : False := by
  let env : Nat → ℚ := fun k =>
    if k = 0 then (4 ^ k4 : ℚ) / u
    else if k = 1 then (3 ^ k3 : ℚ) / u
    else match fullOrder.find? (fun ij => nodeIdx ij == k) with
    | some ij => zOf ij / u
    | none => 0
  have henv0 : env 0 = (4 ^ k4 : ℚ) / u := rfl
  have henv1 : env 1 = (3 ^ k3 : ℚ) / u := by simp [env]
  have henv_node : ∀ ij ∈ fullOrder, env (nodeIdx ij) = zOf ij / u := by
    intro ij hij
    have hge2 := nodeIdx_ge2 ij
    simp [env, show nodeIdx ij ≠ 0 by omega, show nodeIdx ij ≠ 1 by omega,
      find_fullOrder_nodeIdx hij]
  have henv_nn : ∀ k < 23, 0 ≤ env k := by
    intro k _
    dsimp [env]
    split_ifs with h0 h1
    · positivity
    · positivity
    · cases hf : fullOrder.find? (fun ij => nodeIdx ij == k) with
      | none => exact le_rfl
      | some ij =>
        have hij := List.mem_of_find?_eq_some hf
        have h1 := (hnodes ij hij).1.1
        have hvp : 0 ≤ qVal (vNode ij) := by rw [vNode_val]; positivity
        exact div_nonneg (by nlinarith) hu_pos.le
  have hxy_b : (qVal xl ≤ env 0 ∧ env 0 ≤ qVal xr) ∧ (qVal yl ≤ env 1 ∧ env 1 ≤ qVal yr) :=
    ⟨⟨hx_lo.le, hx_hi⟩, ⟨hy_lo.le, hy_hi⟩⟩
  let winMap : List (List PreWin) :=
    allNodes.flatMap fun ij =>
      [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map
         (precomputeWin xl xr yl yr),
       (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map
         (precomputeWin xl xr yl yr)]
  have hwinMap_get : ∀ ij ∈ allNodes, ∀ p : Bool,
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
        (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map
          (precomputeWin xl xr yl yr) := by
    intro ij hij p
    rcases List.mem_iff_getElem.mp hij with ⟨k, hk_lt, hij_eq⟩
    have hk21 : k < 21 := by simpa [allNodes_len] using hk_lt
    have hnidx := List.all_eq_true.mp allNodes_nodeIdx k (List.mem_range.mpr hk21)
    simp only [beq_iff_eq] at hnidx
    have hget : ij = listGetD allNodes k (0, 0) :=
      hij_eq.symm.trans (listGetD_eq_getElem allNodes k (0, 0) hk_lt).symm
    rw [← hget] at hnidx
    have hk_eq : nodeIdx ij - 2 = k := by omega
    rw [hk_eq]
    have hres := listGetD_flatMap2 allNodes
      (fun a => (windowExprs a false epsRoot info4 info3 xl xr yl yr).map
        (precomputeWin xl xr yl yr))
      (fun a => (windowExprs a true epsRoot info4 info3 xl xr yl yr).map
        (precomputeWin xl xr yl yr))
      k p hk_lt
    rw [listGetD_eq_getElem allNodes k _ hk_lt, hij_eq] at hres
    cases p <;> exact hres
  have hnode_chk : ∀ ij ∈ allNodes,
      nodeIdx ij - 2 < 21 ∧
      98 ≤ u * qVal (vNode ij) ∧
      checkXIntNode (toNRat xl) (toNRat xr) ij
        (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true ∧
      checkYIntNode (toNRat yl) (toNRat yr) ij
        (listGetD info3 (nodeIdx ij - 2) ⟨0, false, 0, false⟩) = true := by
    intro ij hij
    rcases List.mem_iff_getElem.mp hij with ⟨k, hk_lt, hij_eq⟩
    have hk21 : k < 21 := by simpa [allNodes_len] using hk_lt
    have hsum := List.all_eq_true.mp allNodes_sum_le_5 ij hij
    simp only [decide_eq_true_eq] at hsum
    have hnidx := List.all_eq_true.mp allNodes_nodeIdx k (List.mem_range.mpr hk21)
    simp only [beq_iff_eq] at hnidx
    have hget : ij = listGetD allNodes k (0, 0) :=
      hij_eq.symm.trans (listGetD_eq_getElem allNodes k (0, 0) hk_lt).symm
    rw [← hget] at hnidx
    have hc4 := List.all_eq_true.mp hchk4 k (List.mem_range.mpr hk21)
    have hc3 := List.all_eq_true.mp hchk3 k (List.mem_range.mpr hk21)
    rw [← hget] at hc4 hc3
    have hden_le : (5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2 ≤ 7 ^ 5 := by
      have h57 : 5 ^ ij.1 * 7 ^ ij.2 ≤ 7 ^ (ij.1 + ij.2) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      have h75 : 7 ^ (ij.1 + ij.2) ≤ 7 ^ 5 :=
        Nat.pow_le_pow_right (by norm_num) hsum
      exact_mod_cast le_trans h57 h75
    have hT0_val : (Erdos1062Lower.T0 : ℚ) = 2 * 7 ^ 7 := by
      simp [Erdos1062Lower.T0]; norm_num
    have hu_ij : 98 ≤ u * qVal (vNode ij) := by
      rw [vNode_val, mul_one_div, le_div_iff₀ (by positivity)]
      have : (98 : ℚ) * ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2) ≤ 98 * 7 ^ 5 := by
        nlinarith
      linarith [hu_T0, hT0_val]
    have hk_eq : nodeIdx ij - 2 = k := by omega
    rw [hk_eq]
    exact ⟨hk21, hu_ij, hc4, hc3⟩
  have hgo : ∀ (order : List (Nat × Nat)) (idx remLeaves : Nat) (curActs : List LazyIneq)
      (piMap : List ((Nat × Nat) × Bool)) (nodeBounds : List (Nat × NRat × NRat))
      (imax : List ((Nat × Nat) × List Term)) (ts : List TaggedTree),
      (∀ ij ∈ order, ij ∈ fullOrder) → order.Nodup →
      order.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) →
      remLeaves = (order.filter (fun ij => ij.1 + ij.2 == 5)).length →
      (∀ iq ∈ evalLazyIneqs curActs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq) →
      (∀ ij ∈ fullOrder, ij ∉ order →
        getPiMap piMap ij = pOf ij ∧
        match nodeBounds.find? (fun (k, _) => k == nodeIdx ij) with
        | none => False
        | some (_, lo, hi) => 0 < lo.2 ∧ 0 < hi.2 ∧ nVal lo ≤ zOf ij / u ∧ zOf ij / u ≤ nVal hi) →
      (∀ p ∈ imax, p.1 ∈ allNodes ∧
        ∃ t ∈ p.2, termValid23 t ∧ env (nodeIdx p.1) ≤ evalTerm env t) →
      checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
        info4 winMap idx remLeaves order curActs piMap nodeBounds imax ts ≠ none →
      False := by
    intro order
    induction order with
    | nil =>
      intro idx remLeaves curActs piMap nodeBounds imax ts _ _ _ _ hineq hnb himax hne
      exact checkDfs_nil_sound epsRoot xl xr yl yr info4 info3 u k4 k3 pOf zOf env winMap
        hu_pos hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi henv0 henv1 henv_node henv_nn
        hxy_b hwinMap_get hnode_chk hroot idx remLeaves curActs piMap nodeBounds imax ts
        hineq hnb himax hne
    | cons ij rest ih =>
      intro idx remLeaves curActs piMap nodeBounds imax ts
        hord hnodup hsort hrem hineq hnb himax hne
      have hij_full : ij ∈ fullOrder := hord ij List.mem_cons_self
      have hij_all : ij ∈ allNodes := mem_allNodes_of_mem_fullOrder hij_full
      have hc := hnode_chk ij hij_all
      have hn := hnodes ij hij_full
      have hzIdx_lt : nodeIdx ij < 23 := nodeIdx_lt23_of_mem hij_all
      have hv_pos : 0 < (vNode ij).1 ∧ 0 < (vNode ij).2 := vNode_pos ij
      have hv_val : qVal (vNode ij) = 1 / ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2) := vNode_val ij
      have hsum_le : ij.1 + ij.2 ≤ 5 :=
        by simpa using List.all_eq_true.mp allNodes_sum_le_5 ij hij_all
      have hrest_ord : ∀ a ∈ rest, a ∈ fullOrder :=
        fun a ha => hord a (List.mem_cons_of_mem _ ha)
      have hrest_nd : rest.Nodup := hnodup.of_cons
      have hrest_sort : rest.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) :=
        hsort.of_cons
      by_cases hleaf : ij.1 + ij.2 = 5
      · exact checkDfs_leaf_sound epsRoot xl xr yl yr info4 info3 u k4 k3 pOf zOf env winMap
          hu_pos hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi henv0 henv1 henv_node henv_nn
          hxy_b hwinMap_get ij rest idx remLeaves curActs piMap nodeBounds imax ts
          hleaf hij_full hij_all hc ⟨hn.1, hn.2.1⟩ hzIdx_lt hv_pos hv_val
          hrest_ord hrest_nd hrest_sort hrem hineq hnb himax ih hne
      · unfold checkDfsGo at hne
        dsimp only at hne
        split at hne
        · rename_i res hhe
          split at hhe
          · split_ifs at hhe with hcf
            simp only [Bool.and_eq_true] at hcf
            exact checkFarkas_sound (evalLazyIneqs curActs) _ env hineq henv_nn hcf.2
          · simp at hhe
        have hlt5 : ij.1 + ij.2 < 5 := by omega
        have hrest_nil : rest.filter (fun x => x.1 + x.2 == 5) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          simp only [beq_iff_eq]
          have hle := List.rel_of_pairwise_cons hsort ha
          omega
        have hrest_rl0 : (rest.filter (fun x => x.1 + x.2 == 5)).length = 0 := by
          rw [hrest_nil]; rfl
        have hrl0 : remLeaves = 0 := by
          rw [hrem]
          have : (ij :: rest).filter (fun x => x.1 + x.2 == 5) = [] := by
            rw [List.filter_cons]
            have hbf : (ij.1 + ij.2 == 5) = false := beq_false_of_ne hleaf
            rw [hbf]; exact hrest_nil
          rw [this]; rfl
        rw [hrl0] at hne
        dsimp only at hne
        have hc5_full : (ij.1 + 1, ij.2) ∈ fullOrder :=
          (mem_children_of_mem_fullOrder hij_full hlt5).1
        have hc7_full : (ij.1, ij.2 + 1) ∈ fullOrder :=
          (mem_children_of_mem_fullOrder hij_full hlt5).2
        have hc5_all : (ij.1 + 1, ij.2) ∈ allNodes := mem_allNodes_of_mem_fullOrder hc5_full
        have hc7_all : (ij.1, ij.2 + 1) ∈ allNodes := mem_allNodes_of_mem_fullOrder hc7_full
        have hc5_not : (ij.1 + 1, ij.2) ∉ ij :: rest := by
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | h1
          · have := congrArg Prod.fst h1; simp at this
          · have := List.rel_of_pairwise_cons hsort h1; simp at this
        have hc7_not : (ij.1, ij.2 + 1) ∉ ij :: rest := by
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | h1
          · have := congrArg Prod.snd h1; simp at this
          · have := List.rel_of_pairwise_cons hsort h1; simp at this
        have hnb5 := hnb (ij.1 + 1, ij.2) hc5_full hc5_not
        have hnb7 := hnb (ij.1, ij.2 + 1) hc7_full hc7_not
        dsimp only at hnb5 hnb7
        cases hf5 : nodeBounds.find? (fun (k, _) => k == nodeIdx (ij.1 + 1, ij.2)) with
        | none => rw [hf5] at hnb5; exact hnb5.2.elim
        | some e5 =>
          rcases e5 with ⟨k5, l5_, h5_⟩
          have hk5 : k5 = nodeIdx (ij.1 + 1, ij.2) := by simpa using List.find?_some hf5
          subst hk5; rw [hf5] at hnb5
          cases hf7 : nodeBounds.find? (fun (k, _) => k == nodeIdx (ij.1, ij.2 + 1)) with
          | none => rw [hf7] at hnb7; exact hnb7.2.elim
          | some e7 =>
            rcases e7 with ⟨k7, l7_, h7_⟩
            have hk7 : k7 = nodeIdx (ij.1, ij.2 + 1) := by simpa using List.find?_some hf7
            subst hk7; rw [hf7] at hnb7
            set i4 := listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩
            set pPref := i4.p4
            set idx5 := nodeIdx (ij.1 + 1, ij.2)
            set idx7 := nodeIdx (ij.1, ij.2 + 1)
            set p5 := getPiMap piMap (ij.1 + 1, ij.2)
            set p7 := getPiMap piMap (ij.1, ij.2 + 1)
            set vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
            set baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
            have hvn_p : 0 < vn.2 := by simp [vn]
            have hbase_p : 0 < baseVn.2 := by simp [baseVn]
            have hvn_val : nVal vn = qVal (vNode ij) := by simp [vn, nVal, hv_val]
            have hbase_val : nVal baseVn = 3 / 4 * qVal (vNode ij) := by
              simp only [baseVn, nVal, hv_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; ring
            have hnode_step_none :=
              checkDfs_internal_step_sound epsRoot xl xr yl yr info4 info3 u k4 k3 pOf zOf
                env winMap hu_pos hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi
                henv0 henv1 henv_node hxy_b hwinMap_get ij rest idx piMap nodeBounds imax
                hlt5 hij_full hij_all hc hn hzIdx_lt hv_pos hv_val hrest_ord hrest_nd
                hrest_sort hc5_full hc7_full hc5_all hc7_all l5_ h5_ l7_ h7_ hf5 hf7
                hnb5 hnb7 hnb himax hrest_rl0 ih
            set winsPref := listGetD winMap (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []
            set winsAlt := listGetD winMap (2 * (nodeIdx ij - 2) + if !pPref then 1 else 0) []
            set stepPref : Option (List TaggedTree) × Bool → PreWin →
                Option (List TaggedTree) × Bool := fun (st, cf) pw' =>
              match st with
              | none => (none, cf)
              | some curTs =>
                let g5 : Nat := if pPref == p5 then 4 else 6
                let g7 : Nat := if pPref == p7 then 4 else 6
                let (l5, h5) := evalChildBound nodeBounds idx5 g5
                let (l7, h7) := evalChildBound nodeBounds idx7 g7
                let zLo := nMax (nMax baseVn pw'.loMin) (nMax l5 l7)
                let zHi := nMax (nMax baseVn pw'.loMax) (nMax h5 h7)
                if nLt vn zLo || (if pw'.hiStrict then nLe pw'.hiHi zLo else nLt pw'.hiHi zLo)
                  then (some curTs, true)
                else
                  let cf' := cf || nLt vn zHi ||
                    (if pw'.hiStrict then nLe pw'.hiLo zHi else nLt pw'.hiLo zHi)
                  let terms := lowerTermsFor ij pPref p5 p7 pw'.loTerms
                  let act := LazyIneq.node pw'.bIneqs (nodeIdx ij) terms (vNode ij)
                    pw'.hiTerm pw'.hiStrict
                  (checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
                    info4 winMap (idx + 1) 0 rest (act :: curActs) ((ij, pPref) :: piMap)
                    ((nodeIdx ij, (zLo, nMin zHi (nMin vn pw'.hiHi))) :: nodeBounds)
                    (imax ++ [(ij, terms)]) curTs, cf')
            set stepAlt : Option (List TaggedTree) → List LazyIneq → PreWin →
                Option (List TaggedTree) := fun st3 preActs pw2 =>
              match st3 with
              | none => none
              | some curTs =>
                let g5a : Nat := if (!pPref) == p5 then 4 else 6
                let g7a : Nat := if (!pPref) == p7 then 4 else 6
                let (l5a, h5a) := evalChildBound nodeBounds idx5 g5a
                let (l7a, h7a) := evalChildBound nodeBounds idx7 g7a
                let z2Lo := nMax (nMax baseVn pw2.loMin) (nMax l5a l7a)
                let z2Hi := nMax (nMax baseVn pw2.loMax) (nMax h5a h7a)
                if nLt vn z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo)
                  then some curTs
                else
                  let terms2 := lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                  let act := LazyIneq.node pw2.bIneqs (nodeIdx ij) terms2 (vNode ij)
                    pw2.hiTerm pw2.hiStrict
                  checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
                    info4 winMap (idx + 1) 0 rest (act :: preActs) ((ij, !pPref) :: piMap)
                    ((nodeIdx ij, (z2Lo, nMin z2Hi (nMin vn pw2.hiHi))) :: nodeBounds)
                    (imax ++ [(ij, terms2)]) curTs
            set step1 : Option (List TaggedTree) → PreWin → Option (List TaggedTree) :=
              fun st pw =>
                let g5 : Nat := if pPref == p5 then 4 else 6
                let g7 : Nat := if pPref == p7 then 4 else 6
                let h5 := (evalChildBound nodeBounds idx5 g5).2
                let h7 := (evalChildBound nodeBounds idx7 g7).2
                let terms := lowerTermsFor ij pPref p5 p7 pw.loTerms
                let getTHi (t : Term) : NRat :=
                  match t.1 with
                  | [] => baseVn
                  | [(k, _)] =>
                    if k == 0 || k == 1 then
                      (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                    else if k == idx5 then h5
                    else h7
                  | _ => (0, 1)
                let failOpts := terms.foldl (fun facc t =>
                  let tHi := getTHi t
                  let f1 := if nLt vn tHi then facc ++ [[failIneqFirst t (vNode ij)]] else facc
                  if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                    f1 ++ [[failIneqSecond t pw.hiTerm pw.hiStrict]]
                  else f1) []
                failOpts.foldl (fun st2 fIneqs =>
                  winsAlt.foldl (fun st3 pw2 =>
                    stepAlt st3 (LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs) pw2)
                    st2) st
            have hstepAlt_none : ∀ preActs pw2, stepAlt none preActs pw2 = none :=
              fun _ _ => rfl
            have hstep1_none : ∀ pw, step1 none pw = none := by
              intro pw
              dsimp [step1]
              refine foldl_option_none _ _ (fun fIneqs =>
                foldl_option_none winsAlt _
                  (hstepAlt_none (LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs)))
            have hfrom_stNone : ∀ (res : Option (List TaggedTree) × Bool),
                res.1 = none →
                (if !res.2 then res.1 else
                  let stAfter1 := winsPref.foldl step1 res.1
                  if !winsPref.isEmpty then stAfter1
                  else winsAlt.foldl (fun st3 pw2 => stepAlt st3 curActs pw2) stAfter1) = none := by
              intro res hres
              rw [hres]
              split_ifs
              · rfl
              · exact foldl_option_none winsPref step1 hstep1_none
              · rw [foldl_option_none winsPref step1 hstep1_none]
                exact foldl_option_none winsAlt _ (hstepAlt_none curActs)
            by_cases hp : pPref = pOf ij
            · rcases hnode_step_none pPref curActs hp hineq with
                ⟨pw, hpw_mem, hno_fail, hrec_none⟩
              have hst_none : (winsPref.foldl stepPref (some ts, winsPref.isEmpty)).1 = none := by
                refine foldl_option_bool_eq_none_of_mem winsPref stepPref (fun _ _ => rfl)
                  pw hpw_mem (fun curTs cf => ?_) _
                dsimp only [stepPref]
                exact (congrArg Prod.fst (ite_false_eq hno_fail)).trans (hrec_none curTs)
              exact hne (hfrom_stNone _ hst_none)
            · have hp_alt : (!pPref) = pOf ij := by
                cases hp1 : pPref <;> cases hp2 : pOf ij <;> simp [hp1, hp2] at hp ⊢
              set res := winsPref.foldl stepPref (some ts, winsPref.isEmpty)
              cases hres1 : res.1 with
              | none => exact hne (hfrom_stNone res hres1)
              | some ts' =>
                have htry : Erdos1062Lower.tryParity (if ij.1 == 0 then epsRoot else true)
                    (u * qVal (vNode ij)) (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
                    (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1)) pPref = none :=
                  hn.2.2.2.1 hlt5 (Ne.symm hp)
                have hws := windowExprs_sound (ij := ij) (p := pPref) (epsRoot := epsRoot)
                  (info4 := info4) (info3 := info3) (xl := xl) (xr := xr) (yl := yl) (yr := yr)
                  hc.1 hu_pos hc.2.1 ⟨hxl_p.1, hxl_p.2⟩ ⟨hxr_p.1, hxr_p.2⟩
                  ⟨hyl_p.1, hyl_p.2⟩ ⟨hyr_p.1, hyr_p.2⟩ hx_lo hx_hi hy_lo hy_hi henv0 henv1
                  hc.2.2.1 hc.2.2.2
                rcases hws.1 with ⟨w, hw_mem, hw_iq⟩
                set pw := precomputeWin xl xr yl yr w
                have hweq := hwinMap_get ij hij_all pPref
                have hpw_mem : pw ∈ winsPref := by
                  rw [show winsPref = listGetD winMap
                    (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) [] from rfl, hweq]
                  exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
                have hne_empty : winsPref.isEmpty = false := by
                  cases hwe : winsPref with
                  | nil => rw [hwe] at hpw_mem; simp at hpw_mem
                  | cons _ _ => rfl
                have hfail := hws.2.2 w hw_mem hw_iq (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
                  (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1)) (by simpa using htry)
                rcases hfail with ⟨t, ht_mem, ht_prop⟩
                have ht_res := ht_prop env henv0 henv1 (henv_node _ hc5_full) (henv_node _ hc7_full)
                have hv := windowExprs_valid ij pPref epsRoot info4 info3 xl xr yl yr w hw_mem
                have hvt := winValid_termValid23 hv
                have hb := preWin_pos_bounds pw xl xr yl yr env hv rfl
                  ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                  ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
                have ht_mem' : t ∈ lowerTermsFor ij pPref p5 p7 pw.loTerms := by
                  rw [show p5 = pOf (ij.1 + 1, ij.2) from hnb5.1,
                    show p7 = pOf (ij.1, ij.2 + 1) from hnb7.1]
                  exact ht_mem
                have ht_v : termValid23 t :=
                  lowerTermsFor_valid ij pPref p5 p7 pw.loTerms hc5_all hc7_all hvt.2.1 t ht_mem'
                set g5 : Nat := if pPref == p5 then 4 else 6
                set g7 : Nat := if pPref == p7 then 4 else 6
                have hg5_p : 0 < g5 := by dsimp [g5]; split_ifs <;> norm_num
                have hg7_p : 0 < g7 := by dsimp [g7]; split_ifs <;> norm_num
                have hcb5 := evalChildBound_spec hg5_p hf5 hnb5.2.1 hnb5.2.2.1
                  hnb5.2.2.2.1 hnb5.2.2.2.2
                have hcb7 := evalChildBound_spec hg7_p hf7 hnb7.2.1 hnb7.2.2.1
                  hnb7.2.2.2.1 hnb7.2.2.2.2
                set h5 := (evalChildBound nodeBounds idx5 g5).2
                set h7 := (evalChildBound nodeBounds idx7 g7).2
                have hh5_p : 0 < h5.2 := hcb5.2.1
                have hh7_p : 0 < h7.2 := hcb7.2.1
                have hterm_le_bound : ∀ (t0 : Term), t0 ∈ lowerTermsFor ij pPref p5 p7 pw.loTerms →
                    let tHi0 : NRat := match t0.1 with
                      | [] => baseVn
                      | [(k, _)] =>
                        if k == 0 || k == 1 then
                          (evalTermBoundsN t0 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                        else if k == idx5 then h5
                        else h7
                      | _ => (0, 1)
                    0 < tHi0.2 ∧ evalTerm env t0 ≤ nVal tHi0 ∧
                      evalTerm env t0 ≤ nVal (nMax (nMax baseVn pw.loMax) (nMax h5 h7)) := by
                  intro t0 ht0
                  set zHi := nMax (nMax baseVn pw.loMax) (nMax h5 h7)
                  have hzHi_m : nVal zHi = max (max (nVal baseVn) (nVal pw.loMax))
                      (max (nVal h5) (nVal h7)) := by
                    dsimp only [zHi]
                    rw [nMax_val (nMax_pos hbase_p hb.2.1) (nMax_pos hh5_p hh7_p),
                      nMax_val hbase_p hb.2.1, nMax_val hh5_p hh7_p]
                  simp only [lowerTermsFor, List.mem_cons, List.mem_append, List.not_mem_nil,
                    or_false] at ht0
                  rcases ht0 with (rfl | hlo) | rfl | rfl
                  · have hq34 : evalTerm env ([], qMul (3, 4) (vNode ij)) = nVal baseVn := by
                      simp only [evalTerm, List.map_nil, List.sum_nil, zero_add]
                      rw [qMul_val (by norm_num) hv_pos.2, hbase_val]
                      simp [qVal]
                    refine ⟨hbase_p, hq34.le, ?_⟩
                    rw [hzHi_m, hq34]
                    exact le_max_of_le_left (le_max_left _ _)
                  · have ht_w := hv.2.1 t0 hlo
                    have htb := evalTermBoundsN_sound t0 xl xr yl yr env ht_w.1 ht_w.2.1 ht_w.2.2
                      ⟨hxl_p.1.le, hxl_p.2⟩ ⟨hxr_p.1.le, hxr_p.2⟩ ⟨hyl_p.1.le, hyl_p.2⟩
                      ⟨hyr_p.1.le, hyr_p.2⟩ hxy_b.1 hxy_b.2
                    rcases windowExprs_loTerms_strict ij pPref epsRoot info4 info3 xl xr yl yr
                      w hw_mem t0 hlo with ⟨k0, c0, heqt, hk01, _⟩
                    subst heqt
                    have hk0 : (k0 == 0 || k0 == 1) = true := by
                      rcases hk01 with rfl | rfl <;> rfl
                    simp only [hk0, ↓reduceIte]
                    refine ⟨htb.2.1, htb.2.2.2, ?_⟩
                    rw [hzHi_m]
                    exact le_max_of_le_left (le_max_of_le_right (hb.2.2.2.2.2.1 _ hlo))
                  · have hne5 : (idx5 == 0 || idx5 == 1) = false := by
                      have := nodeIdx_ge2 (ij.1 + 1, ij.2); simp [idx5]; omega
                    have hev5 : evalTerm env ([(nodeIdx (ij.1 + 1, ij.2),
                        if pPref == p5 then (4, 1) else (6, 1))], (0, 1)) =
                        (g5 : ℚ) * (zOf (ij.1 + 1, ij.2) / u) := by
                      simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons,
                        List.sum_nil, add_zero, henv_node _ hc5_full]
                      dsimp [g5]; split_ifs <;> simp [qVal]
                    dsimp only
                    rw [show nodeIdx (ij.1 + 1, ij.2) = idx5 from rfl]
                    simp only [hne5, beq_self_eq_true, ↓reduceIte]
                    rw [hev5]
                    refine ⟨hcb5.2.1, hcb5.2.2.2, ?_⟩
                    rw [hzHi_m]
                    exact le_max_of_le_right (le_max_of_le_left hcb5.2.2.2)
                  · have hne7 : (idx7 == 0 || idx7 == 1) = false := by
                      have := nodeIdx_ge2 (ij.1, ij.2 + 1); simp [idx7]; omega
                    have hne75 : (idx7 == idx5) = false := by
                      rw [beq_eq_false_iff_ne]
                      intro heq
                      have := nodeIdx_inj_of_mem_allNodes hc7_all hc5_all heq
                      have := congrArg Prod.fst this; simp at this
                    have hev7 : evalTerm env ([(nodeIdx (ij.1, ij.2 + 1),
                        if pPref == p7 then (4, 1) else (6, 1))], (0, 1)) =
                        (g7 : ℚ) * (zOf (ij.1, ij.2 + 1) / u) := by
                      simp only [evalTerm, List.map_cons, List.map_nil, List.sum_cons,
                        List.sum_nil, add_zero, henv_node _ hc7_full]
                      dsimp [g7]; split_ifs <;> simp [qVal]
                    dsimp only
                    rw [show nodeIdx (ij.1, ij.2 + 1) = idx7 from rfl]
                    simp only [hne7, hne75, Bool.false_eq_true, ↓reduceIte]
                    rw [hev7]
                    refine ⟨hcb7.2.1, hcb7.2.2.2, ?_⟩
                    rw [hzHi_m]
                    exact le_max_of_le_right (le_max_of_le_right hcb7.2.2.2)
                have htb := hterm_le_bound t ht_mem'
                dsimp only at htb
                have hst_pw : pw.hiStrict = true := hv.2.2.2
                set zHi := nMax (nMax baseVn pw.loMax) (nMax h5 h7)
                have hzHi_p : 0 < zHi.2 := nMax_pos (nMax_pos hbase_p hb.2.1)
                  (nMax_pos hh5_p hh7_p)
                have hstep_pres : ∀ p pw', p.2 = true → (stepPref p pw').2 = true := by
                  intro ⟨o, cf⟩ pw' hcf
                  dsimp only [stepPref]
                  cases o with
                  | none => exact hcf
                  | some _ => exact ite_pair_snd_true hcf
                have hstep_none : ∀ (l : List PreWin) (cf : Bool),
                    (l.foldl stepPref (none, cf)).1 = none := by
                  intro l
                  induction l with
                  | nil => intro cf; rfl
                  | cons a as iha => intro cf; simp only [List.foldl_cons, stepPref]; exact iha cf
                have hpw_true : ∀ o cf, (stepPref (some o, cf) pw).2 = true := by
                  intro curTs cf
                  dsimp only [stepPref]
                  refine ite_pair_snd_of_or2 ?_
                  rcases ht_res with hlt_v | hge_hi
                  · left
                    exact (nLt_iff hvn_p hzHi_p).mpr (by
                      rw [hvn_val]; exact lt_of_lt_of_le hlt_v htb.2.2)
                  · right
                    rw [hst_pw, ite_eq_left rfl]
                    exact (nLe_iff hb.2.2.1 hzHi_p).mpr
                      (le_trans hb.2.2.2.2.2.2.1 (le_trans hge_hi htb.2.2))
                have hres2_true : res.2 = true := by
                  have hfold_snd : ∀ (l : List PreWin) (init : Option (List TaggedTree) × Bool),
                      pw ∈ l → (l.foldl stepPref init).1 = some ts' →
                      (l.foldl stepPref init).2 = true := by
                    intro l
                    induction l with
                    | nil => intro _ hmem; simp at hmem
                    | cons a as ihl =>
                      intro init hmem h1
                      simp only [List.foldl_cons] at h1 ⊢
                      rcases List.mem_cons.mp hmem with rfl | hmem'
                      · rcases init with ⟨o, cf⟩
                        cases o with
                        | none =>
                          dsimp only [stepPref] at h1
                          rw [hstep_none] at h1; simp at h1
                        | some curTs =>
                          have ht2 : (stepPref (some curTs, cf) pw).2 = true := hpw_true curTs cf
                          have hpres_fold : ∀ (l : List PreWin)
                              (p0 : Option (List TaggedTree) × Bool),
                              p0.2 = true → (l.foldl stepPref p0).2 = true := by
                            intro l
                            induction l with
                            | nil => intro p0 hp0; exact hp0
                            | cons c cs ihc =>
                              intro p0 hp0
                              simp only [List.foldl_cons]
                              exact ihc (stepPref p0 c) (hstep_pres p0 c hp0)
                          exact hpres_fold as _ ht2
                      · exact ihl _ hmem' h1
                  exact hfold_snd winsPref (some ts, winsPref.isEmpty) hpw_mem hres1
                set terms := lowerTermsFor ij pPref p5 p7 pw.loTerms
                set getTHi : Term → NRat := fun t0 =>
                  match t0.1 with
                  | [] => baseVn
                  | [(k, _)] =>
                    if k == 0 || k == 1 then
                      (evalTermBoundsN t0 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                    else if k == idx5 then h5
                    else h7
                  | _ => (0, 1)
                set failOpts := terms.foldl (fun facc t0 =>
                  let tHi := getTHi t0
                  let f1 := if nLt vn tHi then facc ++ [[failIneqFirst t0 (vNode ij)]] else facc
                  if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                    f1 ++ [[failIneqSecond t0 pw.hiTerm pw.hiStrict]]
                  else f1) []
                have hfopt_ex : ∃ fIneqs ∈ failOpts,
                    ∀ iq ∈ fIneqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
                  let Q : List (List Ineq) → Prop :=
                    fun acc => ∃ fIneqs ∈ acc,
                      ∀ iq ∈ fIneqs, ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq
                  have hpres_f : ∀ (acc : List (List Ineq)) (t0 : Term), Q acc →
                      Q (let tHi := getTHi t0
                        let f1 := if nLt vn tHi then acc ++ [[failIneqFirst t0 (vNode ij)]]
                          else acc
                        if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                          f1 ++ [[failIneqSecond t0 pw.hiTerm pw.hiStrict]]
                        else f1) := by
                    intro acc t0 ⟨f, hf_mem, hf_ok⟩
                    exact ⟨f, mem_cond_append2 hf_mem, hf_ok⟩
                  refine foldl_prop_of_mem terms _ Q hpres_f t ht_mem' (fun acc => ?_) []
                  dsimp only
                  rcases ht_res with hlt_v | hge_hi
                  · have hnlt : nLt vn (getTHi t) = true :=
                      (nLt_iff hvn_p htb.1).mpr
                        (by rw [hvn_val]; exact lt_of_lt_of_le hlt_v htb.2.1)
                    rw [hnlt, ite_eq_left rfl]
                    refine ⟨[failIneqFirst t (vNode ij)], ?_, fun iq hiq => ?_⟩
                    · split_ifs <;> simp
                    · simp only [List.mem_singleton] at hiq; subst hiq
                      exact failIneqFirst_valid t (vNode ij) env ht_v hv_pos.2 hlt_v
                  · have hle_hi : (if pw.hiStrict then nLe pw.hiLo (getTHi t)
                        else nLt pw.hiLo (getTHi t)) = true := by
                      rw [hst_pw, ite_eq_left rfl]
                      exact (nLe_iff hb.2.2.1 htb.1).mpr
                        (le_trans hb.2.2.2.2.2.2.1 (le_trans hge_hi htb.2.1))
                    rw [hle_hi, ite_eq_left rfl]
                    refine ⟨[failIneqSecond t pw.hiTerm pw.hiStrict], ?_, fun iq hiq => ?_⟩
                    · simp
                    · simp only [List.mem_singleton] at hiq; subst hiq
                      exact failIneqSecond_valid t pw.hiTerm pw.hiStrict env ht_v hvt.2.2
                        (by rw [hst_pw, ite_eq_left rfl]; exact hge_hi)
                rcases hfopt_ex with ⟨fIneqs, hf_mem, hf_ok⟩
                have hpre_ok : ∀ iq ∈ evalLazyIneqs (LazyIneq.raw fIneqs ::
                    LazyIneq.raw pw.bIneqs :: curActs),
                    ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
                  intro iq hiq
                  simp only [evalLazyIneqs] at hiq
                  rw [revAppend_mem] at hiq
                  rcases hiq with hiq1 | hiq2
                  · exact hf_ok iq hiq1
                  · rw [revAppend_mem] at hiq2
                    rcases hiq2 with hiq2a | hiq2b
                    · exact ⟨(hvt.1 iq hiq2a).1, (hvt.1 iq hiq2a).2, hw_iq iq hiq2a⟩
                    · exact hineq iq hiq2b
                rcases hnode_step_none (!pPref)
                    (LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs) hp_alt hpre_ok with
                  ⟨pw2, hpw2_mem, hno_fail2, hrec_none2⟩
                have hst1_none : winsPref.foldl step1 res.1 = none := by
                  refine foldl_option_eq_none_of_mem winsPref step1 hstep1_none pw hpw_mem
                    (fun curTs => ?_) res.1
                  dsimp only [step1]
                  refine foldl_option_eq_none_of_mem failOpts _ (fun fIneqs' =>
                    foldl_option_none winsAlt _
                      (hstepAlt_none (LazyIneq.raw fIneqs' :: LazyIneq.raw pw.bIneqs :: curActs)))
                    fIneqs hf_mem (fun curTs2 => ?_) (some curTs)
                  refine foldl_option_eq_none_of_mem winsAlt _
                    (hstepAlt_none (LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs))
                    pw2 hpw2_mem (fun curTs3 => ?_) (some curTs2)
                  dsimp only [stepAlt]
                  exact (ite_false_eq hno_fail2).trans (hrec_none2 curTs3)
                apply hne
                change (if !res.2 then res.1 else
                  let stAfter1 := winsPref.foldl step1 res.1
                  if !winsPref.isEmpty then stAfter1
                  else winsAlt.foldl (fun st3 pw2 => stepAlt st3 curActs pw2) stAfter1) = none
                rw [hres2_true, hne_empty, hst1_none]
                rfl
  unfold checkDfs at hdfs
  dsimp only at hdfs
  set baseIneqs : List Ineq :=
    [⟨[(0, (-1, 1))], qNeg xl, true⟩,
     ⟨[(0, (1, 1))], xr, false⟩,
     ⟨[(1, (-1, 1))], qNeg yl, true⟩,
     ⟨[(1, (1, 1))], yr, false⟩]
  have hbase_ok : ∀ iq ∈ evalLazyIneqs [LazyIneq.raw baseIneqs],
      ineqPos iq ∧ ineqVarsLt23 iq ∧ evalIneq env iq := by
    intro iq hiq
    simp only [evalLazyIneqs, revAppend_mem, List.not_mem_nil, or_false] at hiq
    simp only [baseIneqs, List.mem_cons, List.not_mem_nil, or_false] at hiq
    rcases hiq with rfl | rfl | rfl | rfl
    · refine ⟨⟨fun p hp => by simp at hp; rcases hp with rfl; norm_num, hxl_p.2⟩,
        fun p hp => by simp at hp; rcases hp with rfl; norm_num, ?_⟩
      simp only [evalIneq, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, qNeg_val, henv0]
      have hm1 : qVal (-1, 1) = -1 := by simp [qVal]
      rw [hm1]; linarith [hx_lo]
    · refine ⟨⟨fun p hp => by simp at hp; rcases hp with rfl; norm_num, hxr_p.2⟩,
        fun p hp => by simp at hp; rcases hp with rfl; norm_num, ?_⟩
      simp only [evalIneq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, henv0]
      have h1 : qVal (1, 1) = 1 := by simp [qVal]
      rw [h1]; linarith [hx_hi]
    · refine ⟨⟨fun p hp => by simp at hp; rcases hp with rfl; norm_num, hyl_p.2⟩,
        fun p hp => by simp at hp; rcases hp with rfl; norm_num, ?_⟩
      simp only [evalIneq, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, qNeg_val, henv1]
      have hm1 : qVal (-1, 1) = -1 := by simp [qVal]
      rw [hm1]; linarith [hy_lo]
    · refine ⟨⟨fun p hp => by simp at hp; rcases hp with rfl; norm_num, hyr_p.2⟩,
        fun p hp => by simp at hp; rcases hp with rfl; norm_num, ?_⟩
      simp only [evalIneq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, henv1]
      have h1 : qVal (1, 1) = 1 := by simp [qVal]
      rw [h1]; linarith [hy_hi]
  have hne : checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
      info4 winMap 0 6 fullOrder [LazyIneq.raw baseIneqs] [] [] [] trees ≠ none := by
    intro heq
    rw [heq] at hdfs
    simp at hdfs
  exact hgo fullOrder 0 6 [LazyIneq.raw baseIneqs] [] [] [] trees (fun _ h => h)
    fullOrder_nodup fullOrder_sorted fullOrder_leaves_count.symm hbase_ok
    (fun _ h1 h2 => absurd h1 h2) (fun _ hm => by simp at hm) hne


end Erdos1062LowerBridge
