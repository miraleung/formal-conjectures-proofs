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
public import Erdos390.Stage4ShellsCertAlgo
public import Erdos390.Stage4ShellsCertDec
public import Erdos390.Stage4ShellsCertOp

/-!
# Stage 4.2 Certificate Soundness Part A (`Erdos390Stage4ShellsCertCheckA`)

Sections 1–2: Pure-`ℕ` combinators, `btreeOfListFast`, `packStrictDC`, SWAR primitives,
geometry equivalence, `BasicOk`, `aLo`/`aHi` bounds, and `PInfoSpec`.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertCheck

open scoped BigOperators
open Finset
open Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom Erdos390Stage4ShellsCertEdge
open Erdos390Stage4ShellsCertAlgo Erdos390Stage4ShellsCertOp Erdos390Stage4ShellsCertDec

/-! ### Section 1: Pure-`ℕ` Combinators, `btreeOfListFast`, `packStrictDC`, and SWAR Primitives -/

lemma lt_of_ble_eq_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have hnot : ¬(a ≤ b) := by
    intro hle
    have := Nat.ble_eq.mpr hle
    rw [h] at this
    exact Bool.false_ne_true this
  omega

lemma testBit_land (a b k : ℕ) :
    (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := by
  change (a &&& b).testBit k = _
  exact Nat.testBit_and a b k

lemma minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases h : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h
    exact (min_eq_left hab).symm
  | false =>
    have hba : b ≤ a := by
      have := lt_of_ble_eq_false h
      omega
    exact (min_eq_right hba).symm

lemma maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  cases h : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h
    exact (max_eq_right hab).symm
  | false =>
    have hba : b ≤ a := by
      have := lt_of_ble_eq_false h
      omega
    exact (max_eq_left hba).symm

lemma absDiffN_eq (a b : ℕ) : (absDiffN a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold absDiffN
  cases h : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h
    rw [Nat.cast_sub hab, abs_of_nonpos (by omega)]
    ring
  | false =>
    have hba : b < a := lt_of_ble_eq_false h
    rw [Nat.cast_sub (by omega), abs_of_nonneg (by omega)]

lemma absDiffN_real (a b : ℕ) : (absDiffN a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  have h := absDiffN_eq a b
  have hR : ((absDiffN a b : ℤ) : ℝ) = ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h
  simpa using hR

lemma allRangeAux_iff (p : ℕ → Bool) :
    ∀ k s, allRangeAux p k s = true ↔ ∀ i, s ≤ i → i < s + k → p i = true := by
  intro k
  induction k with
  | zero =>
    intro s; simp [allRangeAux]; omega
  | succ k ih =>
    intro s
    unfold allRangeAux
    cases hp : p s with
    | false =>
      simp only [Bool.false_eq_true, false_iff]
      intro h; have := h s le_rfl (by omega); simp [hp] at this
    | true =>
      rw [ih (s + 1)]
      constructor
      · intro h i hsi hik
        by_cases heq : i = s
        · subst heq; exact hp
        · exact h i (by omega) (by omega)
      · intro h i hsi hik
        exact h i (by omega) (by omega)

lemma allRange_iff (n : ℕ) (p : ℕ → Bool) :
    allRange n p = true ↔ ∀ i < n, p i = true := by
  unfold allRange
  rw [allRangeAux_iff]
  constructor
  · intro h i hi; exact h i (Nat.zero_le i) (by omega)
  · intro h i _ hi; exact h i (by omega)

lemma allIcc_iff (lo hi : ℕ) (p : ℕ → Bool) :
    allIcc lo hi p = true ↔ ∀ i, lo ≤ i → i ≤ hi → p i = true := by
  unfold allIcc
  cases h : Nat.ble lo hi with
  | false =>
    have hlt : hi < lo := lt_of_ble_eq_false h
    simp only [true_iff]; intro i h1 h2; omega
  | true =>
    have hle : lo ≤ hi := Nat.le_of_ble_eq_true h
    rw [allRangeAux_iff]
    constructor
    · intro hf i h1 h2; exact hf i h1 (by omega)
    · intro hf i h1 h2; exact hf i h1 (by omega)

lemma sumRangeNAux_eq (f : ℕ → ℕ) :
    ∀ k s acc, sumRangeNAux f k s acc = acc + ∑ j ∈ Finset.range k, f (s + j) := by
  intro k
  induction k with
  | zero => intro s acc; simp [sumRangeNAux]
  | succ k ih =>
    intro s acc
    unfold sumRangeNAux
    rw [ih (s + 1) (acc + f s), Finset.sum_range_succ']
    have : ∀ j, s + 1 + j = s + (j + 1) := fun j => by omega
    simp_rw [this, Nat.add_zero]
    omega

lemma sumRangeN_eq (n : ℕ) (f : ℕ → ℕ) :
    sumRangeN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumRangeN
  rw [sumRangeNAux_eq]
  simp

lemma foldRangeAux_ind {α : Type} (f : α → ℕ → α) (P : ℕ → α → Prop) :
    ∀ k s acc, P s acc → (∀ i a, s ≤ i → i < s + k → P i a → P (i + 1) (f a i)) →
      P (s + k) (foldRangeAux f k s acc) := by
  intro k
  induction k with
  | zero => intro s acc hP _; simpa [foldRangeAux] using hP
  | succ k ih =>
    intro s acc hP hstep
    unfold foldRangeAux
    have h1 : P (s + 1) (f acc s) := hstep s acc le_rfl (by omega) hP
    have h2 := ih (s + 1) (f acc s) h1 (fun i a h1' h2' => hstep i a (by omega) (by omega))
    have : s + 1 + k = s + (k + 1) := by omega
    rwa [this] at h2

lemma foldRange_ind {α : Type} (n : ℕ) (init : α) (f : α → ℕ → α) (P : ℕ → α → Prop)
    (h0 : P 0 init) (hstep : ∀ i a, i < n → P i a → P (i + 1) (f a i)) :
    P n (foldRange n init f) := by
  unfold foldRange
  have := foldRangeAux_ind f P n 0 init h0 (fun i a _ hi => hstep i a (by omega))
  simpa using this

lemma foldIcc_ind {α : Type} (lo hi : ℕ) (init : α) (f : α → ℕ → α) (P : ℕ → α → Prop)
    (h0 : P lo init) (hstep : ∀ i a, lo ≤ i → i ≤ hi → P i a → P (i + 1) (f a i)) :
    (hi < lo → foldIcc lo hi init f = init) ∧
    (lo ≤ hi → P (hi + 1) (foldIcc lo hi init f)) := by
  unfold foldIcc
  cases h : Nat.ble lo hi with
  | false =>
    have hlt : hi < lo := lt_of_ble_eq_false h
    exact ⟨fun _ => rfl, fun hle => by omega⟩
  | true =>
    have hle : lo ≤ hi := Nat.le_of_ble_eq_true h
    refine ⟨fun hlt => by omega, fun _ => ?_⟩
    have h1 := foldRangeAux_ind f P (hi + 1 - lo) lo init h0
      (fun i a h1' h2' => hstep i a h1' (by omega))
    have heq : lo + (hi + 1 - lo) = hi + 1 := by omega
    rwa [heq] at h1

/-! #### `btreeOfListFast` equivalence to `List.getD` and `BTree.ofList` -/

lemma btreePair_getD {α : Type} (defT : BTree α) :
    ∀ (ts : List (BTree α)) (m : ℕ),
      (btreePair defT ts).getD m (.node defT defT) =
        .node (ts.getD (2 * m) defT) (ts.getD (2 * m + 1) defT) := by
  intro ts
  induction ts using List.twoStepInduction with
  | nil => intro m; simp [btreePair]
  | singleton x =>
    intro m
    cases m with
    | zero => simp [btreePair]
    | succ m =>
      simp only [btreePair, List.getD_eq_getElem?_getD]
      simp
  | cons_cons x y rest ih =>
    intro m
    cases m with
    | zero => simp [btreePair]
    | succ m =>
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      simp only [btreePair, List.getD_cons_succ, h1]
      exact ih m

lemma get_btreeLevels {α : Type} :
    ∀ (d k : ℕ) (defT : BTree α) (ts : List (BTree α)) (i : ℕ),
      i < 2 ^ (d + k) →
      BTree.get (d + k) (btreeLevels d defT ts) i =
        BTree.get k (ts.getD (i / 2 ^ k) defT) (i % 2 ^ k) := by
  intro d
  induction d with
  | zero =>
    intro k defT ts i hi
    simp only [Nat.zero_add] at hi ⊢
    rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    cases ts with
    | nil => simp [btreeLevels]
    | cons x xs => simp [btreeLevels]
  | succ d ih =>
    intro k defT ts i hi
    have hdk : d + 1 + k = d + (k + 1) := by omega
    rw [hdk] at hi ⊢
    unfold btreeLevels
    rw [ih (k + 1) (.node defT defT) (btreePair defT ts) i hi]
    rw [btreePair_getD]
    change (if i % 2 ^ (k + 1) < 1 <<< k then
      BTree.get k (ts.getD (2 * (i / 2 ^ (k + 1))) defT) (i % 2 ^ (k + 1))
    else
      BTree.get k (ts.getD (2 * (i / 2 ^ (k + 1)) + 1) defT) (i % 2 ^ (k + 1) - (1 <<< k))) =
      BTree.get k (ts.getD (i / 2 ^ k) defT) (i % 2 ^ k)
    rw [one_shiftLeft_eq]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv_mod : i = 2 ^ (k + 1) * (i / 2 ^ (k + 1)) + i % 2 ^ (k + 1) :=
      (Nat.div_add_mod i (2 ^ (k + 1))).symm
    split_ifs with hlt
    · have hq : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) := by
        have : i = 2 ^ k * (2 * (i / 2 ^ (k + 1))) + i % 2 ^ (k + 1) := by
          calc i = 2 ^ (k + 1) * (i / 2 ^ (k + 1)) + i % 2 ^ (k + 1) := hdiv_mod
            _ = 2 ^ k * (2 * (i / 2 ^ (k + 1))) + i % 2 ^ (k + 1) := by rw [hpow]; ring
        conv_lhs => rw [this]
        rw [Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hr : i % 2 ^ k = i % 2 ^ (k + 1) := by
        have : i = 2 ^ k * (2 * (i / 2 ^ (k + 1))) + i % 2 ^ (k + 1) := by
          calc i = 2 ^ (k + 1) * (i / 2 ^ (k + 1)) + i % 2 ^ (k + 1) := hdiv_mod
            _ = 2 ^ k * (2 * (i / 2 ^ (k + 1))) + i % 2 ^ (k + 1) := by rw [hpow]; ring
        conv_lhs => rw [this]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hq, hr]
    · have hge : 2 ^ k ≤ i % 2 ^ (k + 1) := Nat.le_of_not_lt hlt
      have hlt2 : i % 2 ^ (k + 1) < 2 * 2 ^ k := by
        rw [← hpow]; exact Nat.mod_lt i (Nat.two_pow_pos (k + 1))
      have hsub_lt : i % 2 ^ (k + 1) - 2 ^ k < 2 ^ k := by omega
      have hdecomp : i = 2 ^ k * (2 * (i / 2 ^ (k + 1)) + 1) + (i % 2 ^ (k + 1) - 2 ^ k) := by
        have hmul : 2 ^ (k + 1) * (i / 2 ^ (k + 1)) + 2 ^ k =
            2 ^ k * (2 * (i / 2 ^ (k + 1)) + 1) := by rw [hpow]; ring
        omega
      have hq : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) + 1 := by
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hsub_lt, Nat.add_zero]
      have hr : i % 2 ^ k = i % 2 ^ (k + 1) - 2 ^ k := by
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
      rw [hq, hr]

lemma BTree.get_btreeOfListFast {α : Type} (defv : α) (d : ℕ) (xs : List α)
    {i : ℕ} (hi : i < 2 ^ d) :
    BTree.get d (btreeOfListFast defv d xs) i = xs.getD i defv := by
  unfold btreeOfListFast
  have h := get_btreeLevels d 0 (.leaf defv) (xs.map .leaf) i (by simpa using hi)
  simp only [Nat.add_zero, pow_zero, Nat.div_one, Nat.mod_one] at h
  rw [h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some v => rfl

lemma BTree.get_btreeOfListFast_eq_ofList {α : Type} (defv : α) (d : ℕ) (xs : List α)
    {i : ℕ} (hi : i < 2 ^ d) :
    BTree.get d (btreeOfListFast defv d xs) i = BTree.get d (BTree.ofList defv d xs) i := by
  rw [BTree.get_btreeOfListFast defv d xs hi, BTree.get_ofList defv d xs hi]

lemma buildQLoAux_congr (a : ℕ → ℕ) (pT1 pT2 : BTree (ℕ × ℕ × ℕ × ℕ))
    (heq : ∀ u ≤ 708, BTree.get 10 pT1 u = BTree.get 10 pT2 u) :
    ∀ k q2 q3 q4 acc, k ≤ 708 →
      buildQLoAux a pT1 k q2 q3 q4 acc = buildQLoAux a pT2 k q2 q3 q4 acc := by
  intro k
  induction k with
  | zero => intro q2 q3 q4 acc _; rfl
  | succ bi ih =>
    intro q2 q3 q4 acc hk
    unfold buildQLoAux
    have hget : BTree.get 10 pT1 bi = BTree.get 10 pT2 bi := heq bi (by omega)
    rw [hget]
    exact ih _ _ _ _ (by omega)

lemma buildQHiAux_congr (a : ℕ → ℕ) (pT1 pT2 : BTree (ℕ × ℕ × ℕ × ℕ))
    (heq : ∀ u ≤ 708, BTree.get 10 pT1 u = BTree.get 10 pT2 u) :
    ∀ k q2 q3 q4 acc, k ≤ 708 →
      buildQHiAux a pT1 k q2 q3 q4 acc = buildQHiAux a pT2 k q2 q3 q4 acc := by
  intro k
  induction k with
  | zero => intro q2 q3 q4 acc _; rfl
  | succ bi ih =>
    intro q2 q3 q4 acc hk
    unfold buildQHiAux
    have hget : BTree.get 10 pT1 (bi + 1) = BTree.get 10 pT2 (bi + 1) := heq (bi + 1) (by omega)
    rw [hget]
    exact ih _ _ _ _ (by omega)

lemma buildP_fast_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) {u : ℕ} (hu : u ≤ 708) :
    BTree.get 10 (btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)) u =
      (packPoly W_POLY 1000 (polyP_nat a 1 u),
       packPoly W_POLY 1000 (polyP_nat a 2 u),
       packPoly W_POLY 1000 (polyP_nat a 3 u),
       packPoly W_POLY 1000 (polyP_nat a 4 u)) := by
  rw [BTree.get_btreeOfListFast_eq_ofList _ 10 _ (by omega)]
  exact buildPList_spec a ha hu

lemma buildQLo_fast_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) {u0 : ℕ} (hu0 : u0 ≤ 708) :
    let pTree := btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)
    BTree.get 10 (btreeOfListFast (0, 0, 0) 10 (buildQLoList a pTree)) u0 =
      (packPoly W_POLY 1000 (polyQ_lo_nat a 2 u0),
       packPoly W_POLY 1000 (polyQ_lo_nat a 3 u0),
       packPoly W_POLY 1000 (polyQ_lo_nat a 4 u0)) := by
  intro pTree
  have hcongr : buildQLoList a pTree = buildQLoList a (BTree.ofList (0, 0, 0, 0) 10 (buildPList a)) :=
    buildQLoAux_congr a pTree _
      (fun u hu => BTree.get_btreeOfListFast_eq_ofList _ 10 _ (by omega)) 708 0 0 0 [] le_rfl
  rw [BTree.get_btreeOfListFast_eq_ofList _ 10 _ (by omega), hcongr]
  exact buildQLoList_spec a ha hu0

lemma buildQHi_fast_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) {u0 : ℕ} (hu0 : u0 ≤ 708) :
    let pTree := btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)
    BTree.get 10 (btreeOfListFast (0, 0, 0) 10 (buildQHiList a pTree)) u0 =
      (packPoly W_POLY 1000 (polyQ_hi_nat a 2 u0),
       packPoly W_POLY 1000 (polyQ_hi_nat a 3 u0),
       packPoly W_POLY 1000 (polyQ_hi_nat a 4 u0)) := by
  intro pTree
  have hcongr : buildQHiList a pTree = buildQHiList a (BTree.ofList (0, 0, 0, 0) 10 (buildPList a)) :=
    buildQHiAux_congr a pTree _
      (fun u hu => BTree.get_btreeOfListFast_eq_ofList _ 10 _ (by omega)) 708 0 0 0 [] le_rfl
  rw [BTree.get_btreeOfListFast_eq_ofList _ 10 _ (by omega), hcongr]
  exact buildQHiList_spec a ha hu0

/-! #### `packStrictDC`, `packStrictDCRev`, and Bitwise Lane Algebra -/

/-- Extract the `k`-th `W`-bit lane from `x`. -/
def lane (W x k : ℕ) : ℕ := (x >>> (W * k)) % 2 ^ W

lemma land_mask_eq_mod (x W : ℕ) : Nat.land x ((1 <<< W) - 1) = x % 2 ^ W := by
  rw [one_shiftLeft_eq]
  exact Nat.and_two_pow_sub_one_eq_mod x W

lemma getPacked18_eq (v j : ℕ) : getPacked18 v j = lane 18 v j := land_mask_eq_mod _ 18

lemma getPacked20_eq (v j : ℕ) : getPacked20 v j = lane 20 v j := land_mask_eq_mod _ 20

lemma getPacked24_eq (v j : ℕ) : getPacked24 v j = lane 24 v j := land_mask_eq_mod _ 24

lemma getPacked30_eq (v j : ℕ) : getPacked30 v j = lane 30 v j := land_mask_eq_mod _ 30

lemma getPacked32_eq (v j : ℕ) : getPacked32 v j = lane 32 v j := land_mask_eq_mod _ 32

lemma getPacked40_eq (v j : ℕ) : getPacked40 v j = lane 40 v j := land_mask_eq_mod _ 40

lemma getPacked44_eq (v j : ℕ) : getPacked44 v j = lane 44 v j := land_mask_eq_mod _ 44

lemma getPacked80_eq (v j : ℕ) : getPacked80 v j = lane 80 v j := land_mask_eq_mod _ 80

lemma getPacked96_eq (v j : ℕ) : getPacked96 v j = lane 96 v j := land_mask_eq_mod _ 96

lemma getCoeffFast_eq (p t : ℕ) : getCoeffFast p t = lane W_POLY p t := by
  unfold getCoeffFast MASK_POLY B_POLY
  exact land_mask_eq_mod _ W_POLY

lemma lane_lt (W x k : ℕ) : lane W x k < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

lemma lane_testBit (W x k b : ℕ) :
    (lane W x k).testBit b = (decide (b < W) && x.testBit (W * k + b)) := by
  unfold lane
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma lane_land (W x y k : ℕ) :
    lane W (Nat.land x y) k = Nat.land (lane W x k) (lane W y k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [lane_testBit, testBit_land, testBit_land, lane_testBit, lane_testBit]
  cases decide (b < W) <;> simp

lemma lane_shiftRight (W x s k : ℕ) :
    lane W (x >>> (W * s)) k = lane W x (k + s) := by
  unfold lane
  rw [← Nat.shiftRight_add]
  have : W * s + W * k = W * (k + s) := by ring
  rw [this]

lemma lane_shiftLeft (W x s k : ℕ) :
    lane W (x <<< (W * s)) k = if s ≤ k then lane W x (k - s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [lane_testBit]
  split_ifs with hsk
  · rw [lane_testBit, Nat.testBit_shiftLeft]
    by_cases hb : b < W
    · have hge : W * s ≤ W * k + b := by nlinarith
      have hsub : W * k + b - W * s = W * (k - s) + b := by
        have : W * s ≤ W * k := Nat.mul_le_mul_left W hsk
        have : W * (k - s) = W * k - W * s := Nat.mul_sub_left_distrib W k s
        omega
      simp [hb, hge, hsub]
    · simp [hb]
  · simp only [Nat.testBit_shiftLeft]
    by_cases hb : b < W
    · have hlt : W * k + b < W * s := by
        have : k + 1 ≤ s := by omega
        have : W * (k + 1) ≤ W * s := Nat.mul_le_mul_left W this
        linarith [Nat.mul_add W k 1]
      simp [hb, show ¬(W * s ≤ W * k + b) by omega]
    · simp [hb]

lemma packPoly_eq_of_lt (W N : ℕ) (x : ℕ) (hx : x < 2 ^ (W * N)) :
    x = packPoly W N (lane W x) := by
  induction N generalizing x with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [packPoly]
  | succ N ih =>
    unfold packPoly
    rw [Finset.sum_range_succ]
    set q := x / 2 ^ (W * N)
    set r := x % 2 ^ (W * N)
    have hdecomp : x = r + q * 2 ^ (W * N) := by
      dsimp only [q, r]
      have := Nat.div_add_mod x (2 ^ (W * N)); rw [Nat.mul_comm] at this; omega
    have hr_lt : r < 2 ^ (W * N) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hq_lt : q < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show W + W * N = W * (N + 1) by ring]
      exact hx
    have hq_eq : lane W x N = q := by
      unfold lane
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq_lt]
    have hr_lane : ∀ k < N, lane W x k = lane W r k := by
      intro k hk
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [lane_testBit]
      by_cases hb : b < W
      · simp only [decide_eq_true hb, Bool.true_and]
        have hlt : W * k + b < W * N := by
          have : k + 1 ≤ N := by omega
          have : W * (k + 1) ≤ W * N := Nat.mul_le_mul_left W this
          linarith [Nat.mul_add W k 1]
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
      · simp [hb]
    have hsum_eq : ∑ k ∈ Finset.range N, lane W x k * 2 ^ (W * k) =
        ∑ k ∈ Finset.range N, lane W r k * 2 ^ (W * k) :=
      Finset.sum_congr rfl fun k hk => by rw [hr_lane k (Finset.mem_range.mp hk)]
    rw [hq_eq, hsum_eq, hdecomp]
    congr 1
    exact ih r hr_lt

lemma lane_packPoly (W N : ℕ) (f : ℕ → ℕ) (hf : ∀ k < N, f k < 2 ^ W) (k : ℕ) :
    lane W (packPoly W N f) k = if k < N then f k else 0 := by
  split_ifs with hk
  · exact packPoly_coeff W N f hf hk
  · unfold lane
    have hlt : packPoly W N f < 2 ^ (W * k) := by
      have h1 := packPoly_lt W N f hf
      have h2 : 2 ^ (W * N) ≤ 2 ^ (W * k) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left W (by omega))
      omega
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt, Nat.zero_mod]

lemma packStrictDC_eq (W n : ℕ) (f : ℕ → ℕ) :
    ∀ d i0, packStrictDC W n f d i0 =
      packPoly W (2 ^ d) (fun k => if i0 + k < n then f (i0 + k) else 0) := by
  intro d
  induction d with
  | zero =>
    intro i0
    unfold packStrictDC packPoly
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.add_zero, mul_one]
    cases h : Nat.ble (i0 + 1) n with
    | true =>
      have hlt : i0 < n := by have := Nat.le_of_ble_eq_true h; omega
      rw [ite_eq_left hlt]
    | false =>
      have hge : n ≤ i0 := by have := lt_of_ble_eq_false h; omega
      rw [ite_eq_right (by omega)]
  | succ d ih =>
    intro i0
    unfold packStrictDC
    rw [one_shiftLeft_eq, ih i0]
    have hsplit : packPoly W (2 ^ (d + 1)) (fun k => if i0 + k < n then f (i0 + k) else 0) =
        packPoly W (2 ^ d) (fun k => if i0 + k < n then f (i0 + k) else 0) +
        packPoly W (2 ^ d) (fun k => if i0 + 2 ^ d + k < n then f (i0 + 2 ^ d + k) else 0) *
          2 ^ (W * 2 ^ d) := by
      unfold packPoly
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [h2, Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      have heq : i0 + (2 ^ d + k) = i0 + 2 ^ d + k := by omega
      rw [heq, Nat.mul_add, pow_add]
      ring
    rw [hsplit]
    dsimp only
    cases h : Nat.ble n (i0 + 2 ^ d) with
    | true =>
      dsimp only
      have hge : n ≤ i0 + 2 ^ d := Nat.le_of_ble_eq_true h
      have hzero : packPoly W (2 ^ d) (fun k => if i0 + 2 ^ d + k < n then f (i0 + 2 ^ d + k) else 0) = 0 := by
        unfold packPoly
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only
        rw [ite_eq_right (by omega), zero_mul]
      rw [hzero, zero_mul, add_zero]
    | false =>
      dsimp only
      rw [ih (i0 + 2 ^ d), Nat.shiftLeft_eq]

lemma packStrictDC_eq_packPoly (W n : ℕ) (f : ℕ → ℕ) (d : ℕ) (hn : n ≤ 2 ^ d) :
    packStrictDC W n f d 0 = packPoly W n f := by
  rw [packStrictDC_eq]
  unfold packPoly
  have hsplit : 2 ^ d = n + (2 ^ d - n) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range n, (if 0 + k < n then f (0 + k) else 0) * 2 ^ (W * k) =
      ∑ k ∈ Finset.range n, f k * 2 ^ (W * k) :=
    Finset.sum_congr rfl fun k hk => by
      have := Finset.mem_range.mp hk
      simp [this]
  have h2 : ∑ k ∈ Finset.range (2 ^ d - n),
      (if 0 + (n + k) < n then f (0 + (n + k)) else 0) * 2 ^ (W * (n + k)) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp
  rw [h1, h2, add_zero]

lemma lane_packStrictDC (W n : ℕ) (f : ℕ → ℕ) (d : ℕ) (hn : n ≤ 2 ^ d)
    (hf : ∀ k < n, f k < 2 ^ W) (k : ℕ) :
    lane W (packStrictDC W n f d 0) k = if k < n then f k else 0 := by
  rw [packStrictDC_eq_packPoly W n f d hn]
  exact lane_packPoly W n f hf k

lemma packStrictDC_lt (W n : ℕ) (f : ℕ → ℕ) (d : ℕ) (hn : n ≤ 2 ^ d)
    (hf : ∀ k < n, f k < 2 ^ W) :
    packStrictDC W n f d 0 < 2 ^ (W * n) := by
  rw [packStrictDC_eq_packPoly W n f d hn]
  exact packPoly_lt W n f hf

lemma lane_packStrictDCRev (W n : ℕ) (f : ℕ → ℕ) (d : ℕ) (hn : n ≤ 2 ^ d)
    (hf : ∀ k < n, f k < 2 ^ W) (k : ℕ) :
    lane W (packStrictDCRev W n f d) k = if k < n then f (n - 1 - k) else 0 := by
  unfold packStrictDCRev
  exact lane_packStrictDC W n (fun k => f (n - 1 - k)) d hn (fun k hk => hf (n - 1 - k) (by omega)) k

lemma unitMask_eq_packPoly (W N : ℕ) (hW : 1 ≤ W) :
    unitMask W N = packPoly W N (fun _ => 1) := by
  unfold unitMask packPoly
  rw [one_shiftLeft_eq, one_shiftLeft_eq]
  have hgeom : (2 ^ W - 1) * (∑ k ∈ Finset.range N, 1 * 2 ^ (W * k)) = 2 ^ (W * N) - 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have h1 : 1 ≤ 2 ^ (W * N) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
      have hpow : 2 ^ (W * (N + 1)) = 2 ^ W * 2 ^ (W * N) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
      have h3 : 1 ≤ 2 ^ W * 2 ^ (W * N) := Nat.mul_pos h2 h1
      rw [hpow, one_mul]
      zify [h1, h2, h3]
      ring
  have hpos : 0 < 2 ^ W - 1 := by
    have : 2 ≤ 2 ^ W := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
    omega
  rw [← hgeom, Nat.mul_div_cancel_left _ hpos]

lemma guardMask_eq_packPoly (W N : ℕ) (hW : 1 ≤ W) :
    guardMask W N = packPoly W N (fun _ => 2 ^ (W - 1)) := by
  unfold guardMask
  rw [unitMask_eq_packPoly W N hW, Nat.shiftLeft_eq, packPoly, packPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma mul_unitMask_eq_packPoly (W N c : ℕ) (hW : 1 ≤ W) :
    c * unitMask W N = packPoly W N (fun _ => c) := by
  rw [unitMask_eq_packPoly W N hW, packPoly_smul]
  unfold packPoly
  refine Finset.sum_congr rfl fun k _ => by ring

lemma packPoly_sub (W N : ℕ) (f g : ℕ → ℕ) (hfg : ∀ k < N, g k ≤ f k) :
    packPoly W N f - packPoly W N g = packPoly W N (fun k => f k - g k) := by
  have hadd : packPoly W N (fun k => f k - g k) + packPoly W N g = packPoly W N f := by
    rw [packPoly_add]
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    have := hfg k (Finset.mem_range.mp hk)
    rw [Nat.sub_add_cancel this]
  omega

/-- General SWAR lane-wise `≤` theorem covering both dense guard masks (`G20_708`, `G18_118`,
`G80_708`, `G_k`) and sparse guard masks (`G_sp`, `G6_80`), allowing `b` to have arbitrary
high bits above lane `N`. -/
lemma swarLe_sound {W N : ℕ} (hW : 2 ≤ W) (S : ℕ → Bool)
    {G a b : ℕ}
    (hG : G = packPoly W N (fun k => if S k then 2 ^ (W - 1) else 0))
    (ha_lt : a < 2 ^ (W * N))
    (ha_lanes : ∀ k < N, lane W a k < 2 ^ (W - 1))
    (ha_zero : ∀ k < N, S k = false → lane W a k = 0)
    (hb_lanes : ∀ k < N, lane W b k < 2 ^ (W - 1))
    (hok : swarLe G a b = true) :
    ∀ k < N, S k = true → lane W a k ≤ lane W b k := by
  have hpowW : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  set b_lo := b % 2 ^ (W * N)
  set b_hi := b / 2 ^ (W * N)
  have hb_eq : b = b_lo + b_hi * 2 ^ (W * N) := by
    dsimp only [b_lo, b_hi]
    have := Nat.div_add_mod b (2 ^ (W * N)); rw [Nat.mul_comm] at this; omega
  have hb_lo_lane : ∀ k < N, lane W b_lo k = lane W b k := by
    intro k hk
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [lane_testBit]
    by_cases hj : j < W
    · simp only [decide_eq_true hj, Bool.true_and]
      have hlt : W * k + j < W * N := by
        have : k + 1 ≤ N := by omega
        have : W * (k + 1) ≤ W * N := Nat.mul_le_mul_left W this
        linarith [Nat.mul_add W k 1]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    · simp [hj]
  have ha_pack : a = packPoly W N (lane W a) := packPoly_eq_of_lt W N a ha_lt
  have hb_pack : b_lo = packPoly W N (lane W b) := by
    rw [packPoly_eq_of_lt W N b_lo (Nat.mod_lt b (Nat.two_pow_pos _))]
    unfold packPoly
    exact Finset.sum_congr rfl fun k hk => by rw [hb_lo_lane k (Finset.mem_range.mp hk)]
  set diffF : ℕ → ℕ := fun k => (if S k then 2 ^ (W - 1) else 0) + lane W b k - lane W a k
  have hdiffF_lt : ∀ k < N, diffF k < 2 ^ W := by
    intro k hk
    dsimp only [diffF]
    have h1 := hb_lanes k hk
    split_ifs <;> omega
  have hge_lane : ∀ k < N, lane W a k ≤ (if S k then 2 ^ (W - 1) else 0) + lane W b k := by
    intro k hk
    cases hSk : S k with
    | true => have := ha_lanes k hk; simp; omega
    | false => have := ha_zero k hk hSk; simp; omega
  have hsub_eq : (G + b) - a = packPoly W N diffF + b_hi * 2 ^ (W * N) := by
    have h1 : G + b_lo = packPoly W N (fun k => (if S k then 2 ^ (W - 1) else 0) + lane W b k) := by
      rw [hG, hb_pack, packPoly_add]
    have h2 : a ≤ G + b_lo := by
      rw [ha_pack, h1]
      unfold packPoly
      exact Finset.sum_le_sum fun k hk =>
        Nat.mul_le_mul_right _ (hge_lane k (Finset.mem_range.mp hk))
    have h3 : (G + b_lo) - a = packPoly W N diffF := by
      rw [h1, ha_pack, packPoly_sub W N _ _ hge_lane]
    rw [hb_eq]
    omega
  have hbeq : Nat.land ((G + b) - a) G = G := Nat.eq_of_beq_eq_true hok
  intro k hk hSk
  have hlane_eq : lane W (Nat.land ((G + b) - a) G) k = lane W G k := by rw [hbeq]
  rw [lane_land, hsub_eq, hG] at hlane_eq
  have hG_lt : ∀ j < N, (if S j then 2 ^ (W - 1) else 0) < 2 ^ W := fun j _ => by
    have hpos : 0 < 2 ^ (W - 1) := Nat.two_pow_pos _
    split_ifs <;> omega
  rw [lane_packPoly W N _ hG_lt k, ite_eq_left hk, ite_eq_left hSk] at hlane_eq
  have hlane_add : lane W (packPoly W N diffF + b_hi * 2 ^ (W * N)) k = diffF k := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [lane_testBit]
    by_cases hj : j < W
    · simp only [decide_eq_true hj, Bool.true_and]
      have hlt : W * k + j < W * N := by
        have : k + 1 ≤ N := by omega
        have : W * (k + 1) ≤ W * N := Nat.mul_le_mul_left W this
        linarith [Nat.mul_add W k 1]
      have hmod : (packPoly W N diffF + b_hi * 2 ^ (W * N)) % 2 ^ (W * N) = packPoly W N diffF := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (packPoly_lt W N diffF hdiffF_lt)]
      have htb := Nat.testBit_mod_two_pow (packPoly W N diffF + b_hi * 2 ^ (W * N)) (W * N) (W * k + j)
      rw [hmod, decide_eq_true hlt, Bool.true_and] at htb
      rw [← htb]
      have hlp := lane_packPoly W N diffF hdiffF_lt k
      rw [ite_eq_left hk] at hlp
      have htb2 := congrArg (fun z => z.testBit j) hlp
      rw [lane_testBit, decide_eq_true hj, Bool.true_and] at htb2
      exact htb2
    · simp only [decide_eq_false hj, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hdiffF_lt k hk)
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))).symm
  rw [hlane_add] at hlane_eq
  have hbit := congrArg (fun z => z.testBit (W - 1)) hlane_eq
  rw [testBit_land, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hge_half : 2 ^ (W - 1) ≤ diffF k := by
    by_contra hlt
    push Not at hlt
    have := Nat.testBit_lt_two_pow hlt
    rw [this] at hbit
    exact Bool.false_ne_true hbit
  dsimp only [diffF] at hge_half
  rw [ite_eq_left hSk] at hge_half
  have := ha_lanes k hk
  omega

/-- Lane-wise specification of the 80-bit SWAR mask `m = b - (b >>> 79)` used by
`swarMax80`, `swarMin80`, and `swarPosNeg80`. -/
lemma swar80_mask_spec {N : ℕ} (S : ℕ → Bool) {G x y : ℕ}
    (hG : G = packPoly 80 N (fun k => if S k then 2 ^ 79 else 0))
    (hx_lt : x < 2 ^ (80 * N)) (hy_lt : y < 2 ^ (80 * N))
    (hx_lanes : ∀ k < N, lane 80 x k < 2 ^ 79)
    (hy_lanes : ∀ k < N, lane 80 y k < 2 ^ 79)
    (_hx_zero : ∀ k < N, S k = false → lane 80 x k = 0)
    (hy_zero : ∀ k < N, S k = false → lane 80 y k = 0) :
    let b := Nat.land ((G + x) - y) G
    let m := b - (b >>> 79)
    m = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then 2 ^ 79 - 1 else 0) ∧
    Nat.land x m = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 x k else 0) ∧
    Nat.land y m = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 y k else 0) := by
  intro b m
  have hx_pack : x = packPoly 80 N (lane 80 x) := packPoly_eq_of_lt 80 N x hx_lt
  have hy_pack : y = packPoly 80 N (lane 80 y) := packPoly_eq_of_lt 80 N y hy_lt
  have hge_lane : ∀ k < N, lane 80 y k ≤ (if S k then 2 ^ 79 else 0) + lane 80 x k := by
    intro k hk
    cases hSk : S k with
    | true => have := hy_lanes k hk; simp; omega
    | false => have := hy_zero k hk hSk; simp; omega
  set diffF : ℕ → ℕ := fun k => (if S k then 2 ^ 79 else 0) + lane 80 x k - lane 80 y k
  have hdiffF_lt : ∀ k < N, diffF k < 2 ^ 80 := by
    intro k hk; dsimp only [diffF]; have := hx_lanes k hk; split_ifs <;> omega
  have hsub_eq : (G + x) - y = packPoly 80 N diffF := by
    rw [hG, hx_pack, hy_pack, packPoly_add, packPoly_sub 80 N _ _ hge_lane]
  have hb_lt : b < 2 ^ (80 * N) := by
    have hG_lt : G < 2 ^ (80 * N) := by
      rw [hG]; exact packPoly_lt 80 N _ fun k _ => by split_ifs <;> norm_num
    exact lt_of_le_of_lt Nat.and_le_right hG_lt
  have hb_lane : ∀ k < N, lane 80 b k = if S k = true ∧ lane 80 y k ≤ lane 80 x k then 2 ^ 79 else 0 := by
    intro k hk
    dsimp only [b]
    rw [lane_land, hsub_eq, hG, lane_packPoly 80 N diffF hdiffF_lt k, ite_eq_left hk,
      lane_packPoly 80 N _ (fun j _ => by split_ifs <;> norm_num) k, ite_eq_left hk]
    cases hSk : S k with
    | false => simp
    | true =>
      simp only [true_and, ite_true]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_land]
      by_cases hj : j = 79
      · subst hj
        rw [Nat.testBit_two_pow_self, Bool.and_true]
        dsimp only [diffF]; rw [ite_eq_left hSk]
        have hx79 := hx_lanes k hk
        have hy79 := hy_lanes k hk
        split_ifs with hle
        · rw [Nat.testBit_two_pow_self]
          have hge : 2 ^ 79 ≤ 2 ^ 79 + lane 80 x k - lane 80 y k := by omega
          have hlt2 : 2 ^ 79 + lane 80 x k - lane 80 y k < 2 ^ 80 := by omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hq : (2 ^ 79 + lane 80 x k - lane 80 y k) / 2 ^ 79 = 1 := by omega
          rw [hq]; rfl
        · rw [Nat.zero_testBit]
          exact Nat.testBit_lt_two_pow (by omega)
      · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hj), Bool.and_false]
        split_ifs
        · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hj)]
        · rw [Nat.zero_testBit]
  have hb_pack : b = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then 2 ^ 79 else 0) := by
    rw [packPoly_eq_of_lt 80 N b hb_lt]
    unfold packPoly
    exact Finset.sum_congr rfl fun k hk => by rw [hb_lane k (Finset.mem_range.mp hk)]
  have hb_sh : b >>> 79 = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then 1 else 0) := by
    rw [hb_pack, Nat.shiftRight_eq_div_pow]
    unfold packPoly
    have hmul : ∑ k ∈ Finset.range N, (if S k = true ∧ lane 80 y k ≤ lane 80 x k then 2 ^ 79 else 0) * 2 ^ (80 * k) =
        2 ^ 79 * ∑ k ∈ Finset.range N, (if S k = true ∧ lane 80 y k ≤ lane 80 x k then 1 else 0) * 2 ^ (80 * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 79)]
  have hm_eq : m = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then 2 ^ 79 - 1 else 0) := by
    dsimp only [m]
    rw [hb_sh, hb_pack, packPoly_sub 80 N _ _ (fun k _ => by split_ifs <;> norm_num)]
    unfold packPoly
    exact Finset.sum_congr rfl fun k _ => by dsimp only; split_ifs <;> simp
  have hland_eq : ∀ z : ℕ, z < 2 ^ (80 * N) → (∀ k < N, lane 80 z k < 2 ^ 79) →
      Nat.land z m = packPoly 80 N (fun k => if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 z k else 0) := by
    intro z hz_lt hz_lanes
    have hzm_lt : Nat.land z m < 2 ^ (80 * N) := lt_of_le_of_lt Nat.and_le_left hz_lt
    rw [packPoly_eq_of_lt 80 N (Nat.land z m) hzm_lt]
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN := Finset.mem_range.mp hk
    rw [lane_land, hm_eq, lane_packPoly 80 N _ (fun j _ => by split_ifs <;> norm_num) k, ite_eq_left hkN]
    dsimp only
    split_ifs with hc
    · rw [show 2 ^ 79 - 1 = (1 <<< 79) - 1 by rw [one_shiftLeft_eq],
        land_mask_eq_mod, Nat.mod_eq_of_lt (hz_lanes k hkN)]
    · simp
  exact ⟨hm_eq, hland_eq x hx_lt hx_lanes, hland_eq y hy_lt hy_lanes⟩

lemma swarMax80_spec {N : ℕ} (S : ℕ → Bool) {G x y : ℕ}
    (hG : G = packPoly 80 N (fun k => if S k then 2 ^ 79 else 0))
    (hx_lt : x < 2 ^ (80 * N)) (hy_lt : y < 2 ^ (80 * N))
    (hx_lanes : ∀ k < N, lane 80 x k < 2 ^ 79)
    (hy_lanes : ∀ k < N, lane 80 y k < 2 ^ 79)
    (hx_zero : ∀ k < N, S k = false → lane 80 x k = 0)
    (hy_zero : ∀ k < N, S k = false → lane 80 y k = 0) :
    swarMax80 G x y = packPoly 80 N (fun k => max (lane 80 x k) (lane 80 y k)) := by
  have ⟨_, hxm, hym⟩ := swar80_mask_spec S hG hx_lt hy_lt hx_lanes hy_lanes hx_zero hy_zero
  unfold swarMax80
  dsimp only
  set m := (G + x - y).land G - (G + x - y).land G >>> 79
  have hy_sub : y - Nat.land y m =
      packPoly 80 N (fun k => lane 80 y k -
        if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 y k else 0) := by
    conv_lhs => arg 1; rw [packPoly_eq_of_lt 80 N y hy_lt]
    rw [hym]
    exact packPoly_sub 80 N _ _ (fun k _ => by split_ifs <;> omega)
  rw [hxm, hy_sub, packPoly_add]
  unfold packPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only
  have hkN := Finset.mem_range.mp hk
  cases hSk : S k with
  | false =>
    rw [hx_zero k hkN hSk, hy_zero k hkN hSk]; simp
  | true =>
    by_cases hle : lane 80 y k ≤ lane 80 x k
    · simp [hle]
    · simp [hle, max_eq_right (Nat.le_of_not_le hle)]

lemma swarMin80_spec {N : ℕ} (S : ℕ → Bool) {G x y : ℕ}
    (hG : G = packPoly 80 N (fun k => if S k then 2 ^ 79 else 0))
    (hx_lt : x < 2 ^ (80 * N)) (hy_lt : y < 2 ^ (80 * N))
    (hx_lanes : ∀ k < N, lane 80 x k < 2 ^ 79)
    (hy_lanes : ∀ k < N, lane 80 y k < 2 ^ 79)
    (hx_zero : ∀ k < N, S k = false → lane 80 x k = 0)
    (hy_zero : ∀ k < N, S k = false → lane 80 y k = 0) :
    swarMin80 G x y = packPoly 80 N (fun k => min (lane 80 x k) (lane 80 y k)) := by
  have ⟨_, hxm, hym⟩ := swar80_mask_spec S hG hx_lt hy_lt hx_lanes hy_lanes hx_zero hy_zero
  unfold swarMin80
  dsimp only
  set m := (G + x - y).land G - (G + x - y).land G >>> 79
  have hx_sub : x - Nat.land x m =
      packPoly 80 N (fun k => lane 80 x k -
        if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 x k else 0) := by
    conv_lhs => arg 1; rw [packPoly_eq_of_lt 80 N x hx_lt]
    rw [hxm]
    exact packPoly_sub 80 N _ _ (fun k _ => by split_ifs <;> omega)
  rw [hym, hx_sub, packPoly_add]
  unfold packPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only
  have hkN := Finset.mem_range.mp hk
  cases hSk : S k with
  | false =>
    rw [hx_zero k hkN hSk, hy_zero k hkN hSk]; simp
  | true =>
    by_cases hle : lane 80 y k ≤ lane 80 x k
    · simp [hle]
    · simp [hle, min_eq_left (Nat.le_of_not_le hle)]

lemma swarPosNeg80_spec {N : ℕ} (S : ℕ → Bool) {G x y : ℕ}
    (hG : G = packPoly 80 N (fun k => if S k then 2 ^ 79 else 0))
    (hx_lt : x < 2 ^ (80 * N)) (hy_lt : y < 2 ^ (80 * N))
    (hx_lanes : ∀ k < N, lane 80 x k < 2 ^ 79)
    (hy_lanes : ∀ k < N, lane 80 y k < 2 ^ 79)
    (hx_zero : ∀ k < N, S k = false → lane 80 x k = 0)
    (hy_zero : ∀ k < N, S k = false → lane 80 y k = 0) :
    (swarPosNeg80 G x y).1 = packPoly 80 N (fun k => lane 80 x k - lane 80 y k) ∧
    (swarPosNeg80 G x y).2 = packPoly 80 N (fun k => lane 80 y k - lane 80 x k) := by
  have ⟨_, hxm, hym⟩ := swar80_mask_spec S hG hx_lt hy_lt hx_lanes hy_lanes hx_zero hy_zero
  unfold swarPosNeg80
  dsimp only
  set m := (G + x - y).land G - (G + x - y).land G >>> 79
  constructor
  · rw [hxm, hym, packPoly_sub 80 N _ _ (fun k _ => by split_ifs with h <;> [exact h.2; exact le_rfl])]
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    have hkN := Finset.mem_range.mp hk
    cases hSk : S k with
    | false => rw [hx_zero k hkN hSk, hy_zero k hkN hSk]; simp
    | true =>
      by_cases hle : lane 80 y k ≤ lane 80 x k
      · simp [hle]
      · simp [hle, Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)]
  · have hy_sub : y - Nat.land y m =
        packPoly 80 N (fun k => lane 80 y k -
          if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 y k else 0) := by
      conv_lhs => arg 1; rw [packPoly_eq_of_lt 80 N y hy_lt]
      rw [hym]
      exact packPoly_sub 80 N _ _ (fun k _ => by split_ifs <;> omega)
    have hx_sub : x - Nat.land x m =
        packPoly 80 N (fun k => lane 80 x k -
          if S k = true ∧ lane 80 y k ≤ lane 80 x k then lane 80 x k else 0) := by
      conv_lhs => arg 1; rw [packPoly_eq_of_lt 80 N x hx_lt]
      rw [hxm]
      exact packPoly_sub 80 N _ _ (fun k _ => by split_ifs <;> omega)
    rw [hy_sub, hx_sub, packPoly_sub 80 N _ _ (fun k hk => by
      cases hSk : S k with
      | false => rw [hx_zero k hk hSk, hy_zero k hk hSk]
      | true =>
        by_cases hle : lane 80 y k ≤ lane 80 x k
        · simp [hle]
        · simp [hle]; omega)]
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    have hkN := Finset.mem_range.mp hk
    cases hSk : S k with
    | false => rw [hx_zero k hkN hSk, hy_zero k hkN hSk]; simp
    | true =>
      by_cases hle : lane 80 y k ≤ lane 80 x k
      · simp [hle, Nat.sub_eq_zero_of_le hle]
      · simp [hle]

lemma rangeMask80_eq_packPoly (a b : ℕ) :
    rangeMask80 a b = packPoly 80 708 (fun k => if a ≤ k ∧ k ≤ b then 2 ^ 80 - 1 else 0) := by
  unfold rangeMask80
  cases hab : Nat.ble a b with
  | false =>
    dsimp only
    have hlt : b < a := lt_of_ble_eq_false hab
    unfold packPoly
    symm; refine Finset.sum_eq_zero fun k _ => ?_
    dsimp only
    rw [ite_eq_right (by omega), zero_mul]
  | true =>
    dsimp only
    have hle : a ≤ b := Nat.le_of_ble_eq_true hab
    rw [minN_eq]
    cases hab' : Nat.ble a (min b 707) with
    | false =>
      dsimp only
      have hlt : min b 707 < a := lt_of_ble_eq_false hab'
      unfold packPoly
      symm; refine Finset.sum_eq_zero fun k hk => ?_
      dsimp only
      have hk708 := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega), zero_mul]
    | true =>
      dsimp only
      have hle' : a ≤ min b 707 := Nat.le_of_ble_eq_true hab'
      set b' := min b 707
      have hb'707 : b' ≤ 707 := min_le_right b 707
      have hones : (1 <<< (80 * (b' + 1 - a))) - 1 =
          packPoly 80 (b' + 1 - a) (fun _ => 2 ^ 80 - 1) := by
        rw [one_shiftLeft_eq]
        unfold packPoly
        symm
        induction (b' + 1 - a) with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : 1 ≤ 2 ^ (80 * m) := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ 80 := Nat.one_le_two_pow
          have h3 : 1 ≤ 2 ^ 80 * 2 ^ (80 * m) := Nat.mul_pos h2 h1
          have hpow : 2 ^ (80 * (m + 1)) = 2 ^ 80 * 2 ^ (80 * m) := by
            rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
          rw [hpow]
          zify [h1, h2, h3]
          ring
      rw [hones, Nat.shiftLeft_eq]
      unfold packPoly
      rw [Finset.sum_mul]
      have h708 : ∑ k ∈ Finset.range 708,
          (if a ≤ k ∧ k ≤ b then 2 ^ 80 - 1 else 0) * 2 ^ (80 * k) =
          ∑ k ∈ (Finset.range 708).filter (fun k => a ≤ k ∧ k ≤ b'), (2 ^ 80 - 1) * 2 ^ (80 * k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk708 := Finset.mem_range.mp hk
        have hiff : (a ≤ k ∧ k ≤ b) ↔ (a ≤ k ∧ k ≤ b') := by dsimp only [b']; omega
        simp [hiff]
      rw [h708]
      symm
      refine Finset.sum_bij (fun k _ => k - a)
        (fun k hk => Finset.mem_range.mpr (by
          rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩; omega))
        (fun k1 hk1 k2 hk2 heq => by
          rcases Finset.mem_filter.mp hk1 with ⟨_, h1, _⟩
          rcases Finset.mem_filter.mp hk2 with ⟨_, h2, _⟩; omega)
        (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          exact ⟨a + j, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩)
        (fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨_, h1, _⟩
          rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h1])

lemma smear6_eq_packPoly (W M : ℕ) (hW : 1 ≤ W) (fc : ℕ → ℕ) :
    packPoly (6 * W) M fc * unitMask W 6 = packPoly W (6 * M) (fun q => fc (q / 6)) := by
  rw [unitMask_eq_packPoly W 6 hW]
  unfold packPoly
  rw [Finset.sum_mul]
  have h1 : ∑ j ∈ Finset.range M, fc j * 2 ^ (6 * W * j) * ∑ s ∈ Finset.range 6, 1 * 2 ^ (W * s) =
      ∑ j ∈ Finset.range M, ∑ s ∈ Finset.range 6, fc j * 2 ^ (W * (6 * j + s)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [one_mul, Nat.mul_add, pow_add]
    have : 6 * W * j = W * (6 * j) := by ring
    rw [this]; ring
  rw [h1, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => 6 * p.1 + p.2)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2
      exact Finset.mem_range.mpr (by omega))
    (fun p1 hp1 p2 hp2 heq => by
      rcases Finset.mem_product.mp hp1 with ⟨_, h1b⟩
      rcases Finset.mem_product.mp hp2 with ⟨_, h2b⟩
      have := Finset.mem_range.mp h1b; have := Finset.mem_range.mp h2b
      exact Prod.ext (by omega) (by omega))
    (fun q hq => by
      have := Finset.mem_range.mp hq
      exact ⟨(q / 6, q % 6), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩)
    (fun p hp => by
      dsimp only
      rcases Finset.mem_product.mp hp with ⟨_, h2⟩
      have := Finset.mem_range.mp h2
      have hdiv : (6 * p.1 + p.2) / 6 = p.1 := by omega
      rw [hdiv])

/-- Kronecker dot product for two 118-entry 480-bit packed vectors (second reversed):
used for `daDot` and all six `m1Dot` lanes in `packRowBoundsSwarVal`. -/
lemma kroneckerDot480_spec (A B : ℕ → ℕ)
    (_hsum : ∑ j ∈ Finset.range 118, A j * B j < 2 ^ 480)
    (hcross : ∀ slot < 235,
      ∑ j ∈ Finset.range 118, (if j ≤ slot ∧ slot ≤ 117 + j then A j * B (117 + j - slot) else 0) < 2 ^ 480) :
    Nat.land ((packPoly 480 118 A * packPoly 480 118 (fun k => B (117 - k))) >>> (480 * 117)) MASK480 =
      ∑ j ∈ Finset.range 118, A j * B j := by
  have hmask : MASK480 = (1 <<< 480) - 1 := rfl
  rw [hmask, land_mask_eq_mod]
  let coeff : ℕ → ℕ := fun slot =>
    ∑ j ∈ Finset.range 118, if j ≤ slot ∧ slot ≤ 117 + j then A j * B (117 + j - slot) else 0
  have hprod : packPoly 480 118 A * packPoly 480 118 (fun k => B (117 - k)) =
      packPoly 480 235 coeff := by
    unfold packPoly
    rw [Finset.sum_mul]
    have h1 : ∑ j ∈ Finset.range 118, A j * 2 ^ (480 * j) *
        ∑ k ∈ Finset.range 118, B (117 - k) * 2 ^ (480 * k) =
        ∑ j ∈ Finset.range 118, ∑ slot ∈ Finset.range 235,
          (if j ≤ slot ∧ slot ≤ 117 + j then A j * B (117 + j - slot) else 0) * 2 ^ (480 * slot) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj118 := Finset.mem_range.mp hj
      rw [Finset.mul_sum]
      have hfilt : ∑ slot ∈ Finset.range 235,
          (if j ≤ slot ∧ slot ≤ 117 + j then A j * B (117 + j - slot) else 0) * 2 ^ (480 * slot) =
          ∑ slot ∈ (Finset.range 235).filter (fun slot => j ≤ slot ∧ slot ≤ 117 + j),
            A j * B (117 + j - slot) * 2 ^ (480 * slot) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun k _ => j + k)
        (fun k hk => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
           by have := Finset.mem_range.mp hk; omega⟩)
        (fun k1 _ k2 _ heq => by omega)
        (fun s hs => by
          rcases Finset.mem_filter.mp hs with ⟨_, h1, h2⟩
          exact ⟨s - j, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k hk => by
          have hk118 := Finset.mem_range.mp hk
          have heq : 117 + j - (j + k) = 117 - k := by omega
          rw [heq, Nat.mul_add, pow_add]; ring)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
  rw [hprod, packPoly_coeff 480 235 coeff hcross (t := 117) (by omega)]
  dsimp only [coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj118 := Finset.mem_range.mp hj
  rw [ite_eq_left (by omega)]
  have : 117 + j - 117 = j := by omega
  rw [this]

/-! ### Section 2: Pure-`ℕ` Regime / Partner Geometry Equivalence and Basic Range Checks -/

lemma regMaskN_eq (tL tR q : ℕ) (r : Fin 4) :
    regMaskN tL tR q r.1 = regMask tL tR q r := by
  fin_cases r <;> simp only [regMaskN, regMask] <;>
  apply Bool.eq_iff_iff.mpr <;>
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] <;> omega

lemma partnerQMinN_eq (tL q : ℕ) : partnerQMinN tL q = partnerQMin tL q := by
  unfold partnerQMinN partnerQMin
  dsimp only
  cases h : Nat.ble (16 * (145 + q) + 1) (3 * tL) with
  | true =>
    dsimp only
    have hle : 16 * (145 + q) + 1 ≤ 3 * tL := Nat.le_of_ble_eq_true h
    have hnum : 3 * (tL : ℤ) - 16 * (72 + (q : ℤ) + 1) - 16 * 72 - 1 =
        ((3 * tL - (16 * (145 + q) + 1) : ℕ) : ℤ) := by omega
    rw [hnum, show (16 : ℤ) = ((16 : ℕ) : ℤ) by rfl, ← Int.natCast_ediv, Int.toNat_natCast]
  | false =>
    dsimp only
    have hlt : 3 * tL < 16 * (145 + q) + 1 := lt_of_ble_eq_false h
    symm
    exact Int.toNat_of_nonpos (by omega)

lemma partnerQMaxN_eq (tR q : ℕ) : partnerQMaxN tR q = partnerQMax tR q := by
  unfold partnerQMaxN partnerQMax
  dsimp only
  cases h : Nat.ble (16 * (144 + q) + 1) (3 * tR) with
  | true =>
    dsimp only
    rw [minN_eq]
    have hle : 16 * (144 + q) + 1 ≤ 3 * tR := Nat.le_of_ble_eq_true h
    have hnum : 3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) - 16 * 72 - 1 =
        ((3 * tR - (16 * (144 + q) + 1) : ℕ) : ℤ) := by omega
    rw [hnum, show (16 : ℤ) = ((16 : ℕ) : ℤ) by rfl, ← Int.natCast_ediv, Int.toNat_natCast]
  | false =>
    dsimp only
    have hlt : 3 * tR < 16 * (144 + q) + 1 := lt_of_ble_eq_false h
    have hz : Int.toNat ((3 * (tR : ℤ) - 16 * (72 + (q : ℤ)) - 16 * 72 - 1) / 16) = 0 :=
      Int.toNat_of_nonpos (by omega)
    rw [hz]; simp

lemma partnerRegN_eq (q : ℕ) : partnerRegN q = (partnerRegOf q).1 := by
  unfold partnerRegN partnerRegOf
  cases h1 : Nat.ble 348 q with
  | true =>
    dsimp only
    have hge : 348 ≤ q := Nat.le_of_ble_eq_true h1
    simp [hge]
  | false =>
    dsimp only
    have hlt : q < 348 := lt_of_ble_eq_false h1
    cases h2 : Nat.ble 228 q with
    | true =>
      dsimp only
      have hge2 : 228 ≤ q := Nat.le_of_ble_eq_true h2
      simp [show ¬(348 ≤ q) by omega, hge2]
    | false =>
      dsimp only
      have hlt2 : q < 228 := lt_of_ble_eq_false h2
      simp [show ¬(348 ≤ q) by omega, show ¬(228 ≤ q) by omega]

lemma isPartnerN_iff (tL tR q qp : ℕ) :
    isPartnerN tL tR q qp = true ↔ isPartnerQ tL tR q qp := by
  unfold isPartnerN isPartnerQ
  rw [partnerQMinN_eq, partnerQMaxN_eq, partnerRegN_eq, regMaskN_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, by omega, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩⟩

lemma partnerInRegN_iff (r : Fin 4) (qp : ℕ) :
    partnerInRegN r.1 qp = true ↔ partnerInReg r qp := by
  fin_cases r <;> simp only [partnerInRegN, partnerInReg,
    Bool.and_eq_true, Nat.ble_eq, Bool.false_eq_true] <;> omega

lemma rstarLoN_eq_S6 {q m : ℕ} (hm : q < 348 → 2 * m ≤ 2400) :
    (rstarLoN q m : ℤ) = rstarLoS6 q m := by
  unfold rstarLoN rstarLoS6 divFloorZ
  cases h : Nat.ble (q + 1) 348 with
  | true =>
    dsimp only
    have hq : q < 348 := by have := Nat.le_of_ble_eq_true h; omega
    have h2m := hm hq
    rw [ite_eq_left hq]
    have hnum : ((2400 * (2400 - 2 * m) * 1000000 : ℕ) : ℤ) =
        2400 * (2400 - 2 * (m : ℤ)) * 1000000 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2m]; push_cast; ring
    rw [← hnum]; exact (Int.natCast_ediv _ _).symm
  | false =>
    dsimp only
    have hq : ¬(q < 348) := by have := lt_of_ble_eq_false h; omega
    rw [ite_eq_right hq]
    exact (Int.natCast_ediv 2370000000 m).symm

lemma rstarHiN_eq_S6 {q m : ℕ} (hm0 : 0 < m) (hm1 : m < 2400) (hm2 : q < 348 → 2 * m ≤ 2400) :
    (rstarHiN q m : ℤ) = rstarHiS6 q m := by
  unfold rstarHiN rstarHiS6 divCeilN divCeilZ
  cases h : Nat.ble (q + 1) 348 with
  | true =>
    dsimp only
    have hq : q < 348 := by have := Nat.le_of_ble_eq_true h; omega
    have h2m := hm2 hq
    rw [ite_eq_left hq]
    have hd_pos : 1 ≤ m * (2400 - m) := Nat.mul_pos hm0 (by omega)
    have hnum : ((2400 * (2400 - 2 * m) * 1000000 + m * (2400 - m) - 1 : ℕ) : ℤ) =
        2400 * (2400 - 2 * (m : ℤ)) * 1000000 + ((m * (2400 - m) : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2m]
      push_cast; ring
    rw [← hnum]; exact (Int.natCast_ediv _ _).symm
  | false =>
    dsimp only
    have hq : ¬(q < 348) := by have := lt_of_ble_eq_false h; omega
    rw [ite_eq_right hq]
    have hnum : ((2370000000 + m - 1 : ℕ) : ℤ) = 2370 * 1000000 + (m : ℤ) - 1 := by omega
    rw [← hnum]; exact (Int.natCast_ediv _ _).symm

lemma errFQHiN_eq_S6 (q : ℕ) : errFQHiN q = errFQHiS6 q := by
  unfold errFQHiN errFQHiS6
  cases h : Nat.ble (q + 1) 348 with
  | true =>
    dsimp only
    have hq : q < 348 := by have := Nat.le_of_ble_eq_true h; omega
    rw [ite_eq_left hq]
  | false =>
    dsimp only
    have hq : ¬(q < 348) := by have := lt_of_ble_eq_false h; omega
    rw [ite_eq_right hq]

lemma rstarBoundsN_sound {q m : ℕ} (hm0 : 0 < m) (hm1 : m < 2400) (hm2 : q < 348 → 2 * m ≤ 2400) :
    ((rstarLoN q m : ℕ) : ℝ) / 1000000 ≤ RstarQ q ((m : ℝ) / 2400) ∧
    RstarQ q ((m : ℝ) / 2400) ≤ ((rstarHiN q m : ℕ) : ℝ) / 1000000 := by
  have h := rstarBoundsS6_sound (q := q) hm0 hm1
  rw [← rstarLoN_eq_S6 hm2, ← rstarHiN_eq_S6 hm0 hm1 hm2] at h
  simpa only [RstarQ, Int.cast_natCast] using h

lemma errFQHiN_sound {q : ℕ} (hq : q < 708) :
    ErrFQ q ≤ ((errFQHiN q : ℕ) : ℝ) / 1000000 := by
  rw [errFQHiN_eq_S6]
  simpa only [ErrFQ, losF] using errFQHiS6_sound hq

/-- Basic range facts extracted from `checkBasic c brMRowT FRowT RRowT = true`. -/
structure BasicOk (c : CellCert) (brMRowT FRowT RRowT : BTree ℕ) : Prop where
  htL_lo : 4800 ≤ c.tL_num
  ht_le : c.tL_num ≤ c.tR_num
  htR_hi : c.tR_num ≤ 6408
  hc0 : 5 * c.c0_num ≤ 1000
  hal : c.al_nat ≤ 16
  heta_lo : 100 ≤ c.eta_num
  heta_hi : c.eta_num ≤ 950
  hbrM : ∀ r < 4, ∀ q < 708, 1000 ≤ brMGet brMRowT r q ∧ brMGet brMRowT r q ≤ 350000
  hF : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT i) j ≤ 100000
  hR : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 RRowT i) j ≤ 100000
  hz : ∀ i < 118, 10000 ≤ getPacked20 c.z_packed i ∧ getPacked20 c.z_packed i ≤ 1000000

lemma land_guard_zero_lt {W N x : ℕ} (hW : 2 ≤ W)
    (_hx_lt : x < 2 ^ (W * N)) (h0 : Nat.land x (guardMask W N) = 0) :
    ∀ k < N, lane W x k < 2 ^ (W - 1) := by
  intro k hk
  have hl := congrArg (fun z => lane W z k) h0
  rw [lane_land, guardMask_eq_packPoly W N (by omega),
    lane_packPoly W N _ (fun _ _ => by
      have : W - 1 < W := by omega
      exact Nat.pow_lt_pow_right (by omega) this) k, ite_eq_left hk] at hl
  have hzero : lane W 0 k = 0 := by unfold lane; simp
  rw [hzero] at hl
  have hbit := congrArg (fun z => z.testBit (W - 1)) hl
  rw [testBit_land, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at hbit
  have hltW : lane W x k < 2 ^ W := lane_lt W x k
  have hpowW : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  by_contra hge
  push Not at hge
  have hpos : 0 < 2 ^ (W - 1) := Nat.two_pow_pos _
  have hq : lane W x k / 2 ^ (W - 1) = 1 := by
    have hsplit : lane W x k = 2 ^ (W - 1) * 1 + (lane W x k - 2 ^ (W - 1)) := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have htrue : (lane W x k).testBit (W - 1) = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]; rfl
  rw [htrue] at hbit
  exact Bool.noConfusion hbit

lemma basicOk_of_checkBasic {c : CellCert} {brMRowT FRowT RRowT : BTree ℕ}
    (hok : checkBasic c brMRowT FRowT RRowT = true) : BasicOk c brMRowT FRowT RRowT := by
  unfold checkBasic at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hbr⟩, hFR⟩, hz⟩
  rw [allRange_iff] at hbr hFR hz
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩
  · intro r hr q hq
    have hrow := hbr r hr
    simp only [Bool.and_eq_true, Nat.beq_eq] at hrow
    rcases hrow with ⟨⟨hguard, hlo⟩, hhi⟩
    set row := Nat.land (BTree.get 2 brMRowT r) ((1 <<< (20 * 708)) - 1)
    have hrow_lt : row < 2 ^ (20 * 708) := by
      dsimp only [row]
      generalize 20 * 708 = W
      rw [land_mask_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos W)
    have hrow_lane : lane 20 row q = brMGet brMRowT r q := by
      dsimp only [row]; rw [land_mask_eq_mod, brMGet, getPacked20_eq]
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane_testBit]
      by_cases hb : b < 20
      · simp only [decide_eq_true hb, Bool.true_and]
        have hlt20 : 20 * q + b < 20 * 708 := by clear hrow_lt; omega
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt20, Bool.true_and]
      · simp only [decide_eq_false hb, Bool.false_and]
    have hrow_lt19 : ∀ k < 708, lane 20 row k < 2 ^ 19 :=
      land_guard_zero_lt (W := 20) (N := 708) (by omega) hrow_lt hguard
    have hlo_lt : 1000 * U20_708 < 2 ^ (20 * 708) := by
      unfold U20_708; rw [mul_unitMask_eq_packPoly 20 708 1000 (by omega)]
      exact packPoly_lt 20 708 _ fun _ _ => by norm_num
    have hhi_lanes : ∀ k < 708, lane 20 (350000 * U20_708) k = 350000 := fun k hk => by
      unfold U20_708; rw [mul_unitMask_eq_packPoly 20 708 350000 (by omega),
        lane_packPoly 20 708 _ (fun _ _ => by norm_num) k, ite_eq_left hk]
    have hlo_lanes : ∀ k < 708, lane 20 (1000 * U20_708) k = 1000 := fun k hk => by
      unfold U20_708; rw [mul_unitMask_eq_packPoly 20 708 1000 (by omega),
        lane_packPoly 20 708 _ (fun _ _ => by norm_num) k, ite_eq_left hk]
    have hG20 : G20_708 = packPoly 20 708 (fun k => if (fun _ => true) k then 2 ^ 19 else 0) := by
      unfold G20_708; simpa using guardMask_eq_packPoly 20 708 (by omega)
    have hle1 := swarLe_sound (W := 20) (N := 708) (by omega) (fun _ => true) hG20 hlo_lt
      (fun k hk => by rw [hlo_lanes k hk]; norm_num) (fun _ _ h => by simp at h) hrow_lt19 hlo q hq rfl
    have hle2 := swarLe_sound (W := 20) (N := 708) (by omega) (fun _ => true) hG20 hrow_lt
      hrow_lt19 (fun _ _ h => by simp at h) (fun k hk => by rw [hhi_lanes k hk]; norm_num) hhi q hq rfl
    rw [hlo_lanes q hq, hrow_lane] at hle1
    rw [hhi_lanes q hq, hrow_lane] at hle2
    exact ⟨hle1, hle2⟩
  · intro i hi j hj
    have hrow := hFR i hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hrow
    rcases hrow with ⟨⟨⟨hf_g, hf_hi⟩, _⟩, _⟩
    set frow := Nat.land (BTree.get 7 FRowT i) ((1 <<< (18 * 118)) - 1)
    have hf_lt : frow < 2 ^ (18 * 118) := by
      dsimp only [frow]; generalize 18 * 118 = W; rw [land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
    have hf_lane : lane 18 frow j = getPacked18 (BTree.get 7 FRowT i) j := by
      dsimp only [frow]; rw [land_mask_eq_mod, getPacked18_eq]
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane_testBit]
      by_cases hb : b < 18
      · simp only [decide_eq_true hb, Bool.true_and]
        have hlt18 : 18 * j + b < 18 * 118 := by clear hf_lt; omega
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt18, Bool.true_and]
      · simp only [decide_eq_false hb, Bool.false_and]
    have hf_lt17 : ∀ k < 118, lane 18 frow k < 2 ^ 17 :=
      land_guard_zero_lt (W := 18) (N := 118) (by omega) hf_lt hf_g
    have hhi_lanes : ∀ k < 118, lane 18 (100000 * U18_118) k = 100000 := fun k hk => by
      unfold U18_118; rw [mul_unitMask_eq_packPoly 18 118 100000 (by omega),
        lane_packPoly 18 118 _ (fun _ _ => by norm_num) k, ite_eq_left hk]
    have hG18 : G18_118 = packPoly 18 118 (fun k => if (fun _ => true) k then 2 ^ 17 else 0) := by
      unfold G18_118; simpa using guardMask_eq_packPoly 18 118 (by omega)
    have hle := swarLe_sound (W := 18) (N := 118) (by omega) (fun _ => true) hG18 hf_lt
      hf_lt17 (fun _ _ h => by simp at h) (fun k hk => by rw [hhi_lanes k hk]; norm_num) hf_hi j hj rfl
    rwa [hhi_lanes j hj, hf_lane] at hle
  · intro i hi j hj
    have hrow := hFR i hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hrow
    rcases hrow with ⟨⟨_, hr_g⟩, hr_hi⟩
    set rrow := Nat.land (BTree.get 7 RRowT i) ((1 <<< (18 * 118)) - 1)
    have hr_lt : rrow < 2 ^ (18 * 118) := by
      dsimp only [rrow]; generalize 18 * 118 = W; rw [land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
    have hr_lane : lane 18 rrow j = getPacked18 (BTree.get 7 RRowT i) j := by
      dsimp only [rrow]; rw [land_mask_eq_mod, getPacked18_eq]
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane_testBit]
      by_cases hb : b < 18
      · simp only [decide_eq_true hb, Bool.true_and]
        have hlt18 : 18 * j + b < 18 * 118 := by clear hr_lt; omega
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt18, Bool.true_and]
      · simp only [decide_eq_false hb, Bool.false_and]
    have hr_lt17 : ∀ k < 118, lane 18 rrow k < 2 ^ 17 :=
      land_guard_zero_lt (W := 18) (N := 118) (by omega) hr_lt hr_g
    have hhi_lanes : ∀ k < 118, lane 18 (100000 * U18_118) k = 100000 := fun k hk => by
      unfold U18_118; rw [mul_unitMask_eq_packPoly 18 118 100000 (by omega),
        lane_packPoly 18 118 _ (fun _ _ => by norm_num) k, ite_eq_left hk]
    have hG18 : G18_118 = packPoly 18 118 (fun k => if (fun _ => true) k then 2 ^ 17 else 0) := by
      unfold G18_118; simpa using guardMask_eq_packPoly 18 118 (by omega)
    have hle := swarLe_sound (W := 18) (N := 118) (by omega) (fun _ => true) hG18 hr_lt
      hr_lt17 (fun _ _ h => by simp at h) (fun k hk => by rw [hhi_lanes k hk]; norm_num) hr_hi j hj rfl
    rwa [hhi_lanes j hj, hr_lane] at hle
  · intro i hi
    have hzi := hz i hi
    simp only [Bool.and_eq_true, Nat.ble_eq] at hzi
    exact hzi

lemma aLo_aHi_spec {c : CellCert} {brMRowT FRowT RRowT : BTree ℕ}
    (hb : BasicOk c brMRowT FRowT RRowT)
    (hokA : checkABounds (mkALoP c.tL_num c.tR_num brMRowT) (mkAHiP c.tL_num c.tR_num brMRowT) = true) :
    let aLoP := mkALoP c.tL_num c.tR_num brMRowT
    let aHiP := mkAHiP c.tL_num c.tR_num brMRowT
    (∀ q < 708, 1000 ≤ getPacked20 aLoP q ∧ getPacked20 aLoP q ≤ getPacked20 aHiP q ∧
      getPacked20 aHiP q ≤ 350000) ∧
    (∀ q < 708, ∀ r : Fin 4, regMask c.tL_num c.tR_num q r = true →
      getPacked20 aLoP q ≤ brMGet brMRowT r.1 q ∧ brMGet brMRowT r.1 q ≤ getPacked20 aHiP q) := by
  intro aLoP aHiP
  have hlo_val_lt : ∀ q < 708, aLoVal c.tL_num c.tR_num
      (BTree.get 2 brMRowT 0) (BTree.get 2 brMRowT 1)
      (BTree.get 2 brMRowT 2) (BTree.get 2 brMRowT 3) q < 2 ^ 20 := by
    intro q hq
    unfold aLoVal
    dsimp only
    have h0 := (hb.hbrM 0 (by omega) q hq).2
    unfold brMGet getPacked20 at h0
    simp only [minN_eq]
    have hstep : ∀ (b : Bool) (a x : ℕ), (match b with | true => min a x | false => a) ≤ a := by
      intro b a x; cases b <;> [exact le_rfl; exact min_le_left a x]
    set x0 := (BTree.get 2 brMRowT 0 >>> (20 * q)).land MASK20
    set x1 := (BTree.get 2 brMRowT 1 >>> (20 * q)).land MASK20
    set x2 := (BTree.get 2 brMRowT 2 >>> (20 * q)).land MASK20
    set x3 := (BTree.get 2 brMRowT 3 >>> (20 * q)).land MASK20
    set v0 := match regMaskN c.tL_num c.tR_num q 0 with | true => x0 | false => 350001
    set v1 := match regMaskN c.tL_num c.tR_num q 1 with | true => min v0 x1 | false => v0
    set v2 := match regMaskN c.tL_num c.tR_num q 2 with | true => min v1 x2 | false => v1
    have hx0 : x0 ≤ 350000 := h0
    have hv0 : v0 ≤ 350001 := by
      dsimp only [v0]
      cases regMaskN c.tL_num c.tR_num q 0
      · exact le_rfl
      · exact Nat.le_succ_of_le hx0
    have hv1 : v1 ≤ 350001 := le_trans (hstep (regMaskN c.tL_num c.tR_num q 1) v0 x1) hv0
    have hv2 : v2 ≤ 350001 := le_trans (hstep (regMaskN c.tL_num c.tR_num q 2) v1 x2) hv1
    have hv3 := le_trans (hstep (regMaskN c.tL_num c.tR_num q 3) v2 x3) hv2
    exact lt_of_le_of_lt hv3 (by norm_num)
  have hhi_val_lt : ∀ q < 708, aHiVal c.tL_num c.tR_num
      (BTree.get 2 brMRowT 0) (BTree.get 2 brMRowT 1)
      (BTree.get 2 brMRowT 2) (BTree.get 2 brMRowT 3) q < 2 ^ 20 := by
    intro q hq
    unfold aHiVal
    dsimp only
    have h0 := (hb.hbrM 0 (by omega) q hq).2
    have h1 := (hb.hbrM 1 (by omega) q hq).2
    have h2 := (hb.hbrM 2 (by omega) q hq).2
    have h3 := (hb.hbrM 3 (by omega) q hq).2
    unfold brMGet getPacked20 at h0 h1 h2 h3
    simp only [maxN_eq]
    have hstep : ∀ (b : Bool) (a x : ℕ), a ≤ 350000 → x ≤ 350000 →
        (match b with | true => max a x | false => a) ≤ 350000 := by
      intro b a x ha hx; cases b <;> [exact ha; exact max_le ha hx]
    set x0 := (BTree.get 2 brMRowT 0 >>> (20 * q)).land MASK20
    set x1 := (BTree.get 2 brMRowT 1 >>> (20 * q)).land MASK20
    set x2 := (BTree.get 2 brMRowT 2 >>> (20 * q)).land MASK20
    set x3 := (BTree.get 2 brMRowT 3 >>> (20 * q)).land MASK20
    set v0 := match regMaskN c.tL_num c.tR_num q 0 with | true => x0 | false => 0
    set v1 := match regMaskN c.tL_num c.tR_num q 1 with | true => max v0 x1 | false => v0
    set v2 := match regMaskN c.tL_num c.tR_num q 2 with | true => max v1 x2 | false => v1
    have hv0 : v0 ≤ 350000 := by
      dsimp only [v0]; cases regMaskN c.tL_num c.tR_num q 0 <;> dsimp only <;> omega
    have hv1 : v1 ≤ 350000 := hstep (regMaskN c.tL_num c.tR_num q 1) v0 x1 hv0 h1
    have hv2 : v2 ≤ 350000 := hstep (regMaskN c.tL_num c.tR_num q 2) v1 x2 hv1 h2
    have hv3 := hstep (regMaskN c.tL_num c.tR_num q 3) v2 x3 hv2 h3
    exact lt_of_le_of_lt hv3 (by norm_num)
  have haLo_lt : aLoP < 2 ^ (20 * 708) :=
    packStrictDC_lt 20 708 _ 10 (by omega) hlo_val_lt
  have haHi_lt : aHiP < 2 ^ (20 * 708) :=
    packStrictDC_lt 20 708 _ 10 (by omega) hhi_val_lt
  unfold checkABounds at hokA
  dsimp only at hokA
  simp only [Bool.and_eq_true, Nat.beq_eq] at hokA
  rcases hokA with ⟨⟨⟨⟨hgLo, hgHi⟩, h1⟩, h2⟩, h3⟩
  have hlo19 := land_guard_zero_lt (W := 20) (N := 708) (by omega) haLo_lt hgLo
  have hhi19 := land_guard_zero_lt (W := 20) (N := 708) (by omega) haHi_lt hgHi
  have hG20 : G20_708 = packPoly 20 708 (fun k => if (fun _ => true) k then 2 ^ 19 else 0) := by
    unfold G20_708; simpa using guardMask_eq_packPoly 20 708 (by omega)
  have hloA_lt : 1000 * U20_708 < 2 ^ (20 * 708) := by
    unfold U20_708; rw [mul_unitMask_eq_packPoly 20 708 1000 (by omega)]
    exact packPoly_lt 20 708 _ fun _ _ => by norm_num
  have hloA_lanes : ∀ k < 708, lane 20 (1000 * U20_708) k = 1000 := fun k hk => by
    unfold U20_708; rw [mul_unitMask_eq_packPoly 20 708 1000 (by omega),
      lane_packPoly 20 708 _ (fun _ _ => by norm_num) k, ite_eq_left hk]
  have hhiA_lanes : ∀ k < 708, lane 20 (350000 * U20_708) k = 350000 := fun k hk => by
    unfold U20_708; rw [mul_unitMask_eq_packPoly 20 708 350000 (by omega),
      lane_packPoly 20 708 _ (fun _ _ => by norm_num) k, ite_eq_left hk]
  constructor
  · intro q hq
    have s1 := swarLe_sound (W := 20) (N := 708) (by omega) (fun _ => true) hG20 hloA_lt
      (fun k hk => by rw [hloA_lanes k hk]; norm_num) (fun _ _ h => by simp at h) hlo19 h1 q hq rfl
    have s2 := swarLe_sound (W := 20) (N := 708) (by omega) (fun _ => true) hG20 haLo_lt
      hlo19 (fun _ _ h => by simp at h) hhi19 h2 q hq rfl
    have s3 := swarLe_sound (W := 20) (N := 708) (by omega) (fun _ => true) hG20 haHi_lt
      hhi19 (fun _ _ h => by simp at h) (fun k hk => by rw [hhiA_lanes k hk]; norm_num) h3 q hq rfl
    rw [hloA_lanes q hq] at s1
    rw [hhiA_lanes q hq] at s3
    rw [getPacked20_eq, getPacked20_eq]
    exact ⟨s1, s2, s3⟩
  · intro q hq r hr
    have hrN : regMaskN c.tL_num c.tR_num q r.1 = true := by rw [regMaskN_eq]; exact hr
    have hgetLo : getPacked20 aLoP q = aLoVal c.tL_num c.tR_num
        (BTree.get 2 brMRowT 0) (BTree.get 2 brMRowT 1)
        (BTree.get 2 brMRowT 2) (BTree.get 2 brMRowT 3) q := by
      rw [getPacked20_eq]; dsimp only [aLoP, mkALoP]
      rw [lane_packStrictDC 20 708 _ 10 (by omega) hlo_val_lt q, ite_eq_left hq]
    have hgetHi : getPacked20 aHiP q = aHiVal c.tL_num c.tR_num
        (BTree.get 2 brMRowT 0) (BTree.get 2 brMRowT 1)
        (BTree.get 2 brMRowT 2) (BTree.get 2 brMRowT 3) q := by
      rw [getPacked20_eq]; dsimp only [aHiP, mkAHiP]
      rw [lane_packStrictDC 20 708 _ 10 (by omega) hhi_val_lt q, ite_eq_left hq]
    rw [hgetLo, hgetHi]
    unfold aLoVal aHiVal brMGet getPacked20
    dsimp only
    simp only [minN_eq, maxN_eq]
    have hminL : ∀ (b : Bool) (a x : ℕ), (match b with | true => min a x | false => a) ≤ a := by
      intro b a x; cases b <;> [exact le_rfl; exact min_le_left a x]
    have hmaxL : ∀ (b : Bool) (a x : ℕ), a ≤ (match b with | true => max a x | false => a) := by
      intro b a x; cases b <;> [exact le_rfl; exact le_max_left a x]
    fin_cases r <;> dsimp only at hrN ⊢
    · rw [hrN]; dsimp only
      exact ⟨le_trans (hminL _ _ _) (le_trans (hminL _ _ _) (hminL _ _ _)),
        le_trans (hmaxL _ _ _) (le_trans (hmaxL _ _ _) (hmaxL _ _ _))⟩
    · rw [hrN]; dsimp only
      exact ⟨le_trans (hminL _ _ _) (le_trans (hminL _ _ _) (min_le_right _ _)),
        le_trans (le_max_right _ _) (le_trans (hmaxL _ _ _) (hmaxL _ _ _))⟩
    · rw [hrN]; dsimp only
      exact ⟨le_trans (hminL _ _ _) (min_le_right _ _),
        le_trans (le_max_right _ _) (hmaxL _ _ _)⟩
    · rw [hrN]; dsimp only
      exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Specification of `mkPInfoP` and `checkPInfoSpan`. -/
structure PInfoSpec (tL tR pInfoP : ℕ) : Prop where
  hhasP : ∀ q < 708, pInfoHasP (getPacked40 pInfoP q) = true ↔ hasPartnerCond tL tR q
  hstrictP : ∀ q < 708, pInfoStrictP (getPacked40 pInfoP q) = true ↔ strictPartnerIn tL tR q
  hqpm_le : ∀ q < 708, ∀ qp, isPartnerQ tL tR q qp →
    pInfoQpm (getPacked40 pInfoP q) ≤ qp ∧ qp ≤ pInfoQpx (getPacked40 pInfoP q)
  hqpx_lt : ∀ q < 708, hasPartnerCond tL tR q → pInfoQpx (getPacked40 pInfoP q) < 708
  hqpm_le_qpx : ∀ q < 708, hasPartnerCond tL tR q →
    pInfoQpm (getPacked40 pInfoP q) ≤ pInfoQpx (getPacked40 pInfoP q)
  hipm_eq : ∀ q < 708, pInfoIpm (getPacked40 pInfoP q) = pInfoQpm (getPacked40 pInfoP q) / 6
  hipx_eq : ∀ q < 708, pInfoIpx (getPacked40 pInfoP q) = pInfoQpx (getPacked40 pInfoP q) / 6
  hspan : ∀ q < 708, hasPartnerCond tL tR q →
    pInfoIpm (getPacked40 pInfoP q) ≤ pInfoIpx (getPacked40 pInfoP q) ∧
    pInfoIpx (getPacked40 pInfoP q) ≤ pInfoIpm (getPacked40 pInfoP q) + 1 ∧
    pInfoIpx (getPacked40 pInfoP q) < 118

lemma pInfoSpec_of_check {tL tR : ℕ} (hok : checkPInfoSpan (mkPInfoP tL tR) = true) :
    PInfoSpec tL tR (mkPInfoP tL tR) := by
  have hfold_spec : ∀ q,
      let qm := partnerQMinN tL q
      let qx := partnerQMaxN tR q
      let rk := partnerRegN q
      let res := foldIcc qm qx (false, 708, 0) fun (fnd, lo, hi) qp =>
        match Nat.ble (qp + 1) 708 && regMaskN tL tR qp rk with
        | true =>
          match fnd with
          | true => (true, minN lo qp, maxN hi qp)
          | false => (true, qp, qp)
        | false => (fnd, lo, hi)
      res.2.1 ≤ 708 ∧ res.2.2 ≤ 707 ∧
      (res.1 = true ↔ ∃ qp, isPartnerQ tL tR q qp) ∧
      (res.1 = true → res.2.1 ≤ res.2.2 ∧ res.2.2 < 708) ∧
      (∀ qp, isPartnerQ tL tR q qp → res.2.1 ≤ qp ∧ qp ≤ res.2.2) := by
    intro q qm qx rk
    set step := fun (st : Bool × ℕ × ℕ) (qp : ℕ) =>
      match Nat.ble (qp + 1) 708 && regMaskN tL tR qp rk with
      | true =>
        match st.1 with
        | true => (true, minN st.2.1 qp, maxN st.2.2 qp)
        | false => (true, qp, qp)
      | false => st
    let P : ℕ → Bool × ℕ × ℕ → Prop := fun cur st =>
      st.2.1 ≤ 708 ∧ st.2.2 ≤ 707 ∧
      (st.1 = true ↔ ∃ qp, qm ≤ qp ∧ qp < cur ∧ qp < 708 ∧ regMaskN tL tR qp rk = true) ∧
      (st.1 = true → st.2.1 ≤ st.2.2 ∧ st.2.2 < 708) ∧
      (∀ qp, qm ≤ qp → qp < cur → qp < 708 → regMaskN tL tR qp rk = true →
        st.2.1 ≤ qp ∧ qp ≤ st.2.2)
    have h0 : P qm (false, 708, 0) := by
      dsimp only [P]
      refine ⟨by omega, by omega, ?_, by simp, fun qp h1 h2 => by omega⟩
      simp; intro qp h1 h2; omega
    have hstep : ∀ i st, qm ≤ i → i ≤ qx → P i st → P (i + 1) (step st i) := by
      intro i ⟨fnd, lo, hi⟩ hqi hiqx ⟨hlo708, hhi707, hfnd, hle_hi, hcov⟩
      dsimp only [step]
      cases hc : (Nat.ble (i + 1) 708 && regMaskN tL tR i rk) with
      | false =>
        have hnot : ¬(i < 708 ∧ regMaskN tL tR i rk = true) := by
          intro ⟨h1, h2⟩
          have : (Nat.ble (i + 1) 708 && regMaskN tL tR i rk) = true := by
            simp [Nat.ble_eq, h2]; omega
          rw [this] at hc; exact Bool.noConfusion hc
        refine ⟨hlo708, hhi707, ?_, hle_hi, fun qp h1 h2 h3 h4 => ?_⟩
        · rw [hfnd]
          constructor
          · rintro ⟨qp, h1, h2, h3, h4⟩; exact ⟨qp, h1, by omega, h3, h4⟩
          · rintro ⟨qp, h1, h2, h3, h4⟩
            by_cases hqpi : qp = i
            · subst hqpi; exact False.elim (hnot ⟨h3, h4⟩)
            · exact ⟨qp, h1, by omega, h3, h4⟩
        · by_cases hqpi : qp = i
          · subst hqpi; exact False.elim (hnot ⟨h3, h4⟩)
          · exact hcov qp h1 (by omega) h3 h4
      | true =>
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        rcases hc with ⟨hi708, hregi⟩
        cases fnd with
        | false =>
          have hnone : ∀ qp, qm ≤ qp → qp < i → qp < 708 → regMaskN tL tR qp rk = true → False := by
            intro qp h1 h2 h3 h4
            have : false = true := hfnd.mpr ⟨qp, h1, h2, h3, h4⟩
            exact Bool.false_ne_true this
          refine ⟨?_, ?_, ?_, ?_, fun qp h1 h2 h3 h4 => ?_⟩
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; simp only [true_iff]; exact ⟨i, hqi, by omega, by omega, hregi⟩
          · dsimp only; intro _; exact ⟨le_rfl, by omega⟩
          · dsimp only
            by_cases hqpi : qp = i
            · subst hqpi; exact ⟨le_rfl, le_rfl⟩
            · exact False.elim (hnone qp h1 (by omega) h3 h4)
        | true =>
          have ⟨hlh, hhi708⟩ := hle_hi rfl
          dsimp only [P]
          simp only [minN_eq, maxN_eq]
          refine ⟨le_trans (min_le_left _ _) hlo708, max_le hhi707 (by omega), ?_,
            fun _ => ⟨le_trans (min_le_left _ _) (le_trans hlh (le_max_left _ _)),
              max_lt hhi708 (by omega)⟩, fun qp h1 h2 h3 h4 => ?_⟩
          · simp only [true_iff]; exact ⟨i, hqi, by omega, by omega, hregi⟩
          · by_cases hqpi : qp = i
            · subst hqpi; exact ⟨min_le_right _ _, le_max_right _ _⟩
            · have hc := hcov qp h1 (by omega) h3 h4
              exact ⟨le_trans (min_le_left _ _) hc.1, le_trans hc.2 (le_max_left _ _)⟩
    have hind := foldIcc_ind qm qx (false, 708, 0) step P h0 hstep
    by_cases hle : qm ≤ qx
    · have hp := hind.2 hle
      refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, fun qp hqp => ?_⟩
      · rw [hp.2.2.1]
        constructor
        · rintro ⟨qp, h1, h2, h3, h4⟩
          refine ⟨qp, ?_, ?_, h3, ?_⟩
          · rwa [← partnerQMinN_eq]
          · rw [← partnerQMaxN_eq]; omega
          · rw [← regMaskN_eq, ← partnerRegN_eq]; exact h4
        · rintro ⟨qp, h1, h2, h3, h4⟩
          rw [← partnerQMinN_eq] at h1; rw [← partnerQMaxN_eq] at h2
          rw [← regMaskN_eq, ← partnerRegN_eq] at h4
          exact ⟨qp, h1, by omega, h3, h4⟩
      · rcases hqp with ⟨h1, h2, h3, h4⟩
        rw [← partnerQMinN_eq] at h1; rw [← partnerQMaxN_eq] at h2
        rw [← regMaskN_eq, ← partnerRegN_eq] at h4
        exact hp.2.2.2.2 qp h1 (by omega) h3 h4
    · have hlt : qx < qm := by omega
      have heq := hind.1 hlt
      rw [heq]
      refine ⟨by omega, by omega, ?_, by simp, fun qp hqp => ?_⟩
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨qp, h1, h2, _, _⟩
        rw [← partnerQMinN_eq] at h1; rw [← partnerQMaxN_eq] at h2; omega
      · rcases hqp with ⟨h1, h2, _, _⟩
        rw [← partnerQMinN_eq] at h1; rw [← partnerQMaxN_eq] at h2; omega
  have hval_lt : ∀ q < 708, packPInfoVal tL tR q < 2 ^ 40 := by
    intro q _
    unfold packPInfoVal
    have hf := hfold_spec q
    dsimp only at hf ⊢
    rcases hf with ⟨hmn, hmx, _, _, _⟩
    set res := foldIcc (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0) fun x qp =>
      match (qp + 1).ble 708 && regMaskN tL tR qp (partnerRegN q) with
      | true => match x.1 with | true => (true, minN x.2.1 qp, maxN x.2.2 qp) | false => (true, qp, qp)
      | false => (x.1, x.2.1, x.2.2)
    have hmn' : res.2.1 ≤ 708 := hmn
    have hmx' : res.2.2 ≤ 707 := hmx
    have hsh : ∀ a b, a <<< b = a * 2 ^ b := fun a b => Nat.shiftLeft_eq a b
    simp only [hsh]
    have hb0 : ∀ b : Bool, (match b with | true => 1 | false => 0) ≤ 1 := fun b => by cases b <;> decide
    have h1 := hb0 (Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
      (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && res.1)
    have h2 := hb0 (Nat.ble (16 * (145 + q) + 1) (3 * tL) &&
      Nat.ble (3 * tR + 1) (16 * (852 + q)))
    have h3 := hb0 (!(Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
        (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && res.1) ||
        (Nat.ble (res.2.2 / 6) (res.2.1 / 6 + 1) && Nat.ble (res.2.1 / 6) (res.2.2 / 6) &&
          Nat.ble (res.2.2 / 6 + 1) 118))
    have hsum : ∀ b0 b1 mn mx ipm ipx b38 : ℕ,
        b0 ≤ 1 → b1 ≤ 1 → mn ≤ 708 → mx ≤ 707 → ipm ≤ 118 → ipx ≤ 117 → b38 ≤ 1 →
        b0 + b1 * 2 ^ 1 + mn * 2 ^ 2 + mx * 2 ^ 12 + ipm * 2 ^ 22 + ipx * 2 ^ 30 + b38 * 2 ^ 38 < 2 ^ 40 := by
      intro b0 b1 mn mx ipm ipx b38 _ _ _ _ _ _ _; omega
    exact hsum _ _ res.2.1 res.2.2 (res.2.1 / 6) (res.2.2 / 6) _ h1 h2 hmn' hmx' (by omega) (by omega) h3
  have hget : ∀ q < 708, getPacked40 (mkPInfoP tL tR) q = packPInfoVal tL tR q := by
    intro q hq
    rw [getPacked40_eq]; unfold mkPInfoP
    rw [lane_packStrictDC 40 708 _ 10 (by omega) hval_lt q, ite_eq_left hq]
  have hbit_extract : ∀ (b0 b1 mn mx ipm ipx b38 : ℕ),
      b0 ≤ 1 → b1 ≤ 1 → mn < 1024 → mx < 1024 → ipm < 256 → ipx < 256 → b38 ≤ 1 →
      let w := b0 + (b1 <<< 1) + (mn <<< 2) + (mx <<< 12) + (ipm <<< 22) + (ipx <<< 30) + (b38 <<< 38)
      Nat.land w 1 = b0 ∧ Nat.land (w >>> 1) 1 = b1 ∧
      Nat.land (w >>> 2) 1023 = mn ∧ Nat.land (w >>> 12) 1023 = mx ∧
      Nat.land (w >>> 22) 255 = ipm ∧ Nat.land (w >>> 30) 255 = ipx ∧
      Nat.land (w >>> 38) 1 = b38 := by
    intro b0 b1 mn mx ipm ipx b38 h0 h1 h2 h3 h4 h5 h6 w
    have hland1 : ∀ x, Nat.land x 1 = x % 2 := fun x => land_mask_eq_mod x 1
    have hland1023 : ∀ x, Nat.land x 1023 = x % 1024 := fun x => land_mask_eq_mod x 10
    have hland255 : ∀ x, Nat.land x 255 = x % 256 := fun x => land_mask_eq_mod x 8
    dsimp only [w]
    simp only [hland1, hland1023, hland255, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have hfields : ∀ q < 708,
      let pw := getPacked40 (mkPInfoP tL tR) q
      let res := foldIcc (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0) fun (fnd, lo, hi) qp =>
        match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
        | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
        | false => (fnd, lo, hi)
      let hp := Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
        (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && res.1
      let sp := Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (852 + q))
      let ipm := res.2.1 / 6
      let ipx := res.2.2 / 6
      pInfoHasP pw = hp ∧ pInfoStrictP pw = sp ∧
      pInfoQpm pw = res.2.1 ∧ pInfoQpx pw = res.2.2 ∧
      pInfoIpm pw = ipm ∧ pInfoIpx pw = ipx ∧
      pInfoSpanOk pw = (!hp || (Nat.ble ipx (ipm + 1) && Nat.ble ipm ipx && Nat.ble (ipx + 1) 118)) := by
    intro q hq
    rw [hget q hq]
    unfold packPInfoVal pInfoHasP pInfoStrictP pInfoQpm pInfoQpx pInfoIpm pInfoIpx pInfoSpanOk
    have hf := hfold_spec q
    dsimp only at hf ⊢
    rcases hf with ⟨hmn, hmx, _, _, _⟩
    set res := foldIcc (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0) fun x qp =>
      match (qp + 1).ble 708 && regMaskN tL tR qp (partnerRegN q) with
      | true => match x.1 with | true => (true, minN x.2.1 qp, maxN x.2.2 qp) | false => (true, qp, qp)
      | false => (x.1, x.2.1, x.2.2)
    have hmn' : res.2.1 ≤ 708 := hmn
    have hmx' : res.2.2 ≤ 707 := hmx
    set hp := Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
      (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && res.1
    set sp := Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (852 + q))
    set sOk := !hp || (Nat.ble (res.2.2 / 6) (res.2.1 / 6 + 1) &&
      Nat.ble (res.2.1 / 6) (res.2.2 / 6) && Nat.ble (res.2.2 / 6 + 1) 118)
    have hbool1 : ∀ b : Bool, (match b with | true => 1 | false => 0) ≤ 1 := fun b => by cases b <;> decide
    have hb := hbit_extract
      (match hp with | true => 1 | false => 0)
      (match sp with | true => 1 | false => 0)
      res.2.1 res.2.2 (res.2.1 / 6) (res.2.2 / 6)
      (match sOk with | true => 1 | false => 0)
      (hbool1 hp) (hbool1 sp) (by omega) (by omega) (by omega) (by omega) (hbool1 sOk)
    dsimp only at hb
    refine ⟨?_, ?_, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, ?_⟩
    · exact (congrArg (fun n => Nat.beq n 1) hb.1).trans (by cases hp <;> rfl)
    · exact (congrArg (fun n => Nat.beq n 1) hb.2.1).trans (by cases sp <;> rfl)
    · exact (congrArg (fun n => Nat.beq n 1) hb.2.2.2.2.2.2).trans (by cases sOk <;> rfl)
  have hhasP : ∀ q < 708, pInfoHasP (getPacked40 (mkPInfoP tL tR) q) = true ↔ hasPartnerCond tL tR q := by
    intro q hq
    rw [(hfields q hq).1]
    have hf := (hfold_spec q).2.2.1
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, hf, hasPartnerCond]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  have hspanAll : ∀ q < 708, pInfoSpanOk (getPacked40 (mkPInfoP tL tR) q) = true :=
    (allRange_iff 708 _).mp hok
  refine ⟨hhasP, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [(hfields q hq).2.1]
    simp only [Bool.and_eq_true, Nat.ble_eq, strictPartnerIn]
    omega
  · intro q hq qp hqp
    rw [(hfields q hq).2.2.1, (hfields q hq).2.2.2.1]
    exact (hfold_spec q).2.2.2.2 qp hqp
  · intro q hq hhp
    rw [(hfields q hq).2.2.2.1]
    exact ((hfold_spec q).2.2.2.1 ((hfold_spec q).2.2.1.mpr hhp.2.2)).2
  · intro q hq hhp
    rw [(hfields q hq).2.2.1, (hfields q hq).2.2.2.1]
    exact ((hfold_spec q).2.2.2.1 ((hfold_spec q).2.2.1.mpr hhp.2.2)).1
  · intro q hq
    rw [(hfields q hq).2.2.1, (hfields q hq).2.2.2.2.1]
  · intro q hq
    rw [(hfields q hq).2.2.2.1, (hfields q hq).2.2.2.2.2.1]
  · intro q hq hhp
    have hs := hspanAll q hq
    rw [(hfields q hq).2.2.2.2.2.2] at hs
    have hhpB : pInfoHasP (getPacked40 (mkPInfoP tL tR) q) = true := (hhasP q hq).mpr hhp
    rw [(hfields q hq).1] at hhpB
    rw [hhpB] at hs
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at hs
    rw [(hfields q hq).2.2.2.2.1, (hfields q hq).2.2.2.2.2.1]
    exact ⟨hs.1.2, hs.1.1, Nat.lt_of_succ_le hs.2⟩


end Erdos390Stage4ShellsCertCheck
