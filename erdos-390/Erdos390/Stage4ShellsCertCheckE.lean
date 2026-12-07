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
public import Erdos390.Stage4ShellsCertCheckD

/-!
# Stage 4.2 Certificate Soundness Part E (`Erdos390Stage4ShellsCertCheckE`)

Section 5C: Full-SWAR Stage 6 `packRowBoundsSwarVal` soundness, `checkSuperKzZLe` soundness,
and `checkExpCap` soundness (`M_all`, `M_fin`, `C_w0`, exponential weight cap).
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertCheck

open scoped BigOperators
open Finset
open Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom Erdos390Stage4ShellsCertEdge
open Erdos390Stage4ShellsCertAlgo Erdos390Stage4ShellsCertOp Erdos390Stage4ShellsCertDec

/-! ### Section 5C: Full-SWAR Stage 6, Contraction `Kz`, and Exponential Weight Cap -/

lemma g80_708_eq :
    G80_708 = packPoly 80 708 (fun k => if (fun _ => true) k then 2 ^ 79 else 0) := by
  unfold G80_708
  simpa using guardMask_eq_packPoly 80 708 (by omega)

private lemma sum_range_mul_six (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (n * 6), f k = ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range 6, f (6 * j + s) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    rw [Finset.sum_range_succ (fun j => ∑ s ∈ Finset.range 6, f (6 * j + s)) m]
    congr 1; refine Finset.sum_congr rfl fun s _ => by rw [Nat.mul_comm m 6]

lemma g6_80_eq :
    G6_80 = packPoly 80 708 (fun k => if Nat.beq (k % 6) 0 then 2 ^ 79 else 0) := by
  unfold G6_80 U480_118
  rw [unitMask_eq_packPoly 480 118 (by norm_num), Nat.shiftLeft_eq]
  unfold packPoly
  rw [Finset.sum_mul]
  have hsplit : ∑ k ∈ Finset.range 708,
      (if Nat.beq (k % 6) 0 then 2 ^ 79 else 0) * 2 ^ (80 * k) =
      ∑ j ∈ Finset.range 118, ∑ s ∈ Finset.range 6,
        (if Nat.beq ((6 * j + s) % 6) 0 then 2 ^ 79 else 0) * 2 ^ (80 * (6 * j + s)) := by
    rw [show (708 : ℕ) = 118 * 6 by rfl]
    exact sum_range_mul_six _ 118
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Nat.beq ((6 * j + 0) % 6) 0 = true := by simp
  have h1 : Nat.beq ((6 * j + 1) % 6) 0 = false := by
    have : (6 * j + 1) % 6 = 1 := by omega
    rw [this]; rfl
  have h2 : Nat.beq ((6 * j + 2) % 6) 0 = false := by
    have : (6 * j + 2) % 6 = 2 := by omega
    rw [this]; rfl
  have h3 : Nat.beq ((6 * j + 3) % 6) 0 = false := by
    have : (6 * j + 3) % 6 = 3 := by omega
    rw [this]; rfl
  have h4 : Nat.beq ((6 * j + 4) % 6) 0 = false := by
    have : (6 * j + 4) % 6 = 4 := by omega
    rw [this]; rfl
  have h5 : Nat.beq ((6 * j + 5) % 6) 0 = false := by
    have : (6 * j + 5) % 6 = 5 := by omega
    rw [this]; rfl
  rw [h0, h1, h2, h3, h4, h5]
  simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero, one_mul]
  rw [show 80 * (6 * j) = 480 * j by ring, Nat.mul_comm]

lemma packPoly_disjoint_mask3 (p1 p2 p3 : ℕ → Bool)
    (h12 : ∀ q < 708, ¬(p1 q = true ∧ p2 q = true))
    (h13 : ∀ q < 708, ¬(p1 q = true ∧ p3 q = true))
    (h23 : ∀ q < 708, ¬(p2 q = true ∧ p3 q = true)) :
    packPoly 80 708 (fun q => if p1 q then 2 ^ 80 - 1 else 0) +
    packPoly 80 708 (fun q => if p2 q then 2 ^ 80 - 1 else 0) +
    packPoly 80 708 (fun q => if p3 q then 2 ^ 80 - 1 else 0) =
      packPoly 80 708 (fun q => if p1 q || p2 q || p3 q then 2 ^ 80 - 1 else 0) := by
  rw [packPoly_add, packPoly_add]
  unfold packPoly
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.mp hq
  have d12 := h12 q hq'
  have d13 := h13 q hq'
  have d23 := h23 q hq'
  cases hp1 : p1 q <;> cases hp2 : p2 q <;> cases hp3 : p3 q <;> simp_all

lemma lane_packPoly_smul (W N c : ℕ) (f : ℕ → ℕ) (hf : ∀ k < N, c * f k < 2 ^ W) (q : ℕ) :
    lane W (c * packPoly W N f) q = if q < N then c * f q else 0 := by
  rw [packPoly_smul, lane_packPoly W N (fun k => c * f k) hf q]

lemma packPoly_480_of_MASK6_80 {x : ℕ} (hx : x < 2 ^ (80 * 708))
    (hzero : ∀ q < 708, q % 6 ≠ 0 → lane 80 x q = 0) :
    x = packPoly 480 118 (fun j => lane 80 x (6 * j)) := by
  have hx_lt : x < 2 ^ (480 * 118) := by
    rw [show 480 * 118 = 80 * 708 by norm_num]
    exact hx
  conv_lhs => rw [packPoly_eq_of_lt 480 118 x hx_lt]
  unfold packPoly
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hland : Nat.land x MASK6_80 = x := by
    have hlt80 : ∀ q < 708, lane 80 x q < 2 ^ 80 := fun q _ => lane_lt 80 x q
    have h1 : x = packPoly 80 708 (lane 80 x) := packPoly_eq_of_lt 80 708 x hx
    have h2 : Nat.land x MASK6_80 < 2 ^ (80 * 708) := lt_of_le_of_lt Nat.and_le_left hx
    rw [packPoly_eq_of_lt 80 708 (Nat.land x MASK6_80) h2]
    conv_rhs => rw [h1]
    unfold packPoly
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    rw [lane_land_MASK6_80]
    by_cases hm : q % 6 = 0
    · rw [ite_eq_left ⟨hq', hm⟩]
    · rw [ite_eq_right (fun h => hm h.2), hzero q hq' hm]
  have h480 := lane_480_of_MASK6_80 (x := x) (fun q _ _ => lane_lt 80 x q) j hj'
  rw [hland] at h480
  dsimp only
  rw [h480]

/-- Pure scalar `h2` lower-bound mask predicate for `(tL, tR, qk, ql)`. -/
def h2lMaskPred (tL tR qk ql : ℕ) : Bool :=
  let R0 := (3 * tR) / 16
  let L0 := (3 * tL) / 16
  let p1 :=
    Nat.ble 228 qk &&
    Nat.ble (match Nat.ble (216 + 2 * qk) (R0 + 1) with | true => R0 + 1 - (216 + 2 * qk) | false => 0) ql &&
    Nat.ble ql (qk - 1)
  let a2 := maxN (maxN 228 (qk + 1))
    (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0)
  let p2 := Nat.ble a2 ql && Nat.ble ql 707
  let mx3 := maxN 228 (qk + 1)
  let p3 :=
    Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0 &&
    Nat.ble ql (minN (L0 - (218 + qk + mx3)) ((L0 - (219 + qk)) / 2))
  p1 || p2 || p3

/-- Pure scalar `h2p` lower-bound mask predicate for `(qk, qpm, qpx, ql)`. -/
def h2plMaskPred (qk qpm qpx ql : ℕ) : Bool :=
  let qk73 := qk - 73
  let p1 :=
    Nat.ble 228 qpm &&
    Nat.ble (match Nat.ble (70 + qpm) qk with | true => qk - (70 + qpm) | false => 0) ql &&
    Nat.ble ql (minN (qpm - 1) qk73)
  let p2a := maxN (maxN 228 (qpx + 1))
    (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0)
  let p2 := Nat.ble p2a ql && Nat.ble ql qk73
  let pmx3 := maxN 228 (qpx + 1)
  let p3 :=
    Nat.ble (73 + pmx3) qk && Nat.ble 74 qk &&
    Nat.ble ql (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
  p1 || p2 || p3

/-- Pure scalar `h2` lower/upper and partner `h2p`/`h34p` lane values matching `packRowBoundsSwarVal`. -/
def h2lScalar (tL tR aLoP qk ql : ℕ) : ℕ :=
  if h2lMaskPred tL tR qk ql then h2LoAllVal tL tR aLoP (qk + ql) else 0

def h2hScalar (tL tR aHiP qk ql : ℕ) : ℕ :=
  if 228 ≤ qk then h2HiAllVal tL tR aHiP (qk + ql)
  else if ql < 228 then h2Hi228Val tL tR aHiP (qk + ql)
  else h2HiAllVal tL tR aHiP (qk + ql)

def h34LoScalar (h34LoColT : BTree ℕ) (i j : ℕ) : ℕ :=
  if i ≤ j then getPacked30 (BTree.get 7 h34LoColT j) i else getPacked30 (BTree.get 7 h34LoColT i) j

def h34HiScalar (h34HiColT : BTree ℕ) (i j : ℕ) : ℕ :=
  if i ≤ j then getPacked30 (BTree.get 7 h34HiColT j) i else getPacked30 (BTree.get 7 h34HiColT i) j

def t2lScalar (aLoP pInfoP btP : ℕ) (h34LoColT : BTree ℕ) (qk ql : ℕ) : ℕ :=
  let pw := getPacked40 pInfoP qk
  if pInfoHasP pw then
    let strictP := pInfoStrictP pw
    let qpm := pInfoQpm pw
    let qpx := pInfoQpx pw
    let ipm := pInfoIpm pw
    let ipx := pInfoIpx pw
    let h34pl :=
      if strictP then
        if ipm + 1 ≤ ipx then min (h34LoScalar h34LoColT ipm (ql / 6)) (h34LoScalar h34LoColT (ipm + 1) (ql / 6))
        else h34LoScalar h34LoColT ipm (ql / 6)
      else 0
    let h2pl :=
      if strictP && Nat.ble 73 qk && h2plMaskPred qk qpm qpx ql && Nat.ble ql qk then
        h2pLoAllVal aLoP (qk - ql)
      else 0
    btBolGet btP qk * (h2pl * 100 + h34pl)
  else 0

def t2hScalar (aHiP pInfoP btP : ℕ) (h34HiColT : BTree ℕ) (qk ql : ℕ) : ℕ :=
  let pw := getPacked40 pInfoP qk
  if pInfoHasP pw then
    let qpx := pInfoQpx pw
    let ipm := pInfoIpm pw
    let ipx := pInfoIpx pw
    let h34ph :=
      if ipm + 1 ≤ ipx then max (h34HiScalar h34HiColT ipm (ql / 6)) (h34HiScalar h34HiColT (ipm + 1) (ql / 6))
      else h34HiScalar h34HiColT ipm (ql / 6)
    let h2ph :=
      if ql ≤ qk then
        if 228 ≤ qpx then h2pHiAllVal aHiP (qk - ql)
        else if ql < 228 then h2pHi228Val aHiP (qk - ql)
        else h2pHiAllVal aHiP (qk - ql)
      else 0
    btBohGet btP qk * (h2ph * 100 + h34ph)
  else 0

def bloScalar (tL tR aLoP aHiP pInfoP btP : ℕ) (h34LoColT h34HiColT : BTree ℕ) (qk ql : ℕ) : ℕ :=
  OFF_12 + btBdlGet btP qk * (h2lScalar tL tR aLoP qk ql * 100 + h34LoScalar h34LoColT (qk / 6) (ql / 6)) -
    t2hScalar aHiP pInfoP btP h34HiColT qk ql

def bhiScalar (tL tR aLoP aHiP pInfoP btP : ℕ) (h34LoColT h34HiColT : BTree ℕ) (qk ql : ℕ) : ℕ :=
  OFF_12 + btBdhGet btP qk * (h2hScalar tL tR aHiP qk ql * 100 + h34HiScalar h34HiColT (qk / 6) (ql / 6)) -
    t2lScalar aLoP pInfoP btP h34LoColT qk ql

noncomputable def bloReal (tL tR aLoP aHiP pInfoP btP : ℕ) (h34LoColT h34HiColT : BTree ℕ) (qk ql : ℕ) : ℝ :=
  ((bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) - (OFF_12 : ℝ)) / 1000000000000

noncomputable def bhiReal (tL tR aLoP aHiP pInfoP btP : ℕ) (h34LoColT h34HiColT : BTree ℕ) (qk ql : ℕ) : ℝ :=
  ((bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) - (OFF_12 : ℝ)) / 1000000000000

private lemma lt_two_mul_of_div_add_one_le {a b : ℕ} (h : a / 2 + 1 ≤ b) : a < 2 * b := by omega

private lemma le_two_mul_add_one_of_div_le {a b : ℕ} (h : a / 2 ≤ b) : a ≤ 2 * b + 1 := by omega

lemma h2lMaskPred_sound {tL tR qk ql : ℕ} (ht : tL ≤ tR) (hpred : h2lMaskPred tL tR qk ql = true) :
    ∀ qz : ℕ, qz < 708 →
      (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
      (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
      (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
        (228 ≤ qz ∧ qk < qz ∧ ql < qz) := by
  intro qz hqz hlo hhi
  set R0 := (3 * tR) / 16
  set L0 := (3 * tL) / 16
  have hL0_le : L0 ≤ R0 := Nat.div_le_div_right (Nat.mul_le_mul_left 3 ht)
  have hlo' : (L0 : ℤ) - (218 + (qk : ℤ) + (ql : ℤ)) ≤ (qz : ℤ) := by
    have h1 : (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 =
        (3 * (tL : ℤ)) / 16 - (218 + (qk : ℤ) + (ql : ℤ)) := by omega
    have h2 : (3 * (tL : ℤ)) / 16 = (L0 : ℤ) := by dsimp only [L0]; omega
    omega
  have hhi' : (qz : ℤ) ≤ (R0 : ℤ) - (216 + (qk : ℤ) + (ql : ℤ)) := by
    have h1 : (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 =
        (3 * (tR : ℤ)) / 16 - (216 + (qk : ℤ) + (ql : ℤ)) := by omega
    have h2 : (3 * (tR : ℤ)) / 16 = (R0 : ℤ) := by dsimp only [R0]; omega
    omega
  unfold h2lMaskPred at hpred
  dsimp only at hpred
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hpred
  rcases hpred with (⟨⟨h228, ha1⟩, hlt⟩ | ⟨ha2, _⟩) | ⟨⟨hL1, hL2⟩, hql3⟩
  · left
    have hqz_lt : qz < qk := by
      cases hb : Nat.ble (216 + 2 * qk) (R0 + 1)
      · have := lt_of_ble_eq_false hb; omega
      · rw [hb] at ha1; dsimp only at ha1; have := Nat.le_of_ble_eq_true hb; omega
    exact ⟨h228, by omega, hqz_lt⟩
  · right; left
    rw [maxN_eq, maxN_eq] at ha2
    have h228 : 228 ≤ ql := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha2
    have hqk : qk + 1 ≤ ql := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha2
    have hmid : (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0) ≤ ql :=
      le_trans (le_max_right _ _) ha2
    have hqz_lt : qz < ql := by
      cases hb : Nat.ble (216 + qk) R0
      · have := lt_of_ble_eq_false hb; omega
      · rw [hb] at hmid; dsimp only at hmid
        have hleR := Nat.le_of_ble_eq_true hb
        have hge := lt_two_mul_of_div_add_one_le hmid
        omega
    exact ⟨h228, by omega, hqz_lt⟩
  · right; right
    rw [minN_eq] at hql3
    rw [maxN_eq] at hql3 hL1
    have h1 : ql ≤ L0 - (218 + qk + max 228 (qk + 1)) := le_trans hql3 (min_le_left _ _)
    have h2 : ql ≤ (L0 - (219 + qk)) / 2 := le_trans hql3 (min_le_right _ _)
    omega

lemma h2plMaskPred_sound {qk qpm qpx qp ql : ℕ} (hqk : 73 ≤ qk) (hqp_lo : qpm ≤ qp) (hqp_hi : qp ≤ qpx)
    (hpred : h2plMaskPred qk qpm qpx ql = true) :
    ∀ qz : ℕ, qz < 708 → (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) → (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 →
      (228 ≤ qp ∧ ql < qp ∧ qz < qp) ∨ (228 ≤ ql ∧ qp < ql ∧ qz < ql) ∨
        (228 ≤ qz ∧ qp < qz ∧ ql < qz) := by
  intro qz hqz hlo hhi
  unfold h2plMaskPred at hpred
  dsimp only at hpred
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hpred
  rcases hpred with (⟨⟨h228, hp1a⟩, hlt⟩ | ⟨hp2a, _⟩) | ⟨⟨h1, h2⟩, hql3⟩
  · left
    rw [minN_eq] at hlt
    have hql_lt : ql ≤ qpm - 1 := le_trans hlt (min_le_left _ _)
    have hqz_lt : qz < qp := by
      cases hb : Nat.ble (70 + qpm) qk
      · have := lt_of_ble_eq_false hb; omega
      · rw [hb] at hp1a; dsimp only at hp1a; have := Nat.le_of_ble_eq_true hb; omega
    exact ⟨by omega, by omega, hqz_lt⟩
  · right; left
    rw [maxN_eq, maxN_eq] at hp2a
    have h228 : 228 ≤ ql := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp2a
    have hqp : qpx + 1 ≤ ql := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp2a
    have hmid : (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0) ≤ ql :=
      le_trans (le_max_right _ _) hp2a
    have hb69 : Nat.ble 69 qk = true := Nat.ble_eq.mpr (by omega)
    rw [hb69] at hmid; dsimp only at hmid
    have hge := le_two_mul_add_one_of_div_le hmid
    exact ⟨h228, by omega, by omega⟩
  · right; right
    rw [minN_eq] at hql3
    rw [maxN_eq] at hql3 h1
    have ha : ql ≤ qk - (73 + max 228 (qpx + 1)) := le_trans hql3 (min_le_left _ _)
    have hb : ql ≤ (qk - 74) / 2 := le_trans hql3 (min_le_right _ _)
    omega

lemma blo_bhi_scalar_bounds {tL tR aLoP aHiP pInfoP btP : ℕ} {h34LoColT h34HiColT : BTree ℕ}
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hh34 : ∀ i < 118, ∀ j < 118, h34LoScalar h34LoColT i j ≤ h34HiScalar h34HiColT i j ∧
      h34HiScalar h34HiColT i j ≤ 1000000000)
    (hbt : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000)
    (hPI : PInfoSpec tL tR pInfoP)
    {qk ql : ℕ} (hqk : qk < 708) (hql : ql < 708) :
    h2lScalar tL tR aLoP qk ql ≤ 350000 ∧
    h2hScalar tL tR aHiP qk ql ≤ 350000 ∧
    t2lScalar aLoP pInfoP btP h34LoColT qk ql ≤ 103500000000000000 ∧
    t2hScalar aHiP pInfoP btP h34HiColT qk ql ≤ 103500000000000000 ∧
    btBdlGet btP qk * (h2lScalar tL tR aLoP qk ql * 100 + h34LoScalar h34LoColT (qk / 6) (ql / 6)) ≤
      103500000000000000 ∧
    btBdhGet btP qk * (h2hScalar tL tR aHiP qk ql * 100 + h34HiScalar h34HiColT (qk / 6) (ql / 6)) ≤
      103500000000000000 ∧
    bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql < 2 ^ 79 ∧
    bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql < 2 ^ 79 := by
  have ⟨hh2, hh2p, _, _, _, _⟩ := h2_tables_spec (tL := tL) (tR := tR) haLo_le haHi_le
  have hh2l : h2lScalar tL tR aLoP qk ql ≤ 350000 := by
    unfold h2lScalar
    by_cases h : h2lMaskPred tL tR qk ql = true
    · rw [ite_eq_left h]; exact (hh2 (qk + ql)).2.2
    · rw [ite_eq_right h]; omega
  have hh2h : h2hScalar tL tR aHiP qk ql ≤ 350000 := by
    unfold h2hScalar
    split_ifs
    · exact (hh2 (qk + ql)).1
    · exact (hh2 (qk + ql)).2.1
    · exact (hh2 (qk + ql)).1
  have h34_k := hh34 (qk / 6) (by omega) (ql / 6) (by omega)
  have hbt_k := hbt qk hqk
  have ht1l : btBdlGet btP qk * (h2lScalar tL tR aLoP qk ql * 100 + h34LoScalar h34LoColT (qk / 6) (ql / 6)) ≤
      103500000000000000 := by
    calc btBdlGet btP qk * (h2lScalar tL tR aLoP qk ql * 100 + h34LoScalar h34LoColT (qk / 6) (ql / 6))
        ≤ 100000000 * (350000 * 100 + 1000000000) := Nat.mul_le_mul (by omega) (by omega)
      _ = 103500000000000000 := by norm_num
  have ht1h : btBdhGet btP qk * (h2hScalar tL tR aHiP qk ql * 100 + h34HiScalar h34HiColT (qk / 6) (ql / 6)) ≤
      103500000000000000 := by
    calc btBdhGet btP qk * (h2hScalar tL tR aHiP qk ql * 100 + h34HiScalar h34HiColT (qk / 6) (ql / 6))
        ≤ 100000000 * (350000 * 100 + 1000000000) := Nat.mul_le_mul hbt_k.2.1 (by omega)
      _ = 103500000000000000 := by norm_num
  have ht2l : t2lScalar aLoP pInfoP btP h34LoColT qk ql ≤ 103500000000000000 := by
    unfold t2lScalar; dsimp only
    by_cases hhas : pInfoHasP (getPacked40 pInfoP qk) = true
    · rw [ite_eq_left hhas]
      have hhasP := (hPI.hhasP qk hqk).mp hhas
      have hsp := hPI.hspan qk hqk hhasP
      have h34p : (if pInfoStrictP (getPacked40 pInfoP qk) = true then
            if pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) then
              min (h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6))
                  (h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk) + 1) (ql / 6))
            else h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6)
          else 0) ≤ 1000000000 := by
        split_ifs
        · have := hh34 (pInfoIpm (getPacked40 pInfoP qk)) (by omega) (ql / 6) (by omega)
          exact le_trans (min_le_left _ _) (le_trans this.1 this.2)
        · have := hh34 (pInfoIpm (getPacked40 pInfoP qk)) (by omega) (ql / 6) (by omega)
          exact le_trans this.1 this.2
        · omega
      have h2p : (if (pInfoStrictP (getPacked40 pInfoP qk) && Nat.ble 73 qk &&
            h2plMaskPred qk (pInfoQpm (getPacked40 pInfoP qk)) (pInfoQpx (getPacked40 pInfoP qk)) ql &&
            Nat.ble ql qk) = true then h2pLoAllVal aLoP (qk - ql) else 0) ≤ 350000 := by
        split_ifs
        · exact (hh2p (qk - ql)).2.2
        · omega
      calc btBolGet btP qk * (_ * 100 + _)
          ≤ 100000000 * (350000 * 100 + 1000000000) := Nat.mul_le_mul (by omega) (by omega)
        _ = 103500000000000000 := by norm_num
    · rw [ite_eq_right hhas]; omega
  have ht2h : t2hScalar aHiP pInfoP btP h34HiColT qk ql ≤ 103500000000000000 := by
    unfold t2hScalar; dsimp only
    by_cases hhas : pInfoHasP (getPacked40 pInfoP qk) = true
    · rw [ite_eq_left hhas]
      have hhasP := (hPI.hhasP qk hqk).mp hhas
      have hsp := hPI.hspan qk hqk hhasP
      have h34p : (if pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) then
            max (h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6))
                (h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk) + 1) (ql / 6))
          else h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6)) ≤ 1000000000 := by
        split_ifs
        · exact max_le (hh34 _ (by omega) (ql / 6) (by omega)).2 (hh34 _ (by omega) (ql / 6) (by omega)).2
        · exact (hh34 _ (by omega) (ql / 6) (by omega)).2
      have h2p : (if ql ≤ qk then
            if 228 ≤ pInfoQpx (getPacked40 pInfoP qk) then h2pHiAllVal aHiP (qk - ql)
            else if ql < 228 then h2pHi228Val aHiP (qk - ql) else h2pHiAllVal aHiP (qk - ql)
          else 0) ≤ 350000 := by
        split_ifs
        · exact (hh2p (qk - ql)).1
        · exact (hh2p (qk - ql)).2.1
        · exact (hh2p (qk - ql)).1
        · omega
      calc btBohGet btP qk * (_ * 100 + _)
          ≤ 100000000 * (350000 * 100 + 1000000000) := Nat.mul_le_mul hbt_k.2.2.2 (by omega)
        _ = 103500000000000000 := by norm_num
    · rw [ite_eq_right hhas]; omega
  have hoff : OFF_12 + 103500000000000000 < 2 ^ 79 := by unfold OFF_12; norm_num
  refine ⟨hh2l, hh2h, ht2l, ht2h, ht1l, ht1h, ?_, ?_⟩
  · unfold bloScalar; omega
  · unfold bhiScalar; omega

lemma bloReal_bhiReal_ker_spec {tL tR aLoP aHiP pInfoP btP : ℕ} {h34LoColT h34HiColT : BTree ℕ}
    (ht : tL ≤ tR)
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hh34 : ∀ i < 118, ∀ j < 118, h34LoScalar h34LoColT i j ≤ h34HiScalar h34HiColT i j ∧
      h34HiScalar h34HiColT i j ≤ 1000000000)
    (hbt : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000)
    (hPI : PInfoSpec tL tR pInfoP) :
    let a_lo : ℕ → ℝ := fun q => (getPacked20 aLoP q : ℝ) / 10000
    let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
    let H34_lo : ℕ → ℕ → ℝ := fun i j => (h34LoScalar h34LoColT i j : ℝ) / 1000000
    let H34_hi : ℕ → ℕ → ℝ := fun i j => (h34HiScalar h34HiColT i j : ℝ) / 1000000
    let bt_d_lo : ℕ → ℝ := fun q => (btBdlGet btP q : ℝ) / 1000000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let bt_o_lo : ℕ → ℝ := fun q => (btBolGet btP q : ℝ) / 1000000
    let bt_o_hi : ℕ → ℝ := fun q => (btBohGet btP q : ℝ) / 1000000
    let blo := bloReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT
    let bhi := bhiReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT
    (∀ qk < (708 : ℕ), ∀ ql < (708 : ℕ), ¬hasPartnerCond tL tR qk →
      ∀ bd h2 h34, bt_d_lo qk ≤ bd → bd ≤ bt_d_hi qk →
        (h2 = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
          ((3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
           (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
           ((228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
            (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz)) ∧
           a_lo qz ≤ h2 ∧ h2 ≤ a_hi qz)) →
        (16 * 72 < 3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) →
         3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) < 16 * 780 →
         (∀ qz : ℕ, qz < 708 →
           (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
           (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
           (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
            (228 ≤ qz ∧ qk < qz ∧ ql < qz)) →
         ∃ qz : ℕ, qz < 708 ∧
           (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
           (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
           a_lo qz ≤ h2) →
        H34_lo (qk / 6) (ql / 6) ≤ h34 → h34 ≤ H34_hi (qk / 6) (ql / 6) →
        blo qk ql ≤ bd * (h2 + h34) ∧ bd * (h2 + h34) ≤ bhi qk ql) ∧
    (∀ qk < (708 : ℕ), ∀ ql < (708 : ℕ), hasPartnerCond tL tR qk →
      ∀ bd bo h2 h34 h2p h34p,
        bt_d_lo qk ≤ bd → bd ≤ bt_d_hi qk →
        bt_o_lo qk ≤ bo → bo ≤ bt_o_hi qk →
        (h2 = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
          ((3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
           (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
           ((228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
            (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz)) ∧
           a_lo qz ≤ h2 ∧ h2 ≤ a_hi qz)) →
        (16 * 72 < 3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) →
         3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) < 16 * 780 →
         (∀ qz : ℕ, qz < 708 →
           (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
           (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
           (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
            (228 ≤ qz ∧ qk < qz ∧ ql < qz)) →
         ∃ qz : ℕ, qz < 708 ∧
           (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
           (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
           a_lo qz ≤ h2) →
        H34_lo (qk / 6) (ql / 6) ≤ h34 → h34 ≤ H34_hi (qk / 6) (ql / 6) →
        ((¬strictPartnerIn tL tR qk ∧ h2p = 0 ∧ h34p = 0) ∨
          ∃ qp : ℕ, isPartnerQ tL tR qk qp ∧
            H34_lo (qp / 6) (ql / 6) ≤ h34p ∧ h34p ≤ H34_hi (qp / 6) (ql / 6) ∧
            (h2p = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
              ((qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 ∧
               ((228 ≤ qp ∧ ql ≤ qp ∧ qz ≤ qp) ∨ (228 ≤ ql ∧ qp ≤ ql ∧ qz ≤ ql) ∨
                (228 ≤ qz ∧ qp ≤ qz ∧ ql ≤ qz)) ∧
               a_lo qz ≤ h2p ∧ h2p ≤ a_hi qz)) ∧
            (strictPartnerIn tL tR qk →
             (72 : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 1 → (qk : ℤ) - (ql : ℤ) + 1 < 780 →
             (∀ qz : ℕ, qz < 708 → (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) → (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 →
               (228 ≤ qp ∧ ql < qp ∧ qz < qp) ∨ (228 ≤ ql ∧ qp < ql ∧ qz < ql) ∨
               (228 ≤ qz ∧ qp < qz ∧ ql < qz)) →
             ∃ qz : ℕ, qz < 708 ∧ (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 ∧
               a_lo qz ≤ h2p)) →
        blo qk ql ≤ bd * (h2 + h34) - bo * (h2p + h34p) ∧
        bd * (h2 + h34) - bo * (h2p + h34p) ≤ bhi qk ql) := by
  intro a_lo a_hi H34_lo H34_hi bt_d_lo bt_d_hi bt_o_lo bt_o_hi blo bhi
  have ⟨_, _, hh2_hi, hh2_lo, hh2p_hi, hh2p_lo⟩ := h2_tables_spec (tL := tL) (tR := tR) haLo_le haHi_le
  have hh2_encl : ∀ {qk ql : ℕ} {h2 : ℝ}, qk < 708 → ql < 708 →
      (h2 = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
        ((3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
         (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
         ((228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
          (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz)) ∧
         a_lo qz ≤ h2 ∧ h2 ≤ a_hi qz)) →
      (16 * 72 < 3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) →
       3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) < 16 * 780 →
       (∀ qz : ℕ, qz < 708 →
         (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
         (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
         (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
          (228 ≤ qz ∧ qk < qz ∧ ql < qz)) →
       ∃ qz : ℕ, qz < 708 ∧
         (3 * (tL : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
         (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
         a_lo qz ≤ h2) →
      (h2lScalar tL tR aLoP qk ql : ℝ) / 10000 ≤ h2 ∧ h2 ≤ (h2hScalar tL tR aHiP qk ql : ℝ) / 10000 := by
    intro qk ql h2 hqk hql h2_up h2_dn
    have h2_nn : 0 ≤ h2 := by
      rcases h2_up with rfl | ⟨qz, _, _, _, _, hlo, _⟩
      · exact le_rfl
      · exact le_trans (by dsimp only [a_lo]; positivity) hlo
    constructor
    · by_cases hpos : 0 < h2lScalar tL tR aLoP qk ql
      · unfold h2lScalar at hpos ⊢
        cases hp : h2lMaskPred tL tR qk ql
        · rw [hp] at hpos; simp at hpos
        · rw [hp] at hpos; simp only [ite_true] at hpos ⊢
          have ⟨hL_lt, hR_lt, hmin⟩ := hh2_lo (qk + ql) hpos
          have ⟨qz, hqz, hlo, hhi, halo⟩ := h2_dn (by omega) (by omega) (h2lMaskPred_sound ht hp)
          have hleN := hmin qz hqz (by push_cast; omega) (by push_cast; omega)
          have hleR : (h2LoAllVal tL tR aLoP (qk + ql) : ℝ) / 10000 ≤ a_lo qz := by
            dsimp only [a_lo]; exact div_le_div_of_nonneg_right (by exact_mod_cast hleN) (by norm_num)
          exact le_trans hleR halo
      · have hz : h2lScalar tL tR aLoP qk ql = 0 := by omega
        rw [hz]; simp [h2_nn]
    · rcases h2_up with rfl | ⟨qz, hqz, hlo, hhi, hdisj, _, hahi⟩
      · positivity
      · have hhiN := hh2_hi (qk + ql) qz hqz (by push_cast; omega) (by push_cast; omega)
        have hleN : getPacked20 aHiP qz ≤ h2hScalar tL tR aHiP qk ql := by
          unfold h2hScalar
          split_ifs with h1 h2
          · exact hhiN.1
          · exact hhiN.2 (by omega)
          · exact hhiN.1
        exact le_trans hahi (div_le_div_of_nonneg_right (by exact_mod_cast hleN) (by norm_num))
  have hreal_eq : ∀ qk < 708, ∀ ql < 708,
      blo qk ql = bt_d_lo qk * ((h2lScalar tL tR aLoP qk ql : ℝ) / 10000 + H34_lo (qk / 6) (ql / 6)) -
        (t2hScalar aHiP pInfoP btP h34HiColT qk ql : ℝ) / 1000000000000 ∧
      bhi qk ql = bt_d_hi qk * ((h2hScalar tL tR aHiP qk ql : ℝ) / 10000 + H34_hi (qk / 6) (ql / 6)) -
        (t2lScalar aLoP pInfoP btP h34LoColT qk ql : ℝ) / 1000000000000 := by
    intro qk hqk ql hql
    have hb := blo_bhi_scalar_bounds haLo_le haHi_le hh34 hbt hPI hqk hql
    have hsub1 : t2hScalar aHiP pInfoP btP h34HiColT qk ql ≤
        OFF_12 + btBdlGet btP qk * (h2lScalar tL tR aLoP qk ql * 100 + h34LoScalar h34LoColT (qk / 6) (ql / 6)) := by
      unfold OFF_12; omega
    have hsub2 : t2lScalar aLoP pInfoP btP h34LoColT qk ql ≤
        OFF_12 + btBdhGet btP qk * (h2hScalar tL tR aHiP qk ql * 100 + h34HiScalar h34HiColT (qk / 6) (ql / 6)) := by
      unfold OFF_12; omega
    constructor
    · dsimp only [blo, bloReal, bloScalar, bt_d_lo, H34_lo]
      rw [Nat.cast_sub hsub1]; push_cast; ring
    · dsimp only [bhi, bhiReal, bhiScalar, bt_d_hi, H34_hi]
      rw [Nat.cast_sub hsub2]; push_cast; ring
  constructor
  · intro qk hqk ql hql hnoP bd h2 h34 hbdl hbdh h2_up h2_dn h34l h34h
    have ⟨hh2l, hh2h⟩ := hh2_encl hqk hql h2_up h2_dn
    have ⟨hblo_eq, hbhi_eq⟩ := hreal_eq qk hqk ql hql
    have hhasF : pInfoHasP (getPacked40 pInfoP qk) = false := by
      cases h : pInfoHasP (getPacked40 pInfoP qk)
      · rfl
      · exact False.elim (hnoP ((hPI.hhasP qk hqk).mp h))
    have ht2h0 : t2hScalar aHiP pInfoP btP h34HiColT qk ql = 0 := by
      unfold t2hScalar; dsimp only; rw [hhasF]; simp
    have ht2l0 : t2lScalar aLoP pInfoP btP h34LoColT qk ql = 0 := by
      unfold t2lScalar; dsimp only; rw [hhasF]; simp
    rw [hblo_eq, hbhi_eq, ht2h0, ht2l0, Nat.cast_zero, zero_div, sub_zero, sub_zero]
    have hbdl_nn : 0 ≤ bt_d_lo qk := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hsum_nn : 0 ≤ (h2lScalar tL tR aLoP qk ql : ℝ) / 10000 + H34_lo (qk / 6) (ql / 6) :=
      add_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    exact ⟨mul_le_mul hbdl (add_le_add hh2l h34l) hsum_nn (le_trans hbdl_nn hbdl),
      mul_le_mul hbdh (add_le_add hh2h h34h) (le_trans hsum_nn (add_le_add hh2l h34l))
        (le_trans (le_trans hbdl_nn hbdl) hbdh)⟩
  · intro qk hqk ql hql hhasP bd bo h2 h34 h2p h34p hbdl hbdh hbol hboh h2_up h2_dn h34l h34h hpart
    have ⟨hh2l, hh2h⟩ := hh2_encl hqk hql h2_up h2_dn
    have ⟨hblo_eq, hbhi_eq⟩ := hreal_eq qk hqk ql hql
    have hhasT : pInfoHasP (getPacked40 pInfoP qk) = true := (hPI.hhasP qk hqk).mpr hhasP
    have hbdl_nn : 0 ≤ bt_d_lo qk := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hbol_nn : 0 ≤ bt_o_lo qk := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hsum1_nn : 0 ≤ (h2lScalar tL tR aLoP qk ql : ℝ) / 10000 + H34_lo (qk / 6) (ql / 6) :=
      add_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    have ht1_lo : bt_d_lo qk * ((h2lScalar tL tR aLoP qk ql : ℝ) / 10000 + H34_lo (qk / 6) (ql / 6)) ≤
        bd * (h2 + h34) :=
      mul_le_mul hbdl (add_le_add hh2l h34l) hsum1_nn (le_trans hbdl_nn hbdl)
    have ht1_hi : bd * (h2 + h34) ≤
        bt_d_hi qk * ((h2hScalar tL tR aHiP qk ql : ℝ) / 10000 + H34_hi (qk / 6) (ql / 6)) :=
      mul_le_mul hbdh (add_le_add hh2h h34h) (le_trans hsum1_nn (add_le_add hh2l h34l))
        (le_trans (le_trans hbdl_nn hbdl) hbdh)
    have ht2_encl : (t2lScalar aLoP pInfoP btP h34LoColT qk ql : ℝ) / 1000000000000 ≤ bo * (h2p + h34p) ∧
        bo * (h2p + h34p) ≤ (t2hScalar aHiP pInfoP btP h34HiColT qk ql : ℝ) / 1000000000000 := by
      rcases hpart with ⟨hns, rfl, rfl⟩ | ⟨qp, hqp, h34pl, h34ph, h2p_up, h2p_dn⟩
      · have hstF : pInfoStrictP (getPacked40 pInfoP qk) = false := by
          cases h : pInfoStrictP (getPacked40 pInfoP qk)
          · rfl
          · exact False.elim (hns ((hPI.hstrictP qk hqk).mp h))
        have ht2l0 : t2lScalar aLoP pInfoP btP h34LoColT qk ql = 0 := by
          unfold t2lScalar; dsimp only; rw [hhasT, hstF]; simp
        rw [ht2l0]; simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, le_refl, true_and]
        positivity
      · have ⟨hqpm_le, hqp_le_qpx⟩ := hPI.hqpm_le qk hqk qp hqp
        have hipm := hPI.hipm_eq qk hqk
        have hipx := hPI.hipx_eq qk hqk
        have hsp := hPI.hspan qk hqk hhasP
        have hqp6 : qp / 6 = pInfoIpm (getPacked40 pInfoP qk) ∨
            (pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) ∧
             qp / 6 = pInfoIpm (getPacked40 pInfoP qk) + 1) := by
          omega
        have h2p_nn : 0 ≤ h2p := by
          rcases h2p_up with rfl | ⟨qz, _, _, _, _, hlo, _⟩
          · exact le_rfl
          · exact le_trans (by dsimp only [a_lo]; positivity) hlo
        have h34p_nn : 0 ≤ h34p := le_trans (by dsimp only [H34_lo]; positivity) h34pl
        have h2ph_le : h2p ≤
            ((if ql ≤ qk then
                if 228 ≤ pInfoQpx (getPacked40 pInfoP qk) then h2pHiAllVal aHiP (qk - ql)
                else if ql < 228 then h2pHi228Val aHiP (qk - ql) else h2pHiAllVal aHiP (qk - ql)
              else 0 : ℕ) : ℝ) / 10000 := by
          rcases h2p_up with rfl | ⟨qz, hqz, hlo, hhi, hdisj, _, hahi⟩
          · positivity
          · have hql_le : ql ≤ qk := by omega
            have hhiN := hh2p_hi (qk - ql) qz hqz (by omega) (by omega)
            have hleN : getPacked20 aHiP qz ≤
                (if ql ≤ qk then
                  if 228 ≤ pInfoQpx (getPacked40 pInfoP qk) then h2pHiAllVal aHiP (qk - ql)
                  else if ql < 228 then h2pHi228Val aHiP (qk - ql) else h2pHiAllVal aHiP (qk - ql)
                else 0) := by
              rw [ite_eq_left hql_le]
              split_ifs with h1 h2
              · exact hhiN.1
              · exact hhiN.2 (by omega)
              · exact hhiN.1
            exact le_trans hahi (div_le_div_of_nonneg_right (by exact_mod_cast hleN) (by norm_num))
        have h34ph_le : h34p ≤
            ((if pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) then
                max (h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6))
                    (h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk) + 1) (ql / 6))
              else h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6) : ℕ) : ℝ) / 1000000 := by
          refine le_trans h34ph ?_
          dsimp only [H34_hi]
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact_mod_cast (show h34HiScalar h34HiColT (qp / 6) (ql / 6) ≤ _ by
            rcases hqp6 with heq | ⟨hle, heq⟩
            · rw [heq]
              split_ifs
              · exact le_max_left _ _
              · exact le_rfl
            · rw [ite_eq_left hle, heq]; exact le_max_right _ _)
        have h2pl_le : ((if (pInfoStrictP (getPacked40 pInfoP qk) && Nat.ble 73 qk &&
              h2plMaskPred qk (pInfoQpm (getPacked40 pInfoP qk)) (pInfoQpx (getPacked40 pInfoP qk)) ql &&
              Nat.ble ql qk) = true then h2pLoAllVal aLoP (qk - ql) else 0 : ℕ) : ℝ) / 10000 ≤ h2p := by
          split_ifs with hc
          · simp only [Bool.and_eq_true, Nat.ble_eq] at hc
            rcases hc with ⟨⟨⟨hst, h73⟩, hmp⟩, hql_le⟩
            by_cases hpos : 0 < h2pLoAllVal aLoP (qk - ql)
            · have ⟨hd73, hd780, hmin⟩ := hh2p_lo (qk - ql) hpos
              have ⟨qz, hqz, hlo, hhi, halo⟩ := h2p_dn ((hPI.hstrictP qk hqk).mp hst)
                (by omega) (by omega) (h2plMaskPred_sound h73 hqpm_le hqp_le_qpx hmp)
              have hleN := hmin qz hqz (by omega) (by omega)
              exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hleN) (by norm_num)) halo
            · have hz : h2pLoAllVal aLoP (qk - ql) = 0 := by omega
              rw [hz]; simp [h2p_nn]
          · simp [h2p_nn]
        have h34pl_le : ((if pInfoStrictP (getPacked40 pInfoP qk) = true then
              if pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) then
                min (h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6))
                    (h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk) + 1) (ql / 6))
              else h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6)
            else 0 : ℕ) : ℝ) / 1000000 ≤ h34p := by
          split_ifs with hst hle
          · refine le_trans ?_ h34pl
            dsimp only [H34_lo]
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast (show min _ _ ≤ h34LoScalar h34LoColT (qp / 6) (ql / 6) by
              rcases hqp6 with heq | ⟨_, heq⟩ <;> rw [heq]
              · exact min_le_left _ _
              · exact min_le_right _ _)
          · refine le_trans ?_ h34pl
            dsimp only [H34_lo]
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            have heq : qp / 6 = pInfoIpm (getPacked40 pInfoP qk) := by
              rcases hqp6 with h | ⟨h, _⟩
              · exact h
              · exact False.elim (hle h)
            rw [heq]
          · simp [h34p_nn]
        constructor
        · have h1 := mul_le_mul hbol (add_le_add h2pl_le h34pl_le) (by positivity) (le_trans hbol_nn hbol)
          have hlhs : (t2lScalar aLoP pInfoP btP h34LoColT qk ql : ℝ) / 1000000000000 =
              bt_o_lo qk * (((if (pInfoStrictP (getPacked40 pInfoP qk) && Nat.ble 73 qk &&
                h2plMaskPred qk (pInfoQpm (getPacked40 pInfoP qk)) (pInfoQpx (getPacked40 pInfoP qk)) ql &&
                Nat.ble ql qk) = true then h2pLoAllVal aLoP (qk - ql) else 0 : ℕ) : ℝ) / 10000 +
                ((if pInfoStrictP (getPacked40 pInfoP qk) = true then
                  if pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) then
                    min (h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6))
                        (h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk) + 1) (ql / 6))
                  else h34LoScalar h34LoColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6)
                else 0 : ℕ) : ℝ) / 1000000) := by
            unfold t2lScalar; dsimp only [bt_o_lo]; rw [ite_eq_left hhasT]; push_cast; ring
          linarith
        · have h1 := mul_le_mul hboh (add_le_add h2ph_le h34ph_le) (add_nonneg h2p_nn h34p_nn)
            (le_trans (le_trans hbol_nn hbol) hboh)
          have hrhs : (t2hScalar aHiP pInfoP btP h34HiColT qk ql : ℝ) / 1000000000000 =
              bt_o_hi qk * (((if ql ≤ qk then
                  if 228 ≤ pInfoQpx (getPacked40 pInfoP qk) then h2pHiAllVal aHiP (qk - ql)
                  else if ql < 228 then h2pHi228Val aHiP (qk - ql) else h2pHiAllVal aHiP (qk - ql)
                else 0 : ℕ) : ℝ) / 10000 +
                ((if pInfoIpm (getPacked40 pInfoP qk) + 1 ≤ pInfoIpx (getPacked40 pInfoP qk) then
                  max (h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6))
                      (h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk) + 1) (ql / 6))
                else h34HiScalar h34HiColT (pInfoIpm (getPacked40 pInfoP qk)) (ql / 6) : ℕ) : ℝ) / 1000000) := by
            unfold t2hScalar; dsimp only [bt_o_hi]; rw [ite_eq_left hhasT]; push_cast; ring
          linarith
    rw [hblo_eq, hbhi_eq]
    exact ⟨sub_le_sub ht1_lo ht2_encl.2, sub_le_sub ht1_hi ht2_encl.1⟩

private lemma max_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

/-- Scalar `F_mid` lane value (`OFF_12 + 10^12 * F_mid i j`). -/
def fmScalar (FRowT : BTree ℕ) (i j : ℕ) : ℕ :=
  199950000000000000 + getPacked18 (BTree.get 7 FRowT i) j * 1000000000

/-- Scalar radius `max(|bhi - F_mid|, |blo - F_mid|)` at scale `10^12`. -/
def radScalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP i sk ql : ℕ) : ℕ :=
  max (absDiffN (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql)
        (fmScalar FRowT i (ql / 6)))
      (absDiffN (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql)
        (fmScalar FRowT i (ql / 6)))

/-- Scalar `daMax` lane value for coarse `(i, j)`. -/
def daMaxScalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP i j : ℕ) : ℕ :=
  foldRange 6 0 fun acc sk =>
    max acc (∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * j + sl))

/-- Real-valued `dF_da_abs i j` for `CellRealBounds`. -/
noncomputable def dF_da_absReal (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP i j : ℕ) : ℝ :=
  ((daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j : ℝ) *
    ((foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl))) : ℕ) : ℝ)) /
    12000000000000000000

/-- Scalar `lp/ln/hp/hn` and `m1` accumulators across `sk ∈ Finset.range 6`. -/
def lpScalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ) (aLoP aHiP pInfoP btP i ql : ℕ) : ℕ :=
  ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk) *
    (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql - fmScalar FRowT i (ql / 6))

def lnScalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ) (aLoP aHiP pInfoP btP i ql : ℕ) : ℕ :=
  ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk) *
    (fmScalar FRowT i (ql / 6) - bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql)

def hpScalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ) (aLoP aHiP pInfoP btP i ql : ℕ) : ℕ :=
  ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk) *
    (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql - fmScalar FRowT i (ql / 6))

def hnScalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ) (aLoP aHiP pInfoP btP i ql : ℕ) : ℕ :=
  ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk) *
    (fmScalar FRowT i (ql / 6) - bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql)

def m1Scalar (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ) (aLoP aHiP pInfoP btP i ql : ℕ) : ℕ :=
  max (absDiffN (lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql)
        (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql))
      (absDiffN (hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql)
        (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql))

/-- Real-valued `dF_m1 i j` for `CellRealBounds`. -/
noncomputable def dF_m1Real (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP i j : ℕ) : ℝ :=
  (∑ sl ∈ Finset.range 6, (getPacked20 aHiP (6 * j + sl) : ℝ) *
    (m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i (6 * j + sl) : ℝ)) /
    144000000000000000000000000

lemma foldRange_max_ge (n : ℕ) (f : ℕ → ℕ) :
    ∀ k < n, f k ≤ foldRange n 0 (fun acc s => max acc (f s)) := by
  intro k hk
  exact foldRange_ind n 0 (fun acc s => max acc (f s)) (fun idx acc => k < idx → f k ≤ acc)
    (fun h => by omega)
    (fun s acc _ ih hlt => by
      by_cases hks : k = s
      · subst hks; exact le_max_right _ _
      · exact le_trans (ih (by omega)) (le_max_left _ _)) hk

lemma foldRange_maxN_ge (n : ℕ) (f : ℕ → ℕ) :
    ∀ k < n, f k ≤ foldRange n 0 (fun acc s => maxN acc (f s)) := by
  intro k hk
  have heq : (fun acc s => maxN acc (f s)) = (fun acc s => max acc (f s)) := by
    ext acc s; exact maxN_eq acc (f s)
  rw [heq]; exact foldRange_max_ge n f k hk

lemma foldRange_maxN_le (n B : ℕ) (f : ℕ → ℕ) (hf : ∀ k < n, f k ≤ B) :
    foldRange n 0 (fun acc s => maxN acc (f s)) ≤ B :=
  foldRange_ind n 0 (fun acc s => maxN acc (f s)) (fun _ acc => acc ≤ B) (by omega)
    (fun s acc hs ih => by rw [maxN_eq]; exact max_le ih (hf s hs))

lemma dF_da_absReal_sound {tL tR : ℕ} {FRowT h34LoColT h34HiColT : BTree ℕ}
    {aLoP aHiP pInfoP btP : ℕ}
    {i j sk : ℕ} (_hi : i < 118) (_hj : j < 118) (hsk : sk < 6) :
    let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
    let F_mid : ℕ → ℕ → ℝ := fun r c => (((getPacked18 (BTree.get 7 FRowT r) c : ℕ) : ℝ) - 50000) / 1000
    let blo := bloReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT
    let bhi := bhiReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT
    (1 / 1200 : ℝ) * ∑ sl ∈ Finset.range 6,
      a_hi (6 * j + sl) *
        max |blo (6 * i + sk) (6 * j + sl) - F_mid i j| |bhi (6 * i + sk) (6 * j + sl) - F_mid i j| ≤
      dF_da_absReal tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j := by
  intro a_hi F_mid blo bhi
  set am := foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl)))
  have ham_ge : ∀ sl < 6, a_hi (6 * j + sl) ≤ (am : ℝ) / 10000 := fun sl hsl => by
    dsimp only [a_hi]
    exact div_le_div_of_nonneg_right (by exact_mod_cast foldRange_maxN_ge 6 (fun s => getPacked20 aHiP (6 * j + s)) sl hsl) (by norm_num)
  have hrad_eq : ∀ sl < 6,
      max |blo (6 * i + sk) (6 * j + sl) - F_mid i j| |bhi (6 * i + sk) (6 * j + sl) - F_mid i j| =
        (radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * j + sl) : ℝ) / 1000000000000 := by
    intro sl hsl
    have hdiv : (6 * j + sl) / 6 = j := by omega
    have hfm : ((fmScalar FRowT i j : ℝ) - (OFF_12 : ℝ)) / 1000000000000 = F_mid i j := by
      unfold fmScalar OFF_12; dsimp only [F_mid]; push_cast; ring
    have hlo : blo (6 * i + sk) (6 * j + sl) - F_mid i j =
        ((bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) (6 * j + sl) : ℝ) -
          (fmScalar FRowT i j : ℝ)) / 1000000000000 := by
      rw [← hfm]; dsimp only [blo, bloReal]; ring
    have hhi : bhi (6 * i + sk) (6 * j + sl) - F_mid i j =
        ((bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) (6 * j + sl) : ℝ) -
          (fmScalar FRowT i j : ℝ)) / 1000000000000 := by
      rw [← hfm]; dsimp only [bhi, bhiReal]; ring
    rw [hlo, hhi, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000000),
      ← absDiffN_real, ← absDiffN_real]
    unfold radScalar; rw [hdiv, Nat.cast_max, max_div_nonneg (by norm_num : (0 : ℝ) ≤ 1000000000000), max_comm]
  have hsum_le : ∑ sl ∈ Finset.range 6,
      a_hi (6 * j + sl) *
        max |blo (6 * i + sk) (6 * j + sl) - F_mid i j| |bhi (6 * i + sk) (6 * j + sl) - F_mid i j| ≤
      ((am : ℝ) / 10000) *
        ((∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * j + sl) : ℕ) : ℝ) /
          1000000000000 := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun sl hsl => ?_
    have hsl' := Finset.mem_range.mp hsl
    rw [hrad_eq sl hsl', mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (ham_ge sl hsl') (by positivity)
  have hda_ge : (∑ sl ∈ Finset.range 6,
      radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * j + sl)) ≤
      daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j :=
    foldRange_max_ge 6 (fun s => ∑ sl ∈ Finset.range 6,
      radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * j + sl)) sk hsk
  have hda_geR : ((∑ sl ∈ Finset.range 6,
      radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * j + sl) : ℕ) : ℝ) ≤
      (daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j : ℝ) := by
    exact_mod_cast hda_ge
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 1200)
  have hstep : (1 / 1200 : ℝ) * (((am : ℝ) / 10000) *
      ((∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * j + sl) : ℕ) : ℝ) /
        1000000000000) ≤
      dF_da_absReal tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j := by
    unfold dF_da_absReal
    have ham_nn : (0 : ℝ) ≤ (am : ℝ) := Nat.cast_nonneg _
    have hprod := mul_le_mul_of_nonneg_right hda_geR ham_nn
    have hdiv := div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 12000000000000000000)
    linarith
  exact le_trans hmul hstep

lemma dF_m1Real_sound {tL tR : ℕ} {FRowT h34LoColT h34HiColT : BTree ℕ}
    {aLoP aHiP pInfoP btP : ℕ}
    (ha_le : ∀ q < 708, getPacked20 aLoP q ≤ getPacked20 aHiP q)
    {i j : ℕ} (hi : i < 118) (_hj : j < 118)
    (hblo_le : ∀ sk < 6, ∀ sl < 6,
      bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) (6 * j + sl) ≤
        bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) (6 * j + sl))
    (pval : ℕ → ℕ → ℝ)
    (hpval : ∀ sk < 6, ∀ sl < 6,
      let qk := 6 * i + sk
      let ql := 6 * j + sl
      let a_lo : ℕ → ℝ := fun q => (getPacked20 aLoP q : ℝ) / 10000
      let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
      let F_mid : ℕ → ℕ → ℝ := fun r c => (((getPacked18 (BTree.get 7 FRowT r) c : ℕ) : ℝ) - 50000) / 1000
      let fl := bloReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql - F_mid i j
      let fh := bhiReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql - F_mid i j
      min (min (a_lo qk * fl) (a_lo qk * fh)) (min (a_hi qk * fl) (a_hi qk * fh)) ≤ pval sk sl ∧
      pval sk sl ≤ max (max (a_lo qk * fl) (a_lo qk * fh)) (max (a_hi qk * fl) (a_hi qk * fh))) :
    let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
    (1 / 1200 : ℝ) * ∑ sl ∈ Finset.range 6,
      a_hi (6 * j + sl) * |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl| ≤
      dF_m1Real tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j := by
  intro a_hi
  unfold dF_m1Real
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun sl hsl => ?_
  have hsl' := Finset.mem_range.mp hsl
  set ql := 6 * j + sl
  have hdiv : ql / 6 = j := by dsimp only [ql]; omega
  have hfm : ((fmScalar FRowT i j : ℝ) - (OFF_12 : ℝ)) / 1000000000000 =
      (((getPacked18 (BTree.get 7 FRowT i) j : ℕ) : ℝ) - 50000) / 1000 := by
    unfold fmScalar OFF_12; push_cast; ring
  have hterm : ∀ sk < 6,
      let qk := 6 * i + sk
      ((getPacked20 aLoP qk * (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql - fmScalar FRowT i j) : ℕ) : ℝ) /
          10000000000000000 -
        ((getPacked20 aHiP qk * (fmScalar FRowT i j - bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) : ℕ) : ℝ) /
          10000000000000000 ≤ pval sk sl ∧
      pval sk sl ≤
      ((getPacked20 aHiP qk * (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql - fmScalar FRowT i j) : ℕ) : ℝ) /
          10000000000000000 -
        ((getPacked20 aLoP qk * (fmScalar FRowT i j - bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) : ℕ) : ℝ) /
          10000000000000000 := by
    intro sk hsk qk
    have ⟨hp1, hp2⟩ := hpval sk hsk sl hsl'
    dsimp only at hp1 hp2
    have ha : (getPacked20 aLoP qk : ℝ) / 10000 ≤ (getPacked20 aHiP qk : ℝ) / 10000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha_le qk (by omega)) (by norm_num)
    have halo_nn : (0 : ℝ) ≤ (getPacked20 aLoP qk : ℝ) / 10000 := by positivity
    have hahi_nn : (0 : ℝ) ≤ (getPacked20 aHiP qk : ℝ) / 10000 := by positivity
    set bL := bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql
    set bH := bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql
    set fm := fmScalar FRowT i j
    have hbLH : bL ≤ bH := hblo_le sk hsk sl hsl'
    have hfl : bloReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql -
        (((getPacked18 (BTree.get 7 FRowT i) j : ℕ) : ℝ) - 50000) / 1000 =
        ((bL : ℝ) - (fm : ℝ)) / 1000000000000 := by
      rw [← hfm]; unfold bloReal; ring
    have hfh : bhiReal tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql -
        (((getPacked18 (BTree.get 7 FRowT i) j : ℕ) : ℝ) - 50000) / 1000 =
        ((bH : ℝ) - (fm : ℝ)) / 1000000000000 := by
      rw [← hfm]; unfold bhiReal; ring
    have hfl_le_fh : ((bL : ℝ) - (fm : ℝ)) / 1000000000000 ≤ ((bH : ℝ) - (fm : ℝ)) / 1000000000000 := by
      have : (bL : ℝ) ≤ (bH : ℝ) := by exact_mod_cast hbLH
      linarith
    rw [hfl, hfh] at hp1 hp2
    constructor
    · by_cases hcmp : fm ≤ bL
      · have hsub0 : fm - bL = 0 := Nat.sub_eq_zero_of_le hcmp
        have hsubR : ((bL - fm : ℕ) : ℝ) = (bL : ℝ) - (fm : ℝ) := Nat.cast_sub hcmp
        have hfl_nn : 0 ≤ ((bL : ℝ) - (fm : ℝ)) / 1000000000000 := by
          have : (fm : ℝ) ≤ (bL : ℝ) := by exact_mod_cast hcmp
          linarith
        have hmin_ge : (getPacked20 aLoP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000) ≤
            min (min ((getPacked20 aLoP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aLoP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000)))
                (min ((getPacked20 aHiP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aHiP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000))) := by
          refine le_min (le_min le_rfl (mul_le_mul_of_nonneg_left hfl_le_fh halo_nn))
            (le_min (mul_le_mul_of_nonneg_right ha hfl_nn)
              (le_trans (mul_le_mul_of_nonneg_right ha hfl_nn) (mul_le_mul_of_nonneg_left hfl_le_fh hahi_nn)))
        rw [hsub0, mul_zero, Nat.cast_zero, zero_div, sub_zero, Nat.cast_mul, hsubR]
        linarith
      · have hle : bL ≤ fm := by omega
        have hsub0 : bL - fm = 0 := Nat.sub_eq_zero_of_le hle
        have hsubR : ((fm - bL : ℕ) : ℝ) = (fm : ℝ) - (bL : ℝ) := Nat.cast_sub hle
        have hfl_np : ((bL : ℝ) - (fm : ℝ)) / 1000000000000 ≤ 0 := by
          have : (bL : ℝ) ≤ (fm : ℝ) := by exact_mod_cast hle
          linarith
        have hmin_ge : (getPacked20 aHiP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000) ≤
            min (min ((getPacked20 aLoP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aLoP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000)))
                (min ((getPacked20 aHiP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aHiP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000))) := by
          have h1 : (getPacked20 aHiP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000) ≤
              (getPacked20 aLoP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000) :=
            mul_le_mul_of_nonpos_right ha hfl_np
          refine le_min (le_min h1 (le_trans h1 (mul_le_mul_of_nonneg_left hfl_le_fh halo_nn)))
            (le_min le_rfl (mul_le_mul_of_nonneg_left hfl_le_fh hahi_nn))
        rw [hsub0, mul_zero, Nat.cast_zero, zero_div, zero_sub, Nat.cast_mul, hsubR]
        linarith
    · by_cases hcmp : fm ≤ bH
      · have hsub0 : fm - bH = 0 := Nat.sub_eq_zero_of_le hcmp
        have hsubR : ((bH - fm : ℕ) : ℝ) = (bH : ℝ) - (fm : ℝ) := Nat.cast_sub hcmp
        have hfh_nn : 0 ≤ ((bH : ℝ) - (fm : ℝ)) / 1000000000000 := by
          have : (fm : ℝ) ≤ (bH : ℝ) := by exact_mod_cast hcmp
          linarith
        have hmax_le :
            max (max ((getPacked20 aLoP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aLoP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000)))
                (max ((getPacked20 aHiP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aHiP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000))) ≤
            (getPacked20 aHiP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000) := by
          have h1 := mul_le_mul_of_nonneg_right ha hfh_nn
          refine max_le (max_le (le_trans (mul_le_mul_of_nonneg_left hfl_le_fh halo_nn) h1) h1)
            (max_le (mul_le_mul_of_nonneg_left hfl_le_fh hahi_nn) le_rfl)
        rw [hsub0, mul_zero, Nat.cast_zero, zero_div, sub_zero, Nat.cast_mul, hsubR]
        linarith
      · have hle : bH ≤ fm := by omega
        have hsub0 : bH - fm = 0 := Nat.sub_eq_zero_of_le hle
        have hsubR : ((fm - bH : ℕ) : ℝ) = (fm : ℝ) - (bH : ℝ) := Nat.cast_sub hle
        have hfh_np : ((bH : ℝ) - (fm : ℝ)) / 1000000000000 ≤ 0 := by
          have : (bH : ℝ) ≤ (fm : ℝ) := by exact_mod_cast hle
          linarith
        have hmax_le :
            max (max ((getPacked20 aLoP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aLoP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000)))
                (max ((getPacked20 aHiP qk : ℝ) / 10000 * (((bL : ℝ) - (fm : ℝ)) / 1000000000000))
                     ((getPacked20 aHiP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000))) ≤
            (getPacked20 aLoP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000) := by
          have h1 : (getPacked20 aHiP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000) ≤
              (getPacked20 aLoP qk : ℝ) / 10000 * (((bH : ℝ) - (fm : ℝ)) / 1000000000000) :=
            mul_le_mul_of_nonpos_right ha hfh_np
          refine max_le (max_le (mul_le_mul_of_nonneg_left hfl_le_fh halo_nn) le_rfl)
            (max_le (le_trans (mul_le_mul_of_nonneg_left hfl_le_fh hahi_nn) h1) h1)
        rw [hsub0, mul_zero, Nat.cast_zero, zero_div, zero_sub, Nat.cast_mul, hsubR]
        linarith
  have hsum_lo : ((lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)) / 10000000000000000 ≤
      ∑ sk ∈ Finset.range 6, pval sk sl := by
    unfold lpScalar lnScalar; rw [hdiv, Nat.cast_sum, Nat.cast_sum, sub_div, Finset.sum_div,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun sk hsk => (hterm sk (Finset.mem_range.mp hsk)).1
  have hsum_hi : ∑ sk ∈ Finset.range 6, pval sk sl ≤
      ((hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
        (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)) / 10000000000000000 := by
    unfold hpScalar hnScalar; rw [hdiv, Nat.cast_sum, Nat.cast_sum, sub_div, Finset.sum_div,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun sk hsk => (hterm sk (Finset.mem_range.mp hsk)).2
  have habs_le : |∑ sk ∈ Finset.range 6, pval sk sl| ≤
      (m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) / 10000000000000000 := by
    rw [abs_le]
    unfold m1Scalar
    rw [Nat.cast_max, max_div_nonneg (by norm_num : (0 : ℝ) ≤ 10000000000000000),
      absDiffN_real, absDiffN_real]
    have h1 := le_max_left (|(lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)| / 10000000000000000)
      (|(hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)| / 10000000000000000)
    have h2 := le_max_right (|(lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)| / 10000000000000000)
      (|(hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)| / 10000000000000000)
    have ha1 := abs_le.mp (le_refl |(lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)|)
    have ha2 := abs_le.mp (le_refl |(hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ) -
      (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql : ℝ)|)
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1200)]
  have hmul := mul_le_mul_of_nonneg_left habs_le
    (show (0 : ℝ) ≤ (1 / 1200 : ℝ) * a_hi ql * (1 / 1200 : ℝ) by dsimp only [a_hi]; positivity)
  dsimp only [a_hi] at hmul ⊢
  linarith

lemma m1_m2_m3_eq_packPoly {tL tR qk : ℕ} (ht : tL ≤ tR) :
    let R0 := (3 * tR) / 16
    let L0 := (3 * tL) / 16
    let m1 := match Nat.ble 228 qk with
      | true =>
        let a1 := match Nat.ble (216 + 2 * qk) (R0 + 1) with
          | true => R0 + 1 - (216 + 2 * qk) | false => 0
        rangeMask80 a1 (qk - 1)
      | false => 0
    let a2 := maxN (maxN 228 (qk + 1))
      (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0)
    let m2 := rangeMask80 a2 707
    let mx3 := maxN 228 (qk + 1)
    let m3 := match Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0 with
      | true => rangeMask80 0 (minN (L0 - (218 + qk + mx3)) ((L0 - (219 + qk)) / 2))
      | false => 0
    m1 + m2 + m3 = packPoly 80 708 (fun ql => if h2lMaskPred tL tR qk ql then 2 ^ 80 - 1 else 0) := by
  intro R0 L0 m1 a2 m2 mx3 m3
  have hL0_le : L0 ≤ R0 := Nat.div_le_div_right (Nat.mul_le_mul_left 3 ht)
  let p1 : ℕ → Bool := fun ql =>
    Nat.ble 228 qk &&
    Nat.ble (match Nat.ble (216 + 2 * qk) (R0 + 1) with | true => R0 + 1 - (216 + 2 * qk) | false => 0) ql &&
    Nat.ble ql (qk - 1)
  let p2 : ℕ → Bool := fun ql => Nat.ble a2 ql && Nat.ble ql 707
  let p3 : ℕ → Bool := fun ql =>
    Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0 &&
    Nat.ble ql (minN (L0 - (218 + qk + mx3)) ((L0 - (219 + qk)) / 2))
  have hm1 : m1 = packPoly 80 708 (fun ql => if p1 ql then 2 ^ 80 - 1 else 0) := by
    dsimp only [m1]
    cases hb : Nat.ble 228 qk
    · dsimp only; unfold packPoly
      symm; refine Finset.sum_eq_zero fun ql _ => ?_
      simp [p1, hb]
    · dsimp only; rw [rangeMask80_eq_packPoly]
      refine Finset.sum_congr rfl fun ql _ => ?_
      simp [p1, hb, Bool.and_eq_true, Nat.ble_eq]
  have hm2 : m2 = packPoly 80 708 (fun ql => if p2 ql then 2 ^ 80 - 1 else 0) := by
    dsimp only [m2, p2]; rw [rangeMask80_eq_packPoly]
    refine Finset.sum_congr rfl fun ql _ => ?_
    simp [Bool.and_eq_true, Nat.ble_eq]
  have hm3 : m3 = packPoly 80 708 (fun ql => if p3 ql then 2 ^ 80 - 1 else 0) := by
    dsimp only [m3]
    cases hb : Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0
    · dsimp only; unfold packPoly
      symm; refine Finset.sum_eq_zero fun ql _ => ?_
      simp [p3, hb]
    · dsimp only; rw [rangeMask80_eq_packPoly]
      refine Finset.sum_congr rfl fun ql _ => ?_
      simp [p3, hb, Nat.ble_eq]
  rw [hm1, hm2, hm3, packPoly_disjoint_mask3 p1 p2 p3]
  · rfl
  · intro ql _ ⟨h1, h2⟩
    dsimp only [p1, p2, a2] at h1 h2
    simp only [Bool.and_eq_true, Nat.ble_eq, maxN_eq] at h1 h2
    omega
  · intro ql _ ⟨h1, h3⟩
    dsimp only [p1, p3, mx3] at h1 h3
    simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at h1 h3
    have h216 : Nat.ble (216 + 2 * qk) (R0 + 1) = true := Nat.ble_eq.mpr (by omega)
    rw [h216] at h1; dsimp only at h1; omega
  · intro ql _ ⟨h2, h3⟩
    dsimp only [p2, p3, a2] at h2 h3
    simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at h2 h3
    have h216 : Nat.ble (216 + qk) R0 = true := Nat.ble_eq.mpr (by omega)
    rw [h216] at h2; dsimp only at h2
    have hdiv_le : (L0 - (219 + qk)) / 2 ≤ (R0 - (216 + qk)) / 2 :=
      Nat.div_le_div_right (by omega)
    omega

lemma mp1_mp2_mp3_eq_packPoly {qk qpm qpx : ℕ} (hqk : 73 ≤ qk) (hpm : qpm ≤ qpx) :
    let qk73 := qk - 73
    let mp1 := match Nat.ble 228 qpm with
      | true =>
        let p1a := match Nat.ble (70 + qpm) qk with
          | true => qk - (70 + qpm) | false => 0
        rangeMask80 p1a (minN (qpm - 1) qk73)
      | false => 0
    let p2a := maxN (maxN 228 (qpx + 1))
      (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0)
    let mp2 := rangeMask80 p2a qk73
    let pmx3 := maxN 228 (qpx + 1)
    let mp3 := match Nat.ble (73 + pmx3) qk && Nat.ble 74 qk with
      | true => rangeMask80 0 (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
      | false => 0
    mp1 + mp2 + mp3 = packPoly 80 708 (fun ql => if h2plMaskPred qk qpm qpx ql then 2 ^ 80 - 1 else 0) := by
  intro qk73 mp1 p2a mp2 pmx3 mp3
  let p1 : ℕ → Bool := fun ql =>
    Nat.ble 228 qpm &&
    Nat.ble (match Nat.ble (70 + qpm) qk with | true => qk - (70 + qpm) | false => 0) ql &&
    Nat.ble ql (minN (qpm - 1) qk73)
  let p2 : ℕ → Bool := fun ql => Nat.ble p2a ql && Nat.ble ql qk73
  let p3 : ℕ → Bool := fun ql =>
    Nat.ble (73 + pmx3) qk && Nat.ble 74 qk &&
    Nat.ble ql (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
  have hm1 : mp1 = packPoly 80 708 (fun ql => if p1 ql then 2 ^ 80 - 1 else 0) := by
    dsimp only [mp1]
    cases hb : Nat.ble 228 qpm
    · dsimp only; unfold packPoly
      symm; refine Finset.sum_eq_zero fun ql _ => ?_
      simp [p1, hb]
    · dsimp only; rw [rangeMask80_eq_packPoly]
      refine Finset.sum_congr rfl fun ql _ => ?_
      simp [p1, hb, Bool.and_eq_true, Nat.ble_eq]
  have hm2 : mp2 = packPoly 80 708 (fun ql => if p2 ql then 2 ^ 80 - 1 else 0) := by
    dsimp only [mp2, p2]; rw [rangeMask80_eq_packPoly]
    refine Finset.sum_congr rfl fun ql _ => ?_
    simp [Bool.and_eq_true, Nat.ble_eq]
  have hm3 : mp3 = packPoly 80 708 (fun ql => if p3 ql then 2 ^ 80 - 1 else 0) := by
    dsimp only [mp3]
    cases hb : Nat.ble (73 + pmx3) qk && Nat.ble 74 qk
    · dsimp only; unfold packPoly
      symm; refine Finset.sum_eq_zero fun ql _ => ?_
      simp [p3, hb]
    · dsimp only; rw [rangeMask80_eq_packPoly]
      refine Finset.sum_congr rfl fun ql _ => ?_
      simp [p3, hb, Nat.ble_eq]
  rw [hm1, hm2, hm3, packPoly_disjoint_mask3 p1 p2 p3]
  · rfl
  · intro ql _ ⟨h1, h2⟩
    dsimp only [p1, p2, p2a] at h1 h2
    simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at h1 h2
    omega
  · intro ql _ ⟨h1, h3⟩
    dsimp only [p1, p3, pmx3] at h1 h3
    simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at h1 h3
    have h70 : Nat.ble (70 + qpm) qk = true := Nat.ble_eq.mpr (by omega)
    rw [h70] at h1; dsimp only at h1; omega
  · intro ql _ ⟨h2, h3⟩
    dsimp only [p2, p3, p2a] at h2 h3
    simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at h2 h3
    have h69 : Nat.ble 69 qk = true := Nat.ble_eq.mpr (by omega)
    rw [h69] at h2; dsimp only at h2
    have hdiv_lt : (qk - 74) / 2 + 1 ≤ (qk - 69) / 2 := by
      have hsub : (qk - 74) + 2 ≤ qk - 69 := by omega
      have hle := Nat.div_le_div_right (c := 2) hsub
      rwa [Nat.add_div_right _ (by norm_num : 0 < 2)] at hle
    omega

private lemma packRowBounds_aux (a b c : ℕ) (hc : c ≤ 1) :
    minN a MASK32 + (minN b MASK44 <<< 32) + (c <<< 76) < 2 ^ 80 := by
  rw [minN_eq, minN_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h1 : min a MASK32 ≤ MASK32 := min_le_right _ _
  have h2 : min b MASK44 ≤ MASK44 := min_le_right _ _
  have hM32 : MASK32 = 2 ^ 32 - 1 := by unfold MASK32; rw [Nat.shiftLeft_eq]; norm_num
  have hM44 : MASK44 = 2 ^ 44 - 1 := by unfold MASK44; rw [Nat.shiftLeft_eq]; norm_num
  rw [hM32] at h1; rw [hM44] at h2
  omega

lemma packRowBoundsSwarVal_lt (tL tR z_packed : ℕ) (FRowT : BTree ℕ)
    (aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP : ℕ)
    (h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (azMaxP i : ℕ) :
    packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
      h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
      h34LoT h34HiT h34LoAdjT h34HiAdjT
      azMaxP i < 2 ^ 80 := by
  delta packRowBoundsSwarVal
  extract_lets R0 L0 fRow fmV h34lV h34hV
  generalize foldRange 6 (true, 0, 0, 0, 0, 0) _ = st
  rcases st with ⟨okRow, daMax, lp, ln, hp, hn⟩
  dsimp only
  generalize swarPosNeg80 G80_708 lp ln = pL; rcases pL with ⟨dpL, dnL⟩
  dsimp only
  generalize swarPosNeg80 G80_708 hp hn = pH; rcases pH with ⟨dpH, dnH⟩
  dsimp only
  exact packRowBounds_aux _ _ _ (by split <;> omega)

private lemma rowBounds_unpack_aux {v d g b : ℕ}
    (hd : d < 2 ^ 32) (hg : g < 2 ^ 44) (hb : b < 2)
    (hv : v = d + (g <<< 32) + (b <<< 76)) :
    Nat.land v MASK32 = d ∧
    Nat.land (v >>> 32) MASK44 = g ∧
    Nat.land (v >>> 76) 1 = b := by
  have hM32 : MASK32 = 2 ^ 32 - 1 := by unfold MASK32; rw [Nat.shiftLeft_eq]; norm_num
  have hM44 : MASK44 = 2 ^ 44 - 1 := by unfold MASK44; rw [Nat.shiftLeft_eq]; norm_num
  have h76 : (2 : ℕ) ^ 76 = 2 ^ 32 * 2 ^ 44 := by rw [← pow_add]
  have hland_mod : ∀ (x k : ℕ), Nat.land x (2 ^ k - 1) = x % 2 ^ k := fun x k =>
    Nat.and_two_pow_sub_one_eq_mod x k
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, hM32, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h76, hland_mod]
    have hr : d + g * 2 ^ 32 + b * (2 ^ 32 * 2 ^ 44) = d + 2 ^ 32 * (g + b * 2 ^ 44) := by
      generalize (2 : ℕ) ^ 32 = p32; generalize (2 : ℕ) ^ 44 = p44; ring
    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  · rw [hv, hM44, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h76, hland_mod]
    have hr : d + g * 2 ^ 32 + b * (2 ^ 32 * 2 ^ 44) = d + 2 ^ 32 * (g + 2 ^ 44 * b) := by
      generalize (2 : ℕ) ^ 32 = p32; generalize (2 : ℕ) ^ 44 = p44; ring
    rw [hr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hd, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  · rw [hv, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      show (1 : ℕ) = 2 ^ 1 - 1 by rfl, hland_mod]
    have hlow : d + g * 2 ^ 32 < 2 ^ 76 := by
      rw [h76]
      generalize (2 : ℕ) ^ 32 = p32 at hd ⊢
      generalize (2 : ℕ) ^ 44 = p44 at hg ⊢
      calc d + g * p32 < p32 + g * p32 := Nat.add_lt_add_right hd _
        _ = (g + 1) * p32 := by ring
        _ ≤ p44 * p32 := Nat.mul_le_mul_right _ hg
        _ = p32 * p44 := mul_comm _ _
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 76), Nat.div_eq_of_lt hlow, zero_add,
      Nat.mod_eq_of_lt (by simpa using hb)]

lemma rowBounds_extract {rowBoundsP i da g : ℕ} {ok : Bool}
    (hlane : lane 80 rowBoundsP i =
      minN da MASK32 + (minN g MASK44 <<< 32) + ((match ok with | true => 1 | false => 0) <<< 76)) :
    rowDaGet rowBoundsP i = minN da MASK32 ∧
    rowGGet rowBoundsP i = minN g MASK44 ∧
    rowOkGet rowBoundsP i = ok := by
  have hM32 : MASK32 = 2 ^ 32 - 1 := by unfold MASK32; rw [Nat.shiftLeft_eq]; norm_num
  have hM44 : MASK44 = 2 ^ 44 - 1 := by unfold MASK44; rw [Nat.shiftLeft_eq]; norm_num
  have hda_lt : minN da MASK32 < 2 ^ 32 := by rw [minN_eq, hM32]; have := min_le_right da (2 ^ 32 - 1); omega
  have hg_lt : minN g MASK44 < 2 ^ 44 := by rw [minN_eq, hM44]; have := min_le_right g (2 ^ 44 - 1); omega
  have hget : ∀ (off M W : ℕ), off + W ≤ 80 → M = 2 ^ W - 1 →
      Nat.land (rowBoundsP >>> (80 * i + off)) M = Nat.land ((lane 80 rowBoundsP i) >>> off) M := by
    intro off M W hoff hM
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    by_cases hb : b < W
    · have hMbit : M.testBit b = true := by rw [hM, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
      rw [hMbit, Bool.and_true, Bool.and_true, decide_eq_true (by omega : off + b < 80), Bool.true_and,
        show 80 * i + off + b = 80 * i + (off + b) by omega]
    · have hMbit : M.testBit b = false := by rw [hM, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hb
      simp [hMbit]
  rcases rowBounds_unpack_aux hda_lt hg_lt (by cases ok <;> decide) hlane with ⟨hu1, hu2, hu3⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold rowDaGet
    have h0 := hget 0 MASK32 32 (by omega) hM32
    simp only [add_zero, Nat.shiftRight_zero] at h0
    rw [h0, hu1]
  · unfold rowGGet
    rw [hget 32 MASK44 44 (by omega) hM44, hu2]
  · unfold rowOkGet
    rw [hget 76 1 1 (by omega) (by norm_num), hu3]
    cases ok <;> decide

private lemma packPoly_congr {W N : ℕ} {f g : ℕ → ℕ} (h : ∀ q < N, f q = g q) :
    packPoly W N f = packPoly W N g := by
  unfold packPoly
  exact Finset.sum_congr rfl fun q hq => by rw [h q (Finset.mem_range.mp hq)]

private lemma packRowBoundsSwarVal_ind (tL tR z_packed : ℕ) (FRowT : BTree ℕ)
    (aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP : ℕ)
    (h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (azMaxP i : ℕ)
    (P : ℕ → Bool × ℕ × ℕ × ℕ × ℕ × ℕ → Prop)
    (hP0 : P 0 (true, 0, 0, 0, 0, 0))
    (hPstep : ∀ sk st, sk < 6 → P sk st → P (sk + 1) (
      let R0 := (3 * tR) / 16
      let L0 := (3 * tL) / 16
      let fRow := BTree.get 7 FRowT i
      let fmV := mkFMRow80 fRow
      let h34lV := BTree.get 7 h34LoT i
      let h34hV := BTree.get 7 h34HiT i
      let (okR, daM, lpA, lnA, hpA, hnA) := st
      let qk := 6 * i + sk
      let sh := 80 * qk
      let h2hV :=
        match Nat.ble 228 qk with
        | true => Nat.land (h2HiAllV >>> sh) ALL708_80
        | false => Nat.land (h2Hi228V >>> sh) LO228_80 + Nat.land (h2HiAllV >>> sh) HI480_80
      let m1 := match Nat.ble 228 qk with
        | true =>
          let a1 := match Nat.ble (216 + 2 * qk) (R0 + 1) with
            | true => R0 + 1 - (216 + 2 * qk) | false => 0
          rangeMask80 a1 (qk - 1)
        | false => 0
      let a2 := maxN (maxN 228 (qk + 1))
        (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0)
      let m2 := rangeMask80 a2 707
      let mx3 := maxN 228 (qk + 1)
      let m3 := match Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0 with
        | true => rangeMask80 0 (minN (L0 - (218 + qk + mx3)) ((L0 - (219 + qk)) / 2))
        | false => 0
      let h2lV := Nat.land (h2LoAllV >>> sh) (m1 + m2 + m3)
      let bdl := btBdlGet btP qk
      let bdh := btBdhGet btP qk
      let t1l := (h2lV * 100 + h34lV) * bdl
      let t1h := (h2hV * 100 + h34hV) * bdh
      let pw := getPacked40 pInfoP qk
      let (t2l, t2h) :=
        match pInfoHasP pw with
        | false => (0, 0)
        | true =>
          let strictP := pInfoStrictP pw
          let qpm := pInfoQpm pw
          let qpx := pInfoQpx pw
          let ipm := pInfoIpm pw
          let ipx := pInfoIpx pw
          let h34plV :=
            match strictP with
            | false => 0
            | true =>
              match Nat.ble (ipm + 1) ipx with
              | true => BTree.get 7 h34LoAdjT ipm
              | false => BTree.get 7 h34LoT ipm
          let h34phV :=
            match Nat.ble (ipm + 1) ipx with
            | true => BTree.get 7 h34HiAdjT ipm
            | false => BTree.get 7 h34HiT ipm
          let rsh := 80 * (707 - qk)
          let h2phV :=
            match Nat.ble 228 qpx with
            | true => Nat.land (h2pHiAllV >>> rsh) ALL708_80
            | false => Nat.land (h2pHi228V >>> rsh) LO228_80 + Nat.land (h2pHiAllV >>> rsh) HI480_80
          let h2plV :=
            match strictP && Nat.ble 73 qk with
            | false => 0
            | true =>
              let qk73 := qk - 73
              let mp1 := match Nat.ble 228 qpm with
                | true =>
                  let p1a := match Nat.ble (70 + qpm) qk with
                    | true => qk - (70 + qpm) | false => 0
                  rangeMask80 p1a (minN (qpm - 1) qk73)
                | false => 0
              let p2a := maxN (maxN 228 (qpx + 1))
                (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0)
              let mp2 := rangeMask80 p2a qk73
              let pmx3 := maxN 228 (qpx + 1)
              let mp3 := match Nat.ble (73 + pmx3) qk && Nat.ble 74 qk with
                | true => rangeMask80 0 (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
                | false => 0
              Nat.land (h2pLoAllV >>> rsh) (mp1 + mp2 + mp3)
          let bol := btBolGet btP qk
          let boh := btBohGet btP qk
          ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)
      let bloV := OFF_12_VEC + t1l - t2h
      let bhiV := OFF_12_VEC + t1h - t2l
      let okB := swarLe G80_708 BLO_MIN_VEC bloV && swarLe G80_708 bloV bhiV &&
        swarLe G80_708 bhiV BHI_MAX_VEC
      let (posH, negH) := swarPosNeg80 G80_708 bhiV fmV
      let (posL, negL) := swarPosNeg80 G80_708 bloV fmV
      let rad := swarMax80 G80_708 (posH + negH) (posL + negL)
      let radS6 := Nat.land
        (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400))
        MASK6_80
      let daM' := swarMax80 G6_80 daM radS6
      let al := getPacked20 aLoP qk
      let ah := getPacked20 aHiP qk
      (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al))) :
    ∃ okRow daMax lp ln hp hn,
      P 6 (okRow, daMax, lp, ln, hp, hn) ∧
      let m1V := swarMax80 G80_708
        ((swarPosNeg80 G80_708 lp ln).1 + (swarPosNeg80 G80_708 lp ln).2)
        ((swarPosNeg80 G80_708 hp hn).1 + (swarPosNeg80 G80_708 hp hn).2)
      let daDot := sumRangeN 118 (fun j =>
        Nat.land (daMax >>> (480 * j)) MASK80 * getPacked44 azMaxP j)
      let m1Dot := sumRangeN 118 (fun j =>
        let zj := getPacked20 z_packed j
        let b := 6 * j
        let sh := 480 * j
        let s :=
          Nat.land (m1V >>> sh) MASK80 * getPacked20 aHiP b +
          Nat.land (m1V >>> (sh + 80)) MASK80 * getPacked20 aHiP (b + 1) +
          Nat.land (m1V >>> (sh + 160)) MASK80 * getPacked20 aHiP (b + 2) +
          Nat.land (m1V >>> (sh + 240)) MASK80 * getPacked20 aHiP (b + 3) +
          Nat.land (m1V >>> (sh + 320)) MASK80 * getPacked20 aHiP (b + 4) +
          Nat.land (m1V >>> (sh + 400)) MASK80 * getPacked20 aHiP (b + 5)
        s * zj)
      let aRad2_i := getPacked24 aHiSP i - getPacked24 aLoSP i
      let numG := sumRangeN 118 (fun j =>
        aRad2_i * absDiffN (getPacked18 (BTree.get 7 FRowT i) j) 50000 * getPacked44 aHiZP j)
      let daTerm := divCeilN daDot 12000000000000000000
      let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
      let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
      packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoT h34HiT h34LoAdjT h34HiAdjT
        azMaxP i =
      minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
        ((match okF with | true => 1 | false => 0) <<< 76) := by
  delta packRowBoundsSwarVal
  extract_lets R0 L0 fRow fmV h34lV h34hV
  generalize hst_eq : foldRange 6 (true, 0, 0, 0, 0, 0) _ = st
  have hP6 : P 6 st := by
    rw [← hst_eq]
    refine foldRange_ind 6 (true, 0, 0, 0, 0, 0) _ P hP0 fun sk s hsk hs => ?_
    exact hPstep sk s hsk hs
  rcases st with ⟨okRow, daMax, lp, ln, hp, hn⟩
  refine ⟨okRow, daMax, lp, ln, hp, hn, hP6, ?_⟩
  dsimp only
  generalize swarPosNeg80 G80_708 lp ln = pL; rcases pL with ⟨dpL, dnL⟩
  generalize swarPosNeg80 G80_708 hp hn = pH; rcases pH with ⟨dpH, dnH⟩
  rfl

private lemma lo228_lt_all708 : LO228_80 < 2 ^ (80 * 708) := by
  have h1 : 80 * 228 < 80 * 708 := by omega
  unfold LO228_80; rw [one_shiftLeft_eq]
  generalize 80 * 228 = a at h1 ⊢
  generalize 80 * 708 = b at h1 ⊢
  exact lt_trans (Nat.sub_lt (Nat.two_pow_pos a) Nat.one_pos) (Nat.pow_lt_pow_right (by omega) h1)

private lemma hi480_lt_all708 : HI480_80 < 2 ^ (80 * 708) := by
  unfold HI480_80 ALL708_80; rw [one_shiftLeft_eq]
  generalize 80 * 708 = b
  exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos)

private lemma absDiffN_lt_of_lt {a b M : ℕ} (ha : a < M) (hb : b < M) : absDiffN a b < M := by
  unfold absDiffN; cases Nat.ble a b <;> dsimp only <;> omega

private lemma absDiffN_le_of_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : absDiffN a b ≤ M := by
  unfold absDiffN; cases Nat.ble a b <;> dsimp only <;> omega

private lemma absDiffN_le_of_range {a b lo hi d : ℕ} (ha1 : lo ≤ a) (ha2 : a ≤ hi)
    (hb1 : lo ≤ b) (hb2 : b ≤ hi) (hd : hi - lo ≤ d) : absDiffN a b ≤ d := by
  unfold absDiffN; cases Nat.ble a b <;> dsimp only <;> omega

private def rowBoundsInv (tL tR : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP i : ℕ) : ℕ → Bool × ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun k st =>
  (st.1 = true →
    ∀ sk < k, ∀ ql < 708,
      OFF_12 - 1000000000000000 ≤ bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ∧
      bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ≤
        bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ∧
      bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ≤ OFF_12 + 1000000000000000) ∧
  st.2.1 = packPoly 80 708 (fun q =>
    if Nat.beq (q % 6) 0 then
      foldRange k 0 (fun acc s => max acc (∑ sl ∈ Finset.range 6,
        radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * (q / 6) + sl)))
    else 0) ∧
  st.2.2.1 = packPoly 80 708 (fun ql =>
    ∑ s ∈ Finset.range k, getPacked20 aLoP (6 * i + s) *
      (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) ql - fmScalar FRowT i (ql / 6))) ∧
  st.2.2.2.1 = packPoly 80 708 (fun ql =>
    ∑ s ∈ Finset.range k, getPacked20 aHiP (6 * i + s) *
      (fmScalar FRowT i (ql / 6) - bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) ql)) ∧
  st.2.2.2.2.1 = packPoly 80 708 (fun ql =>
    ∑ s ∈ Finset.range k, getPacked20 aHiP (6 * i + s) *
      (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) ql - fmScalar FRowT i (ql / 6))) ∧
  st.2.2.2.2.2 = packPoly 80 708 (fun ql =>
    ∑ s ∈ Finset.range k, getPacked20 aLoP (6 * i + s) *
      (fmScalar FRowT i (ql / 6) - bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) ql))

private lemma mkRowBoundsP_row_unpack {tL tR z_packed : ℕ} {FRowT h34LoColT h34HiColT : BTree ℕ}
    {aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP azMaxP : ℕ}
    (ht : tL ≤ tR)
    (hF : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT i) j ≤ 100000)
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hh34 : ∀ i < 118, ∀ j < 118, h34LoScalar h34LoColT i j ≤ h34HiScalar h34HiColT i j ∧
      h34HiScalar h34HiColT i j ≤ 1000000000)
    (hbt : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000)
    (hPI : PInfoSpec tL tR pInfoP)
    {i : ℕ} (hi : i < 118) :
    let h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiP) 11 0
    let h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiP) 11 0
    let h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoP) 11 0
    let h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiP) 10
    let h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiP) 10
    let h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoP) 10
    let h34LoT := BTree.ofFn (fun i =>
      match Nat.ble 118 i with
      | true => 0
      | false => mkH34Row80 h34LoColT i) 7 0
    let h34HiT := BTree.ofFn (fun i =>
      match Nat.ble 118 i with
      | true => 0
      | false => mkH34Row80 h34HiColT i) 7 0
    let h34LoAdjT := BTree.ofFn (fun r =>
      match Nat.ble 117 r with
      | true => 0
      | false => swarMin80 G80_708 (BTree.get 7 h34LoT r) (BTree.get 7 h34LoT (r + 1))) 7 0
    let h34HiAdjT := BTree.ofFn (fun r =>
      match Nat.ble 117 r with
      | true => 0
      | false => swarMax80 G80_708 (BTree.get 7 h34HiT r) (BTree.get 7 h34HiT (r + 1))) 7 0
    ∃ okRow daMax lp ln hp hn,
      rowBoundsInv tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i 6 (okRow, daMax, lp, ln, hp, hn) ∧
      let m1V := swarMax80 G80_708
        ((swarPosNeg80 G80_708 lp ln).1 + (swarPosNeg80 G80_708 lp ln).2)
        ((swarPosNeg80 G80_708 hp hn).1 + (swarPosNeg80 G80_708 hp hn).2)
      let daDot := sumRangeN 118 (fun j =>
        Nat.land (daMax >>> (480 * j)) MASK80 * getPacked44 azMaxP j)
      let m1Dot := sumRangeN 118 (fun j =>
        let zj := getPacked20 z_packed j
        let b := 6 * j
        let sh := 480 * j
        let s :=
          Nat.land (m1V >>> sh) MASK80 * getPacked20 aHiP b +
          Nat.land (m1V >>> (sh + 80)) MASK80 * getPacked20 aHiP (b + 1) +
          Nat.land (m1V >>> (sh + 160)) MASK80 * getPacked20 aHiP (b + 2) +
          Nat.land (m1V >>> (sh + 240)) MASK80 * getPacked20 aHiP (b + 3) +
          Nat.land (m1V >>> (sh + 320)) MASK80 * getPacked20 aHiP (b + 4) +
          Nat.land (m1V >>> (sh + 400)) MASK80 * getPacked20 aHiP (b + 5)
        s * zj)
      let aRad2_i := getPacked24 aHiSP i - getPacked24 aLoSP i
      let numG := sumRangeN 118 (fun j =>
        aRad2_i * absDiffN (getPacked18 (BTree.get 7 FRowT i) j) 50000 * getPacked44 aHiZP j)
      let daTerm := divCeilN daDot 12000000000000000000
      let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
      let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
      packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoT h34HiT h34LoAdjT h34HiAdjT
        azMaxP i =
      minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
        ((match okF with | true => 1 | false => 0) <<< 76) := by
  intro h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV h34LoT h34HiT h34LoAdjT h34HiAdjT
  rcases h2_tables_spec (tL := tL) (tR := tR) haLo_le haHi_le with ⟨hh2_le, hh2p_le, _, _, _, _⟩
  rcases h34Row80_fmRow80_spec hF hh34 with ⟨hh34Lo_eq, hh34Hi_eq, hh34LoAdj_eq, hh34HiAdj_eq, hfm_l⟩
  -- Lane specs for the 6 precomputed 1D `h2`/`h2p` tables.
  have hh2HiAll_l : ∀ s, lane 80 h2HiAllV s = if s < 1415 then h2HiAllVal tL tR aHiP s else 0 := fun s =>
    lane_packStrictDC 80 1415 _ 11 (by norm_num) (fun k _ => by have := (hh2_le k).1; omega) s
  have hh2Hi228_l : ∀ s, lane 80 h2Hi228V s = if s < 1415 then h2Hi228Val tL tR aHiP s else 0 := fun s =>
    lane_packStrictDC 80 1415 _ 11 (by norm_num) (fun k _ => by have := (hh2_le k).2.1; omega) s
  have hh2LoAll_l : ∀ s, lane 80 h2LoAllV s = if s < 1415 then h2LoAllVal tL tR aLoP s else 0 := fun s =>
    lane_packStrictDC 80 1415 _ 11 (by norm_num) (fun k _ => by have := (hh2_le k).2.2; omega) s
  have hh2pHiAll_l : ∀ k, lane 80 h2pHiAllV k = if k < 708 then h2pHiAllVal aHiP (707 - k) else 0 := fun k =>
    lane_packStrictDCRev 80 708 _ 10 (by norm_num) (fun m _ => by have := (hh2p_le m).1; omega) k
  have hh2pHi228_l : ∀ k, lane 80 h2pHi228V k = if k < 708 then h2pHi228Val aHiP (707 - k) else 0 := fun k =>
    lane_packStrictDCRev 80 708 _ 10 (by norm_num) (fun m _ => by have := (hh2p_le m).2.1; omega) k
  have hh2pLoAll_l : ∀ k, lane 80 h2pLoAllV k = if k < 708 then h2pLoAllVal aLoP (707 - k) else 0 := fun k =>
    lane_packStrictDCRev 80 708 _ 10 (by norm_num) (fun m _ => by have := (hh2p_le m).2.2; omega) k
  have hALL708_lt : ∀ x, Nat.land x ALL708_80 < 2 ^ (80 * 708) := fun x => by
    unfold ALL708_80; generalize 80 * 708 = W; rw [land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  have hpack_of_lanes : ∀ (v : ℕ) (f : ℕ → ℕ), v < 2 ^ (80 * 708) →
      (∀ ql < 708, lane 80 v ql = f ql) → v = packPoly 80 708 f := by
    intro v f hv hfl
    rw [packPoly_eq_of_lt 80 708 v hv]
    unfold packPoly
    exact Finset.sum_congr rfl fun ql hql => by rw [hfl ql (Finset.mem_range.mp hql)]
  have hfm_pack : mkFMRow80 (BTree.get 7 FRowT i) = packPoly 80 708 (fun ql => fmScalar FRowT i (ql / 6)) := by
    have hlt : mkFMRow80 (BTree.get 7 FRowT i) < 2 ^ (80 * 708) := by
      unfold mkFMRow80 FM_BASE_VEC U80_708 SMEAR6_80
      dsimp only
      rw [mul_unitMask_eq_packPoly 80 708 _ (by norm_num),
        packStrictDC_eq_packPoly 480 118 _ 7 (by norm_num),
        show (480 : ℕ) = 6 * 80 by rfl,
        smear6_eq_packPoly 80 118 (by norm_num), packPoly_add]
      exact packPoly_lt 80 708 _ fun ql hql => by have := hF i hi (ql / 6) (by omega); omega
    exact hpack_of_lanes _ _ hlt fun ql hql => by rw [hfm_l i hi ql, ite_eq_left hql]; rfl
  have hh34l_pack : BTree.get 7 h34LoT i = packPoly 80 708 (fun ql => h34LoScalar h34LoColT i (ql / 6)) :=
    hh34Lo_eq i hi
  have hh34h_pack : BTree.get 7 h34HiT i = packPoly 80 708 (fun ql => h34HiScalar h34HiColT i (ql / 6)) :=
    hh34Hi_eq i hi
  have hOFF12 : OFF_12_VEC = packPoly 80 708 (fun _ => OFF_12) := by
    unfold OFF_12_VEC U80_708; exact mul_unitMask_eq_packPoly 80 708 OFF_12 (by norm_num)
  have hBLOMIN : BLO_MIN_VEC = packPoly 80 708 (fun _ => OFF_12 - 1000000000000000) := by
    unfold BLO_MIN_VEC U80_708; exact mul_unitMask_eq_packPoly 80 708 _ (by norm_num)
  have hBHIMAX : BHI_MAX_VEC = packPoly 80 708 (fun _ => OFF_12 + 1000000000000000) := by
    unfold BHI_MAX_VEC U80_708; exact mul_unitMask_eq_packPoly 80 708 _ (by norm_num)
  -- Per-`sk` step invariant for the `foldRange 6` inside `packRowBoundsSwarVal`.
  refine packRowBoundsSwarVal_ind tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
    h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
    h34LoT h34HiT h34LoAdjT h34HiAdjT
    azMaxP i
    (rowBoundsInv tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i) ?_ ?_
  · refine ⟨fun _ _ h => by omega, ?_, ?_, ?_, ?_, ?_⟩
    · symm; unfold packPoly; exact Finset.sum_eq_zero fun q _ => by simp [foldRange, foldRangeAux]
    · symm; unfold packPoly; simp
    · symm; unfold packPoly; simp
    · symm; unfold packPoly; simp
    · symm; unfold packPoly; simp
  · intro sk ⟨okR, daM, lpA, lnA, hpA, hnA⟩ hsk ⟨hokP, hdaP, hlpP, hlnP, hhpP, hhnP⟩
    dsimp only [rowBoundsInv] at hokP hdaP hlpP hlnP hhpP hhnP ⊢
    set qk := 6 * i + sk
    have hqk : qk < 708 := by omega
    have hqk6 : qk / 6 = i := by omega
    have hsc := fun ql (hql : ql < 708) => blo_bhi_scalar_bounds haLo_le haHi_le hh34 hbt hPI hqk hql
    -- Identify `h2hV` and `h2lV` as `packPoly 80 708`.
    have hh2h_eq : (match Nat.ble 228 qk with
        | true => Nat.land (h2HiAllV >>> (80 * qk)) ALL708_80
        | false => Nat.land (h2Hi228V >>> (80 * qk)) LO228_80 + Nat.land (h2HiAllV >>> (80 * qk)) HI480_80) =
        packPoly 80 708 (fun ql => h2hScalar tL tR aHiP qk ql) := by
      cases hb : Nat.ble 228 qk
      · have hlt : qk < 228 := lt_of_ble_eq_false hb
        have h1 : Nat.land (h2Hi228V >>> (80 * qk)) LO228_80 =
            packPoly 80 708 (fun ql => if ql < 228 then h2Hi228Val tL tR aHiP (qk + ql) else 0) := by
          refine hpack_of_lanes _ _ (lt_of_le_of_lt Nat.and_le_right lo228_lt_all708) fun ql hql => ?_
          have hlt' : qk + ql < 1415 := by omega
          rw [lane_land_LO228, lane_shift_mul, hh2Hi228_l, ite_eq_left hlt']
        have h2 : Nat.land (h2HiAllV >>> (80 * qk)) HI480_80 =
            packPoly 80 708 (fun ql => if 228 ≤ ql then h2HiAllVal tL tR aHiP (qk + ql) else 0) := by
          refine hpack_of_lanes _ _ (lt_of_le_of_lt Nat.and_le_right hi480_lt_all708) fun ql hql => ?_
          have hlt' : qk + ql < 1415 := by omega
          rw [lane_land_HI480, lane_shift_mul, hh2HiAll_l, ite_eq_left hlt']
          by_cases h228 : 228 ≤ ql <;> simp [h228, hql]
        rw [h1, h2, packPoly_add]
        refine packPoly_congr fun ql _ => ?_
        unfold h2hScalar; rw [ite_eq_right (by omega : ¬ 228 ≤ qk)]; split_ifs <;> omega
      · have hge : 228 ≤ qk := Nat.le_of_ble_eq_true hb
        refine hpack_of_lanes _ _ (hALL708_lt _) fun ql hql => ?_
        rw [lane_land_ALL708, ite_eq_left hql, lane_shift_mul, hh2HiAll_l, ite_eq_left (by omega)]
        unfold h2hScalar; rw [ite_eq_left hge]
    have hh2l_eq : Nat.land (h2LoAllV >>> (80 * qk))
        ((match Nat.ble 228 qk with
          | true => rangeMask80 (match Nat.ble (216 + 2 * qk) ((3 * tR) / 16 + 1) with
              | true => (3 * tR) / 16 + 1 - (216 + 2 * qk) | false => 0) (qk - 1)
          | false => 0) +
         rangeMask80 (maxN (maxN 228 (qk + 1))
           (match Nat.ble (216 + qk) ((3 * tR) / 16) with | true => ((3 * tR) / 16 - (216 + qk)) / 2 + 1 | false => 0)) 707 +
         (match Nat.ble (218 + qk + maxN 228 (qk + 1)) ((3 * tL) / 16) && Nat.ble (219 + qk) ((3 * tL) / 16) with
          | true => rangeMask80 0 (minN ((3 * tL) / 16 - (218 + qk + maxN 228 (qk + 1))) (((3 * tL) / 16 - (219 + qk)) / 2))
          | false => 0)) =
        packPoly 80 708 (fun ql => h2lScalar tL tR aLoP qk ql) := by
      rw [m1_m2_m3_eq_packPoly ht]
      have hlt : Nat.land (h2LoAllV >>> (80 * qk))
          (packPoly 80 708 (fun ql => if h2lMaskPred tL tR qk ql then 2 ^ 80 - 1 else 0)) < 2 ^ (80 * 708) :=
        lt_of_le_of_lt Nat.and_le_right (packPoly_lt 80 708 _ fun _ _ => by split_ifs <;> norm_num)
      refine hpack_of_lanes _ _ hlt fun ql hql => ?_
      have hlt' : qk + ql < 1415 := by omega
      rw [lane_land_packPoly_mask, lane_shift_mul, hh2LoAll_l, ite_eq_left hlt']
      unfold h2lScalar
      cases hp : h2lMaskPred tL tR qk ql <;> simp [hql]
    -- Identify `t1l`, `t1h`, `t2l`, `t2h`, `bloV`, `bhiV`.
    have ht1l_eq : (packPoly 80 708 (fun ql => h2lScalar tL tR aLoP qk ql) * 100 +
        BTree.get 7 h34LoT i) * btBdlGet btP qk =
        packPoly 80 708 (fun ql => btBdlGet btP qk * (h2lScalar tL tR aLoP qk ql * 100 + h34LoScalar h34LoColT i (ql / 6))) := by
      rw [mul_comm _ (btBdlGet btP qk), hh34l_pack, mul_comm _ 100, packPoly_smul, packPoly_add, packPoly_smul]
      unfold packPoly; refine Finset.sum_congr rfl fun ql _ => by ring
    have ht1h_eq : (packPoly 80 708 (fun ql => h2hScalar tL tR aHiP qk ql) * 100 +
        BTree.get 7 h34HiT i) * btBdhGet btP qk =
        packPoly 80 708 (fun ql => btBdhGet btP qk * (h2hScalar tL tR aHiP qk ql * 100 + h34HiScalar h34HiColT i (ql / 6))) := by
      rw [mul_comm _ (btBdhGet btP qk), hh34h_pack, mul_comm _ 100, packPoly_smul, packPoly_add, packPoly_smul]
      unfold packPoly; refine Finset.sum_congr rfl fun ql _ => by ring
    have ht2_eq :
        (match pInfoHasP (getPacked40 pInfoP qk) with
        | false => (0, 0)
        | true =>
          let pw := getPacked40 pInfoP qk
          let strictP := pInfoStrictP pw
          let qpm := pInfoQpm pw
          let qpx := pInfoQpx pw
          let ipm := pInfoIpm pw
          let ipx := pInfoIpx pw
          let h34plV :=
            match strictP with
            | false => 0
            | true =>
              match Nat.ble (ipm + 1) ipx with
              | true => BTree.get 7 h34LoAdjT ipm
              | false => BTree.get 7 h34LoT ipm
          let h34phV :=
            match Nat.ble (ipm + 1) ipx with
            | true => BTree.get 7 h34HiAdjT ipm
            | false => BTree.get 7 h34HiT ipm
          let rsh := 80 * (707 - qk)
          let h2phV :=
            match Nat.ble 228 qpx with
            | true => Nat.land (h2pHiAllV >>> rsh) ALL708_80
            | false => Nat.land (h2pHi228V >>> rsh) LO228_80 + Nat.land (h2pHiAllV >>> rsh) HI480_80
          let h2plV :=
            match strictP && Nat.ble 73 qk with
            | false => 0
            | true =>
              let qk73 := qk - 73
              let mp1 := match Nat.ble 228 qpm with
                | true =>
                  let p1a := match Nat.ble (70 + qpm) qk with
                    | true => qk - (70 + qpm) | false => 0
                  rangeMask80 p1a (minN (qpm - 1) qk73)
                | false => 0
              let p2a := maxN (maxN 228 (qpx + 1))
                (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0)
              let mp2 := rangeMask80 p2a qk73
              let pmx3 := maxN 228 (qpx + 1)
              let mp3 := match Nat.ble (73 + pmx3) qk && Nat.ble 74 qk with
                | true => rangeMask80 0 (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
                | false => 0
              Nat.land (h2pLoAllV >>> rsh) (mp1 + mp2 + mp3)
          let bol := btBolGet btP qk
          let boh := btBohGet btP qk
          ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)) =
        (packPoly 80 708 (fun ql => t2lScalar aLoP pInfoP btP h34LoColT qk ql),
         packPoly 80 708 (fun ql => t2hScalar aHiP pInfoP btP h34HiColT qk ql)) := by
      cases hhas : pInfoHasP (getPacked40 pInfoP qk)
      · ext <;> [skip; skip]
        all_goals (unfold t2lScalar t2hScalar; dsimp only; rw [hhas]; simp [packPoly])
      · have hhasP := (hPI.hhasP qk hqk).mp hhas
        have hpm := hPI.hqpm_le_qpx qk hqk hhasP
        have hsp := hPI.hspan qk hqk hhasP
        set pw := getPacked40 pInfoP qk
        have hh34pl : (match pInfoStrictP pw with
            | false => 0
            | true => match Nat.ble (pInfoIpm pw + 1) (pInfoIpx pw) with
              | true => BTree.get 7 h34LoAdjT (pInfoIpm pw)
              | false => BTree.get 7 h34LoT (pInfoIpm pw)) =
            packPoly 80 708 (fun ql =>
              if pInfoStrictP pw = true then
                if pInfoIpm pw + 1 ≤ pInfoIpx pw then
                  min (h34LoScalar h34LoColT (pInfoIpm pw) (ql / 6)) (h34LoScalar h34LoColT (pInfoIpm pw + 1) (ql / 6))
                else h34LoScalar h34LoColT (pInfoIpm pw) (ql / 6)
              else 0) := by
          cases hst : pInfoStrictP pw
          · simp [packPoly]
          · cases hle : Nat.ble (pInfoIpm pw + 1) (pInfoIpx pw)
            · have hlt : ¬(pInfoIpm pw + 1 ≤ pInfoIpx pw) := by have := lt_of_ble_eq_false hle; omega
              have hval : BTree.get 7 h34LoT (pInfoIpm pw) =
                  packPoly 80 708 (fun ql => h34LoScalar h34LoColT (pInfoIpm pw) (ql / 6)) :=
                hh34Lo_eq (pInfoIpm pw) (by omega)
              rw [hval]
              refine packPoly_congr fun ql _ => ?_
              rw [ite_eq_left rfl, ite_eq_right hlt]
            · have hle' : pInfoIpm pw + 1 ≤ pInfoIpx pw := Nat.le_of_ble_eq_true hle
              have hval : BTree.get 7 h34LoAdjT (pInfoIpm pw) =
                  packPoly 80 708 (fun ql =>
                    min (h34LoScalar h34LoColT (pInfoIpm pw) (ql / 6))
                        (h34LoScalar h34LoColT (pInfoIpm pw + 1) (ql / 6))) :=
                hh34LoAdj_eq (pInfoIpm pw) (by omega)
              rw [hval]
              refine packPoly_congr fun ql _ => ?_
              rw [ite_eq_left rfl, ite_eq_left hle']
        have hh34ph : (match Nat.ble (pInfoIpm pw + 1) (pInfoIpx pw) with
            | true => BTree.get 7 h34HiAdjT (pInfoIpm pw)
            | false => BTree.get 7 h34HiT (pInfoIpm pw)) =
            packPoly 80 708 (fun ql =>
              if pInfoIpm pw + 1 ≤ pInfoIpx pw then
                max (h34HiScalar h34HiColT (pInfoIpm pw) (ql / 6)) (h34HiScalar h34HiColT (pInfoIpm pw + 1) (ql / 6))
              else h34HiScalar h34HiColT (pInfoIpm pw) (ql / 6)) := by
          cases hle : Nat.ble (pInfoIpm pw + 1) (pInfoIpx pw)
          · have hlt : ¬(pInfoIpm pw + 1 ≤ pInfoIpx pw) := by have := lt_of_ble_eq_false hle; omega
            have hval : BTree.get 7 h34HiT (pInfoIpm pw) =
                packPoly 80 708 (fun ql => h34HiScalar h34HiColT (pInfoIpm pw) (ql / 6)) :=
              hh34Hi_eq (pInfoIpm pw) (by omega)
            rw [hval]
            refine packPoly_congr fun ql _ => ?_
            rw [ite_eq_right hlt]
          · have hle' : pInfoIpm pw + 1 ≤ pInfoIpx pw := Nat.le_of_ble_eq_true hle
            have hval : BTree.get 7 h34HiAdjT (pInfoIpm pw) =
                packPoly 80 708 (fun ql =>
                  max (h34HiScalar h34HiColT (pInfoIpm pw) (ql / 6))
                      (h34HiScalar h34HiColT (pInfoIpm pw + 1) (ql / 6))) :=
              hh34HiAdj_eq (pInfoIpm pw) (by omega)
            rw [hval]
            refine packPoly_congr fun ql _ => ?_
            rw [ite_eq_left hle']
        have hh2ph : (match Nat.ble 228 (pInfoQpx pw) with
            | true => Nat.land (h2pHiAllV >>> (80 * (707 - qk))) ALL708_80
            | false => Nat.land (h2pHi228V >>> (80 * (707 - qk))) LO228_80 +
                       Nat.land (h2pHiAllV >>> (80 * (707 - qk))) HI480_80) =
            packPoly 80 708 (fun ql =>
              if ql ≤ qk then
                if 228 ≤ pInfoQpx pw then h2pHiAllVal aHiP (qk - ql)
                else if ql < 228 then h2pHi228Val aHiP (qk - ql) else h2pHiAllVal aHiP (qk - ql)
              else 0) := by
          cases hb : Nat.ble 228 (pInfoQpx pw)
          · have hlt : ¬(228 ≤ pInfoQpx pw) := by have := lt_of_ble_eq_false hb; omega
            have h1 : Nat.land (h2pHi228V >>> (80 * (707 - qk))) LO228_80 =
                packPoly 80 708 (fun ql => if ql < 228 ∧ ql ≤ qk then h2pHi228Val aHiP (qk - ql) else 0) := by
              refine hpack_of_lanes _ _ (lt_of_le_of_lt Nat.and_le_right lo228_lt_all708) fun ql hql => ?_
              rw [lane_land_LO228, lane_shift_mul, hh2pHi228_l]
              by_cases h1' : ql < 228 <;> by_cases h2' : ql ≤ qk
              · rw [ite_eq_left h1', ite_eq_left (by omega), ite_eq_left ⟨h1', h2'⟩, show 707 - (707 - qk + ql) = qk - ql by omega]
              · rw [ite_eq_left h1', ite_eq_right (by omega), ite_eq_right (by omega)]
              · rw [ite_eq_right h1', ite_eq_right (by omega)]
              · rw [ite_eq_right h1', ite_eq_right (by omega)]
            have h2 : Nat.land (h2pHiAllV >>> (80 * (707 - qk))) HI480_80 =
                packPoly 80 708 (fun ql => if 228 ≤ ql ∧ ql ≤ qk then h2pHiAllVal aHiP (qk - ql) else 0) := by
              refine hpack_of_lanes _ _ (lt_of_le_of_lt Nat.and_le_right hi480_lt_all708) fun ql hql => ?_
              rw [lane_land_HI480, lane_shift_mul, hh2pHiAll_l]
              by_cases h1' : 228 ≤ ql <;> by_cases h2' : ql ≤ qk
              · rw [ite_eq_left ⟨h1', hql⟩, ite_eq_left (by omega), ite_eq_left ⟨h1', h2'⟩, show 707 - (707 - qk + ql) = qk - ql by omega]
              · rw [ite_eq_left ⟨h1', hql⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
              · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [h1, h2, packPoly_add]
            refine packPoly_congr fun ql _ => ?_
            rw [ite_eq_right hlt]; split_ifs <;> omega
          · have hge : 228 ≤ pInfoQpx pw := Nat.le_of_ble_eq_true hb
            refine hpack_of_lanes _ _ (hALL708_lt _) fun ql hql => ?_
            rw [lane_land_ALL708, ite_eq_left hql, lane_shift_mul, hh2pHiAll_l, ite_eq_left hge]
            by_cases hle : ql ≤ qk
            · rw [ite_eq_left (by omega), ite_eq_left hle, show 707 - (707 - qk + ql) = qk - ql by omega]
            · rw [ite_eq_right (by omega), ite_eq_right hle]
        have hh2pl : (match pInfoStrictP pw && Nat.ble 73 qk with
            | false => 0
            | true =>
              let qk73 := qk - 73
              let mp1 := match Nat.ble 228 (pInfoQpm pw) with
                | true => rangeMask80 (match Nat.ble (70 + pInfoQpm pw) qk with
                    | true => qk - (70 + pInfoQpm pw) | false => 0) (minN (pInfoQpm pw - 1) qk73)
                | false => 0
              let p2a := maxN (maxN 228 (pInfoQpx pw + 1))
                (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0)
              let mp2 := rangeMask80 p2a qk73
              let pmx3 := maxN 228 (pInfoQpx pw + 1)
              let mp3 := match Nat.ble (73 + pmx3) qk && Nat.ble 74 qk with
                | true => rangeMask80 0 (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
                | false => 0
              Nat.land (h2pLoAllV >>> (80 * (707 - qk))) (mp1 + mp2 + mp3)) =
            packPoly 80 708 (fun ql =>
              if (pInfoStrictP pw && Nat.ble 73 qk && h2plMaskPred qk (pInfoQpm pw) (pInfoQpx pw) ql && Nat.ble ql qk) = true
              then h2pLoAllVal aLoP (qk - ql) else 0) := by
          cases hc : pInfoStrictP pw && Nat.ble 73 qk
          · simp [packPoly]
          · simp only [Bool.and_eq_true, Nat.ble_eq] at hc
            have hmp_eq := mp1_mp2_mp3_eq_packPoly hc.2 hpm
            dsimp only at hmp_eq ⊢
            rw [hmp_eq]
            have hlt : Nat.land (h2pLoAllV >>> (80 * (707 - qk)))
                (packPoly 80 708 (fun ql => if h2plMaskPred qk (pInfoQpm pw) (pInfoQpx pw) ql then 2 ^ 80 - 1 else 0)) <
                2 ^ (80 * 708) :=
              lt_of_le_of_lt Nat.and_le_right (packPoly_lt 80 708 _ fun _ _ => by split_ifs <;> norm_num)
            refine hpack_of_lanes _ _ hlt fun ql hql => ?_
            rw [lane_land_packPoly_mask, lane_shift_mul, hh2pLoAll_l]
            cases hp : h2plMaskPred qk (pInfoQpm pw) (pInfoQpx pw) ql
            · simp [hql]
            · by_cases hle : ql ≤ qk
              · simp [hql, Nat.ble_eq.mpr hle, show 707 - (707 - qk + ql) = qk - ql by omega,
                  show 707 - qk + ql < 708 by omega]
              · have hbleF : Nat.ble ql qk = false := by
                  cases h : Nat.ble ql qk
                  · rfl
                  · have := Nat.le_of_ble_eq_true h; omega
                simp [hql, hbleF, show ¬(707 - qk + ql < 708) by omega]
        dsimp only
        rw [hh34pl, hh34ph, hh2ph, hh2pl]
        apply Prod.ext <;> dsimp only
        · rw [mul_comm _ (btBolGet btP qk), mul_comm _ 100, packPoly_smul, packPoly_add, packPoly_smul]
          refine packPoly_congr fun ql _ => ?_
          unfold t2lScalar; rw [ite_eq_left hhas]; dsimp only [pw]; ring
        · rw [mul_comm _ (btBohGet btP qk), mul_comm _ 100, packPoly_smul, packPoly_add, packPoly_smul]
          refine packPoly_congr fun ql _ => ?_
          unfold t2hScalar; rw [ite_eq_left hhas]; dsimp only [pw]; ring
    -- Deduce `bloV` and `bhiV` equal `packPoly 80 708 bloScalar / bhiScalar`.
    have hbloV : OFF_12_VEC +
        (packPoly 80 708 (fun ql => h2lScalar tL tR aLoP qk ql) * 100 + BTree.get 7 h34LoT i) * btBdlGet btP qk -
        packPoly 80 708 (fun ql => t2hScalar aHiP pInfoP btP h34HiColT qk ql) =
        packPoly 80 708 (fun ql => bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) := by
      rw [hOFF12, ht1l_eq, packPoly_add, packPoly_sub 80 708 _ _ (fun ql hql => by have := (hsc ql hql).2.2.2.1; unfold OFF_12; omega)]
      unfold packPoly bloScalar; refine Finset.sum_congr rfl fun ql _ => by rw [hqk6]
    have hbhiV : OFF_12_VEC +
        (packPoly 80 708 (fun ql => h2hScalar tL tR aHiP qk ql) * 100 + BTree.get 7 h34HiT i) * btBdhGet btP qk -
        packPoly 80 708 (fun ql => t2lScalar aLoP pInfoP btP h34LoColT qk ql) =
        packPoly 80 708 (fun ql => bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) := by
      rw [hOFF12, ht1h_eq, packPoly_add, packPoly_sub 80 708 _ _ (fun ql hql => by have := (hsc ql hql).2.2.1; unfold OFF_12; omega)]
      unfold packPoly bhiScalar; refine Finset.sum_congr rfl fun ql _ => by rw [hqk6]
    set bloV := packPoly 80 708 (fun ql => bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql)
    set bhiV := packPoly 80 708 (fun ql => bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql)
    have hblo_lt79 : ∀ ql < 708, lane 80 bloV ql < 2 ^ 79 := fun ql hql => by
      rw [lane_packPoly 80 708 _ (fun q hq => lt_trans (hsc q hq).2.2.2.2.2.2.1 (by norm_num)), ite_eq_left hql]
      exact (hsc ql hql).2.2.2.2.2.2.1
    have hbhi_lt79 : ∀ ql < 708, lane 80 bhiV ql < 2 ^ 79 := fun ql hql => by
      rw [lane_packPoly 80 708 _ (fun q hq => lt_trans (hsc q hq).2.2.2.2.2.2.2 (by norm_num)), ite_eq_left hql]
      exact (hsc ql hql).2.2.2.2.2.2.2
    have hblo_lt : bloV < 2 ^ (80 * 708) :=
      packPoly_lt 80 708 _ fun q hq => lt_trans (hsc q hq).2.2.2.2.2.2.1 (by norm_num)
    have hbhi_lt : bhiV < 2 ^ (80 * 708) :=
      packPoly_lt 80 708 _ fun q hq => lt_trans (hsc q hq).2.2.2.2.2.2.2 (by norm_num)
    have hfm_lt79 : ∀ ql < 708, lane 80 (mkFMRow80 (BTree.get 7 FRowT i)) ql < 2 ^ 79 := fun ql hql => by
      rw [hfm_l i hi ql, ite_eq_left hql]; have := hF i hi (ql / 6) (by omega); omega
    have hfm_lt : mkFMRow80 (BTree.get 7 FRowT i) < 2 ^ (80 * 708) := by
      rw [hfm_pack]; exact packPoly_lt 80 708 _ fun q hq => by unfold fmScalar; have := hF i hi (q / 6) (by omega); omega
    have hpnH := swarPosNeg80_spec (N := 708) (fun _ => true) g80_708_eq hbhi_lt hfm_lt hbhi_lt79 hfm_lt79
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    have hpnL := swarPosNeg80_spec (N := 708) (fun _ => true) g80_708_eq hblo_lt hfm_lt hblo_lt79 hfm_lt79
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    have hblo_lane : ∀ ql < 708, lane 80 bloV ql = bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql :=
      fun ql hql => by rw [lane_packPoly 80 708 _ (fun q hq => lt_trans (hsc q hq).2.2.2.2.2.2.1 (by norm_num)), ite_eq_left hql]
    have hbhi_lane : ∀ ql < 708, lane 80 bhiV ql = bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql :=
      fun ql hql => by rw [lane_packPoly 80 708 _ (fun q hq => lt_trans (hsc q hq).2.2.2.2.2.2.2 (by norm_num)), ite_eq_left hql]
    have hfm_lane : ∀ ql < 708, lane 80 (mkFMRow80 (BTree.get 7 FRowT i)) ql = fmScalar FRowT i (ql / 6) :=
      fun ql hql => by rw [hfm_l i hi ql, ite_eq_left hql]; rfl
    have hposH_eq : (swarPosNeg80 G80_708 bhiV (mkFMRow80 (BTree.get 7 FRowT i))).1 =
        packPoly 80 708 (fun ql => bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql - fmScalar FRowT i (ql / 6)) := by
      rw [hpnH.1]; unfold packPoly
      exact Finset.sum_congr rfl fun ql hql => by
        dsimp only; rw [hbhi_lane ql (Finset.mem_range.mp hql), hfm_lane ql (Finset.mem_range.mp hql)]
    have hnegH_eq : (swarPosNeg80 G80_708 bhiV (mkFMRow80 (BTree.get 7 FRowT i))).2 =
        packPoly 80 708 (fun ql => fmScalar FRowT i (ql / 6) - bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) := by
      rw [hpnH.2]; unfold packPoly
      exact Finset.sum_congr rfl fun ql hql => by
        dsimp only; rw [hbhi_lane ql (Finset.mem_range.mp hql), hfm_lane ql (Finset.mem_range.mp hql)]
    have hposL_eq : (swarPosNeg80 G80_708 bloV (mkFMRow80 (BTree.get 7 FRowT i))).1 =
        packPoly 80 708 (fun ql => bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql - fmScalar FRowT i (ql / 6)) := by
      rw [hpnL.1]; unfold packPoly
      exact Finset.sum_congr rfl fun ql hql => by
        dsimp only; rw [hblo_lane ql (Finset.mem_range.mp hql), hfm_lane ql (Finset.mem_range.mp hql)]
    have hnegL_eq : (swarPosNeg80 G80_708 bloV (mkFMRow80 (BTree.get 7 FRowT i))).2 =
        packPoly 80 708 (fun ql => fmScalar FRowT i (ql / 6) - bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) := by
      rw [hpnL.2]; unfold packPoly
      exact Finset.sum_congr rfl fun ql hql => by
        dsimp only; rw [hblo_lane ql (Finset.mem_range.mp hql), hfm_lane ql (Finset.mem_range.mp hql)]
    have habs_add : ∀ a b : ℕ, (a - b) + (b - a) = absDiffN a b := fun a b => by
      unfold absDiffN; cases hb : Nat.ble a b <;> dsimp only
      · have := lt_of_ble_eq_false hb; omega
      · have := Nat.le_of_ble_eq_true hb; omega
    have hsumH_eq : (swarPosNeg80 G80_708 bhiV (mkFMRow80 (BTree.get 7 FRowT i))).1 +
        (swarPosNeg80 G80_708 bhiV (mkFMRow80 (BTree.get 7 FRowT i))).2 =
        packPoly 80 708 (fun ql => absDiffN (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) (fmScalar FRowT i (ql / 6))) := by
      rw [hposH_eq, hnegH_eq, packPoly_add]; unfold packPoly
      exact Finset.sum_congr rfl fun ql _ => by dsimp only; rw [habs_add]
    have hsumL_eq : (swarPosNeg80 G80_708 bloV (mkFMRow80 (BTree.get 7 FRowT i))).1 +
        (swarPosNeg80 G80_708 bloV (mkFMRow80 (BTree.get 7 FRowT i))).2 =
        packPoly 80 708 (fun ql => absDiffN (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) (fmScalar FRowT i (ql / 6))) := by
      rw [hposL_eq, hnegL_eq, packPoly_add]; unfold packPoly
      exact Finset.sum_congr rfl fun ql _ => by dsimp only; rw [habs_add]
    have habs_lt79 : ∀ ql < 708,
        absDiffN (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) (fmScalar FRowT i (ql / 6)) < 2 ^ 79 ∧
        absDiffN (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql) (fmScalar FRowT i (ql / 6)) < 2 ^ 79 := by
      intro ql hql
      have h1 := (hsc ql hql).2.2.2.2.2.2
      have h2 := hF i hi (ql / 6) (by omega)
      have hfm : fmScalar FRowT i (ql / 6) < 2 ^ 79 := by unfold fmScalar; omega
      exact ⟨absDiffN_lt_of_lt h1.2 hfm, absDiffN_lt_of_lt h1.1 hfm⟩
    have hrad_eq : swarMax80 G80_708
        ((swarPosNeg80 G80_708 bhiV (mkFMRow80 (BTree.get 7 FRowT i))).1 +
         (swarPosNeg80 G80_708 bhiV (mkFMRow80 (BTree.get 7 FRowT i))).2)
        ((swarPosNeg80 G80_708 bloV (mkFMRow80 (BTree.get 7 FRowT i))).1 +
         (swarPosNeg80 G80_708 bloV (mkFMRow80 (BTree.get 7 FRowT i))).2) =
        packPoly 80 708 (fun ql => radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk ql) := by
      rw [hsumH_eq, hsumL_eq]
      rw [swarMax80_spec (N := 708) (fun _ => true) g80_708_eq
        (packPoly_lt 80 708 _ fun q hq => lt_trans (habs_lt79 q hq).1 (by norm_num))
        (packPoly_lt 80 708 _ fun q hq => lt_trans (habs_lt79 q hq).2 (by norm_num))
        (fun q hq => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (habs_lt79 k hk).1 (by norm_num)), ite_eq_left hq]; exact (habs_lt79 q hq).1)
        (fun q hq => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (habs_lt79 k hk).2 (by norm_num)), ite_eq_left hq]; exact (habs_lt79 q hq).2)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
      refine packPoly_congr fun ql hql => ?_
      rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (habs_lt79 k hk).1 (by norm_num)),
        lane_packPoly 80 708 _ (fun k hk => lt_trans (habs_lt79 k hk).2 (by norm_num)),
        ite_eq_left hql, ite_eq_left hql]
      rfl
    have hrad_le_bound : ∀ s < 6, ∀ ql < 708,
        radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s ql ≤ 310000000000000000 := by
      intro s hs ql hql
      have hb := blo_bhi_scalar_bounds haLo_le haHi_le hh34 hbt hPI (qk := 6 * i + s) (by omega) hql
      have h2 := hF i hi (ql / 6) (by omega)
      unfold radScalar
      have hfm_lo : 199950000000000000 ≤ fmScalar FRowT i (ql / 6) := by unfold fmScalar; omega
      have hfm_hi : fmScalar FRowT i (ql / 6) ≤ 200050000000000000 := by unfold fmScalar; omega
      have hblo_hi : bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) ql ≤ 310000000000000000 := by
        unfold bloScalar OFF_12; have := hb.2.2.2.2.1; omega
      have hbhi_hi : bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) ql ≤ 310000000000000000 := by
        unfold bhiScalar OFF_12; have := hb.2.2.2.2.2.1; omega
      exact max_le
        (absDiffN_le_of_le hbhi_hi (by omega))
        (absDiffN_le_of_le hblo_hi (by omega))
    set rad := packPoly 80 708 (fun ql => radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk ql)
    have hrad_sh : ∀ c < 6, rad >>> (80 * c) =
        packPoly 80 708 (fun ql => if ql + c < 708 then radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (ql + c) else 0) := by
      intro c hc
      have hlt : rad >>> (80 * c) < 2 ^ (80 * 708) := by
        rw [Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _)
          (packPoly_lt 80 708 _ fun q hq => by have := hrad_le_bound sk hsk q hq; omega)
      refine hpack_of_lanes _ _ hlt fun ql hql => ?_
      rw [lane_shift_mul, lane_packPoly 80 708 _ (fun q hq => by have := hrad_le_bound sk hsk q hq; omega)]
      rw [show c + ql = ql + c by omega]
    have hradS6_eq : Nat.land (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400)) MASK6_80 =
        packPoly 80 708 (fun q => if Nat.beq (q % 6) 0 then
          ∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * (q / 6) + sl)
        else 0) := by
      have h0 : rad = packPoly 80 708 (fun ql => if ql + 0 < 708 then radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (ql + 0) else 0) := by
        unfold rad packPoly; exact Finset.sum_congr rfl fun ql hql => by simp [Finset.mem_range.mp hql]
      have hsum_pack : rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400) =
          packPoly 80 708 (fun ql =>
            ∑ sl ∈ Finset.range 6, if ql + sl < 708 then
              radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (ql + sl) else 0) := by
        have h1 : rad >>> 80 = _ := hrad_sh 1 (by omega)
        have h2 : rad >>> 160 = _ := hrad_sh 2 (by omega)
        have h3 : rad >>> 240 = _ := hrad_sh 3 (by omega)
        have h4 : rad >>> 320 = _ := hrad_sh 4 (by omega)
        have h5 : rad >>> 400 = _ := hrad_sh 5 (by omega)
        rw [h1, h2, h3, h4, h5, h0]
        rw [packPoly_add, packPoly_add, packPoly_add, packPoly_add, packPoly_add]
        unfold packPoly; refine Finset.sum_congr rfl fun ql _ => ?_
        dsimp only
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hlt_s : ∀ ql < 708,
          (∑ sl ∈ Finset.range 6, if ql + sl < 708 then
            radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (ql + sl) else 0) < 2 ^ 80 := by
        intro ql hql
        have : ∑ sl ∈ Finset.range 6, (if ql + sl < 708 then
            radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (ql + sl) else 0) ≤
            ∑ _sl ∈ Finset.range 6, 310000000000000000 :=
          Finset.sum_le_sum fun sl _ => by
            split_ifs with h
            · exact hrad_le_bound sk hsk _ h
            · omega
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
        omega
      have hltM : Nat.land (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400)) MASK6_80 < 2 ^ (80 * 708) := by
        rw [hsum_pack]; exact lt_of_le_of_lt Nat.and_le_left (packPoly_lt 80 708 _ hlt_s)
      refine hpack_of_lanes _ _ hltM fun q hq => ?_
      rw [lane_land_MASK6_80, hsum_pack, lane_packPoly 80 708 _ hlt_s, ite_eq_left hq]
      by_cases hm : q % 6 = 0
      · rw [ite_eq_left ⟨hq, hm⟩, ite_eq_left (Nat.beq_eq.mpr hm)]
        refine Finset.sum_congr rfl fun sl hsl => ?_
        have hsl' := Finset.mem_range.mp hsl
        rw [ite_eq_left (by omega), show 6 * (q / 6) + sl = q + sl by omega]
      · rw [ite_eq_right (fun h => hm h.2), ite_eq_right (by rw [Nat.beq_eq]; exact hm)]
    -- Check `stepFn` outputs!
    rw [hh2h_eq, hh2l_eq, ht2_eq]
    dsimp only
    rw [hbloV, hbhiV]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hok' s hs ql hql
      simp only [Bool.and_eq_true] at hok'
      by_cases hlt : s < sk
      · exact hokP hok'.1 s hlt ql hql
      · have heq : s = sk := by omega
        subst heq
        rcases hok'.2 with ⟨⟨h1, h2⟩, h3⟩
        have hmin_lt : BLO_MIN_VEC < 2 ^ (80 * 708) := by
          rw [hBLOMIN]; exact packPoly_lt 80 708 _ fun _ _ => by unfold OFF_12; norm_num
        have hmin_79 : ∀ q < 708, lane 80 BLO_MIN_VEC q < 2 ^ 79 := fun q hq => by
          rw [hBLOMIN, lane_packPoly 80 708 _ (fun _ _ => by unfold OFF_12; norm_num), ite_eq_left hq]; unfold OFF_12; norm_num
        have hmax_79 : ∀ q < 708, lane 80 BHI_MAX_VEC q < 2 ^ 79 := fun q hq => by
          rw [hBHIMAX, lane_packPoly 80 708 _ (fun _ _ => by unfold OFF_12; norm_num), ite_eq_left hq]; unfold OFF_12; norm_num
        have s1 := swarLe_sound (W := 80) (N := 708) (by omega) (fun _ => true) g80_708_eq
          hmin_lt hmin_79 (fun _ _ h => by cases h) hblo_lt79 h1 ql hql rfl
        have s2 := swarLe_sound (W := 80) (N := 708) (by omega) (fun _ => true) g80_708_eq
          hblo_lt hblo_lt79 (fun _ _ h => by cases h) hbhi_lt79 h2 ql hql rfl
        have s3 := swarLe_sound (W := 80) (N := 708) (by omega) (fun _ => true) g80_708_eq
          hbhi_lt hbhi_lt79 (fun _ _ h => by cases h) hmax_79 h3 ql hql rfl
        rw [hblo_lane ql hql, hBLOMIN, lane_packPoly 80 708 _ (fun _ _ => by unfold OFF_12; norm_num), ite_eq_left hql] at s1
        rw [hblo_lane ql hql, hbhi_lane ql hql] at s2
        rw [hbhi_lane ql hql, hBHIMAX, lane_packPoly 80 708 _ (fun _ _ => by unfold OFF_12; norm_num), ite_eq_left hql] at s3
        exact ⟨s1, s2, s3⟩
    · -- `daM'`
      rw [hrad_eq, hradS6_eq, hdaP]
      have hda_lt79 : ∀ q < 708,
          (if Nat.beq (q % 6) 0 then
            foldRange sk 0 (fun acc s => max acc (∑ sl ∈ Finset.range 6,
              radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * (q / 6) + sl)))
          else 0) < 2 ^ 79 := by
        intro q hq; split_ifs with hm
        · have hle : foldRange sk 0 (fun acc s => max acc (∑ sl ∈ Finset.range 6,
              radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * (q / 6) + sl))) ≤
              6 * 310000000000000000 :=
            foldRange_ind sk 0 _ (fun _ acc => acc ≤ 6 * 310000000000000000) (by omega)
              (fun s acc hs ih => max_le ih (by
                calc ∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * (q / 6) + sl)
                    ≤ ∑ _sl ∈ Finset.range 6, 310000000000000000 :=
                      Finset.sum_le_sum fun sl hsl => hrad_le_bound s (by omega) _ (by have := Finset.mem_range.mp hsl; omega)
                  _ = 6 * 310000000000000000 := by simp))
          omega
        · norm_num
      have hradS6_lt79 : ∀ q < 708,
          (if Nat.beq (q % 6) 0 then
            ∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * (q / 6) + sl)
          else 0) < 2 ^ 79 := by
        intro q hq; split_ifs with hm
        · have hle : ∑ sl ∈ Finset.range 6,
              radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i sk (6 * (q / 6) + sl) ≤
              6 * 310000000000000000 := by
            calc ∑ sl ∈ Finset.range 6, _ ≤ ∑ _sl ∈ Finset.range 6, 310000000000000000 :=
                  Finset.sum_le_sum fun sl hsl => hrad_le_bound sk hsk _ (by have := Finset.mem_range.mp hsl; omega)
              _ = 6 * 310000000000000000 := by simp
          omega
        · norm_num
      rw [swarMax80_spec (N := 708) (fun q => Nat.beq (q % 6) 0) g6_80_eq
        (packPoly_lt 80 708 _ fun q hq => lt_trans (hda_lt79 q hq) (by norm_num))
        (packPoly_lt 80 708 _ fun q hq => lt_trans (hradS6_lt79 q hq) (by norm_num))
        (fun q hq => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hda_lt79 k hk) (by norm_num)), ite_eq_left hq]; exact hda_lt79 q hq)
        (fun q hq => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hradS6_lt79 k hk) (by norm_num)), ite_eq_left hq]; exact hradS6_lt79 q hq)
        (fun q hq h0 => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hda_lt79 k hk) (by norm_num)), ite_eq_left hq, h0]; rfl)
        (fun q hq h0 => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hradS6_lt79 k hk) (by norm_num)), ite_eq_left hq, h0]; rfl)]
      refine packPoly_congr fun q hq => ?_
      rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hda_lt79 k hk) (by norm_num)),
        lane_packPoly 80 708 _ (fun k hk => lt_trans (hradS6_lt79 k hk) (by norm_num)),
        ite_eq_left hq, ite_eq_left hq]
      cases hb : Nat.beq (q % 6) 0
      · simp
      · simp only [ite_true]
        have hfold_succ : ∀ (f : ℕ → ℕ → ℕ) (n a : ℕ),
            foldRangeAux f (n + 1) 0 a = f (foldRangeAux f n 0 a) n := by
          intro f n
          have aux : ∀ k s acc, foldRangeAux f (k + 1) s acc = f (foldRangeAux f k s acc) (s + k) := by
            intro k; induction k with
            | zero => intro s acc; simp [foldRangeAux]
            | succ k ih =>
              intro s acc; unfold foldRangeAux
              rw [ih (s + 1) (f acc s), show s + 1 + k = s + (k + 1) by omega]
          intro a; simpa using aux n 0 a
        unfold foldRange
        rw [hfold_succ]
    · -- `lpA`
      rw [hlpP, hposL_eq, mul_comm _ (getPacked20 aLoP _), packPoly_smul, packPoly_add]
      exact packPoly_congr fun ql _ => by rw [Finset.sum_range_succ]
    · -- `lnA`
      rw [hlnP, hnegL_eq, mul_comm _ (getPacked20 aHiP _), packPoly_smul, packPoly_add]
      exact packPoly_congr fun ql _ => by rw [Finset.sum_range_succ]
    · -- `hpA`
      rw [hhpP, hposH_eq, mul_comm _ (getPacked20 aHiP _), packPoly_smul, packPoly_add]
      exact packPoly_congr fun ql _ => by rw [Finset.sum_range_succ]
    · -- `hnA`
      rw [hhnP, hnegH_eq, mul_comm _ (getPacked20 aLoP _), packPoly_smul, packPoly_add]
      exact packPoly_congr fun ql _ => by rw [Finset.sum_range_succ]

lemma mkRowBoundsP_sound {tL tR z_packed : ℕ} {FRowT h34LoColT h34HiColT : BTree ℕ}
    {aLoP aHiP pInfoP btP : ℕ}
    (ht : tL ≤ tR)
    (hF : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT i) j ≤ 100000)
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (ha_le : ∀ q < 708, getPacked20 aLoP q ≤ getPacked20 aHiP q)
    (hz_le : ∀ j < 118, getPacked20 z_packed j ≤ 1000000)
    (hh34 : ∀ i < 118, ∀ j < 118, h34LoScalar h34LoColT i j ≤ h34HiScalar h34HiColT i j ∧
      h34HiScalar h34HiColT i j ≤ 1000000000)
    (hbt : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000)
    (hPI : PInfoSpec tL tR pInfoP)
    {i : ℕ} (hi : i < 118) :
    let aLoSP := mkALoSP aLoP
    let aHiSP := mkAHiSP aHiP
    let aHiZP := mkAHiZP aHiSP z_packed
    let rowBoundsP := mkRowBoundsP tL tR z_packed FRowT h34LoColT h34HiColT
      aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
    let F_mid : ℕ → ℕ → ℝ := fun r c => (((getPacked18 (BTree.get 7 FRowT r) c : ℕ) : ℝ) - 50000) / 1000
    let A_rad : ℕ → ℝ := fun u => (((getPacked24 aHiSP u : ℕ) : ℝ) - (getPacked24 aLoSP u : ℝ)) / 24000000
    let A_hi : ℕ → ℝ := fun j => (getPacked24 aHiSP j : ℝ) / 12000000
    let z : ℕ → ℝ := fun j => (getPacked20 z_packed j : ℝ) / 1000000
    rowOkGet rowBoundsP i = true →
      (∀ sk < 6, ∀ ql < 708,
        OFF_12 - 1000000000000000 ≤ bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ∧
        bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ≤
          bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ∧
        bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ≤ OFF_12 + 1000000000000000) ∧
      (∑ j ∈ Finset.range 118,
        dF_da_absReal tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j ≤
        (rowDaGet rowBoundsP i : ℝ) / 1000000) ∧
      (∑ j ∈ Finset.range 118,
        (dF_m1Real tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j +
          A_rad i * |F_mid i j| * A_hi j) * z j ≤
        (rowGGet rowBoundsP i : ℝ) / 1000000000) := by
  intro aLoSP aHiSP aHiZP rowBoundsP F_mid A_rad A_hi z hokRow
  rcases aLoS_aHiS_aHiZ_spec haLo_le haHi_le hz_le with ⟨hloS, hhiS, hhiZ⟩
  set h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiP) 11 0
  set h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiP) 11 0
  set h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoP) 11 0
  set h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiP) 10
  set h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiP) 10
  set h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoP) 10
  set h34LoT := BTree.ofFn (fun i =>
    match Nat.ble 118 i with
    | true => 0
    | false => mkH34Row80 h34LoColT i) 7 0
  set h34HiT := BTree.ofFn (fun i =>
    match Nat.ble 118 i with
    | true => 0
    | false => mkH34Row80 h34HiColT i) 7 0
  set h34LoAdjT := BTree.ofFn (fun r =>
    match Nat.ble 117 r with
    | true => 0
    | false => swarMin80 G80_708 (BTree.get 7 h34LoT r) (BTree.get 7 h34LoT (r + 1))) 7 0
  set h34HiAdjT := BTree.ofFn (fun r =>
    match Nat.ble 117 r with
    | true => 0
    | false => swarMax80 G80_708 (BTree.get 7 h34HiT r) (BTree.get 7 h34HiT (r + 1))) 7 0
  set azMaxP := packStrictDC 44 118 (fun j =>
    let am := foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl)))
    am * getPacked20 z_packed j) 7 0
  have hrow_lane : lane 80 rowBoundsP i =
      packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoT h34HiT h34LoAdjT h34HiAdjT
        azMaxP i := by
    dsimp only [rowBoundsP, mkRowBoundsP]
    rw [lane_packStrictDC 80 118 _ 7 (by norm_num) (fun k _ => packRowBoundsSwarVal_lt ..) i, ite_eq_left hi]
    rfl
  rcases mkRowBoundsP_row_unpack (z_packed := z_packed) (aLoSP := aLoSP) (aHiSP := aHiSP) (aHiZP := aHiZP)
      (azMaxP := azMaxP)
      ht hF haLo_le haHi_le hh34 hbt hPI hi with
    ⟨okRow, daMax, lp, ln, hp, hn, ⟨hok6, hda6, hlp6, hln6, hhp6, hhn6⟩, hrow_eq⟩
  dsimp only [rowBoundsInv] at hok6 hda6 hlp6 hln6 hhp6 hhn6
  rw [hrow_eq] at hrow_lane
  rcases rowBounds_extract hrow_lane with ⟨hda_get, hg_get, hok_get⟩
  rw [hokRow] at hok_get
  symm at hok_get
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hok_get
  rcases hok_get with ⟨⟨hokRowT, hdaM32⟩, hgM44⟩
  have hblo_bhi_ok := hok6 hokRowT
  have hlp6' : lp = packPoly 80 708 (fun ql => lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) := hlp6
  have hln6' : ln = packPoly 80 708 (fun ql => lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) := hln6
  have hhp6' : hp = packPoly 80 708 (fun ql => hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) := hhp6
  have hhn6' : hn = packPoly 80 708 (fun ql => hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) := hhn6
  -- Compute exact `m1V`, `daDot`, `m1Dot`.
  have hlp_le : ∀ ql < 708, lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql < 2 ^ 79 := fun ql hql => by
    unfold lpScalar
    have : ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk) *
        (bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql - fmScalar FRowT i (ql / 6)) ≤
        ∑ _sk ∈ Finset.range 6, 350000 * 1500000000000000 :=
      Finset.sum_le_sum fun sk hsk => by
        have hsk' := Finset.mem_range.mp hsk
        have ha := haLo_le (6 * i + sk) (by omega)
        have hok := hblo_bhi_ok sk hsk' ql hql
        have h2 := hF i hi (ql / 6) (by omega)
        unfold fmScalar; unfold OFF_12 at hok
        exact Nat.mul_le_mul ha (by omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this; omega
  have hln_le : ∀ ql < 708, lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql < 2 ^ 79 := fun ql hql => by
    unfold lnScalar
    have : ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk) *
        (fmScalar FRowT i (ql / 6) - bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql) ≤
        ∑ _sk ∈ Finset.range 6, 350000 * 1500000000000000 :=
      Finset.sum_le_sum fun sk hsk => by
        have hsk' := Finset.mem_range.mp hsk
        have ha := haHi_le (6 * i + sk) (by omega)
        have hok := hblo_bhi_ok sk hsk' ql hql
        have h2 := hF i hi (ql / 6) (by omega)
        unfold fmScalar; unfold OFF_12 at hok
        exact Nat.mul_le_mul ha (by omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this; omega
  have hhp_le : ∀ ql < 708, hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql < 2 ^ 79 := fun ql hql => by
    unfold hpScalar
    have : ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk) *
        (bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql - fmScalar FRowT i (ql / 6)) ≤
        ∑ _sk ∈ Finset.range 6, 350000 * 1500000000000000 :=
      Finset.sum_le_sum fun sk hsk => by
        have hsk' := Finset.mem_range.mp hsk
        have ha := haHi_le (6 * i + sk) (by omega)
        have hok := hblo_bhi_ok sk hsk' ql hql
        have h2 := hF i hi (ql / 6) (by omega)
        unfold fmScalar; unfold OFF_12 at hok
        exact Nat.mul_le_mul ha (by omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this; omega
  have hhn_le : ∀ ql < 708, hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql < 2 ^ 79 := fun ql hql => by
    unfold hnScalar
    have : ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk) *
        (fmScalar FRowT i (ql / 6) - bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql) ≤
        ∑ _sk ∈ Finset.range 6, 350000 * 1500000000000000 :=
      Finset.sum_le_sum fun sk hsk => by
        have hsk' := Finset.mem_range.mp hsk
        have ha := haLo_le (6 * i + sk) (by omega)
        have hok := hblo_bhi_ok sk hsk' ql hql
        have h2 := hF i hi (ql / 6) (by omega)
        unfold fmScalar; unfold OFF_12 at hok
        exact Nat.mul_le_mul ha (by omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this; omega
  have hm1V_eq : swarMax80 G80_708
      ((swarPosNeg80 G80_708 lp ln).1 + (swarPosNeg80 G80_708 lp ln).2)
      ((swarPosNeg80 G80_708 hp hn).1 + (swarPosNeg80 G80_708 hp hn).2) =
      packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) := by
    have hpL := swarPosNeg80_spec (N := 708) (fun _ => true) g80_708_eq
      (hlp6' ▸ packPoly_lt 80 708 _ fun q hq => lt_trans (hlp_le q hq) (by norm_num))
      (hln6' ▸ packPoly_lt 80 708 _ fun q hq => lt_trans (hln_le q hq) (by norm_num))
      (fun q hq => by rw [hlp6', lane_packPoly 80 708 _ (fun k hk => lt_trans (hlp_le k hk) (by norm_num)), ite_eq_left hq]; exact hlp_le q hq)
      (fun q hq => by rw [hln6', lane_packPoly 80 708 _ (fun k hk => lt_trans (hln_le k hk) (by norm_num)), ite_eq_left hq]; exact hln_le q hq)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    have hpH := swarPosNeg80_spec (N := 708) (fun _ => true) g80_708_eq
      (hhp6' ▸ packPoly_lt 80 708 _ fun q hq => lt_trans (hhp_le q hq) (by norm_num))
      (hhn6' ▸ packPoly_lt 80 708 _ fun q hq => lt_trans (hhn_le q hq) (by norm_num))
      (fun q hq => by rw [hhp6', lane_packPoly 80 708 _ (fun k hk => lt_trans (hhp_le k hk) (by norm_num)), ite_eq_left hq]; exact hhp_le q hq)
      (fun q hq => by rw [hhn6', lane_packPoly 80 708 _ (fun k hk => lt_trans (hhn_le k hk) (by norm_num)), ite_eq_left hq]; exact hhn_le q hq)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    have habs_add : ∀ a b : ℕ, (a - b) + (b - a) = absDiffN a b := fun a b => by
      unfold absDiffN; cases hb : Nat.ble a b <;> dsimp only
      · have := lt_of_ble_eq_false hb; omega
      · have := Nat.le_of_ble_eq_true hb; omega
    have hsL : (swarPosNeg80 G80_708 lp ln).1 + (swarPosNeg80 G80_708 lp ln).2 =
        packPoly 80 708 (fun ql => absDiffN (lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql)
          (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql)) := by
      rw [hpL.1, hpL.2, packPoly_add]
      refine packPoly_congr fun ql hql => ?_
      rw [hlp6', hln6', lane_packPoly 80 708 _ (fun k hk => lt_trans (hlp_le k hk) (by norm_num)),
        lane_packPoly 80 708 _ (fun k hk => lt_trans (hln_le k hk) (by norm_num)), ite_eq_left hql, ite_eq_left hql, habs_add]
    have hsH : (swarPosNeg80 G80_708 hp hn).1 + (swarPosNeg80 G80_708 hp hn).2 =
        packPoly 80 708 (fun ql => absDiffN (hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql)
          (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql)) := by
      rw [hpH.1, hpH.2, packPoly_add]
      refine packPoly_congr fun ql hql => ?_
      rw [hhp6', hhn6', lane_packPoly 80 708 _ (fun k hk => lt_trans (hhp_le k hk) (by norm_num)),
        lane_packPoly 80 708 _ (fun k hk => lt_trans (hhn_le k hk) (by norm_num)), ite_eq_left hql, ite_eq_left hql, habs_add]
    have hsL_lt : ∀ q < 708, absDiffN (lpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i q)
        (lnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i q) < 2 ^ 79 := fun q hq =>
      absDiffN_lt_of_lt (hlp_le q hq) (hln_le q hq)
    have hsH_lt : ∀ q < 708, absDiffN (hpScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i q)
        (hnScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i q) < 2 ^ 79 := fun q hq =>
      absDiffN_lt_of_lt (hhp_le q hq) (hhn_le q hq)
    rw [hsL, hsH, swarMax80_spec (N := 708) (fun _ => true) g80_708_eq
      (packPoly_lt 80 708 _ fun q hq => lt_trans (hsL_lt q hq) (by norm_num))
      (packPoly_lt 80 708 _ fun q hq => lt_trans (hsH_lt q hq) (by norm_num))
      (fun q hq => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hsL_lt k hk) (by norm_num)), ite_eq_left hq]; exact hsL_lt q hq)
      (fun q hq => by rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hsH_lt k hk) (by norm_num)), ite_eq_left hq]; exact hsH_lt q hq)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    refine packPoly_congr fun ql hql => ?_
    unfold m1Scalar
    rw [lane_packPoly 80 708 _ (fun k hk => lt_trans (hsL_lt k hk) (by norm_num)),
      lane_packPoly 80 708 _ (fun k hk => lt_trans (hsH_lt k hk) (by norm_num)), ite_eq_left hql, ite_eq_left hql]
  have hm1_lt79 : ∀ ql < 708, m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql < 2 ^ 79 := fun q hq => by
    unfold m1Scalar
    exact max_lt (absDiffN_lt_of_lt (hlp_le q hq) (hln_le q hq)) (absDiffN_lt_of_lt (hhp_le q hq) (hhn_le q hq))
  have hdaMax_lt79 : ∀ j < 118, daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j < 2 ^ 79 := fun j hj => by
    unfold daMaxScalar
    have hle : foldRange 6 0 (fun acc s => max acc (∑ sl ∈ Finset.range 6,
        radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * j + sl))) ≤
        6 * 310000000000000000 :=
      foldRange_ind 6 0 _ (fun _ acc => acc ≤ 6 * 310000000000000000) (by omega)
        (fun s acc hs ih => max_le ih (by
          calc ∑ sl ∈ Finset.range 6, radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * j + sl)
              ≤ ∑ _sl ∈ Finset.range 6, 310000000000000000 := Finset.sum_le_sum fun sl hsl => by
                have hsl' := Finset.mem_range.mp hsl
                have hb := blo_bhi_scalar_bounds haLo_le haHi_le hh34 hbt hPI (qk := 6 * i + s) (by omega) (by omega : 6 * j + sl < 708)
                have h2 := hF i hi ((6 * j + sl) / 6) (by omega)
                unfold radScalar
                have hfm_hi : fmScalar FRowT i ((6 * j + sl) / 6) ≤ 310000000000000000 := by unfold fmScalar; omega
                have hblo_hi : bloScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) (6 * j + sl) ≤ 310000000000000000 := by
                  unfold bloScalar OFF_12; have := hb.2.2.2.2.1; omega
                have hbhi_hi : bhiScalar tL tR aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + s) (6 * j + sl) ≤ 310000000000000000 := by
                  unfold bhiScalar OFF_12; have := hb.2.2.2.2.2.1; omega
                exact max_le (absDiffN_le_of_le hbhi_hi hfm_hi) (absDiffN_le_of_le hblo_hi hfm_hi)
            _ = 6 * 310000000000000000 := by simp))
    omega
  -- Evaluate `daDot` and `m1Dot` directly via `sumRangeN_eq` + 80-bit lane extraction.
  have hland80 : ∀ x k : ℕ, Nat.land (x >>> (80 * k)) MASK80 = lane 80 x k := fun x k => by
    unfold lane MASK80
    rw [land_mask_eq_mod, Nat.shiftRight_eq_div_pow]
  have hazMaxP : ∀ j < 118, getPacked44 azMaxP j =
      foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl))) * getPacked20 z_packed j := by
    intro j hj
    dsimp only [azMaxP]
    rw [getPacked44_eq, lane_packStrictDC 44 118 _ 7 (by norm_num) (fun k hk => by
      have hm := foldRange_maxN_le 6 350000 (fun sl => getPacked20 aHiP (6 * k + sl))
        (fun sl hsl => haHi_le _ (by omega))
      have hz := hz_le k hk
      have hmul := Nat.mul_le_mul hm hz
      omega) j, ite_eq_left hj]
  have hdaMax_lt80 : ∀ q < 708,
      (if Nat.beq (q % 6) 0 then
        foldRange 6 0 (fun acc s => max acc (∑ sl ∈ Finset.range 6,
          radScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i s (6 * (q / 6) + sl)))
      else 0) < 2 ^ 80 := fun q hq => by
    split_ifs
    · exact lt_trans (hdaMax_lt79 (q / 6) (by omega)) (by norm_num)
    · norm_num
  have hdaDot_eq : sumRangeN 118 (fun j => Nat.land (daMax >>> (480 * j)) MASK80 * getPacked44 azMaxP j) =
      ∑ j ∈ Finset.range 118,
        daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j *
        (foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl))) * getPacked20 z_packed j) := by
    rw [sumRangeN_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show 480 * j = 80 * (6 * j) by ring, hland80, hda6,
      lane_packPoly 80 708 _ hdaMax_lt80, ite_eq_left (by omega),
      ite_eq_left (by simp), hazMaxP j hj']
    simp [daMaxScalar, show 6 * j / 6 = j by omega]
  have hm1_lane : ∀ q < 708,
      Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (80 * q)) MASK80 =
      m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i q := fun q hq => by
    rw [hland80, lane_packPoly 80 708 _ (fun ql hql => lt_trans (hm1_lt79 ql hql) (by norm_num)),
      ite_eq_left hq]
  -- Conclude all 3 goals!
  refine ⟨hblo_bhi_ok, ?_, ?_⟩
  · -- `daTerm` bound
    rw [hda_get, minN_eq, min_eq_left hdaM32, hdaDot_eq]
    have hcl := div_le_div_of_nonneg_right
      (le_divCeilN (∑ j ∈ Finset.range 118,
        daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j *
        (foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl))) * getPacked20 z_packed j))
        (by norm_num : 0 < 12000000000000000000))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hsum_eq : ∑ j ∈ Finset.range 118,
        dF_da_absReal tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j =
        ((∑ j ∈ Finset.range 118,
          daMaxScalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j *
          (foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl))) * getPacked20 z_packed j) : ℕ) : ℝ) /
        12000000000000000000 / 1000000 := by
      rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dF_da_absReal; dsimp only [z]; push_cast; ring
    linarith
  · -- `gVec` bound
    rw [hg_get, minN_eq, min_eq_left hgM44, hm1V_eq]
    dsimp only
    have hm1Dot_eq :
        sumRangeN 118 (fun j =>
          (Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (480 * j)) MASK80 * getPacked20 aHiP (6 * j) +
           Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (480 * j + 80)) MASK80 * getPacked20 aHiP (6 * j + 1) +
           Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (480 * j + 160)) MASK80 * getPacked20 aHiP (6 * j + 2) +
           Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (480 * j + 240)) MASK80 * getPacked20 aHiP (6 * j + 3) +
           Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (480 * j + 320)) MASK80 * getPacked20 aHiP (6 * j + 4) +
           Nat.land (packPoly 80 708 (fun ql => m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i ql) >>> (480 * j + 400)) MASK80 * getPacked20 aHiP (6 * j + 5)) *
          getPacked20 z_packed j) =
        ∑ j ∈ Finset.range 118, ∑ sl ∈ Finset.range 6,
          m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i (6 * j + sl) *
          (getPacked20 aHiP (6 * j + sl) * getPacked20 z_packed j) := by
      rw [sumRangeN_eq]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show 480 * j = 80 * (6 * j) by ring, hm1_lane (6 * j) (by omega),
          show 80 * (6 * j) + 80 = 80 * (6 * j + 1) by ring, hm1_lane (6 * j + 1) (by omega),
          show 80 * (6 * j) + 160 = 80 * (6 * j + 2) by ring, hm1_lane (6 * j + 2) (by omega),
          show 80 * (6 * j) + 240 = 80 * (6 * j + 3) by ring, hm1_lane (6 * j + 3) (by omega),
          show 80 * (6 * j) + 320 = 80 * (6 * j + 4) by ring, hm1_lane (6 * j + 4) (by omega),
          show 80 * (6 * j) + 400 = 80 * (6 * j + 5) by ring, hm1_lane (6 * j + 5) (by omega)]
      conv_rhs =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [add_zero]
      ring
    rw [hm1Dot_eq, sumRangeN_eq, Nat.cast_add, add_div]
    have hsplit : ∑ j ∈ Finset.range 118,
        (dF_m1Real tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j +
          A_rad i * |F_mid i j| * A_hi j) * z j =
        (∑ j ∈ Finset.range 118, dF_m1Real tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j) +
        (∑ j ∈ Finset.range 118, A_rad i * |F_mid i j| * A_hi j * z j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hpart1 : ∑ j ∈ Finset.range 118,
        dF_m1Real tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j ≤
        ((divCeilN (∑ j ∈ Finset.range 118, ∑ sl ∈ Finset.range 6,
          m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i (6 * j + sl) *
          (getPacked20 aHiP (6 * j + sl) * getPacked20 z_packed j)) 144000000000000000000000 : ℕ) : ℝ) / 1000000000 := by
      have hcl := div_le_div_of_nonneg_right
        (le_divCeilN (∑ j ∈ Finset.range 118, ∑ sl ∈ Finset.range 6,
          m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i (6 * j + sl) *
          (getPacked20 aHiP (6 * j + sl) * getPacked20 z_packed j)) (by norm_num : 0 < 144000000000000000000000))
        (by norm_num : (0 : ℝ) ≤ 1000000000)
      have heq : ∑ j ∈ Finset.range 118,
          dF_m1Real tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j =
          ((∑ j ∈ Finset.range 118, ∑ sl ∈ Finset.range 6,
            m1Scalar tL tR FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i (6 * j + sl) *
            (getPacked20 aHiP (6 * j + sl) * getPacked20 z_packed j) : ℕ) : ℝ) /
          144000000000000000000000 / 1000000000 := by
        rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold dF_m1Real; dsimp only [z]
        rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun sl _ => by push_cast; ring
      linarith
    have haS_le : getPacked24 aLoSP i ≤ getPacked24 aHiSP i := by
      rw [(hloS i hi).1, (hhiS i hi).1]
      exact Finset.sum_le_sum fun sk hsk => ha_le _ (by have := Finset.mem_range.mp hsk; omega)
    have hpart2 : ∑ j ∈ Finset.range 118, A_rad i * |F_mid i j| * A_hi j * z j ≤
        ((divCeilN (∑ j ∈ Finset.range 118,
          (getPacked24 aHiSP i - getPacked24 aLoSP i) * absDiffN (getPacked18 (BTree.get 7 FRowT i) j) 50000 *
          getPacked44 aHiZP j) 288000000000000 : ℕ) : ℝ) / 1000000000 := by
      have hcl := div_le_div_of_nonneg_right
        (le_divCeilN (∑ j ∈ Finset.range 118,
          (getPacked24 aHiSP i - getPacked24 aLoSP i) * absDiffN (getPacked18 (BTree.get 7 FRowT i) j) 50000 *
          getPacked44 aHiZP j) (by norm_num : 0 < 288000000000000))
        (by norm_num : (0 : ℝ) ≤ 1000000000)
      have heq : ∑ j ∈ Finset.range 118, A_rad i * |F_mid i j| * A_hi j * z j =
          ((∑ j ∈ Finset.range 118,
            (getPacked24 aHiSP i - getPacked24 aLoSP i) * absDiffN (getPacked18 (BTree.get 7 FRowT i) j) 50000 *
            getPacked44 aHiZP j : ℕ) : ℝ) / 288000000000000 / 1000000000 := by
        rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        dsimp only [A_rad, F_mid, A_hi, z]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
          show (50000 : ℝ) = ((50000 : ℕ) : ℝ) by norm_num, ← absDiffN_real, (hhiZ j hj').1]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub haS_le, Nat.cast_mul]
        ring
      linarith
    exact add_le_add hpart1 hpart2


private lemma checkSuperKzZLe_extract {c : CellCert} {RRowT : BTree ℕ} {numRP bTotP rowBoundsP : ℕ}
    (hok : checkSuperKzZLe c RRowT numRP bTotP rowBoundsP = true) :
    ∀ i < 118,
      rowOkGet rowBoundsP i = true ∧ bTotOkGet bTotP i = true ∧
      let kzi := rowDaGet rowBoundsP i + divCeilN (getPacked96 numRP i) 12000000000000 +
        divCeilN (sumRangeN 118 (fun u =>
          absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 + 100
      100 * kzi ≤ 80 * getPacked20 c.z_packed i ∧
      bTotValGet bTotP i + kzi ≤ getPacked20 c.z_packed i ∧
      getPacked20 c.z_packed i * 1200 * c.tR_num ≤
        (c.eta_num - 1) * (c.c0_num * 1200 * c.tR_num + (1000 - 5 * c.c0_num) * (72 + 6 * i) * 6400) := by
  unfold checkSuperKzZLe at hok
  rw [allRange_iff] at hok
  intro i hi
  have hiok := hok i hi
  cases hrb : rowOkGet rowBoundsP i && bTotOkGet bTotP i
  · rw [hrb] at hiok; cases hiok
  · rw [hrb] at hiok
    simp only [Bool.and_eq_true, Nat.ble_eq] at hrb hiok
    exact ⟨hrb.1, hrb.2, hiok.1.1, hiok.1.2, hiok.2⟩

lemma checkSuperKzZLe_sound {c : CellCert} {FRowT RRowT h34LoColT h34HiColT : BTree ℕ}
    {aLoP aHiP pInfoP btP urC2P uraP eaP evP : ℕ}
    (htL : 4800 ≤ c.tL_num) (ht : c.tL_num ≤ c.tR_num)
    (hc0 : 5 * c.c0_num ≤ 1000) (heta : 100 ≤ c.eta_num)
    (hF : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT i) j ≤ 100000)
    (hR : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 RRowT i) j ≤ 100000)
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (ha_le : ∀ q < 708, getPacked20 aLoP q ≤ getPacked20 aHiP q)
    (hz_le : ∀ j < 118, getPacked20 c.z_packed j ≤ 1000000)
    (hh34 : ∀ i < 118, ∀ j < 118, h34LoScalar h34LoColT i j ≤ h34HiScalar h34HiColT i j ∧
      h34HiScalar h34HiColT i j ≤ 1000000000)
    (hbt : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000)
    (hPI : PInfoSpec c.tL_num c.tR_num pInfoP)
    (hok : checkSuperKzZLe c RRowT
      (mkNumRP FRowT RRowT (mkALoSP aLoP) (mkAHiSP aHiP) (mkAHiZP (mkAHiSP aHiP) c.z_packed))
      (mkBTotP RRowT urC2P uraP eaP evP)
      (mkRowBoundsP c.tL_num c.tR_num c.z_packed FRowT h34LoColT h34HiColT
        aLoP aHiP (mkALoSP aLoP) (mkAHiSP aHiP) (mkAHiZP (mkAHiSP aHiP) c.z_packed) pInfoP btP) = true) :
    let aLoSP := mkALoSP aLoP
    let aHiSP := mkAHiSP aHiP
    let aHiZP := mkAHiZP aHiSP c.z_packed
    let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
    let bTotP := mkBTotP RRowT urC2P uraP eaP evP
    let rowBoundsP := mkRowBoundsP c.tL_num c.tR_num c.z_packed FRowT h34LoColT h34HiColT
      aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
    let F_mid : ℕ → ℕ → ℝ := fun r col => (((getPacked18 (BTree.get 7 FRowT r) col : ℕ) : ℝ) - 50000) / 1000
    let R_mat : ℕ → ℕ → ℝ := fun r col => (((getPacked18 (BTree.get 7 RRowT r) col : ℕ) : ℝ) - 50000) / 1000
    let A_mid : ℕ → ℝ := fun u => (((getPacked24 aLoSP u : ℕ) : ℝ) + (getPacked24 aHiSP u : ℕ)) / 24000000
    let A_rad : ℕ → ℝ := fun u => (((getPacked24 aHiSP u : ℕ) : ℝ) - (getPacked24 aLoSP u : ℕ)) / 24000000
    let A_hi : ℕ → ℝ := fun j => (getPacked24 aHiSP j : ℝ) / 12000000
    let Eq_mat : ℕ → ℕ → ℝ := fun i j =>
      R_mat i j + F_mid i j + ∑ u ∈ Finset.range 118, R_mat i u * A_mid u * F_mid u j
    let z : ℕ → ℝ := fun i => (getPacked20 c.z_packed i : ℝ) / 1000000
    let b_tot : ℕ → ℝ := fun i => (bTotValGet bTotP i : ℝ) / 1000000
    let Kz : ℕ → ℝ := fun i =>
      ((rowDaGet rowBoundsP i + divCeilN (getPacked96 numRP i) 12000000000000 +
        divCeilN (sumRangeN 118 (fun u =>
          absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 + 100 : ℕ) : ℝ) /
        1000000
    (∀ i < 118, bTotOkGet bTotP i = true) ∧
    (∀ qk < 708, ∀ ql < 708,
      bloReal c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql ≤
        bhiReal c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql ∧
      |bloReal c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql| ≤ 1000 ∧
      |bhiReal c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql| ≤ 1000) ∧
    (∀ i < 118,
      (∑ j ∈ Finset.range 118,
        (dF_da_absReal c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j +
          |Eq_mat i j| * A_hi j) * z j) +
      (∑ u ∈ Finset.range 118, |R_mat i u| *
        (∑ j ∈ Finset.range 118,
          (dF_m1Real c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP u j +
            A_rad u * |F_mid u j| * A_hi j) * z j)) + 1 / 10000 ≤ Kz i) ∧
    (∀ i < 118, Kz i ≤ (80 / 100 : ℝ) * z i) ∧
    (∀ i < 118, b_tot i + Kz i ≤ z i) ∧
    (∀ i < 118, z i ≤
      ((c.eta_num : ℝ) / 1000 - 1 / 1000) *
        ((c.c0_num : ℝ) / 1000 +
          (1 - 5 * ((c.c0_num : ℝ) / 1000)) * (((72 + 6 * (i : ℝ)) / 1200) / ((c.tR_num : ℝ) / 6400)))) := by
  intro aLoSP aHiSP aHiZP numRP bTotP rowBoundsP F_mid R_mat A_mid A_rad A_hi Eq_mat z b_tot Kz
  have hrow_all := checkSuperKzZLe_extract (numRP := numRP) (bTotP := bTotP) (rowBoundsP := rowBoundsP) hok
  have hrb_sound : ∀ i < 118,
      (∀ sk < 6, ∀ ql < 708,
        OFF_12 - 1000000000000000 ≤ bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ∧
        bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ≤
          bhiScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ∧
        bhiScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT (6 * i + sk) ql ≤ OFF_12 + 1000000000000000) ∧
      (∑ j ∈ Finset.range 118,
        dF_da_absReal c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j ≤
        (rowDaGet rowBoundsP i : ℝ) / 1000000) ∧
      (∑ j ∈ Finset.range 118,
        (dF_m1Real c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j +
          A_rad i * |F_mid i j| * A_hi j) * z j ≤
        (rowGGet rowBoundsP i : ℝ) / 1000000000) := fun i hi =>
    mkRowBoundsP_sound (tL := c.tL_num) (tR := c.tR_num) (z_packed := c.z_packed)
      (FRowT := FRowT) (h34LoColT := h34LoColT) (h34HiColT := h34HiColT)
      (aLoP := aLoP) (aHiP := aHiP) (pInfoP := pInfoP) (btP := btP)
      ht hF haLo_le haHi_le ha_le hz_le hh34 hbt hPI hi (hrow_all i hi).1
  have hnumR : ∀ i < 118, ∑ j ∈ Finset.range 118, |Eq_mat i j| * A_hi j * z j ≤
      (divCeilN (getPacked96 numRP i) 12000000000000 : ℝ) / 1000000 :=
    numRP_spec hF hR haLo_le haHi_le hz_le
  clear hok
  clear_value rowBoundsP numRP bTotP
  refine ⟨fun i hi => (hrow_all i hi).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `bloReal ≤ bhiReal` and `|bloReal| ≤ 1000`, `|bhiReal| ≤ 1000`
    intro qk hqk ql hql
    have hi : qk / 6 < 118 := by omega
    have hsk : qk % 6 < 6 := by omega
    have hqeq : 6 * (qk / 6) + qk % 6 = qk := by omega
    have hb := (hrb_sound (qk / 6) hi).1 (qk % 6) hsk ql hql
    rw [hqeq] at hb
    rcases hb with ⟨h1, h2, h3⟩
    have h1R : (OFF_12 : ℝ) - 1000000000000000 ≤
        (bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) := by
      have : (OFF_12 - 1000000000000000 : ℕ) ≤
          bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql := h1
      have hsub : ((OFF_12 - 1000000000000000 : ℕ) : ℝ) = (OFF_12 : ℝ) - 1000000000000000 := by
        rw [Nat.cast_sub (by unfold OFF_12; norm_num)]; norm_num
      have hcast : ((OFF_12 - 1000000000000000 : ℕ) : ℝ) ≤
          (bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) := by
        exact_mod_cast this
      linarith
    have h2R : (bloScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) ≤
        (bhiScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) := by
      exact_mod_cast h2
    have h3R : (bhiScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) ≤
        (OFF_12 : ℝ) + 1000000000000000 := by
      have hcast : (bhiScalar c.tL_num c.tR_num aLoP aHiP pInfoP btP h34LoColT h34HiColT qk ql : ℝ) ≤
          ((OFF_12 + 1000000000000000 : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at hcast; linarith
    unfold bloReal bhiReal
    refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · -- `hKz` bound
    intro i hi
    have hda := (hrb_sound i hi).2.1
    have hnr := hnumR i hi
    have hsplit1 : ∑ j ∈ Finset.range 118,
        (dF_da_absReal c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j +
          |Eq_mat i j| * A_hi j) * z j =
        (∑ j ∈ Finset.range 118,
          dF_da_absReal c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP i j * z j) +
        (∑ j ∈ Finset.range 118, |Eq_mat i j| * A_hi j * z j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hpart2 : ∑ u ∈ Finset.range 118, |R_mat i u| *
        (∑ j ∈ Finset.range 118,
          (dF_m1Real c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP u j +
            A_rad u * |F_mid u j| * A_hi j) * z j) ≤
        ((divCeilN (sumRangeN 118 (fun u =>
          absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 : ℕ) : ℝ) /
          1000000 := by
      have hterm : ∑ u ∈ Finset.range 118, |R_mat i u| *
          (∑ j ∈ Finset.range 118,
            (dF_m1Real c.tL_num c.tR_num FRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP u j +
              A_rad u * |F_mid u j| * A_hi j) * z j) ≤
          ((sumRangeN 118 (fun u =>
            absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u) : ℕ) : ℝ) /
            1000000 / 1000000 := by
        rw [sumRangeN_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_le_sum fun u hu => ?_
        have hu' := Finset.mem_range.mp hu
        have hg := (hrb_sound u hu').2.2
        have hmul := mul_le_mul_of_nonneg_left hg (abs_nonneg (R_mat i u))
        have hReq : |R_mat i u| = (absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 : ℝ) / 1000 := by
          dsimp only [R_mat]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
            show (50000 : ℝ) = ((50000 : ℕ) : ℝ) by norm_num, ← absDiffN_real]
        rw [hReq] at hmul ⊢
        exact le_trans hmul (le_of_eq (by rw [Nat.cast_mul]; ring))
      have hcl := div_le_div_of_nonneg_right
        (le_divCeilN (sumRangeN 118 (fun u =>
          absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u))
          (by norm_num : 0 < 1000000))
        (by norm_num : (0 : ℝ) ≤ 1000000)
      linarith
    dsimp only [Kz]
    rw [hsplit1]
    push_cast
    linarith
  · -- `Kz i ≤ (80 / 100) * z i`
    intro i hi
    have hle : (100 * (rowDaGet rowBoundsP i + divCeilN (getPacked96 numRP i) 12000000000000 +
        divCeilN (sumRangeN 118 (fun u =>
          absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 + 100) : ℕ) ≤
        80 * getPacked20 c.z_packed i := (hrow_all i hi).2.2.1
    have hleR : (100 : ℝ) * ((rowDaGet rowBoundsP i + divCeilN (getPacked96 numRP i) 12000000000000 +
        divCeilN (sumRangeN 118 (fun u =>
          absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 + 100 : ℕ) : ℝ) ≤
        80 * (getPacked20 c.z_packed i : ℝ) := by exact_mod_cast hle
    dsimp only [Kz, z]; linarith
  · -- `b_tot i + Kz i ≤ z i`
    intro i hi
    have hle := (hrow_all i hi).2.2.2.1
    have hleR : (bTotValGet bTotP i : ℝ) +
        ((rowDaGet rowBoundsP i + divCeilN (getPacked96 numRP i) 12000000000000 +
          divCeilN (sumRangeN 118 (fun u =>
            absDiffN (getPacked18 (BTree.get 7 RRowT i) u) 50000 * rowGGet rowBoundsP u)) 1000000 + 100 : ℕ) : ℝ) ≤
        (getPacked20 c.z_packed i : ℝ) := by exact_mod_cast hle
    dsimp only [b_tot, Kz, z]; linarith
  · -- `z i ≤ (η - 1/1000) * (c0 + (1 - 5*c0) * ...)`
    intro i hi
    have hle := (hrow_all i hi).2.2.2.2
    have htR_pos : (0 : ℝ) < (c.tR_num : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleR : ((getPacked20 c.z_packed i * 1200 * c.tR_num : ℕ) : ℝ) ≤
        (((c.eta_num - 1) * (c.c0_num * 1200 * c.tR_num + (1000 - 5 * c.c0_num) * (72 + 6 * i) * 6400) : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ c.eta_num),
      Nat.cast_sub hc0] at hleR
    push_cast at hleR
    have hden_pos : (0 : ℝ) < 1000000 * 1200 * (c.tR_num : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hleR hden_pos.le
    have hlhs : (getPacked20 c.z_packed i : ℝ) * 1200 * (c.tR_num : ℝ) / (1000000 * 1200 * (c.tR_num : ℝ)) = z i := by
      dsimp only [z]; field_simp [htR_pos.ne']
    have hrhs : ((c.eta_num : ℝ) - 1) * ((c.c0_num : ℝ) * 1200 * (c.tR_num : ℝ) +
          (1000 - 5 * (c.c0_num : ℝ)) * (72 + 6 * (i : ℝ)) * 6400) / (1000000 * 1200 * (c.tR_num : ℝ)) =
        ((c.eta_num : ℝ) / 1000 - 1 / 1000) *
          ((c.c0_num : ℝ) / 1000 +
            (1 - 5 * ((c.c0_num : ℝ) / 1000)) * (((72 + 6 * (i : ℝ)) / 1200) / ((c.tR_num : ℝ) / 6400))) := by
      field_simp [htR_pos.ne']; ring
    linarith

private lemma checkExpCap_eq (tL al_nat aHiP : ℕ) :
    checkExpCap tL al_nat aHiP =
      Nat.ble (39 * computeCW0 tL al_nat (computeMAllFin al_nat aHiP).1 (computeMAllFin al_nat aHiP).2) 380000000000 := by
  unfold checkExpCap
  generalize computeMAllFin al_nat aHiP = p
  rcases p with ⟨a, b⟩
  rfl

lemma checkExpCap_sound {tL al_nat aHiP : ℕ}
    (hal : al_nat ≤ 16)
    (hok : checkExpCap tL al_nat aHiP = true) :
    let mAll := (computeMAllFin al_nat aHiP).1
    let mFin := (computeMAllFin al_nat aHiP).2
    let cw0 := computeCW0 tL al_nat mAll mFin
    let M_all : ℝ := (mAll : ℝ) / 1000000
    let M_fin : ℝ := (mFin : ℝ) / 1000000
    let C_w0 : ℝ := (cw0 : ℝ) / 1000000
    let α : ℝ := (al_nat : ℝ)
    let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
    0 ≤ M_all ∧
    (∀ q < 708, a_hi q * (1 / (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 ≤ M_all) ∧
    (∀ q, 228 ≤ q → q < 708 →
      a_hi q * (1 / (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 ≤ M_fin) ∧
    (∀ m ∈ Finset.Icc (1 : ℕ) 4,
      (1 / ((m.factorial : ℕ) : ℝ)) *
        (1 / (1 + α * ((tL : ℝ) / 6400) / 1024) ^ 1024) * M_all ^ m * M_fin ≤ C_w0) ∧
    0 ≤ C_w0 ∧
    (39 / 20 : ℝ) * C_w0 ≤ 19000 := by
  intro mAll mFin cw0 M_all M_fin C_w0 α a_hi
  -- Prove `computeMAllFin` fold invariant.
  let vOf : ℕ → ℕ := fun q =>
    divCeilN (getPacked20 aHiP q * pow1024Ceil 1228800 (1228800 - al_nat * (73 + q))) 10000000
  have hfold : (∀ q < 708, vOf q ≤ mAll) ∧ (∀ q < 708, 228 ≤ q → vOf q ≤ mFin) := by
    change (fun (p : ℕ × ℕ) => (∀ q < 708, vOf q ≤ p.1) ∧ (∀ q < 708, 228 ≤ q → vOf q ≤ p.2))
      (computeMAllFin al_nat aHiP)
    delta computeMAllFin
    refine foldRange_ind 708 (0, 0) _
      (fun k p => (∀ q < k, vOf q ≤ p.1) ∧ (∀ q < k, 228 ≤ q → vOf q ≤ p.2))
      ⟨fun _ h => by omega, fun _ h _ => by omega⟩
      (fun k p _ ih => ?_)
    rcases p with ⟨p1, p2⟩
    dsimp only at ih ⊢
    refine ⟨fun q hq => ?_, fun q hq h228 => ?_⟩
    · rw [maxN_eq]
      by_cases hlt : q < k
      · exact le_trans (ih.1 q hlt) (le_max_left _ _)
      · have heq : q = k := by omega
        subst heq; exact le_max_right _ _
    · by_cases hlt : q < k
      · cases hb : Nat.ble 228 k
        · exact ih.2 q hlt h228
        · dsimp only; rw [maxN_eq]; exact le_trans (ih.2 q hlt h228) (le_max_left _ _)
      · have heq : q = k := by omega
        subst heq
        rw [Nat.ble_eq.mpr h228]; dsimp only; rw [maxN_eq]
        exact le_max_right _ _
  have hv_bound : ∀ q < 708,
      a_hi q * (1 / (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 ≤ (vOf q : ℝ) / 1000000 := by
    intro q hq
    have hden_pos_nat : 0 < 1228800 - al_nat * (73 + q) := by
      have : al_nat * (73 + q) ≤ 16 * 780 := Nat.mul_le_mul hal (by omega)
      omega
    have hpow := pow1024Ceil_sound 1228800 hden_pos_nat
    have hden_eq : ((1228800 - al_nat * (73 + q) : ℕ) : ℝ) = 1228800 - α * (73 + (q : ℝ)) := by
      rw [Nat.cast_sub (by have : al_nat * (73 + q) ≤ 16 * 780 := Nat.mul_le_mul hal (by omega); omega)]
      dsimp only [α]; push_cast; ring
    have hden_posR : (0 : ℝ) < 1228800 - α * (73 + (q : ℝ)) := by
      rw [← hden_eq]; exact Nat.cast_pos.mpr hden_pos_nat
    have hbase : 1 / (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024) =
        (1228800 : ℝ) / ((1228800 - al_nat * (73 + q) : ℕ) : ℝ) := by
      rw [hden_eq]
      have hne : (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024) ≠ 0 := by linarith
      rw [div_eq_div_iff hne hden_posR.ne']; ring
    rw [hbase]
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show (0 : ℝ) ≤ a_hi q from div_nonneg (Nat.cast_nonneg _) (by norm_num))
    have hcl := div_le_div_of_nonneg_right
      (le_divCeilN (getPacked20 aHiP q * pow1024Ceil 1228800 (1228800 - al_nat * (73 + q))) (by norm_num : 0 < 10000000))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hstep : a_hi q * ((pow1024Ceil 1228800 (1228800 - al_nat * (73 + q)) : ℝ) / 1000000000) =
        ((getPacked20 aHiP q * pow1024Ceil 1228800 (1228800 - al_nat * (73 + q)) : ℕ) : ℝ) / 10000000 / 1000000 := by
      dsimp only [a_hi]; rw [Nat.cast_mul]; ring
    exact le_trans hmul (by rw [hstep]; exact hcl)
  have hM_all_nn : 0 ≤ M_all := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hM_fin_nn : 0 ≤ M_fin := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hC_w0_nn : 0 ≤ C_w0 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  -- Bound `M_all ^ m` for `m = 1, 2, 3, 4`.
  set g_tL := pow1024Ceil 6553600 (6553600 + al_nat * tL)
  let mp1 := mAll
  set mp2 := divCeilN (mp1 * mAll) 1000000
  set mp3 := divCeilN (mp2 * mAll) 1000000
  set mp4 := divCeilN (mp3 * mAll) 1000000
  have hmp1 : M_all ^ 1 ≤ (mp1 : ℝ) / 1000000 := by rw [pow_one]
  have hmp_step : ∀ (k : ℕ) (mp : ℕ), M_all ^ k ≤ (mp : ℝ) / 1000000 →
      M_all ^ (k + 1) ≤ ((divCeilN (mp * mAll) 1000000 : ℕ) : ℝ) / 1000000 := by
    intro k mp hk
    have hmul : M_all ^ (k + 1) ≤ ((mp : ℝ) / 1000000) * M_all := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hk hM_all_nn
    have hcl := div_le_div_of_nonneg_right
      (le_divCeilN (mp * mAll) (by norm_num : 0 < 1000000)) (by norm_num : (0 : ℝ) ≤ 1000000)
    have hstep : ((mp : ℝ) / 1000000) * M_all = ((mp * mAll : ℕ) : ℝ) / 1000000 / 1000000 := by
      dsimp only [M_all]; rw [Nat.cast_mul]; generalize (mAll : ℝ) = x; ring
    exact le_trans hmul (by rw [hstep]; exact hcl)
  have hmp2 : M_all ^ 2 ≤ (mp2 : ℝ) / 1000000 := hmp_step 1 mp1 hmp1
  have hmp3 : M_all ^ 3 ≤ (mp3 : ℝ) / 1000000 := hmp_step 2 mp2 hmp2
  have hmp4 : M_all ^ 4 ≤ (mp4 : ℝ) / 1000000 := hmp_step 3 mp3 hmp3
  have hg_tL : 1 / (1 + α * ((tL : ℝ) / 6400) / 1024) ^ 1024 ≤ (g_tL : ℝ) / 1000000000 := by
    have hpow := pow1024Ceil_sound 6553600 (den := 6553600 + al_nat * tL) (by omega)
    have hden_pos : (0 : ℝ) < 6553600 + α * (tL : ℝ) :=
      add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hrew : 1 / (1 + α * ((tL : ℝ) / 6400) / 1024) ^ 1024 =
        ((6553600 : ℝ) / ((6553600 + al_nat * tL : ℕ) : ℝ)) ^ 1024 := by
      rw [← one_div_pow]
      refine congrArg (· ^ 1024) ?_
      have hne : (1 + α * ((tL : ℝ) / 6400) / 1024) ≠ 0 := by linarith
      dsimp only [α]; push_cast; field_simp [hne, hden_pos.ne']; ring
    rw [hrew]; exact hpow
  have hcw0_ge : ∀ (m fac mp : ℕ), 0 < fac → M_all ^ m ≤ (mp : ℝ) / 1000000 →
      divCeilN (g_tL * mp * mFin) (fac * 1000000000000000) ≤ cw0 →
      (1 / (fac : ℝ)) * (1 / (1 + α * ((tL : ℝ) / 6400) / 1024) ^ 1024) * M_all ^ m * M_fin ≤ C_w0 := by
    intro m fac mp hfac hmp hle
    have hfacR : (0 : ℝ) < (fac : ℝ) := Nat.cast_pos.mpr hfac
    have h1 : (1 / (fac : ℝ)) * (1 / (1 + α * ((tL : ℝ) / 6400) / 1024) ^ 1024) * M_all ^ m * M_fin ≤
        (1 / (fac : ℝ)) * ((g_tL : ℝ) / 1000000000) * ((mp : ℝ) / 1000000) * M_fin := by
      have ha := mul_le_mul_of_nonneg_left hg_tL (div_nonneg zero_le_one hfacR.le)
      have hb := mul_le_mul ha hmp (pow_nonneg hM_all_nn m)
        (mul_nonneg (div_nonneg zero_le_one hfacR.le) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
      exact mul_le_mul_of_nonneg_right hb hM_fin_nn
    have hcl := div_le_div_of_nonneg_right
      (le_divCeilN (g_tL * mp * mFin) (Nat.mul_pos hfac (by norm_num : 0 < 1000000000000000)))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hcwR : ((divCeilN (g_tL * mp * mFin) (fac * 1000000000000000) : ℕ) : ℝ) / 1000000 ≤ C_w0 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
    have heq : (1 / (fac : ℝ)) * ((g_tL : ℝ) / 1000000000) * ((mp : ℝ) / 1000000) * M_fin =
        ((g_tL * mp * mFin : ℕ) : ℝ) / ((fac * 1000000000000000 : ℕ) : ℝ) / 1000000 := by
      dsimp only [M_fin]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      generalize (g_tL : ℝ) = xg; generalize (mFin : ℝ) = xf
      push_cast; field_simp [hfacR.ne']; ring
    exact le_trans h1 (by rw [heq]; exact le_trans hcl hcwR)
  have hcw0_def : cw0 = max (max (divCeilN (g_tL * mp1 * mFin) 1000000000000000)
      (divCeilN (g_tL * mp2 * mFin) 2000000000000000))
    (max (divCeilN (g_tL * mp3 * mFin) 6000000000000000)
      (divCeilN (g_tL * mp4 * mFin) 24000000000000000)) := by
    dsimp only [cw0, computeCW0]; simp only [maxN_eq]; rfl
  refine ⟨hM_all_nn, ?_, ?_, ?_, hC_w0_nn, ?_⟩
  · intro q hq
    refine le_trans (hv_bound q hq) ?_
    dsimp only [M_all]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfold.1 q hq) (by norm_num)
  · intro q h228 hq
    refine le_trans (hv_bound q hq) ?_
    dsimp only [M_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfold.2 q hq h228) (by norm_num)
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm4⟩
    interval_cases m
    · exact hcw0_ge 1 1 mp1 (by omega) hmp1 (by rw [show 1 * 1000000000000000 = 1000000000000000 by norm_num, hcw0_def]; exact le_trans (le_max_left _ _) (le_max_left _ _))
    · exact hcw0_ge 2 2 mp2 (by omega) hmp2 (by rw [show 2 * 1000000000000000 = 2000000000000000 by norm_num, hcw0_def]; exact le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hcw0_ge 3 6 mp3 (by omega) hmp3 (by rw [show 6 * 1000000000000000 = 6000000000000000 by norm_num, hcw0_def]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hcw0_ge 4 24 mp4 (by omega) hmp4 (by rw [show 24 * 1000000000000000 = 24000000000000000 by norm_num, hcw0_def]; exact le_trans (le_max_right _ _) (le_max_right _ _))
  · rw [checkExpCap_eq] at hok
    have hble : 39 * cw0 ≤ 380000000000 := Nat.ble_eq.mp hok
    have hleR : (39 : ℝ) * (cw0 : ℝ) ≤ 380000000000 := by exact_mod_cast hble
    dsimp only [C_w0]; linarith

end Erdos390Stage4ShellsCertCheck
