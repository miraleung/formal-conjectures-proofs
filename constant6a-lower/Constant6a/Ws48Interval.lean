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

public import Constant6a.Ws48Defs
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Verified Fixed-Point Interval Arithmetic and Finite Certificates for WS48

Implements sound fixed-point `Int` interval arithmetic at scale `S = 2^40 = 1099511627776`
and verifies all finite numerical certificates needed for the union-closed sets lower bound
`0.38272 < C6a` via pure Lean 4 kernel reduction (`decide +kernel`).
-/

@[expose] public section

namespace Ws48

/-! ### 1. Scale, floor/ceil division, and interval representation -/

/-- Fixed-point scale `S = 2^40`. -/
def S : Int := 1099511627776

lemma S_pos_int : (0 : Int) < S := by decide

lemma S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

/-- Real value represented by a fixed-point integer `n` at scale `S`. -/
noncomputable def evalInt (n : Int) : ℝ := (n : ℝ) / (S : ℝ)

/-- Closed fixed-point interval `[lo / S, hi / S]`. -/
structure Iv where
  lo : Int
  hi : Int
deriving DecidableEq, Repr

/-- Membership of a real number `x` in a fixed-point interval `I`. -/
def Iv.Mem (I : Iv) (x : ℝ) : Prop :=
  evalInt I.lo ≤ x ∧ x ≤ evalInt I.hi

/-- Exact floor division for positive divisor `b` using Euclidean division `Int.ediv`. -/
def divFloor (a b : Int) : Int := Int.ediv a b

/-- Exact ceiling division for positive divisor `b`. -/
def divCeil (a b : Int) : Int := -(Int.ediv (-a) b)

lemma divFloor_mul_le {a b : Int} (hb : 0 < b) : divFloor a b * b ≤ a := by
  unfold divFloor
  have h1 : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
  have h3 : a.ediv b * b = b * a.ediv b := Int.mul_comm _ _
  omega

lemma le_divCeil_mul {a b : Int} (hb : 0 < b) : a ≤ divCeil a b * b := by
  unfold divCeil
  have h := divFloor_mul_le (a := -a) hb
  unfold divFloor at h
  linarith

lemma divFloor_le_div {a b : Int} (hb : 0 < b) :
    (divFloor a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast divFloor_mul_le hb

lemma div_le_divCeil {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  exact_mod_cast le_divCeil_mul hb

lemma divFloor_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ divFloor a b :=
  Int.ediv_nonneg ha (le_of_lt hb)

lemma evalInt_add (a b : Int) : evalInt (a + b) = evalInt a + evalInt b := by
  unfold evalInt; push_cast; ring

lemma evalInt_sub (a b : Int) : evalInt (a - b) = evalInt a - evalInt b := by
  unfold evalInt; push_cast; ring

lemma evalInt_neg (a : Int) : evalInt (-a) = -evalInt a := by
  unfold evalInt; push_cast; ring

lemma evalInt_mul_int (k a : Int) : evalInt (k * a) = (k : ℝ) * evalInt a := by
  unfold evalInt; push_cast; ring

lemma evalInt_zero : evalInt 0 = 0 := by
  unfold evalInt; simp

lemma evalInt_S : evalInt S = 1 := by
  unfold evalInt
  exact div_self (ne_of_gt S_pos)

lemma evalInt_mono {a b : Int} (h : a ≤ b) : evalInt a ≤ evalInt b := by
  unfold evalInt
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) (le_of_lt S_pos)

lemma evalInt_strictMono {a b : Int} (h : a < b) : evalInt a < evalInt b := by
  unfold evalInt
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) S_pos

lemma evalInt_divFloor_S (p : Int) :
    evalInt (divFloor p S) ≤ (p : ℝ) / ((S : ℝ) * (S : ℝ)) := by
  unfold evalInt
  have h := divFloor_le_div (a := p) S_pos_int
  have hS := S_pos
  calc (divFloor p S : ℝ) / (S : ℝ)
      ≤ ((p : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hS)
    _ = (p : ℝ) / ((S : ℝ) * (S : ℝ)) := by rw [div_div]

lemma div_S_le_evalInt_divCeil (p : Int) :
    (p : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ evalInt (divCeil p S) := by
  unfold evalInt
  have h := div_le_divCeil (a := p) S_pos_int
  have hS := S_pos
  calc (p : ℝ) / ((S : ℝ) * (S : ℝ))
      = ((p : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [div_div]
    _ ≤ (divCeil p S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hS)

lemma evalInt_divFloor_mul (a b : Int) :
    evalInt (divFloor (a * b) S) ≤ evalInt a * evalInt b := by
  calc evalInt (divFloor (a * b) S)
      ≤ ((a * b : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) := evalInt_divFloor_S (a * b)
    _ = evalInt a * evalInt b := by unfold evalInt; push_cast; ring

lemma mul_le_evalInt_divCeil (a b : Int) :
    evalInt a * evalInt b ≤ evalInt (divCeil (a * b) S) := by
  calc evalInt a * evalInt b
      = ((a * b : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) := by unfold evalInt; push_cast; ring
    _ ≤ evalInt (divCeil (a * b) S) := div_S_le_evalInt_divCeil (a * b)

lemma evalInt_divFloor_pos (a b : Int) (hb : 0 < b) :
    evalInt (divFloor a b) ≤ evalInt a / (b : ℝ) := by
  unfold evalInt
  have h := divFloor_le_div (a := a) hb
  have hS := S_pos
  calc (divFloor a b : ℝ) / (S : ℝ)
      ≤ ((a : ℝ) / (b : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hS)
    _ = ((a : ℝ) / (S : ℝ)) / (b : ℝ) := by ring

lemma evalInt_div_le_divCeil_pos (a b : Int) (hb : 0 < b) :
    evalInt a / (b : ℝ) ≤ evalInt (divCeil a b) := by
  unfold evalInt
  have h := div_le_divCeil (a := a) hb
  have hS := S_pos
  calc ((a : ℝ) / (S : ℝ)) / (b : ℝ)
      = ((a : ℝ) / (b : ℝ)) / (S : ℝ) := by ring
    _ ≤ (divCeil a b : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hS)

/-! ### 2. Sound elementary interval operations -/

def ivPoint (n : Int) : Iv := ⟨n, n⟩

def ivOne : Iv := ⟨S, S⟩

def ivConst (num den : Int) : Iv :=
  ⟨divFloor (num * S) den, divCeil (num * S) den⟩

def ivAdd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩

def ivSub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩

def ivNeg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

def ivMulInt (k : Int) (a : Iv) : Iv :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨divFloor (min (min p1 p2) (min p3 p4)) S, divCeil (max (max p1 p2) (max p3 p4)) S⟩

def ivInvPos (a : Iv) : Option Iv :=
  if 0 < a.lo && a.lo ≤ a.hi then
    some ⟨divFloor (S * S) a.hi, divCeil (S * S) a.lo⟩
  else none

def ivDivPos (a b : Iv) : Option Iv :=
  (ivInvPos b).map (ivMul a)

lemma ivPoint_mem (n : Int) : (ivPoint n).Mem (evalInt n) :=
  ⟨le_rfl, le_rfl⟩

lemma ivOne_mem : ivOne.Mem 1 := by
  simp [Iv.Mem, ivOne, evalInt_S]

lemma ivConst_mem {num den : Int} (hd : 0 < den) :
    (ivConst num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hS : (S : ℝ) ≠ 0 := ne_of_gt S_pos
  have hd' : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hd
  constructor
  · unfold ivConst evalInt
    have h := divFloor_le_div (a := num * S) hd
    calc (divFloor (num * S) den : ℝ) / (S : ℝ)
        ≤ (((num * S : Int) : ℝ) / (den : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right h (le_of_lt S_pos)
      _ = (num : ℝ) / (den : ℝ) := by push_cast; field_simp
  · unfold ivConst evalInt
    have h := div_le_divCeil (a := num * S) hd
    calc (num : ℝ) / (den : ℝ)
        = (((num * S : Int) : ℝ) / (den : ℝ)) / (S : ℝ) := by push_cast; field_simp
      _ ≤ (divCeil (num * S) den : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right h (le_of_lt S_pos)

lemma ivAdd_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivAdd a b).Mem (x + y) := by
  constructor <;> simp only [ivAdd, evalInt_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma ivSub_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivSub a b).Mem (x - y) := by
  constructor <;> simp only [ivSub, evalInt_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma ivNeg_mem {a : Iv} {x : ℝ} (hx : a.Mem x) :
    (ivNeg a).Mem (-x) := by
  constructor <;> simp only [ivNeg, evalInt_neg] <;> linarith [hx.1, hx.2]

lemma ivMulInt_mem (k : Int) {a : Iv} {x : ℝ} (hx : a.Mem x) :
    (ivMulInt k a).Mem ((k : ℝ) * x) := by
  unfold ivMulInt
  split_ifs with hk
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    constructor <;> simp only [evalInt_mul_int] <;> nlinarith [hx.1, hx.2]
  · have hk' : (k : ℝ) ≤ 0 := by
      have : k ≤ 0 := by omega
      exact_mod_cast this
    constructor <;> simp only [evalInt_mul_int] <;> nlinarith [hx.1, hx.2]

lemma min4_le_mul {u1 u2 v1 v2 u v : ℝ} (hu1 : u1 ≤ u) (hu2 : u ≤ u2)
    (hv1 : v1 ≤ v) (hv2 : v ≤ v2) :
    min (min (u1 * v1) (u1 * v2)) (min (u2 * v1) (u2 * v2)) ≤ u * v := by
  rcases le_or_gt 0 v with hv | hv
  · rcases le_or_gt 0 u1 with hu | hu
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by nlinarith))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by nlinarith))
  · rcases le_or_gt 0 u2 with hu | hu
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith))

lemma mul_le_max4 {u1 u2 v1 v2 u v : ℝ} (hu1 : u1 ≤ u) (hu2 : u ≤ u2)
    (hv1 : v1 ≤ v) (hv2 : v ≤ v2) :
    u * v ≤ max (max (u1 * v1) (u1 * v2)) (max (u2 * v1) (u2 * v2)) := by
  rcases le_or_gt 0 v with hv | hv
  · rcases le_or_gt 0 u2 with hu | hu
    · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
  · rcases le_or_gt 0 u1 with hu | hu
    · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma ivMul_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivMul a b).Mem (x * y) := by
  have hSS : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos S_pos S_pos
  constructor
  · dsimp only [ivMul]
    set m := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
    have hfl := evalInt_divFloor_S m
    have hmin := min4_le_mul hx.1 hx.2 hy.1 hy.2
    have hmle : (m : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
        min (min (evalInt a.lo * evalInt b.lo) (evalInt a.lo * evalInt b.hi))
            (min (evalInt a.hi * evalInt b.lo) (evalInt a.hi * evalInt b.hi)) := by
      have step : ∀ p q : Int, m ≤ p * q → (m : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ evalInt p * evalInt q := by
        intro p q hpq
        calc (m : ℝ) / ((S : ℝ) * (S : ℝ))
            ≤ ((p * q : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) :=
              div_le_div_of_nonneg_right (Int.cast_le.mpr hpq) (le_of_lt hSS)
          _ = evalInt p * evalInt q := by unfold evalInt; push_cast; ring
      exact le_min
        (le_min (step _ _ (le_trans (min_le_left _ _) (min_le_left _ _)))
                (step _ _ (le_trans (min_le_left _ _) (min_le_right _ _))))
        (le_min (step _ _ (le_trans (min_le_right _ _) (min_le_left _ _)))
                (step _ _ (le_trans (min_le_right _ _) (min_le_right _ _))))
    linarith
  · dsimp only [ivMul]
    set M := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
    have hce := div_S_le_evalInt_divCeil M
    have hmax := mul_le_max4 hx.1 hx.2 hy.1 hy.2
    have hMge :
        max (max (evalInt a.lo * evalInt b.lo) (evalInt a.lo * evalInt b.hi))
            (max (evalInt a.hi * evalInt b.lo) (evalInt a.hi * evalInt b.hi)) ≤
        (M : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      have step : ∀ p q : Int, p * q ≤ M → evalInt p * evalInt q ≤ (M : ℝ) / ((S : ℝ) * (S : ℝ)) := by
        intro p q hpq
        calc evalInt p * evalInt q
            = ((p * q : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) := by unfold evalInt; push_cast; ring
          _ ≤ (M : ℝ) / ((S : ℝ) * (S : ℝ)) :=
              div_le_div_of_nonneg_right (Int.cast_le.mpr hpq) (le_of_lt hSS)
      exact max_le
        (max_le (step _ _ (le_trans (le_max_left _ _) (le_max_left _ _)))
                (step _ _ (le_trans (le_max_right _ _) (le_max_left _ _))))
        (max_le (step _ _ (le_trans (le_max_left _ _) (le_max_right _ _)))
                (step _ _ (le_trans (le_max_right _ _) (le_max_right _ _))))
    linarith

lemma ivInvPos_mem {a r : Iv} {x : ℝ} (hx : a.Mem x) (h : ivInvPos a = some r) :
    r.Mem (1 / x) := by
  unfold ivInvPos at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hloPos, hloHi⟩
    cases h
    have hhiPos : (0 : Int) < a.hi := lt_of_lt_of_le hloPos hloHi
    have hloR : (0 : ℝ) < evalInt a.lo := by
      simpa [evalInt_zero] using evalInt_strictMono hloPos
    have hxPos : (0 : ℝ) < x := lt_of_lt_of_le hloR hx.1
    have hhiR : (0 : ℝ) < evalInt a.hi := lt_of_lt_of_le hxPos hx.2
    have hS := S_pos
    constructor
    · calc evalInt (divFloor (S * S) a.hi)
          ≤ (((S * S : Int) : ℝ) / (a.hi : ℝ)) / (S : ℝ) := by
            unfold evalInt
            exact div_le_div_of_nonneg_right (divFloor_le_div hhiPos) (le_of_lt hS)
        _ = 1 / evalInt a.hi := by
            unfold evalInt; push_cast
            have h1 : (S : ℝ) ≠ 0 := ne_of_gt hS
            have h2 : (a.hi : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hhiPos)
            field_simp
        _ ≤ 1 / x := one_div_le_one_div_of_le hxPos hx.2
    · calc 1 / x
          ≤ 1 / evalInt a.lo := one_div_le_one_div_of_le hloR hx.1
        _ = (((S * S : Int) : ℝ) / (a.lo : ℝ)) / (S : ℝ) := by
            unfold evalInt; push_cast
            have h1 : (S : ℝ) ≠ 0 := ne_of_gt hS
            have h2 : (a.lo : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hloPos)
            field_simp
        _ ≤ evalInt (divCeil (S * S) a.lo) := by
            unfold evalInt
            exact div_le_div_of_nonneg_right (div_le_divCeil hloPos) (le_of_lt hS)

lemma ivDivPos_mem {a b r : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y)
    (h : ivDivPos a b = some r) : r.Mem (x / y) := by
  unfold ivDivPos at h
  cases hb : ivInvPos b with
  | none => simp [hb] at h
  | some bi =>
    simp [hb] at h
    subst h
    have hbi := ivInvPos_mem hy hb
    have hm := ivMul_mem hx hbi
    simpa [div_eq_mul_inv, one_div] using hm

/-! ### 3. Kernel-reducible integer square root and `ivSqrt` -/

def isqrtGuessAux : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | fuel + 1, n, g =>
    if g == 0 then 0
    else
      let g' := (g + n / g) / 2
      if g' < g then isqrtGuessAux fuel n g' else g

def pow2UpperAux : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | fuel + 1, n, p =>
    if n == 0 then p else pow2UpperAux fuel (n / 4) (p * 2)

def isqrtLo (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let r := isqrtGuessAux 20 n (pow2UpperAux 64 n 1)
    if r * r ≤ n then r else 0

def isqrtHi (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let r := isqrtGuessAux 20 n (pow2UpperAux 64 n 1)
    if n ≤ r * r then r
    else if n ≤ (r + 1) * (r + 1) then r + 1
    else n + 1

def ivSqrt (a : Iv) : Iv :=
  let lo : Int := if a.lo ≤ 0 then 0 else (isqrtLo (a.lo * S).toNat : Int)
  let hi : Int := if a.hi ≤ 0 then 0 else (isqrtHi (a.hi * S).toNat : Int)
  ⟨lo, hi⟩

lemma isqrtLo_sq_le (n : Nat) : isqrtLo n * isqrtLo n ≤ n := by
  unfold isqrtLo
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  · have h1 : (n == 0) = false := beq_false_of_ne hne
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h2
    · exact h2
    · simp

lemma le_isqrtHi_sq (n : Nat) : n ≤ isqrtHi n * isqrtHi n := by
  unfold isqrtHi
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  · have h1 : (n == 0) = false := beq_false_of_ne hne
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h2 h3
    · exact h2
    · exact h3
    · nlinarith

lemma ivSqrt_mem {a : Iv} {x : ℝ} (hx : a.Mem x) :
    (ivSqrt a).Mem (Real.sqrt x) := by
  have hS := S_pos
  constructor
  · dsimp only [ivSqrt]
    split_ifs with hlo
    · rw [evalInt_zero]; exact Real.sqrt_nonneg x
    · have hloPos : (0 : Int) < a.lo := by omega
      have hprod : (0 : Int) ≤ a.lo * S := mul_nonneg (le_of_lt hloPos) (le_of_lt S_pos_int)
      have hsq : ((isqrtLo (a.lo * S).toNat : ℕ) : ℝ) ^ 2 ≤ ((a.lo * S : Int) : ℝ) := by
        have h1 : isqrtLo (a.lo * S).toNat * isqrtLo (a.lo * S).toNat ≤ (a.lo * S).toNat :=
          isqrtLo_sq_le _
        have h2 : ((isqrtLo (a.lo * S).toNat : ℕ) : Int) * (isqrtLo (a.lo * S).toNat : Int) ≤ a.lo * S := by
          have := Int.ofNat_le.mpr h1
          simpa [Int.toNat_of_nonneg hprod] using this
        have h3 : ((isqrtLo (a.lo * S).toNat : ℕ) : ℝ) * (isqrtLo (a.lo * S).toNat : ℝ) ≤ ((a.lo * S : Int) : ℝ) := by
          exact_mod_cast h2
        linarith [sq ((isqrtLo (a.lo * S).toNat : ℕ) : ℝ)]
      apply Real.le_sqrt_of_sq_le
      unfold evalInt
      rw [div_pow, div_le_iff₀ (pow_pos hS 2)]
      have hx' : (a.lo : ℝ) ≤ x * (S : ℝ) := by
        have := hx.1; unfold evalInt at this; rwa [div_le_iff₀ hS] at this
      have hsq' : ((isqrtLo (a.lo * S).toNat : Int) : ℝ) ^ 2 ≤ (a.lo : ℝ) * (S : ℝ) := by
        simpa [Int.cast_mul] using hsq
      nlinarith
  · dsimp only [ivSqrt]
    split_ifs with hhi
    · have hxle : x ≤ 0 := by
        have h1 : evalInt a.hi ≤ evalInt 0 := evalInt_mono hhi
        rw [evalInt_zero] at h1; linarith [hx.2]
      rw [Real.sqrt_eq_zero_of_nonpos hxle, evalInt_zero]
    · have hhiPos : (0 : Int) < a.hi := by omega
      have hprod : (0 : Int) ≤ a.hi * S := mul_nonneg (le_of_lt hhiPos) (le_of_lt S_pos_int)
      have hsq : ((a.hi * S : Int) : ℝ) ≤ ((isqrtHi (a.hi * S).toNat : ℕ) : ℝ) ^ 2 := by
        have h1 : (a.hi * S).toNat ≤ isqrtHi (a.hi * S).toNat * isqrtHi (a.hi * S).toNat :=
          le_isqrtHi_sq _
        have h2 : a.hi * S ≤ ((isqrtHi (a.hi * S).toNat : ℕ) : Int) * (isqrtHi (a.hi * S).toNat : Int) := by
          have := Int.ofNat_le.mpr h1
          simpa [Int.toNat_of_nonneg hprod] using this
        have h3 : ((a.hi * S : Int) : ℝ) ≤ ((isqrtHi (a.hi * S).toNat : ℕ) : ℝ) * (isqrtHi (a.hi * S).toNat : ℝ) := by
          exact_mod_cast h2
        linarith [sq ((isqrtHi (a.hi * S).toNat : ℕ) : ℝ)]
      rw [Real.sqrt_le_iff]
      refine ⟨?_, ?_⟩
      · unfold evalInt
        exact div_nonneg (by positivity) (le_of_lt hS)
      · unfold evalInt
        rw [div_pow, le_div_iff₀ (pow_pos hS 2)]
        have hx' : x * (S : ℝ) ≤ (a.hi : ℝ) := by
          have := hx.2; unfold evalInt at this; rwa [le_div_iff₀ hS] at this
        have hsq' : (a.hi : ℝ) * (S : ℝ) ≤ ((isqrtHi (a.hi * S).toNat : Int) : ℝ) ^ 2 := by
          simpa [Int.cast_mul] using hsq
        nlinarith

/-! ### 4. Verified exponential `ivExpNonneg` and `ivExpNeg` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

lemma fact_eq (n : Nat) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial, ih]

lemma fact_pos_int (n : Nat) : (0 : Int) < (fact n : Int) := by
  rw [fact_eq]
  exact_mod_cast Nat.factorial_pos n

def expPowSumLo : Nat → Int → Int × Int
  | 0, _ => (0, S)
  | n + 1, y =>
    let (s, p) := expPowSumLo n y
    (s + divFloor p (fact n), divFloor (p * y) S)

def expPowSumHi : Nat → Int → Int × Int
  | 0, _ => (0, S)
  | n + 1, y =>
    let (s, p) := expPowSumHi n y
    (s + divCeil p (fact n), divCeil (p * y) S)

lemma expPowSumLo_spec (n : Nat) {y : Int} {x : ℝ} (hy0 : 0 ≤ y) (hyx : evalInt y ≤ x) :
    0 ≤ (expPowSumLo n y).2 ∧
    evalInt (expPowSumLo n y).2 ≤ x ^ n ∧
    evalInt (expPowSumLo n y).1 ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero =>
    simp [expPowSumLo, evalInt_zero, evalInt_S, le_of_lt S_pos_int]
  | succ n ih =>
    rcases ih with ⟨hp0, hpx, hs⟩
    have hyR : (0 : ℝ) ≤ evalInt y := by simpa [evalInt_zero] using evalInt_mono hy0
    have hpR : (0 : ℝ) ≤ evalInt (expPowSumLo n y).2 := by
      simpa [evalInt_zero] using evalInt_mono hp0
    have hfnPos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [expPowSumLo]
      exact divFloor_nonneg (mul_nonneg hp0 hy0) S_pos_int
    · dsimp only [expPowSumLo]
      calc evalInt (divFloor ((expPowSumLo n y).2 * y) S)
          ≤ evalInt (expPowSumLo n y).2 * evalInt y := evalInt_divFloor_mul _ _
        _ ≤ x ^ n * x := mul_le_mul hpx hyx hyR (le_trans hpR hpx)
        _ = x ^ (n + 1) := by rw [pow_succ]
    · dsimp only [expPowSumLo]
      rw [Finset.sum_range_succ, evalInt_add]
      have hterm : evalInt (divFloor (expPowSumLo n y).2 (fact n)) ≤ x ^ n / (n.factorial : ℝ) := by
        calc evalInt (divFloor (expPowSumLo n y).2 (fact n))
            ≤ evalInt (expPowSumLo n y).2 / ((fact n : Int) : ℝ) :=
              evalInt_divFloor_pos _ _ (fact_pos_int n)
          _ = evalInt (expPowSumLo n y).2 / (n.factorial : ℝ) := by rw [fact_eq]; norm_cast
          _ ≤ x ^ n / (n.factorial : ℝ) := div_le_div_of_nonneg_right hpx (le_of_lt hfnPos)
      linarith

lemma expPowSumHi_spec (n : Nat) {y : Int} {x : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ evalInt y) :
    x ^ n ≤ evalInt (expPowSumHi n y).2 ∧
    ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) ≤ evalInt (expPowSumHi n y).1 := by
  induction n with
  | zero =>
    simp [expPowSumHi, evalInt_zero, evalInt_S]
  | succ n ih =>
    rcases ih with ⟨hpx, hs⟩
    have hfnPos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hyR : (0 : ℝ) ≤ evalInt y := le_trans hx0 hxy
    refine ⟨?_, ?_⟩
    · dsimp only [expPowSumHi]
      calc x ^ (n + 1)
          = x ^ n * x := by rw [pow_succ]
        _ ≤ evalInt (expPowSumHi n y).2 * evalInt y :=
            mul_le_mul hpx hxy hx0 (le_trans (pow_nonneg hx0 n) hpx)
        _ ≤ evalInt (divCeil ((expPowSumHi n y).2 * y) S) := mul_le_evalInt_divCeil _ _
    · dsimp only [expPowSumHi]
      rw [Finset.sum_range_succ, evalInt_add]
      have hterm : x ^ n / (n.factorial : ℝ) ≤ evalInt (divCeil (expPowSumHi n y).2 (fact n)) := by
        calc x ^ n / (n.factorial : ℝ)
            ≤ evalInt (expPowSumHi n y).2 / (n.factorial : ℝ) :=
              div_le_div_of_nonneg_right hpx (le_of_lt hfnPos)
          _ = evalInt (expPowSumHi n y).2 / ((fact n : Int) : ℝ) := by rw [fact_eq]; norm_cast
          _ ≤ evalInt (divCeil (expPowSumHi n y).2 (fact n)) :=
              evalInt_div_le_divCeil_pos _ _ (fact_pos_int n)
      linarith

def ivExpSmallNonneg (y : Iv) : Option Iv :=
  if 0 ≤ y.lo && y.lo ≤ y.hi && y.hi ≤ S / 4 then
    let (sLo, _) := expPowSumLo 11 y.lo
    let (sHi, pHi) := expPowSumHi 11 y.hi
    let rem := divCeil (2 * pHi) (fact 11)
    some ⟨sLo, sHi + rem⟩
  else none

lemma ivExpSmallNonneg_mem {y r : Iv} {x : ℝ} (hx : y.Mem x)
    (h : ivExpSmallNonneg y = some r) : r.Mem (Real.exp x) := by
  unfold ivExpSmallNonneg at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hlo0, _⟩, hhi4⟩
    cases h
    have hx0 : 0 ≤ x := by
      have h1 : evalInt 0 ≤ evalInt y.lo := evalInt_mono hlo0
      rw [evalInt_zero] at h1; linarith [hx.1]
    have hx1 : x ≤ 1 := by
      have h1 : evalInt y.hi ≤ evalInt (S / 4) := evalInt_mono hhi4
      have h2 : evalInt (S / 4) ≤ 1 := by unfold evalInt S; norm_num
      linarith [hx.2]
    have hloSpec := expPowSumLo_spec 11 hlo0 hx.1
    have hhiSpec := expPowSumHi_spec 11 hx0 hx.2
    constructor
    · exact le_trans hloSpec.2.2 (Real.sum_le_exp_of_nonneg hx0 11)
    · have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
        (n := 11) (by decide)
      rw [abs_of_nonneg hx0] at hb
      have habs : Real.exp x - ∑ m ∈ Finset.range 11, x ^ m / (m.factorial : ℝ) ≤
          x ^ 11 * ((12 : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) :=
        le_trans (le_abs_self _) (by simpa using hb)
      have hcoeff : (12 : ℝ) / ((Nat.factorial 11 : ℝ) * 11) ≤ 2 / (Nat.factorial 11 : ℝ) := by
        have hfp : (0 : ℝ) < (Nat.factorial 11 : ℝ) := by exact_mod_cast Nat.factorial_pos 11
        rw [div_le_div_iff₀ (by positivity) hfp]
        nlinarith
      have hrem1 : x ^ 11 * ((12 : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) ≤
          evalInt (expPowSumHi 11 y.hi).2 * (2 / (Nat.factorial 11 : ℝ)) := by
        calc x ^ 11 * ((12 : ℝ) / ((Nat.factorial 11 : ℝ) * 11))
            ≤ x ^ 11 * (2 / (Nat.factorial 11 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hx0 11)
          _ ≤ evalInt (expPowSumHi 11 y.hi).2 * (2 / (Nat.factorial 11 : ℝ)) :=
              mul_le_mul_of_nonneg_right hhiSpec.1 (by positivity)
      have hrem2 : evalInt (expPowSumHi 11 y.hi).2 * (2 / (Nat.factorial 11 : ℝ)) ≤
          evalInt (divCeil (2 * (expPowSumHi 11 y.hi).2) (fact 11)) := by
        calc evalInt (expPowSumHi 11 y.hi).2 * (2 / (Nat.factorial 11 : ℝ))
            = evalInt (2 * (expPowSumHi 11 y.hi).2) / ((fact 11 : Int) : ℝ) := by
              rw [evalInt_mul_int, fact_eq]; norm_cast; ring
          _ ≤ evalInt (divCeil (2 * (expPowSumHi 11 y.hi).2) (fact 11)) :=
              evalInt_div_le_divCeil_pos _ _ (fact_pos_int 11)
      change Real.exp x ≤
        evalInt ((expPowSumHi 11 y.hi).1 + divCeil (2 * (expPowSumHi 11 y.hi).2) (fact 11))
      rw [evalInt_add]
      linarith [hhiSpec.2]

def ivExpNonneg : Nat → Iv → Option Iv
  | 0, x => ivExpSmallNonneg x
  | fuel + 1, x =>
    if x.hi ≤ S / 4 then ivExpSmallNonneg x
    else
      let half : Iv := ⟨divFloor x.lo 2, divCeil x.hi 2⟩
      match ivExpNonneg fuel half with
      | none => none
      | some e => some (ivMul e e)

lemma ivExpNonneg_mem (fuel : Nat) {a r : Iv} {x : ℝ} (hx : a.Mem x)
    (h : ivExpNonneg fuel a = some r) : r.Mem (Real.exp x) := by
  induction fuel generalizing a r x with
  | zero => exact ivExpSmallNonneg_mem hx h
  | succ fuel ih =>
    unfold ivExpNonneg at h
    split_ifs at h with hle
    · exact ivExpSmallNonneg_mem hx h
    · cases he : ivExpNonneg fuel ⟨divFloor a.lo 2, divCeil a.hi 2⟩ with
      | none => simp [he] at h
      | some e =>
        simp [he] at h
        subst h
        have hhalf : (⟨divFloor a.lo 2, divCeil a.hi 2⟩ : Iv).Mem (x / 2) := by
          constructor
          · calc evalInt (divFloor a.lo 2)
                ≤ evalInt a.lo / ((2 : Int) : ℝ) := evalInt_divFloor_pos a.lo 2 (by decide)
              _ ≤ x / 2 := by norm_num; linarith [hx.1]
          · calc x / 2
                ≤ evalInt a.hi / ((2 : Int) : ℝ) := by norm_num; linarith [hx.2]
              _ ≤ evalInt (divCeil a.hi 2) := evalInt_div_le_divCeil_pos a.hi 2 (by decide)
        have hm := ivMul_mem (ih hhalf he) (ih hhalf he)
        have hexp : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
          rw [← Real.exp_add]; ring_nf
        rwa [hexp] at hm

def ivExpNeg (x : Iv) : Option Iv :=
  (ivExpNonneg 10 x).bind ivInvPos

lemma ivExpNeg_mem {a r : Iv} {x : ℝ} (hx : a.Mem x) (h : ivExpNeg a = some r) :
    r.Mem (Real.exp (-x)) := by
  unfold ivExpNeg at h
  cases he : ivExpNonneg 10 a with
  | none => simp [he] at h
  | some e =>
    simp [he] at h
    have hi := ivInvPos_mem (ivExpNonneg_mem 10 hx he) h
    simpa [Real.exp_neg, one_div] using hi

/-! ### 5. Verified natural logarithm `ivLogPos` -/

def log2Iv : Iv :=
  ⟨divFloor (6931471803 * S) 10000000000, divCeil (6931471808 * S) 10000000000⟩

lemma log2Iv_mem : log2Iv.Mem (Real.log 2) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hc1 := ivConst_mem (num := 6931471803) (den := 10000000000) (by decide)
  have hc2 := ivConst_mem (num := 6931471808) (den := 10000000000) (by decide)
  constructor
  · have hlo : evalInt log2Iv.lo ≤ (6931471803 : ℝ) / 10000000000 := by
      simpa [log2Iv, ivConst] using hc1.1
    linarith
  · have hhi : (6931471808 : ℝ) / 10000000000 ≤ evalInt log2Iv.hi := by
      simpa [log2Iv, ivConst] using hc2.2
    linarith

lemma geom_sum_even (t : ℝ) (n : Nat) :
    (1 - t ^ 2) * (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) = 2 * (1 - t ^ (2 * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 5) :
    (∑ k ∈ Finset.range 10, (2 * u ^ (2 * k + 1)) / (2 * (k : ℝ) + 1)) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      (∑ k ∈ Finset.range 10, (2 * u ^ (2 * k + 1)) / (2 * (k : ℝ) + 1)) +
        3 * u ^ 21 / 21 := by
  let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range 10, (2 * t ^ (2 * k + 1)) / (2 * (k : ℝ) + 1)
  let L : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t)
  let f : ℝ → ℝ := fun t => L t - P t
  let g : ℝ → ℝ := fun t => 3 * t ^ 21 / 21 - f t
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (∑ k ∈ Finset.range 10, (2 : ℝ) * t ^ (2 * k)) t := by
    intro t
    have hterm : ∀ k ∈ Finset.range 10,
        HasDerivAt (fun x : ℝ => (2 * x ^ (2 * k + 1)) / (2 * (k : ℝ) + 1))
          ((2 : ℝ) * t ^ (2 * k)) t := by
      intro k _
      have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
        simpa using hasDerivAt_pow (2 * k + 1) t
      have h2 := (h1.const_mul 2).div_const (2 * (k : ℝ) + 1)
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      exact h2.congr_deriv (by rw [div_eq_iff hne]; push_cast; ring)
    simpa [P] using HasDerivAt.fun_sum hterm
  have hL_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt L (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p
      simpa using h
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m
      simpa using h
    have hd : HasDerivAt L (1 / (1 + t) - (-1 / (1 - t))) t := hd1.sub hd2
    convert hd using 1
    have h1t2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    rw [div_sub_div _ _ h1p h1m, div_eq_div_iff h1t2 (mul_ne_zero h1p h1m)]
    ring
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt f (2 * t ^ 20 / (1 - t ^ 2)) t := by
    intro t ht
    have hd : HasDerivAt f (2 / (1 - t ^ 2) - ∑ k ∈ Finset.range 10, (2 : ℝ) * t ^ (2 * k)) t :=
      (hL_deriv t ht).sub (hP_deriv t)
    convert hd using 1
    have h1t2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    have hgs := geom_sum_even t 10
    norm_num at hgs
    have hgs' : (∑ k ∈ Finset.range 10, (2 : ℝ) * t ^ (2 * k)) =
        2 * (1 - t ^ 20) / (1 - t ^ 2) := by
      rw [eq_div_iff h1t2]
      linarith [hgs]
    rw [hgs', ← sub_div]
    congr 1
    ring
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt g (3 * t ^ 20 - 2 * t ^ 20 / (1 - t ^ 2)) t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℝ => 3 * x ^ 21 / 21) (3 * t ^ 20) t := by
      have h := ((hasDerivAt_pow 21 t).const_mul 3).div_const 21
      exact h.congr_deriv (by norm_num; ring)
    exact hpow.sub (hf_deriv t ht)
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 5)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hf_deriv t ht').deriv]
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      positivity
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 5)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hbound : 2 / (1 - t ^ 2) ≤ 3 := by
        rw [div_le_iff₀ h1t2]
        nlinarith [ht'.1, ht'.2]
      have htp : 0 ≤ t ^ 20 := by positivity
      have : 2 * t ^ 20 / (1 - t ^ 2) = t ^ 20 * (2 / (1 - t ^ 2)) := by ring
      rw [this]
      nlinarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨le_rfl, by norm_num⟩
  have humem : u ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hu0, hu1⟩
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = L u :=
    Real.log_div (by linarith) (by linarith)
  have hf0 : f 0 = 0 := by simp [f, L, P]
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hfu : 0 ≤ f u := by simpa [hf0] using hf_mono h0mem humem hu0
  have hgu : 0 ≤ g u := by simpa [hg0] using hg_mono h0mem humem hu0
  rw [hlog_eq]
  constructor <;> dsimp only [f, g, P] at hfu hgu ⊢ <;> linarith

def scalePow2 : Nat → Int → Int → Int → Int × Int × Int
  | 0, p, q, m => (p, q, m)
  | fuel + 1, p, q, m =>
    if 3 * p < 2 * q then scalePow2 fuel (2 * p) q (m - 1)
    else if 4 * q < 3 * p then scalePow2 fuel p (2 * q) (m + 1)
    else (p, q, m)

lemma scalePow2_spec (fuel : Nat) (p q m : Int) (hp : 0 < p) (hq : 0 < q) :
    let r := scalePow2 fuel p q m
    0 < r.1 ∧ 0 < r.2.1 ∧
    ((r.1 : ℝ) / (r.2.1 : ℝ)) * (2 : ℝ) ^ r.2.2 = ((p : ℝ) / (q : ℝ)) * (2 : ℝ) ^ m := by
  induction fuel generalizing p q m with
  | zero => exact ⟨hp, hq, rfl⟩
  | succ fuel ih =>
    unfold scalePow2
    split_ifs with h1 h2
    · have hrec := ih (2 * p) q (m - 1) (by omega) hq
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [hrec.2.2]
      push_cast
      rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    · have hrec := ih p (2 * q) (m + 1) hp (by omega)
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [hrec.2.2]
      push_cast
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    · exact ⟨hp, hq, rfl⟩

def atanhSumLo : Nat → Int → Int → Int × Int
  | 0, _, p => (0, p)
  | n + 1, u2, p =>
    let (s, pk) := atanhSumLo n u2 p
    (s + divFloor (2 * pk) (2 * n + 1), divFloor (pk * u2) S)

def atanhSumHi : Nat → Int → Int → Int × Int
  | 0, _, p => (0, p)
  | n + 1, u2, p =>
    let (s, pk) := atanhSumHi n u2 p
    (s + divCeil (2 * pk) (2 * n + 1), divCeil (pk * u2) S)

lemma atanhSumLo_spec (n : Nat) {u2 u : Int} {t : ℝ}
    (hu0 : 0 ≤ u) (hu20 : 0 ≤ u2) (hut : evalInt u ≤ t) (hu2t : evalInt u2 ≤ t ^ 2) :
    0 ≤ (atanhSumLo n u2 u).2 ∧
    evalInt (atanhSumLo n u2 u).2 ≤ t ^ (2 * n + 1) ∧
    evalInt (atanhSumLo n u2 u).1 ≤
      ∑ k ∈ Finset.range n, (2 * t ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) := by
  induction n with
  | zero =>
    simp [atanhSumLo, hu0, hut, evalInt_zero]
  | succ n ih =>
    rcases ih with ⟨hp0, hpt, hs⟩
    have hpR : (0 : ℝ) ≤ evalInt (atanhSumLo n u2 u).2 := by
      simpa [evalInt_zero] using evalInt_mono hp0
    have hu2R : (0 : ℝ) ≤ evalInt u2 := by
      simpa [evalInt_zero] using evalInt_mono hu20
    have hdenPos : (0 : Int) < 2 * (n : Int) + 1 := by omega
    have hdenR : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [atanhSumLo]
      exact divFloor_nonneg (mul_nonneg hp0 hu20) S_pos_int
    · dsimp only [atanhSumLo]
      calc evalInt (divFloor ((atanhSumLo n u2 u).2 * u2) S)
          ≤ evalInt (atanhSumLo n u2 u).2 * evalInt u2 := evalInt_divFloor_mul _ _
        _ ≤ t ^ (2 * n + 1) * t ^ 2 := mul_le_mul hpt hu2t hu2R (le_trans hpR hpt)
        _ = t ^ (2 * (n + 1) + 1) := by rw [← pow_add]; congr 1
    · dsimp only [atanhSumLo]
      rw [Finset.sum_range_succ, evalInt_add]
      have hterm : evalInt (divFloor (2 * (atanhSumLo n u2 u).2) (2 * n + 1)) ≤
          (2 * t ^ (2 * n + 1)) / (2 * (n : ℝ) + 1) := by
        calc evalInt (divFloor (2 * (atanhSumLo n u2 u).2) (2 * n + 1))
            ≤ evalInt (2 * (atanhSumLo n u2 u).2) / (((2 * (n : Int) + 1 : Int)) : ℝ) :=
              evalInt_divFloor_pos _ _ hdenPos
          _ = (2 * evalInt (atanhSumLo n u2 u).2) / (2 * (n : ℝ) + 1) := by
              rw [evalInt_mul_int]; push_cast; ring
          _ ≤ (2 * t ^ (2 * n + 1)) / (2 * (n : ℝ) + 1) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenR)
      linarith

lemma atanhSumHi_spec (n : Nat) {u2 u : Int} {t : ℝ}
    (ht0 : 0 ≤ t) (htu : t ≤ evalInt u) (ht2u2 : t ^ 2 ≤ evalInt u2) :
    t ^ (2 * n + 1) ≤ evalInt (atanhSumHi n u2 u).2 ∧
    ∑ k ∈ Finset.range n, (2 * t ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) ≤
      evalInt (atanhSumHi n u2 u).1 := by
  induction n with
  | zero =>
    simp [atanhSumHi, htu, evalInt_zero]
  | succ n ih =>
    rcases ih with ⟨hpt, hs⟩
    have hdenPos : (0 : Int) < 2 * (n : Int) + 1 := by omega
    have hdenR : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · dsimp only [atanhSumHi]
      calc t ^ (2 * (n + 1) + 1)
          = t ^ (2 * n + 1) * t ^ 2 := by rw [← pow_add]; congr 1
        _ ≤ evalInt (atanhSumHi n u2 u).2 * evalInt u2 :=
            mul_le_mul hpt ht2u2 (sq_nonneg t) (le_trans (pow_nonneg ht0 _) hpt)
        _ ≤ evalInt (divCeil ((atanhSumHi n u2 u).2 * u2) S) := mul_le_evalInt_divCeil _ _
    · dsimp only [atanhSumHi]
      rw [Finset.sum_range_succ, evalInt_add]
      have hterm : (2 * t ^ (2 * n + 1)) / (2 * (n : ℝ) + 1) ≤
          evalInt (divCeil (2 * (atanhSumHi n u2 u).2) (2 * n + 1)) := by
        calc (2 * t ^ (2 * n + 1)) / (2 * (n : ℝ) + 1)
            ≤ (2 * evalInt (atanhSumHi n u2 u).2) / (2 * (n : ℝ) + 1) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenR)
          _ = evalInt (2 * (atanhSumHi n u2 u).2) / (((2 * (n : Int) + 1 : Int)) : ℝ) := by
              rw [evalInt_mul_int]; push_cast; ring
          _ ≤ evalInt (divCeil (2 * (atanhSumHi n u2 u).2) (2 * n + 1)) :=
              evalInt_div_le_divCeil_pos _ _ hdenPos
      linarith

def atanh2Nonneg (u : Iv) : Iv :=
  let u2Lo := divFloor (u.lo * u.lo) S
  let u2Hi := divCeil (u.hi * u.hi) S
  let (sLo, _) := atanhSumLo 10 u2Lo u.lo
  let (sHi, pHi) := atanhSumHi 10 u2Hi u.hi
  let rem := divCeil (3 * pHi) 21
  ⟨sLo, sHi + rem⟩

lemma atanh2Nonneg_mem {u : Iv} {t : ℝ} (hu0 : 0 ≤ u.lo) (ht : u.Mem t) (ht1 : t ≤ 1 / 5) :
    (atanh2Nonneg u).Mem (Real.log ((1 + t) / (1 - t))) := by
  have ht0 : 0 ≤ t := by
    have h1 : evalInt 0 ≤ evalInt u.lo := evalInt_mono hu0
    rw [evalInt_zero] at h1; linarith [ht.1]
  have hu2Lo0 : 0 ≤ divFloor (u.lo * u.lo) S :=
    divFloor_nonneg (mul_nonneg hu0 hu0) S_pos_int
  have hu2Lo : evalInt (divFloor (u.lo * u.lo) S) ≤ t ^ 2 := by
    have huloR : 0 ≤ evalInt u.lo := by simpa [evalInt_zero] using evalInt_mono hu0
    calc evalInt (divFloor (u.lo * u.lo) S)
        ≤ evalInt u.lo * evalInt u.lo := evalInt_divFloor_mul _ _
      _ ≤ t * t := mul_le_mul ht.1 ht.1 huloR ht0
      _ = t ^ 2 := (sq t).symm
  have hu2Hi : t ^ 2 ≤ evalInt (divCeil (u.hi * u.hi) S) := by
    calc t ^ 2
        = t * t := sq t
      _ ≤ evalInt u.hi * evalInt u.hi := mul_le_mul ht.2 ht.2 ht0 (le_trans ht0 ht.2)
      _ ≤ evalInt (divCeil (u.hi * u.hi) S) := mul_le_evalInt_divCeil _ _
  have hloSpec := atanhSumLo_spec 10 hu0 hu2Lo0 ht.1 hu2Lo
  have hhiSpec := atanhSumHi_spec 10 ht0 ht.2 hu2Hi
  norm_num at hhiSpec
  have hlog := log_one_add_div_one_sub_bounds ht0 ht1
  constructor
  · exact le_trans hloSpec.2.2 hlog.1
  · dsimp only [atanh2Nonneg]
    rw [evalInt_add]
    have hrem : 3 * t ^ 21 / 21 ≤
        evalInt (divCeil (3 * (atanhSumHi 10 (divCeil (u.hi * u.hi) S) u.hi).2) 21) := by
      calc 3 * t ^ 21 / 21
          ≤ 3 * evalInt (atanhSumHi 10 (divCeil (u.hi * u.hi) S) u.hi).2 / 21 := by
            linarith [hhiSpec.1]
        _ = evalInt (3 * (atanhSumHi 10 (divCeil (u.hi * u.hi) S) u.hi).2) / ((21 : Int) : ℝ) := by
            rw [evalInt_mul_int]; norm_num
        _ ≤ evalInt (divCeil (3 * (atanhSumHi 10 (divCeil (u.hi * u.hi) S) u.hi).2) 21) :=
            evalInt_div_le_divCeil_pos _ _ (by decide)
    linarith [hhiSpec.2, hlog.2]

def logPoint (n : Int) : Option Iv :=
  if 0 < n then
    let (p, q, m) := scalePow2 60 n S 0
    if 0 < p && 0 < q && 2 * q ≤ 3 * p && 3 * p ≤ 4 * q then
      let lpq :=
        if q ≤ p then
          let u : Iv := ⟨divFloor ((p - q) * S) (p + q), divCeil ((p - q) * S) (p + q)⟩
          atanh2Nonneg u
        else
          let u : Iv := ⟨divFloor ((q - p) * S) (p + q), divCeil ((q - p) * S) (p + q)⟩
          ivNeg (atanh2Nonneg u)
      some (ivAdd lpq (ivMulInt m log2Iv))
    else none
  else none

lemma logPoint_mem {n : Int} {r : Iv} (h : logPoint n = some r) :
    r.Mem (Real.log (evalInt n)) := by
  unfold logPoint at h
  by_cases hn : 0 < n
  · simp only [hn, ite_true] at h
    set sc := scalePow2 60 n S 0 with hsc
    rcases sc with ⟨p, q, m⟩
    dsimp only at h
    by_cases hc : (decide (0 < p) && decide (0 < q) && decide (2 * q ≤ 3 * p) &&
        decide (3 * p ≤ 4 * q)) = true
    · simp only [hc, ite_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hp, hq⟩, hlb⟩, hub⟩
      have hspec := scalePow2_spec 60 n S 0 hn S_pos_int
      rw [← hsc] at hspec
      have heq : evalInt n = ((p : ℝ) / (q : ℝ)) * (2 : ℝ) ^ m := by
        have h2 : ((n : ℝ) / (S : ℝ)) * (2 : ℝ) ^ (0 : Int) = evalInt n := by
          simp [evalInt]
        linarith [hspec.2.2]
      have hpR : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
      have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
      have hlogSplit : Real.log (evalInt n) = Real.log ((p : ℝ) / (q : ℝ)) + (m : ℝ) * Real.log 2 := by
        rw [heq, Real.log_mul (ne_of_gt (div_pos hpR hqR)) (ne_of_gt (zpow_pos (by norm_num) m)),
          Real.log_zpow]
      cases h
      rw [hlogSplit]
      apply ivAdd_mem _ (ivMulInt_mem m log2Iv_mem)
      have hpqPos : (0 : Int) < p + q := by omega
      have hpqR : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
      have hlbR : 2 * (q : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast hlb
      have hubR : 3 * (p : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hub
      split_ifs with hqp
      · have hqpR : (q : ℝ) ≤ (p : ℝ) := Int.cast_le.mpr hqp
        set t : ℝ := ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
        have ht1 : t ≤ 1 / 5 := by
          dsimp only [t]; rw [div_le_div_iff₀ hpqR (by norm_num)]; linarith
        have hu0 : 0 ≤ divFloor ((p - q) * S) (p + q) :=
          divFloor_nonneg (mul_nonneg (by omega) (le_of_lt S_pos_int)) hpqPos
        have htMem : (ivConst (p - q) (p + q)).Mem t := by
          have hm := ivConst_mem (num := p - q) (den := p + q) hpqPos
          simpa [t] using hm
        have hrat : (1 + t) / (1 - t) = (p : ℝ) / (q : ℝ) := by
          have h1 : (p : ℝ) + (q : ℝ) ≠ 0 := ne_of_gt hpqR
          have hadd : 1 + t = (2 * (p : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
            dsimp only [t]; field_simp [h1]; ring
          have hsub : 1 - t = (2 * (q : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
            dsimp only [t]; field_simp [h1]; ring
          rw [hadd, hsub, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (by norm_num)]
        have hat := atanh2Nonneg_mem hu0 htMem ht1
        simpa [ivConst, hrat] using hat
      · have hpqLt : p < q := by omega
        have hqpR : (p : ℝ) < (q : ℝ) := Int.cast_lt.mpr hpqLt
        set t : ℝ := ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + (q : ℝ))
        have ht1 : t ≤ 1 / 5 := by
          dsimp only [t]; rw [div_le_div_iff₀ hpqR (by norm_num)]; linarith
        have hu0 : 0 ≤ divFloor ((q - p) * S) (p + q) :=
          divFloor_nonneg (mul_nonneg (by omega) (le_of_lt S_pos_int)) hpqPos
        have htMem : (ivConst (q - p) (p + q)).Mem t := by
          have hm := ivConst_mem (num := q - p) (den := p + q) hpqPos
          simpa [t] using hm
        have hrat : (1 + t) / (1 - t) = (q : ℝ) / (p : ℝ) := by
          have h1 : (p : ℝ) + (q : ℝ) ≠ 0 := ne_of_gt hpqR
          have hadd : 1 + t = (2 * (q : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
            dsimp only [t]; field_simp [h1]; ring
          have hsub : 1 - t = (2 * (p : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
            dsimp only [t]; field_simp [h1]; ring
          rw [hadd, hsub, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (by norm_num)]
        have hat := ivNeg_mem (atanh2Nonneg_mem hu0 htMem ht1)
        have hnegLog : -Real.log ((q : ℝ) / (p : ℝ)) = Real.log ((p : ℝ) / (q : ℝ)) := by
          rw [Real.log_div (ne_of_gt hqR) (ne_of_gt hpR),
              Real.log_div (ne_of_gt hpR) (ne_of_gt hqR)]
          ring
        simpa [ivConst, hrat, hnegLog] using hat
    · simp [hc] at h
  · simp [hn] at h

def ivLogPos (a : Iv) : Option Iv :=
  if 0 < a.lo && a.lo ≤ a.hi then
    if a.lo == a.hi then logPoint a.lo
    else
      match logPoint a.lo, logPoint a.hi with
      | some rLo, some rHi => some ⟨rLo.lo, rHi.hi⟩
      | _, _ => none
  else none

lemma ivLogPos_mem {a r : Iv} {x : ℝ} (hx : a.Mem x) (h : ivLogPos a = some r) :
    r.Mem (Real.log x) := by
  unfold ivLogPos at h
  split_ifs at h with hc heq
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [beq_iff_eq] at heq
    have hxEq : x = evalInt a.lo := le_antisymm (by rw [heq]; exact hx.2) hx.1
    rw [hxEq]
    exact logPoint_mem h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hloR : 0 < evalInt a.lo := by
      simpa [evalInt_zero] using evalInt_strictMono hc.1
    have hxPos : 0 < x := lt_of_lt_of_le hloR hx.1
    cases h1 : logPoint a.lo with
    | none => simp [h1] at h
    | some rLo =>
      cases h2 : logPoint a.hi with
      | none => simp [h1, h2] at h
      | some rHi =>
        simp [h1, h2] at h
        subst h
        have hm1 := logPoint_mem h1
        have hm2 := logPoint_mem h2
        constructor
        · exact le_trans hm1.1 (Real.log_le_log hloR hx.1)
        · exact le_trans (Real.log_le_log hxPos hx.2) hm2.2

/-! ### 6. Derived interval evaluators for `H`, `G`, `Gp`, `q0`, `W0`, and `W0pBound` -/

def ivTau0 : Iv := ivConst 49 100
def ivAlpha0 : Iv := ivConst 2000 2469
def ivBeta0 : Iv := ivConst 469 2469

lemma ivTau0_mem : ivTau0.Mem tau0 := by
  simpa [tau0, ivTau0] using ivConst_mem (num := 49) (den := 100) (by decide)

lemma ivAlpha0_mem : ivAlpha0.Mem alpha0 := by
  simpa [alpha0, ivAlpha0] using ivConst_mem (num := 2000) (den := 2469) (by decide)

lemma ivBeta0_mem : ivBeta0.Mem beta0 := by
  simpa [beta0, ivBeta0] using ivConst_mem (num := 469) (den := 2469) (by decide)

def ivH (p : Iv) : Option Iv := do
  let lp ← ivLogPos p
  let om := ivSub ivOne p
  let lom ← ivLogPos om
  some (ivSub (ivMul (ivNeg p) lp) (ivMul om lom))

lemma ivH_mem {p r : Iv} {x : ℝ} (hx : p.Mem x) (h : ivH p = some r) :
    r.Mem (H x) := by
  unfold ivH at h
  cases h1 : ivLogPos p with
  | none => simp [h1] at h
  | some lp =>
    cases h2 : ivLogPos (ivSub ivOne p) with
    | none => simp [h1, h2] at h
    | some lom =>
      simp [h1, h2] at h
      subst h
      have hlp := ivLogPos_mem hx h1
      have hom := ivSub_mem ivOne_mem hx
      have hlom := ivLogPos_mem hom h2
      simpa [H] using ivSub_mem (ivMul_mem (ivNeg_mem hx) hlp) (ivMul_mem hom hlom)

def ivG (u : Iv) : Option Iv := do
  let eu ← ivExpNonneg 10 u
  let emu ← ivInvPos eu
  let om := ivSub ivOne emu
  let lom ← ivLogPos om
  some (ivSub u (ivMul (ivSub eu ivOne) lom))

lemma ivG_mem {u r : Iv} {x : ℝ} (hx : u.Mem x) (h : ivG u = some r) :
    r.Mem (G x) := by
  unfold ivG at h
  cases h1 : ivExpNonneg 10 u with
  | none => simp [h1] at h
  | some eu =>
    cases h2 : ivInvPos eu with
    | none => simp [h1, h2] at h
    | some emu =>
      cases h3 : ivLogPos (ivSub ivOne emu) with
      | none => simp [h1, h2, h3] at h
      | some lom =>
        simp [h1, h2, h3] at h
        subst h
        have heu := ivExpNonneg_mem 10 hx h1
        have hemu : emu.Mem (Real.exp (-x)) := by
          simpa [Real.exp_neg, one_div] using ivInvPos_mem heu h2
        have hom := ivSub_mem ivOne_mem hemu
        have hlom := ivLogPos_mem hom h3
        simpa [G] using ivSub_mem hx (ivMul_mem (ivSub_mem heu ivOne_mem) hlom)

def ivGp (u : Iv) : Option Iv := do
  let eu ← ivExpNonneg 10 u
  let emu ← ivInvPos eu
  let om := ivSub ivOne emu
  let lom ← ivLogPos om
  some (ivMul (ivNeg eu) lom)

lemma ivGp_mem {u r : Iv} {x : ℝ} (hx : u.Mem x) (h : ivGp u = some r) :
    r.Mem (Gp x) := by
  unfold ivGp at h
  cases h1 : ivExpNonneg 10 u with
  | none => simp [h1] at h
  | some eu =>
    cases h2 : ivInvPos eu with
    | none => simp [h1, h2] at h
    | some emu =>
      cases h3 : ivLogPos (ivSub ivOne emu) with
      | none => simp [h1, h2, h3] at h
      | some lom =>
        simp [h1, h2, h3] at h
        subst h
        have heu := ivExpNonneg_mem 10 hx h1
        have hemu : emu.Mem (Real.exp (-x)) := by
          simpa [Real.exp_neg, one_div] using ivInvPos_mem heu h2
        have hom := ivSub_mem ivOne_mem hemu
        have hlom := ivLogPos_mem hom h3
        simpa [Gp] using ivMul_mem (ivNeg_mem heu) hlom

def ivW0 (u : Iv) : Option Iv := do
  let eu ← ivExpNonneg 10 u
  let e2u := ivMul eu eu
  let emu ← ivInvPos eu
  let emu2 := ivMul emu emu
  let om := ivSub ivOne emu
  let om2 := ivMul om om
  let q := ivMul emu2 (ivAdd ivOne (ivMul ivTau0 om2))
  let hq ← ivH q
  some (ivMul e2u hq)

lemma ivW0_mem {u r : Iv} {x : ℝ} (hx : u.Mem x) (h : ivW0 u = some r) :
    r.Mem (W0 x) := by
  unfold ivW0 at h
  cases h1 : ivExpNonneg 10 u with
  | none => simp [h1] at h
  | some eu =>
    cases h2 : ivInvPos eu with
    | none => simp [h1, h2] at h
    | some emu =>
      set qIv := ivMul (ivMul emu emu) (ivAdd ivOne (ivMul ivTau0 (ivMul (ivSub ivOne emu) (ivSub ivOne emu))))
      cases h3 : ivH qIv with
      | none => simp [h1, h2, qIv, h3] at h
      | some hq =>
        simp [h1, h2, qIv, h3] at h
        subst h
        have heu := ivExpNonneg_mem 10 hx h1
        have he2u : (ivMul eu eu).Mem (Real.exp (2 * x)) := by
          have hm := ivMul_mem heu heu
          have : Real.exp x * Real.exp x = Real.exp (2 * x) := by
            rw [← Real.exp_add]; ring_nf
          rwa [this] at hm
        have hemu : emu.Mem (Real.exp (-x)) := by
          simpa [Real.exp_neg, one_div] using ivInvPos_mem heu h2
        have hqMem : qIv.Mem (q0 x) := by
          have h1' := ivMul_mem hemu hemu
          have hom := ivSub_mem ivOne_mem hemu
          have h2' := ivMul_mem hom hom
          have h3' := ivMul_mem h1' (ivAdd_mem ivOne_mem (ivMul_mem ivTau0_mem h2'))
          have hqeq : q0 x = Real.exp (-x) * Real.exp (-x) *
              (1 + tau0 * ((1 - Real.exp (-x)) * (1 - Real.exp (-x)))) := by
            rw [q0, g0_eq]; ring
          rwa [← hqeq] at h3'
        have hhq := ivH_mem hqMem h3
        simpa [W0] using ivMul_mem he2u hhq

/-- Exact lower-bound expression on `W0'(u)` over `[u1, u2]` matching `hW_lin`. -/
noncomputable def W0pBound (u1 u2 : ℝ) : ℝ :=
  2 * Real.exp (2 * u1) * (-Real.log (1 - q0 u2)) +
    (if 0 ≤ Real.log ((1 - q0 u1) / q0 u1)
     then 2 * tau0 * Real.exp (-u2) * (1 - Real.exp (-u1)) * Real.log ((1 - q0 u1) / q0 u1)
     else 2 * tau0 * Real.exp (-u1) * (1 - Real.exp (-u2)) * Real.log ((1 - q0 u1) / q0 u1))

def ivW0pLo (u1 u2 : Int) : Option Int := do
  let eu1 ← ivExpNonneg 10 (ivPoint u1)
  let eu2 ← ivExpNonneg 10 (ivPoint u2)
  let e2u1 := ivMul eu1 eu1
  let emu1 ← ivInvPos eu1
  let emu2 ← ivInvPos eu2
  let om1 := ivSub ivOne emu1
  let om2 := ivSub ivOne emu2
  let q1 := ivMul (ivMul emu1 emu1) (ivAdd ivOne (ivMul ivTau0 (ivMul om1 om1)))
  let q2 := ivMul (ivMul emu2 emu2) (ivAdd ivOne (ivMul ivTau0 (ivMul om2 om2)))
  let log1mq2 ← ivLogPos (ivSub ivOne q2)
  let term1 := ivMul (ivMulInt 2 e2u1) (ivNeg log1mq2)
  let ratio1 ← ivDivPos (ivSub ivOne q1) q1
  let lrat1 ← ivLogPos ratio1
  let branchPos := ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu2) om1) lrat1
  let branchNeg := ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu1) om2) lrat1
  let term2Lo :=
    if 0 ≤ lrat1.lo then branchPos.lo
    else if lrat1.hi ≤ 0 then branchNeg.lo
    else min branchPos.lo branchNeg.lo
  some (term1.lo + term2Lo)

lemma ivW0pLo_le {u1 u2 wLo : Int} (h : ivW0pLo u1 u2 = some wLo) :
    evalInt wLo ≤ W0pBound (evalInt u1) (evalInt u2) := by
  unfold ivW0pLo at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : ivExpNonneg 10 (ivPoint u1) with
  | none => rw [h1] at h; simp at h
  | some eu1 =>
    rw [h1] at h; simp only [Option.bind_some] at h
    cases h2 : ivExpNonneg 10 (ivPoint u2) with
    | none => rw [h2] at h; simp at h
    | some eu2 =>
      rw [h2] at h; simp only [Option.bind_some] at h
      cases h3 : ivInvPos eu1 with
      | none => rw [h3] at h; simp at h
      | some emu1 =>
        rw [h3] at h; simp only [Option.bind_some] at h
        cases h4 : ivInvPos eu2 with
        | none => rw [h4] at h; simp at h
        | some emu2 =>
          rw [h4] at h; simp only [Option.bind_some] at h
          set om1 := ivSub ivOne emu1
          set om2 := ivSub ivOne emu2
          set q1 := ivMul (ivMul emu1 emu1) (ivAdd ivOne (ivMul ivTau0 (ivMul om1 om1)))
          set q2 := ivMul (ivMul emu2 emu2) (ivAdd ivOne (ivMul ivTau0 (ivMul om2 om2)))
          cases h5 : ivLogPos (ivSub ivOne q2) with
          | none =>
            change Option.bind (ivLogPos (ivSub ivOne q2)) _ = some wLo at h
            rw [h5] at h; simp at h
          | some log1mq2 =>
            change Option.bind (ivLogPos (ivSub ivOne q2)) _ = some wLo at h
            rw [h5] at h; simp only [Option.bind_some] at h
            cases h6 : ivDivPos (ivSub ivOne q1) q1 with
            | none =>
              change Option.bind (ivDivPos (ivSub ivOne q1) q1) _ = some wLo at h
              rw [h6] at h; simp at h
            | some ratio1 =>
              change Option.bind (ivDivPos (ivSub ivOne q1) q1) _ = some wLo at h
              rw [h6] at h; simp only [Option.bind_some] at h
              cases h7 : ivLogPos ratio1 with
              | none =>
                change Option.bind (ivLogPos ratio1) _ = some wLo at h
                rw [h7] at h; simp at h
              | some lrat1 =>
                change Option.bind (ivLogPos ratio1) _ = some wLo at h
                rw [h7] at h; simp only [Option.bind_some, Option.some.injEq] at h
                subst h
                have heu1 := ivExpNonneg_mem 10 (ivPoint_mem u1) h1
                have heu2 := ivExpNonneg_mem 10 (ivPoint_mem u2) h2
                have he2u1 : (ivMul eu1 eu1).Mem (Real.exp (2 * evalInt u1)) := by
                  have hm := ivMul_mem heu1 heu1
                  have : Real.exp (evalInt u1) * Real.exp (evalInt u1) =
                      Real.exp (2 * evalInt u1) := by rw [← Real.exp_add]; ring_nf
                  rwa [this] at hm
                have hemu1 : emu1.Mem (Real.exp (-evalInt u1)) := by
                  simpa [Real.exp_neg, one_div] using ivInvPos_mem heu1 h3
                have hemu2 : emu2.Mem (Real.exp (-evalInt u2)) := by
                  simpa [Real.exp_neg, one_div] using ivInvPos_mem heu2 h4
                have hom1 := ivSub_mem ivOne_mem hemu1
                have hom2 := ivSub_mem ivOne_mem hemu2
                have hq1 : q1.Mem (q0 (evalInt u1)) := by
                  have h' := ivMul_mem (ivMul_mem hemu1 hemu1)
                    (ivAdd_mem ivOne_mem (ivMul_mem ivTau0_mem (ivMul_mem hom1 hom1)))
                  have hqeq : q0 (evalInt u1) = Real.exp (-evalInt u1) * Real.exp (-evalInt u1) *
                      (1 + tau0 * ((1 - Real.exp (-evalInt u1)) * (1 - Real.exp (-evalInt u1)))) := by
                    rw [q0, g0_eq]; ring
                  rwa [← hqeq] at h'
                have hq2 : q2.Mem (q0 (evalInt u2)) := by
                  have h' := ivMul_mem (ivMul_mem hemu2 hemu2)
                    (ivAdd_mem ivOne_mem (ivMul_mem ivTau0_mem (ivMul_mem hom2 hom2)))
                  have hqeq : q0 (evalInt u2) = Real.exp (-evalInt u2) * Real.exp (-evalInt u2) *
                      (1 + tau0 * ((1 - Real.exp (-evalInt u2)) * (1 - Real.exp (-evalInt u2)))) := by
                    rw [q0, g0_eq]; ring
                  rwa [← hqeq] at h'
                have hlog2 := ivLogPos_mem (ivSub_mem ivOne_mem hq2) h5
                have ht1 : (ivMul (ivMulInt 2 (ivMul eu1 eu1)) (ivNeg log1mq2)).Mem
                    (2 * Real.exp (2 * evalInt u1) * (-Real.log (1 - q0 (evalInt u2)))) := by
                  have h' := ivMul_mem (ivMulInt_mem 2 he2u1) (ivNeg_mem hlog2)
                  simpa using h'
                have hrat := ivDivPos_mem (ivSub_mem ivOne_mem hq1) hq1 h6
                have hlrat := ivLogPos_mem hrat h7
                have hbp : (ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu2) om1) lrat1).Mem
                    (2 * tau0 * Real.exp (-evalInt u2) * (1 - Real.exp (-evalInt u1)) *
                      Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1))) := by
                  have h' := ivMul_mem (ivMul_mem (ivMul_mem (ivMulInt_mem 2 ivTau0_mem) hemu2) hom1) hlrat
                  simpa using h'
                have hbn : (ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu1) om2) lrat1).Mem
                    (2 * tau0 * Real.exp (-evalInt u1) * (1 - Real.exp (-evalInt u2)) *
                      Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1))) := by
                  have h' := ivMul_mem (ivMul_mem (ivMul_mem (ivMulInt_mem 2 ivTau0_mem) hemu1) hom2) hlrat
                  simpa using h'
                rw [evalInt_add, W0pBound]
                have ht2 :
                    evalInt (if 0 ≤ lrat1.lo then
                        (ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu2) om1) lrat1).lo
                      else if lrat1.hi ≤ 0 then
                        (ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu1) om2) lrat1).lo
                      else min (ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu2) om1) lrat1).lo
                               (ivMul (ivMul (ivMul (ivMulInt 2 ivTau0) emu1) om2) lrat1).lo) ≤
                    (if 0 ≤ Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1))
                     then 2 * tau0 * Real.exp (-evalInt u2) * (1 - Real.exp (-evalInt u1)) *
                          Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1))
                     else 2 * tau0 * Real.exp (-evalInt u1) * (1 - Real.exp (-evalInt u2)) *
                          Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1))) := by
                  by_cases hlo : 0 ≤ lrat1.lo
                  · simp only [hlo, ↓reduceIte]
                    have hsign : 0 ≤ Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1)) := by
                      have : (0 : ℝ) ≤ evalInt lrat1.lo := by
                        simpa [evalInt_zero] using evalInt_mono hlo
                      linarith [hlrat.1]
                    simp only [hsign, ↓reduceIte]
                    exact hbp.1
                  · simp only [hlo, ↓reduceIte]
                    by_cases hhi : lrat1.hi ≤ 0
                    · simp only [hhi, ↓reduceIte]
                      by_cases hsign : 0 ≤ Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1))
                      · simp only [hsign, ↓reduceIte]
                        have hzero : Real.log ((1 - q0 (evalInt u1)) / q0 (evalInt u1)) = 0 := by
                          have : evalInt lrat1.hi ≤ 0 := by
                            simpa [evalInt_zero] using evalInt_mono hhi
                          linarith [hlrat.2]
                        have hbn0 := hbn.1
                        rw [hzero] at hbn0 ⊢
                        simpa using hbn0
                      · simp only [hsign, ↓reduceIte]
                        exact hbn.1
                    · simp only [hhi, ↓reduceIte]
                      split_ifs
                      · exact le_trans (evalInt_mono (min_le_left _ _)) hbp.1
                      · exact le_trans (evalInt_mono (min_le_right _ _)) hbn.1
                linarith [ht1.1, ht2]

/-! ### 7. Certificate trees, checkers, and kernel `decide +kernel` proofs -/

inductive IvTree1D
  | leaf
  | split (m : Int) (l r : IvTree1D)

inductive BoxTree
  | prune
  | leaf
  | splitS (m : Int) (l r : BoxTree)
  | splitT (m : Int) (l r : BoxTree)
  | splitST (ms mt : Int) (ll lr rl rr : BoxTree)

def checkCase2 : Bool :=
  match ivW0 (ivPoint (3 * S / 2)) with
  | some w =>
    let rhs := ivMul ivBeta0 w
    ivAlpha0.hi < rhs.lo
  | none => false

def checkCase2b : Bool :=
  match ivW0 (ivPoint (7 * S / 32)), ivW0 (ivPoint (7 * S)) with
  | some w1, some w2 =>
    let rhs := ivMul ivBeta0 (ivSqrt (ivMul w1 w2))
    ivAlpha0.hi < rhs.lo
  | _, _ => false

def checkW15Tree : IvTree1D → Int → Int → Bool
  | .leaf, a, b =>
    if 0 < a && a ≤ b then
      match ivW0 (ivPoint a), ivG (ivPoint b) with
      | some wa, some gb => 3 * gb.hi ≤ 2 * wa.lo
      | _, _ => false
    else false
  | .split m l r, a, b =>
    a ≤ m && m ≤ b && checkW15Tree l a m && checkW15Tree r m b

def checkG32Tree : IvTree1D → Int → Int → Bool
  | .leaf, a, b =>
    if 0 < a && a ≤ b then
      match ivG (ivPoint b), ivG (ivPoint (32 * a)) with
      | some gb, some g32a => 9 * gb.hi ≤ g32a.lo
      | _, _ => false
    else false
  | .split m l r, a, b =>
    a ≤ m && m ≤ b && checkG32Tree l a m && checkG32Tree r m b

def checkCorner (a b gaLo gbLo cs ms sm ct mt tm as0 ls s1 at0 lt t1 s t : Int) : Bool :=
  let u := s + t
  let gSumLo := divFloor ((b - u) * gaLo + (u - a) * gbLo) (b - a)
  let gsHi := cs + divCeil (ms * (s - sm)) S
  let gtHi := ct + divCeil (mt * (t - tm)) S
  let gDiffLo := gSumLo - gsHi - gtHi
  let wsLo := as0 + divFloor (ls * (s - s1)) S
  let wtLo := at0 + divFloor (lt * (t - t1)) S
  if 0 ≤ wsLo && 0 ≤ wtLo then
    let term1 := ivMul ivAlpha0 ⟨gDiffLo, gDiffLo⟩
    let term2 := ivMul ivBeta0 (ivMul ⟨wsLo, wsLo⟩ ⟨wtLo, wtLo⟩)
    0 < term1.lo + term2.lo
  else false

def checkBoxLeaf (s1 s2 t1 t2 : Int) : Bool :=
  if 0 < s1 && s1 < s2 && 0 < t1 && t1 < t2 then
    let a := s1 + t1
    let b := s2 + t2
    let sm := divFloor (s1 + s2) 2
    let tm := divFloor (t1 + t2) 2
    match ivG (ivPoint a), ivG (ivPoint b),
          ivG (ivPoint sm), ivGp (ivPoint sm),
          ivG (ivPoint tm), ivGp (ivPoint tm),
          ivW0 (ivPoint s1), ivW0 (ivPoint s2), ivW0pLo s1 s2,
          ivW0 (ivPoint t1), ivW0 (ivPoint t2), ivW0pLo t1 t2 with
    | some ga, some gb, some gsm, some gpsm, some gtm, some gptm,
      some ws1, some ws2, some wpsLo, some wt1, some wt2, some wptLo =>
      let sws1 := ivSqrt ws1
      let sws2 := ivSqrt ws2
      let swt1 := ivSqrt wt1
      let swt2 := ivSqrt wt2
      let lsOpt : Option Int :=
        if 0 ≤ wpsLo then
          if 0 < sws2.hi then some (divFloor (wpsLo * S) (2 * sws2.hi)) else none
        else
          if 0 < sws2.lo then some (divFloor (wpsLo * S) (2 * sws2.lo)) else none
      let ltOpt : Option Int :=
        if 0 ≤ wptLo then
          if 0 < swt2.hi then some (divFloor (wptLo * S) (2 * swt2.hi)) else none
        else
          if 0 < swt2.lo then some (divFloor (wptLo * S) (2 * swt2.lo)) else none
      match lsOpt, ltOpt with
      | some ls, some lt =>
        let cs := gsm.hi + divCeil ((gpsm.hi - gpsm.lo) * (s2 - sm)) S
        let ct := gtm.hi + divCeil ((gptm.hi - gptm.lo) * (t2 - tm)) S
        checkCorner a b ga.lo gb.lo cs gpsm.lo sm ct gptm.lo tm sws1.lo ls s1 swt1.lo lt t1 s1 t1 &&
        checkCorner a b ga.lo gb.lo cs gpsm.lo sm ct gptm.lo tm sws1.lo ls s1 swt1.lo lt t1 s1 t2 &&
        checkCorner a b ga.lo gb.lo cs gpsm.lo sm ct gptm.lo tm sws1.lo ls s1 swt1.lo lt t1 s2 t1 &&
        checkCorner a b ga.lo gb.lo cs gpsm.lo sm ct gptm.lo tm sws1.lo ls s1 swt1.lo lt t1 s2 t2
      | _, _ => false
    | _, _, _, _, _, _, _, _, _, _, _, _ => false
  else false

def checkBoxTree : BoxTree → Int → Int → Int → Int → Bool
  | .prune, s1, s2, t1, t2 => t2 < s1 || 32 * s2 < t1
  | .leaf, s1, s2, t1, t2 => checkBoxLeaf s1 s2 t1 t2
  | .splitS m l r, s1, s2, t1, t2 =>
    s1 ≤ m && m ≤ s2 && checkBoxTree l s1 m t1 t2 && checkBoxTree r m s2 t1 t2
  | .splitT m l r, s1, s2, t1, t2 =>
    t1 ≤ m && m ≤ t2 && checkBoxTree l s1 s2 t1 m && checkBoxTree r s1 s2 m t2
  | .splitST ms mt ll lr rl rr, s1, s2, t1, t2 =>
    s1 ≤ ms && ms ≤ s2 && t1 ≤ mt && mt ≤ t2 &&
    checkBoxTree ll s1 ms t1 mt && checkBoxTree lr s1 ms mt t2 &&
    checkBoxTree rl ms s2 t1 mt && checkBoxTree rr ms s2 mt t2

def w15Tree : IvTree1D :=
  (.split 1100048498688 (.split 550561120256 (.split 275817431040 (.split 138445586432 (.split 69759664128 (.split 35416702976 (.split 18245222400 (.split 9659482112 (.split 5366611968 (.split 3220176896 (.split 2146959360 (.split 1610350592 (.split 1342046208 .leaf .leaf) (.split 1878654976 .leaf .leaf)) (.split 2683568128 (.split 2415263744 .leaf .leaf) .leaf)) (.split 4293394432 (.split 3756785664 .leaf .leaf) (.split 4830003200 .leaf .leaf))) (.split 7513047040 (.split 6439829504 .leaf .leaf) (.split 8586264576 .leaf .leaf))) (.split 13952352256 (.split 11805917184 (.split 10732699648 .leaf .leaf) .leaf) (.split 16098787328 .leaf .leaf))) (.split 26830962688 (.split 22538092544 (.split 20391657472 .leaf .leaf) .leaf) (.split 31123832832 .leaf .leaf))) (.split 52588183552 (.split 44002443264 (.split 39709573120 .leaf .leaf) (.split 48295313408 .leaf .leaf)) (.split 61173923840 (.split 56881053696 .leaf .leaf) .leaf))) (.split 104102625280 (.split 86931144704 (.split 78345404416 .leaf .leaf) (.split 95516884992 .leaf .leaf)) (.split 121274105856 (.split 112688365568 .leaf .leaf) (.split 129859846144 .leaf .leaf)))) (.split 207131508736 (.split 172788547584 (.split 155617067008 (.split 147031326720 .leaf .leaf) .leaf) (.split 189960028160 .leaf .leaf)) (.split 241474469888 (.split 224302989312 .leaf .leaf) (.split 258645950464 .leaf .leaf)))) (.split 413189275648 (.split 344503353344 (.split 310160392192 (.split 292988911616 .leaf .leaf) (.split 327331872768 .leaf .leaf)) (.split 378846314496 .leaf .leaf)) (.split 481875197952 (.split 447532236800 .leaf .leaf) (.split 516218159104 .leaf .leaf)))) (.split 825304809472 (.split 687932964864 (.split 619247042560 .leaf .leaf) (.split 756618887168 .leaf .leaf)) (.split 962676654080 .leaf .leaf))) (.split 1649535877120 (.split 1374792187904 .leaf .leaf) .leaf))

def g32Tree : IvTree1D :=
  (.split 279172874240 (.split 143881404416 (.split 76235669504 (.split 42412802048 (.split 25501368320 (.split 17045651456 (.split 12817793024 .leaf .leaf) .leaf) (.split 33957085184 .leaf .leaf)) (.split 59324235776 .leaf .leaf)) (.split 110058536960 .leaf .leaf)) (.split 211527139328 .leaf .leaf)) (.split 414464344064 .leaf .leaf))

def mainBoxTree : BoxTree :=
  (.splitS 824667275264 (.splitS 412367192064 (.splitS 206217150464 (.splitST 103142129664 3849364439040 (.splitST 51604619264 1925755961344 (.splitST 25835864064 963951722496 (.splitST 12951486464 483049603072 (.splitST 6509297664 242598543360 (.splitST 3288203264 122373013504 (.splitST 1677656064 62260248576 (.splitST 872382464 32203866112 (.splitST 469745664 17175674880 (.splitST 268427264 9661579264 (.splitST 167768064 5904531456 .leaf .prune .leaf .leaf) .prune .leaf .leaf) .prune (.splitT 9661579264 .leaf .leaf) .leaf) .prune (.splitT 17175674880 (.splitT 9661579264 .leaf .leaf) .leaf) .leaf) .prune (.splitT 32203866112 (.splitT 17175674880 (.splitT 9661579264 .leaf .leaf) .leaf) .leaf) .leaf) .prune (.splitT 62260248576 (.splitT 32203866112 (.splitT 17175674880 (.splitT 9661579264 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .prune (.splitT 122373013504 (.splitT 62260248576 (.splitT 32203866112 (.splitT 17175674880 (.splitT 9661579264 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .prune (.splitT 242598543360 (.splitT 122373013504 (.splitT 62260248576 (.splitT 32203866112 (.splitT 17175674880 (.splitT 9661579264 .prune .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .prune (.splitT 483049603072 (.splitT 242598543360 (.splitT 122373013504 (.splitT 62260248576 (.splitT 32203866112 (.splitT 17175674880 .prune .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .prune (.splitT 963951722496 (.splitT 483049603072 (.splitT 242598543360 (.splitT 122373013504 (.splitT 62260248576 (.splitT 32203866112 .prune .leaf) (.splitST 77373374464 92316631040 .leaf .leaf .leaf .leaf)) (.splitST 77373374464 182485778432 .leaf .leaf .leaf .leaf)) (.splitST 77373374464 362824073216 .leaf .leaf .leaf .leaf)) (.splitST 77373374464 723500662784 .leaf .leaf .leaf .leaf)) .leaf) .leaf) .prune (.splitT 1925755961344 (.splitT 963951722496 (.splitT 483049603072 (.splitT 242598543360 (.splitT 122373013504 (.splitT 62260248576 .prune (.splitST 154679640064 92316631040 .prune .leaf .prune .prune)) (.splitST 154679640064 182485778432 (.splitST 128910884864 152429395968 .leaf .leaf .leaf .leaf) .leaf (.splitST 180448395264 152429395968 .prune .leaf .prune .leaf) (.splitST 180448395264 212542160896 .leaf .leaf .leaf .leaf))) (.splitST 154679640064 362824073216 (.splitST 128910884864 302711308288 .leaf .leaf .leaf .leaf) .leaf (.splitST 180448395264 302711308288 .leaf .leaf .leaf .leaf) (.splitST 180448395264 422936838144 .leaf .leaf .leaf .leaf))) (.splitST 154679640064 723500662784 .leaf .leaf .leaf .leaf)) (.splitST 154679640064 1444853841920 .leaf .leaf .leaf .leaf)) .leaf) .leaf) (.splitT 3849364439040 (.splitT 1925755961344 (.splitT 963951722496 (.splitT 483049603072 (.splitT 242598543360 (.splitT 122373013504 .prune (.splitST 309292171264 182485778432 .prune (.splitST 257754660864 212542160896 .leaf .leaf .prune .prune) .prune .prune)) (.splitST 309292171264 362824073216 (.splitST 257754660864 302711308288 (.splitST 231985905664 272654925824 .leaf .leaf .leaf .leaf) (.splitST 231985905664 332767690752 .leaf .leaf .leaf .leaf) (.splitST 283523416064 272654925824 .leaf .leaf .prune .leaf) (.splitST 283523416064 332767690752 .leaf .leaf .leaf .leaf)) (.splitST 257754660864 422936838144 (.splitST 231985905664 392880455680 .leaf .leaf .leaf .leaf) .leaf (.splitST 283523416064 392880455680 .leaf .leaf .leaf .leaf) (.splitST 283523416064 452993220608 .leaf .leaf .leaf .leaf)) (.splitST 360829681664 302711308288 .prune (.splitST 335060926464 332767690752 (.splitST 322176548864 317739499520 .leaf .leaf .prune .leaf) (.splitST 322176548864 347795881984 .leaf .leaf .leaf .leaf) .prune (.splitST 347945304064 347795881984 .leaf .leaf .prune .leaf)) .prune (.splitST 386598436864 332767690752 .prune (.splitST 373714059264 347795881984 .prune .leaf .prune .prune) .prune .prune)) (.splitST 360829681664 422936838144 (.splitST 335060926464 392880455680 (.splitST 322176548864 377852264448 .leaf .leaf .leaf .leaf) .leaf (.splitST 347945304064 377852264448 .leaf .leaf .leaf .leaf) (.splitST 347945304064 407908646912 .leaf .leaf .leaf .leaf)) (.splitST 335060926464 452993220608 .leaf .leaf (.splitST 347945304064 437965029376 .leaf .leaf .leaf .leaf) .leaf) (.splitST 386598436864 392880455680 (.splitST 373714059264 377852264448 .leaf .leaf .leaf .leaf) (.splitST 373714059264 407908646912 .leaf .leaf .leaf .leaf) (.splitST 399482814464 377852264448 .prune .leaf .prune .prune) (.splitST 399482814464 407908646912 .leaf .leaf .leaf .leaf)) (.splitST 386598436864 452993220608 (.splitST 373714059264 437965029376 .leaf .leaf .leaf .leaf) .leaf (.splitST 399482814464 437965029376 .leaf .leaf .leaf .leaf) (.splitST 399482814464 468021411840 .leaf .leaf .leaf .leaf))))) (.splitST 309292171264 723500662784 (.splitST 257754660864 603275132928 .leaf .leaf (.splitST 283523416064 543162368000 .leaf .leaf .leaf .leaf) .leaf) (.splitST 257754660864 843726192640 .leaf .leaf .leaf .leaf) (.splitST 360829681664 603275132928 (.splitST 335060926464 543162368000 .leaf .leaf .leaf .leaf) .leaf (.splitST 386598436864 543162368000 .leaf .leaf .leaf .leaf) .leaf) (.splitST 360829681664 843726192640 .leaf .leaf .leaf .leaf))) (.splitST 309292171264 1444853841920 .leaf .leaf .leaf .leaf)) .leaf) .leaf)) (.splitT 3849364439040 (.splitT 1925755961344 (.splitT 963951722496 (.splitT 483049603072 (.splitT 242598543360 .prune (.splitST 618517233664 362824073216 .prune (.splitST 515442212864 422936838144 (.splitST 463904702464 392880455680 .prune (.splitST 438135947264 407908646912 .prune (.splitST 425251569664 415422742528 .leaf .leaf .prune .prune) .prune .prune) .prune .prune) (.splitST 463904702464 452993220608 (.splitST 438135947264 437965029376 (.splitST 425251569664 430450933760 .leaf .leaf .leaf .leaf) (.splitST 425251569664 445479124992 .leaf .leaf .leaf .leaf) .prune .leaf) (.splitST 438135947264 468021411840 .leaf .leaf .leaf .leaf) .prune (.splitST 489673457664 468021411840 .leaf .leaf .prune .prune)) .prune .prune) .prune .prune)) (.splitST 618517233664 723500662784 (.splitST 515442212864 603275132928 (.splitST 463904702464 543162368000 (.splitST 438135947264 513105985536 .leaf .leaf .leaf .leaf) .leaf (.splitST 489673457664 513105985536 .leaf .leaf .leaf .leaf) .leaf) (.splitST 463904702464 663387897856 .leaf .leaf .leaf .leaf) (.splitST 566979723264 543162368000 .leaf .leaf .prune .leaf) .leaf) (.splitST 515442212864 843726192640 .leaf .leaf .leaf .leaf) (.splitST 721592254464 603275132928 .prune .leaf .prune .leaf) .leaf)) (.splitST 618517233664 1444853841920 (.splitST 515442212864 1204402782208 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf) .leaf)) (.splitT 3849364439040 (.splitT 1925755961344 (.splitT 963951722496 (.splitT 483049603072 .prune (.splitST 1236967358464 723500662784 .prune .leaf .prune .prune)) (.splitST 1236967358464 1444853841920 .leaf .leaf .leaf .leaf)) .leaf) .leaf))

theorem checkCase2_ok : checkCase2 = true := by decide +kernel
theorem checkCase2b_ok : checkCase2b = true := by decide +kernel
theorem checkW15Tree_ok : checkW15Tree w15Tree 1073741824 2199023255552 = true := by decide +kernel
theorem checkG32Tree_ok : checkG32Tree g32Tree 8589934592 549755813888 = true := by decide +kernel
theorem checkBoxTree_ok :
    checkBoxTree mainBoxTree 67108864 1649267441664 2147483648 7696581394432 = true := by
  decide +kernel

/-! ### 8. Soundness of certificate checkers and exported theorems -/

theorem cert_case2 : 1 / (2 * m0) < beta0 * W0 (3 / 2) := by
  have h := checkCase2_ok
  unfold checkCase2 at h
  cases hw : ivW0 (ivPoint (3 * S / 2)) with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    have hpt : evalInt (3 * S / 2) = (3 : ℝ) / 2 := by
      unfold evalInt S; norm_num
    have hwMem : w.Mem (W0 (3 / 2)) := by
      simpa [hpt] using ivW0_mem (ivPoint_mem (3 * S / 2)) hw
    have hrhs := ivMul_mem ivBeta0_mem hwMem
    have hlt : evalInt ivAlpha0.hi < evalInt (ivMul ivBeta0 w).lo := evalInt_strictMono h
    rw [← alpha0_eq]
    linarith [ivAlpha0_mem.2, hrhs.1]

theorem cert_case2b : 1 / (2 * m0) < beta0 * Real.sqrt (W0 (7 / 32) * W0 7) := by
  have h := checkCase2b_ok
  unfold checkCase2b at h
  cases hw1 : ivW0 (ivPoint (7 * S / 32)) with
  | none => simp [hw1] at h
  | some w1 =>
    cases hw2 : ivW0 (ivPoint (7 * S)) with
    | none => simp [hw1, hw2] at h
    | some w2 =>
      simp [hw1, hw2] at h
      have hpt1 : evalInt (7 * S / 32) = (7 : ℝ) / 32 := by
        unfold evalInt S; norm_num
      have hpt2 : evalInt (7 * S) = (7 : ℝ) := by
        unfold evalInt S; norm_num
      have hw1Mem : w1.Mem (W0 (7 / 32)) := by
        simpa [hpt1] using ivW0_mem (ivPoint_mem (7 * S / 32)) hw1
      have hw2Mem : w2.Mem (W0 7) := by
        simpa [hpt2] using ivW0_mem (ivPoint_mem (7 * S)) hw2
      have hrhs := ivMul_mem ivBeta0_mem (ivSqrt_mem (ivMul_mem hw1Mem hw2Mem))
      have hlt : evalInt ivAlpha0.hi < evalInt (ivMul ivBeta0 (ivSqrt (ivMul w1 w2))).lo :=
        evalInt_strictMono h
      rw [← alpha0_eq]
      linarith [ivAlpha0_mem.2, hrhs.1]

lemma checkW15Tree_sound
    (hW_mono : ∀ {u v}, 0 < u → u ≤ v → W0 u ≤ W0 v)
    (hG_mono : ∀ {u v}, 0 < u → u ≤ v → G u ≤ G v) :
    ∀ (t : IvTree1D) (a b : Int), checkW15Tree t a b = true →
      ∀ v, evalInt a ≤ v → v ≤ evalInt b → (3 / 2) * G v ≤ W0 v := by
  intro t
  induction t with
  | leaf =>
    intro a b h v hva hvb
    unfold checkW15Tree at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hwa : ivW0 (ivPoint a) with
      | none => simp [hwa] at h
      | some wa =>
        cases hgb : ivG (ivPoint b) with
        | none => simp [hwa, hgb] at h
        | some gb =>
          simp [hwa, hgb] at h
          have haPos : 0 < evalInt a := by
            simpa [evalInt_zero] using evalInt_strictMono hc.1
          have hvPos : 0 < v := lt_of_lt_of_le haPos hva
          have hwaM := ivW0_mem (ivPoint_mem a) hwa
          have hgbM := ivG_mem (ivPoint_mem b) hgb
          have hW : W0 (evalInt a) ≤ W0 v := hW_mono haPos hva
          have hG : G v ≤ G (evalInt b) := hG_mono hvPos hvb
          have hineq : 3 * evalInt gb.hi ≤ 2 * evalInt wa.lo := by
            have := evalInt_mono h
            simpa [evalInt_mul_int] using this
          linarith [hwaM.1, hgbM.2]
  | split m l r ihl ihr =>
    intro a b h v hva hvb
    unfold checkW15Tree at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
    rcases le_or_gt v (evalInt m) with hvm | hmv
    · exact ihl a m hl v hva hvm
    · exact ihr m b hr v (le_of_lt hmv) hvb

theorem cert_w15_mid
    (hW_mono : ∀ {u v}, 0 < u → u ≤ v → W0 u ≤ W0 v)
    (hG_mono : ∀ {u v}, 0 < u → u ≤ v → G u ≤ G v) :
    ∀ v ∈ Set.Icc ((1 : ℝ) / 1024) 2, (3 / 2) * G v ≤ W0 v := by
  intro v hv
  have ha : evalInt 1073741824 = (1 : ℝ) / 1024 := by unfold evalInt S; norm_num
  have hb : evalInt 2199023255552 = (2 : ℝ) := by unfold evalInt S; norm_num
  exact checkW15Tree_sound hW_mono hG_mono w15Tree 1073741824 2199023255552
    checkW15Tree_ok v (ha ▸ hv.1) (hb ▸ hv.2)

lemma checkG32Tree_sound
    (hG_mono : ∀ {u v}, 0 < u → u ≤ v → G u ≤ G v) :
    ∀ (t : IvTree1D) (a b : Int), checkG32Tree t a b = true →
      ∀ v, evalInt a ≤ v → v ≤ evalInt b → 9 * G v ≤ G (32 * v) := by
  intro t
  induction t with
  | leaf =>
    intro a b h v hva hvb
    unfold checkG32Tree at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hgb : ivG (ivPoint b) with
      | none => simp [hgb] at h
      | some gb =>
        cases hg32 : ivG (ivPoint (32 * a)) with
        | none => simp [hgb, hg32] at h
        | some g32a =>
          simp [hgb, hg32] at h
          have haPos : 0 < evalInt a := by
            simpa [evalInt_zero] using evalInt_strictMono hc.1
          have hvPos : 0 < v := lt_of_lt_of_le haPos hva
          have hgbM := ivG_mem (ivPoint_mem b) hgb
          have hg32M : g32a.Mem (G (32 * evalInt a)) := by
            simpa [evalInt_mul_int] using ivG_mem (ivPoint_mem (32 * a)) hg32
          have hG1 : G v ≤ G (evalInt b) := hG_mono hvPos hvb
          have hG2 : G (32 * evalInt a) ≤ G (32 * v) :=
            hG_mono (by linarith) (by linarith)
          have hineq : 9 * evalInt gb.hi ≤ evalInt g32a.lo := by
            have := evalInt_mono h
            simpa [evalInt_mul_int] using this
          linarith [hgbM.2, hg32M.1]
  | split m l r ihl ihr =>
    intro a b h v hva hvb
    unfold checkG32Tree at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
    rcases le_or_gt v (evalInt m) with hvm | hmv
    · exact ihl a m hl v hva hvm
    · exact ihr m b hr v (le_of_lt hmv) hvb

theorem cert_g32_mid
    (hG_mono : ∀ {u v}, 0 < u → u ≤ v → G u ≤ G v) :
    ∀ v ∈ Set.Icc ((1 : ℝ) / 128) (1 / 2), 9 * G v ≤ G (32 * v) := by
  intro v hv
  have ha : evalInt 8589934592 = (1 : ℝ) / 128 := by unfold evalInt S; norm_num
  have hb : evalInt 549755813888 = (1 : ℝ) / 2 := by unfold evalInt S; norm_num
  exact checkG32Tree_sound hG_mono g32Tree 8589934592 549755813888
    checkG32Tree_ok v (ha ▸ hv.1) (hb ▸ hv.2)

/-- Bilinear positivity on a rectangle from positivity at the 4 corners. -/
lemma bilinear_pos_of_corners
    (B : ℝ → ℝ → ℝ) {s1 s2 t1 t2 s σ : ℝ}
    (hs12 : s1 < s2) (ht12 : t1 < t2)
    (hs1 : s1 ≤ s) (hs2 : s ≤ s2) (ht1 : t1 ≤ σ) (ht2 : σ ≤ t2)
    (hconst : ∃ c00 c10 c01 c11, ∀ u v, B u v = c00 + c10 * u + c01 * v + c11 * u * v)
    (h11 : 0 < B s1 t1) (h12 : 0 < B s1 t2) (h21 : 0 < B s2 t1) (h22 : 0 < B s2 t2) :
    0 < B s σ := by
  rcases hconst with ⟨c00, c10, c01, c11, hB⟩
  set lam : ℝ := (s - s1) / (s2 - s1)
  set mu : ℝ := (σ - t1) / (t2 - t1)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hmu0 : 0 ≤ mu := div_nonneg (by linarith) (by linarith)
  have hmu1 : mu ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsEq : s = (1 - lam) * s1 + lam * s2 := by
    dsimp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hs12)]; ring
  have htEq : σ = (1 - mu) * t1 + mu * t2 := by
    dsimp only [mu]; field_simp [ne_of_gt (sub_pos.mpr ht12)]; ring
  have hexpand : B s σ =
      (1 - lam) * (1 - mu) * B s1 t1 +
      (1 - lam) * mu * B s1 t2 +
      lam * (1 - mu) * B s2 t1 +
      lam * mu * B s2 t2 := by
    rw [hB, hB, hB, hB, hB, hsEq, htEq]; ring
  rw [hexpand]
  set m := min (min (B s1 t1) (B s1 t2)) (min (B s2 t1) (B s2 t2))
  have hmPos : 0 < m := lt_min (lt_min h11 h12) (lt_min h21 h22)
  have hm11 : m ≤ B s1 t1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm12 : m ≤ B s1 t2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm21 : m ≤ B s2 t1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm22 : m ≤ B s2 t2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1 : 0 ≤ (1 - lam) * (1 - mu) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - lam) * mu := mul_nonneg (by linarith) hmu0
  have h3 : 0 ≤ lam * (1 - mu) := mul_nonneg hlam0 (by linarith)
  have h4 : 0 ≤ lam * mu := mul_nonneg hlam0 hmu0
  have hsum : (1 - lam) * (1 - mu) * m + (1 - lam) * mu * m +
      lam * (1 - mu) * m + lam * mu * m = m := by ring
  nlinarith

lemma W0_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ W0 u := by
  unfold W0 q0
  have h1 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h2 : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hg := g0_mem_Icc (le_of_lt h1) (le_of_lt h2)
  exact mul_nonneg (le_of_lt (Real.exp_pos (2 * u))) (H_nonneg hg.1 hg.2)

lemma checkCorner_sound
    {a b gaLo gbLo cs ms sm ct mt tm as0 ls s1 at0 lt t1 s t : Int}
    (hab : a < b)
    (h : checkCorner a b gaLo gbLo cs ms sm ct mt tm as0 ls s1 at0 lt t1 s t = true) :
    0 ≤ evalInt as0 + evalInt ls * (evalInt s - evalInt s1) ∧
    0 ≤ evalInt at0 + evalInt lt * (evalInt t - evalInt t1) ∧
    0 < alpha0 * (((evalInt b - (evalInt s + evalInt t)) * evalInt gaLo +
          ((evalInt s + evalInt t) - evalInt a) * evalInt gbLo) / (evalInt b - evalInt a) -
          (evalInt cs + evalInt ms * (evalInt s - evalInt sm)) -
          (evalInt ct + evalInt mt * (evalInt t - evalInt tm))) +
        beta0 * (evalInt as0 + evalInt ls * (evalInt s - evalInt s1)) *
          (evalInt at0 + evalInt lt * (evalInt t - evalInt t1)) := by
  unfold checkCorner at h
  dsimp only at h
  split_ifs at h with hnn
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
    rcases hnn with ⟨hws0, hwt0⟩
    simp only [decide_eq_true_eq] at h
    set u := s + t
    set gSumLo := divFloor ((b - u) * gaLo + (u - a) * gbLo) (b - a)
    set gsHi := cs + divCeil (ms * (s - sm)) S
    set gtHi := ct + divCeil (mt * (t - tm)) S
    set gDiffLo := gSumLo - gsHi - gtHi
    set wsLo := as0 + divFloor (ls * (s - s1)) S
    set wtLo := at0 + divFloor (lt * (t - t1)) S
    have hbaPos : (0 : Int) < b - a := by omega
    have hbaR : (0 : ℝ) < evalInt b - evalInt a := by
      have := evalInt_strictMono hab; linarith
    have hgSum : evalInt gSumLo ≤
        ((evalInt b - (evalInt s + evalInt t)) * evalInt gaLo +
         ((evalInt s + evalInt t) - evalInt a) * evalInt gbLo) / (evalInt b - evalInt a) := by
      have h1 := evalInt_divFloor_pos ((b - u) * gaLo + (u - a) * gbLo) (b - a) hbaPos
      have h2 : evalInt ((b - u) * gaLo + (u - a) * gbLo) / ((b - a : Int) : ℝ) =
          ((evalInt b - (evalInt s + evalInt t)) * evalInt gaLo +
           ((evalInt s + evalInt t) - evalInt a) * evalInt gbLo) / (evalInt b - evalInt a) := by
        unfold evalInt; simp only [u]; push_cast
        have hS : (S : ℝ) ≠ 0 := ne_of_gt S_pos
        have hba' : ((b : ℝ) - (a : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hbaPos)
        field_simp
      linarith
    have hgs : evalInt cs + evalInt ms * (evalInt s - evalInt sm) ≤ evalInt gsHi := by
      simp only [gsHi, evalInt_add]
      have := mul_le_evalInt_divCeil ms (s - sm)
      rw [evalInt_sub] at this
      linarith
    have hgt : evalInt ct + evalInt mt * (evalInt t - evalInt tm) ≤ evalInt gtHi := by
      simp only [gtHi, evalInt_add]
      have := mul_le_evalInt_divCeil mt (t - tm)
      rw [evalInt_sub] at this
      linarith
    have hgDiff : evalInt gDiffLo ≤
        ((evalInt b - (evalInt s + evalInt t)) * evalInt gaLo +
         ((evalInt s + evalInt t) - evalInt a) * evalInt gbLo) / (evalInt b - evalInt a) -
        (evalInt cs + evalInt ms * (evalInt s - evalInt sm)) -
        (evalInt ct + evalInt mt * (evalInt t - evalInt tm)) := by
      simp only [gDiffLo, evalInt_sub]; linarith
    have hws : evalInt wsLo ≤ evalInt as0 + evalInt ls * (evalInt s - evalInt s1) := by
      simp only [wsLo, evalInt_add]
      have := evalInt_divFloor_mul ls (s - s1)
      rw [evalInt_sub] at this
      linarith
    have hwt : evalInt wtLo ≤ evalInt at0 + evalInt lt * (evalInt t - evalInt t1) := by
      simp only [wtLo, evalInt_add]
      have := evalInt_divFloor_mul lt (t - t1)
      rw [evalInt_sub] at this
      linarith
    have hwsR0 : 0 ≤ evalInt wsLo := by simpa [evalInt_zero] using evalInt_mono hws0
    have hwtR0 : 0 ≤ evalInt wtLo := by simpa [evalInt_zero] using evalInt_mono hwt0
    have hterm1 := ivMul_mem ivAlpha0_mem (ivPoint_mem gDiffLo)
    have hterm2 := ivMul_mem ivBeta0_mem (ivMul_mem (ivPoint_mem wsLo) (ivPoint_mem wtLo))
    have hpos : (0 : ℝ) < evalInt (ivMul ivAlpha0 ⟨gDiffLo, gDiffLo⟩).lo +
        evalInt (ivMul ivBeta0 (ivMul ⟨wsLo, wsLo⟩ ⟨wtLo, wtLo⟩)).lo := by
      have := evalInt_strictMono h
      rwa [evalInt_zero, evalInt_add] at this
    have hprod : evalInt wsLo * evalInt wtLo ≤
        (evalInt as0 + evalInt ls * (evalInt s - evalInt s1)) *
        (evalInt at0 + evalInt lt * (evalInt t - evalInt t1)) :=
      mul_le_mul hws hwt hwtR0 (le_trans hwsR0 hws)
    refine ⟨le_trans hwsR0 hws, le_trans hwtR0 hwt, ?_⟩
    have haP := alpha0_pos
    have hbP := beta0_pos
    have h1' : evalInt (ivMul ivAlpha0 ⟨gDiffLo, gDiffLo⟩).lo ≤ alpha0 * evalInt gDiffLo :=
      hterm1.1
    have h2' : evalInt (ivMul ivBeta0 (ivMul ⟨wsLo, wsLo⟩ ⟨wtLo, wtLo⟩)).lo ≤
        beta0 * (evalInt wsLo * evalInt wtLo) := hterm2.1
    nlinarith

lemma slope_spec {u1 u2 wLo L : Int} {w2 : Iv}
    (hw2 : w2.Mem (W0 (evalInt u2)))
    (hwLo : evalInt wLo ≤ W0pBound (evalInt u1) (evalInt u2))
    (hL : (if 0 ≤ wLo then
            if 0 < (ivSqrt w2).hi then some (divFloor (wLo * S) (2 * (ivSqrt w2).hi)) else none
          else
            if 0 < (ivSqrt w2).lo then some (divFloor (wLo * S) (2 * (ivSqrt w2).lo)) else none)
          = some L) :
    2 * Real.sqrt (W0 (evalInt u2)) * evalInt L ≤ W0pBound (evalInt u1) (evalInt u2) := by
  have hsw2 := ivSqrt_mem hw2
  have hsq0 : 0 ≤ Real.sqrt (W0 (evalInt u2)) := Real.sqrt_nonneg _
  split_ifs at hL with hsign hpos1 hpos2
  · cases hL
    have hdenPos : (0 : Int) < 2 * (ivSqrt w2).hi := by omega
    have hL0 : 0 ≤ divFloor (wLo * S) (2 * (ivSqrt w2).hi) :=
      divFloor_nonneg (mul_nonneg hsign (le_of_lt S_pos_int)) hdenPos
    have hLR0 : 0 ≤ evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).hi)) := by
      simpa [evalInt_zero] using evalInt_mono hL0
    have hdiv := divFloor_le_div (a := wLo * S) hdenPos
    have hS := S_pos
    have hdenR : (0 : ℝ) < 2 * evalInt (ivSqrt w2).hi := by
      have : 0 < evalInt (ivSqrt w2).hi := by
        simpa [evalInt_zero] using evalInt_strictMono hpos1
      linarith
    have hLle : evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).hi)) ≤
        evalInt wLo / (2 * evalInt (ivSqrt w2).hi) := by
      unfold evalInt
      have h1 : (divFloor (wLo * S) (2 * (ivSqrt w2).hi) : ℝ) / (S : ℝ) ≤
          (((wLo * S : Int) : ℝ) / ((2 * (ivSqrt w2).hi : Int) : ℝ)) / (S : ℝ) :=
        div_le_div_of_nonneg_right hdiv (le_of_lt hS)
      have h2 : (((wLo * S : Int) : ℝ) / ((2 * (ivSqrt w2).hi : Int) : ℝ)) / (S : ℝ) =
          ((wLo : ℝ) / (S : ℝ)) / (2 * (((ivSqrt w2).hi : ℝ) / (S : ℝ))) := by
        push_cast
        have hS' : (S : ℝ) ≠ 0 := ne_of_gt hS
        have hd' : ((ivSqrt w2).hi : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hpos1)
        field_simp
      linarith
    have hmul : 2 * evalInt (ivSqrt w2).hi * evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).hi)) ≤
        evalInt wLo := by
      rwa [le_div_iff₀' hdenR] at hLle
    have hstep : 2 * Real.sqrt (W0 (evalInt u2)) *
        evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).hi)) ≤
        2 * evalInt (ivSqrt w2).hi * evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).hi)) := by
      nlinarith [hsw2.2, hLR0]
    linarith
  · cases hL
    have hdenPos : (0 : Int) < 2 * (ivSqrt w2).lo := by omega
    have hLle0 : evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).lo)) ≤ 0 := by
      have hdiv := divFloor_le_div (a := wLo * S) hdenPos
      have hS := S_pos
      have hwNeg : (wLo : ℝ) < 0 := by
        have : wLo < 0 := by omega
        exact_mod_cast this
      have hdR : (0 : ℝ) < ((2 * (ivSqrt w2).lo : Int) : ℝ) := Int.cast_pos.mpr hdenPos
      unfold evalInt
      have hnum : ((wLo * S : Int) : ℝ) ≤ 0 := by push_cast; nlinarith
      have h1 : (divFloor (wLo * S) (2 * (ivSqrt w2).lo) : ℝ) ≤ 0 :=
        le_trans hdiv (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hdR))
      exact div_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hS)
    have hdiv := divFloor_le_div (a := wLo * S) hdenPos
    have hS := S_pos
    have hdenR : (0 : ℝ) < 2 * evalInt (ivSqrt w2).lo := by
      have : 0 < evalInt (ivSqrt w2).lo := by
        simpa [evalInt_zero] using evalInt_strictMono hpos2
      linarith
    have hLle : evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).lo)) ≤
        evalInt wLo / (2 * evalInt (ivSqrt w2).lo) := by
      unfold evalInt
      have h1 : (divFloor (wLo * S) (2 * (ivSqrt w2).lo) : ℝ) / (S : ℝ) ≤
          (((wLo * S : Int) : ℝ) / ((2 * (ivSqrt w2).lo : Int) : ℝ)) / (S : ℝ) :=
        div_le_div_of_nonneg_right hdiv (le_of_lt hS)
      have h2 : (((wLo * S : Int) : ℝ) / ((2 * (ivSqrt w2).lo : Int) : ℝ)) / (S : ℝ) =
          ((wLo : ℝ) / (S : ℝ)) / (2 * (((ivSqrt w2).lo : ℝ) / (S : ℝ))) := by
        push_cast
        have hS' : (S : ℝ) ≠ 0 := ne_of_gt hS
        have hd' : ((ivSqrt w2).lo : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hpos2)
        field_simp
      linarith
    have hmul : 2 * evalInt (ivSqrt w2).lo * evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).lo)) ≤
        evalInt wLo := by
      rwa [le_div_iff₀' hdenR] at hLle
    have hstep : 2 * Real.sqrt (W0 (evalInt u2)) *
        evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).lo)) ≤
        2 * evalInt (ivSqrt w2).lo * evalInt (divFloor (wLo * S) (2 * (ivSqrt w2).lo)) := by
      nlinarith [hsw2.1, hLle0]
    linarith

lemma checkBoxLeaf_sound
    (hG_tan : ∀ {u u0}, 0 < u → 0 < u0 → G u ≤ G u0 + Gp u0 * (u - u0))
    (hG_sec : ∀ {a b u}, 0 < a → a < b → a ≤ u → u ≤ b →
      ((b - u) * G a + (u - a) * G b) / (b - a) ≤ G u)
    (hW_lin : ∀ {u1 u2 L u}, 0 < u1 → u1 ≤ u → u ≤ u2 →
      2 * Real.sqrt (W0 u2) * L ≤ W0pBound u1 u2 →
      Real.sqrt (W0 u1) + L * (u - u1) ≤ Real.sqrt (W0 u))
    {s1 s2 t1 t2 : Int} (h : checkBoxLeaf s1 s2 t1 t2 = true)
    {s σ : ℝ} (hs1 : evalInt s1 ≤ s) (hs2 : s ≤ evalInt s2)
    (ht1 : evalInt t1 ≤ σ) (ht2 : σ ≤ evalInt t2) :
    0 < F0 s σ := by
  unfold checkBoxLeaf at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hs1Pos, hs12⟩, ht1Pos⟩, ht12⟩
    set a := s1 + t1
    set b := s2 + t2
    set sm := divFloor (s1 + s2) 2
    set tm := divFloor (t1 + t2) 2
    cases hga : ivG (ivPoint a) with
    | none => simp [a, b, sm, tm, hga] at h
    | some ga =>
      cases hgb : ivG (ivPoint b) with
      | none => simp [a, b, sm, tm, hga, hgb] at h
      | some gb =>
        cases hgsm : ivG (ivPoint sm) with
        | none => simp [a, b, sm, tm, hga, hgb, hgsm] at h
        | some gsm =>
          cases hgpsm : ivGp (ivPoint sm) with
          | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm] at h
          | some gpsm =>
            cases hgtm : ivG (ivPoint tm) with
            | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm] at h
            | some gtm =>
              cases hgptm : ivGp (ivPoint tm) with
              | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm] at h
              | some gptm =>
                cases hws1 : ivW0 (ivPoint s1) with
                | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm, hws1] at h
                | some ws1 =>
                  cases hws2 : ivW0 (ivPoint s2) with
                  | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm, hws1, hws2] at h
                  | some ws2 =>
                    cases hwps : ivW0pLo s1 s2 with
                    | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm, hws1, hws2, hwps] at h
                    | some wpsLo =>
                      cases hwt1 : ivW0 (ivPoint t1) with
                      | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm, hws1, hws2, hwps, hwt1] at h
                      | some wt1 =>
                        cases hwt2 : ivW0 (ivPoint t2) with
                        | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm, hws1, hws2, hwps, hwt1, hwt2] at h
                        | some wt2 =>
                          cases hwpt : ivW0pLo t1 t2 with
                          | none => simp [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm, hws1, hws2, hwps, hwt1, hwt2, hwpt] at h
                          | some wptLo =>
                            simp only [a, b, sm, tm, hga, hgb, hgsm, hgpsm, hgtm, hgptm,
                              hws1, hws2, hwps, hwt1, hwt2, hwpt] at h
                            set lsOpt : Option Int :=
                              if 0 ≤ wpsLo then
                                if 0 < (ivSqrt ws2).hi then some (divFloor (wpsLo * S) (2 * (ivSqrt ws2).hi)) else none
                              else
                                if 0 < (ivSqrt ws2).lo then some (divFloor (wpsLo * S) (2 * (ivSqrt ws2).lo)) else none
                            set ltOpt : Option Int :=
                              if 0 ≤ wptLo then
                                if 0 < (ivSqrt wt2).hi then some (divFloor (wptLo * S) (2 * (ivSqrt wt2).hi)) else none
                              else
                                if 0 < (ivSqrt wt2).lo then some (divFloor (wptLo * S) (2 * (ivSqrt wt2).lo)) else none
                            cases hls : lsOpt with
                            | none => simp [hls] at h
                            | some ls =>
                              cases hlt : ltOpt with
                              | none => simp [hls, hlt] at h
                              | some lt =>
                                simp only [hls, hlt, Bool.and_eq_true] at h
                                rcases h with ⟨⟨⟨hc11, hc12⟩, hc21⟩, hc22⟩
                                set cs := gsm.hi + divCeil ((gpsm.hi - gpsm.lo) * (s2 - sm)) S
                                set ct := gtm.hi + divCeil ((gptm.hi - gptm.lo) * (t2 - tm)) S
                                have hab : a < b := by omega
                                have h11 := checkCorner_sound hab hc11
                                have h12 := checkCorner_sound hab hc12
                                have h21 := checkCorner_sound hab hc21
                                have h22 := checkCorner_sound hab hc22
                                let B : ℝ → ℝ → ℝ := fun u v =>
                                  alpha0 * (((evalInt b - (u + v)) * evalInt ga.lo +
                                      ((u + v) - evalInt a) * evalInt gb.lo) / (evalInt b - evalInt a) -
                                      (evalInt cs + evalInt gpsm.lo * (u - evalInt sm)) -
                                      (evalInt ct + evalInt gptm.lo * (v - evalInt tm))) +
                                    beta0 * (evalInt (ivSqrt ws1).lo + evalInt ls * (u - evalInt s1)) *
                                      (evalInt (ivSqrt wt1).lo + evalInt lt * (v - evalInt t1))
                                have hBpos : 0 < B s σ := by
                                  apply bilinear_pos_of_corners B (evalInt_strictMono hs12)
                                    (evalInt_strictMono ht12) hs1 hs2 ht1 ht2
                                  · refine ⟨
                                      alpha0 * ((evalInt b * evalInt ga.lo - evalInt a * evalInt gb.lo) /
                                          (evalInt b - evalInt a) -
                                          (evalInt cs - evalInt gpsm.lo * evalInt sm) -
                                          (evalInt ct - evalInt gptm.lo * evalInt tm)) +
                                        beta0 * (evalInt (ivSqrt ws1).lo - evalInt ls * evalInt s1) *
                                          (evalInt (ivSqrt wt1).lo - evalInt lt * evalInt t1),
                                      alpha0 * ((evalInt gb.lo - evalInt ga.lo) / (evalInt b - evalInt a) -
                                          evalInt gpsm.lo) +
                                        beta0 * evalInt ls *
                                          (evalInt (ivSqrt wt1).lo - evalInt lt * evalInt t1),
                                      alpha0 * ((evalInt gb.lo - evalInt ga.lo) / (evalInt b - evalInt a) -
                                          evalInt gptm.lo) +
                                        beta0 * (evalInt (ivSqrt ws1).lo - evalInt ls * evalInt s1) *
                                          evalInt lt,
                                      beta0 * evalInt ls * evalInt lt,
                                      ?_⟩
                                    intro u v
                                    dsimp only [B]
                                    have hbaNe : evalInt b - evalInt a ≠ 0 :=
                                      ne_of_gt (by linarith [evalInt_strictMono hab])
                                    field_simp [hbaNe]
                                    ring
                                  · exact h11.2.2
                                  · exact h12.2.2
                                  · exact h21.2.2
                                  · exact h22.2.2
                                -- Now show B s σ ≤ F0 s σ
                                have hs1R : 0 < evalInt s1 := by
                                  simpa [evalInt_zero] using evalInt_strictMono hs1Pos
                                have ht1R : 0 < evalInt t1 := by
                                  simpa [evalInt_zero] using evalInt_strictMono ht1Pos
                                have hsPos : 0 < s := lt_of_lt_of_le hs1R hs1
                                have htPos : 0 < σ := lt_of_lt_of_le ht1R ht1
                                have haPos : 0 < evalInt a := by
                                  simp only [a, evalInt_add]; linarith
                                have habR : evalInt a < evalInt b := evalInt_strictMono hab
                                have hgaM := ivG_mem (ivPoint_mem a) hga
                                have hgbM := ivG_mem (ivPoint_mem b) hgb
                                have hgSum_le :
                                    ((evalInt b - (s + σ)) * evalInt ga.lo +
                                     ((s + σ) - evalInt a) * evalInt gb.lo) / (evalInt b - evalInt a) ≤
                                    G (s + σ) := by
                                  have haLe : evalInt a ≤ s + σ := by simp only [a, evalInt_add]; linarith
                                  have hbLe : s + σ ≤ evalInt b := by simp only [b, evalInt_add]; linarith
                                  have hsec := hG_sec haPos habR haLe hbLe
                                  have hbaPos' : 0 < evalInt b - evalInt a := sub_pos.mpr habR
                                  have hnum : (evalInt b - (s + σ)) * evalInt ga.lo +
                                      ((s + σ) - evalInt a) * evalInt gb.lo ≤
                                      (evalInt b - (s + σ)) * G (evalInt a) +
                                      ((s + σ) - evalInt a) * G (evalInt b) := by
                                    nlinarith [hgaM.1, hgbM.1]
                                  exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hbaPos')) hsec
                                have hsmPos : 0 < evalInt sm := by
                                  have h1 : (1 : Int) ≤ sm :=
                                    (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 2)).mpr (by omega)
                                  have := evalInt_strictMono (lt_of_lt_of_le (by decide : (0 : Int) < 1) h1)
                                  rwa [evalInt_zero] at this
                                have htmPos : 0 < evalInt tm := by
                                  have h1 : (1 : Int) ≤ tm :=
                                    (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 2)).mpr (by omega)
                                  have := evalInt_strictMono (lt_of_lt_of_le (by decide : (0 : Int) < 1) h1)
                                  rwa [evalInt_zero] at this
                                have hsmLe : evalInt sm ≤ evalInt s2 := by
                                  have : sm * 2 ≤ s1 + s2 := divFloor_mul_le (by decide : (0 : Int) < 2)
                                  exact evalInt_mono (by omega)
                                have htmLe : evalInt tm ≤ evalInt t2 := by
                                  have : tm * 2 ≤ t1 + t2 := divFloor_mul_le (by decide : (0 : Int) < 2)
                                  exact evalInt_mono (by omega)
                                have hgsmM := ivG_mem (ivPoint_mem sm) hgsm
                                have hgpsmM := ivGp_mem (ivPoint_mem sm) hgpsm
                                have hGs_le : G s ≤ evalInt cs + evalInt gpsm.lo * (s - evalInt sm) := by
                                  have htan := hG_tan hsPos hsmPos
                                  have hce := mul_le_evalInt_divCeil (gpsm.hi - gpsm.lo) (s2 - sm)
                                  rw [evalInt_sub, evalInt_sub] at hce
                                  have hcs : evalInt cs = evalInt gsm.hi +
                                      evalInt (divCeil ((gpsm.hi - gpsm.lo) * (s2 - sm)) S) :=
                                    evalInt_add _ _
                                  have hdp0 : 0 ≤ Gp (evalInt sm) - evalInt gpsm.lo := by linarith only [hgpsmM.1]
                                  have hdp1 : Gp (evalInt sm) - evalInt gpsm.lo ≤
                                      evalInt gpsm.hi - evalInt gpsm.lo := by linarith only [hgpsmM.2]
                                  have hterm : (Gp (evalInt sm) - evalInt gpsm.lo) * (s - evalInt sm) ≤
                                      (evalInt gpsm.hi - evalInt gpsm.lo) * (evalInt s2 - evalInt sm) := by
                                    rcases le_or_gt 0 (s - evalInt sm) with hsp | hsn
                                    · nlinarith only [hdp0, hdp1, hs2, hsp]
                                    · nlinarith only [hdp0, hdp1, hsmLe, hsn]
                                  linarith only [htan, hce, hcs, hterm, hgsmM.2]
                                have hgtmM := ivG_mem (ivPoint_mem tm) hgtm
                                have hgptmM := ivGp_mem (ivPoint_mem tm) hgptm
                                have hGt_le : G σ ≤ evalInt ct + evalInt gptm.lo * (σ - evalInt tm) := by
                                  have htan := hG_tan htPos htmPos
                                  have hce := mul_le_evalInt_divCeil (gptm.hi - gptm.lo) (t2 - tm)
                                  rw [evalInt_sub, evalInt_sub] at hce
                                  have hct : evalInt ct = evalInt gtm.hi +
                                      evalInt (divCeil ((gptm.hi - gptm.lo) * (t2 - tm)) S) :=
                                    evalInt_add _ _
                                  have hdp0 : 0 ≤ Gp (evalInt tm) - evalInt gptm.lo := by linarith only [hgptmM.1]
                                  have hdp1 : Gp (evalInt tm) - evalInt gptm.lo ≤
                                      evalInt gptm.hi - evalInt gptm.lo := by linarith only [hgptmM.2]
                                  have hterm : (Gp (evalInt tm) - evalInt gptm.lo) * (σ - evalInt tm) ≤
                                      (evalInt gptm.hi - evalInt gptm.lo) * (evalInt t2 - evalInt tm) := by
                                    rcases le_or_gt 0 (σ - evalInt tm) with htp | htn
                                    · nlinarith only [hdp0, hdp1, ht2, htp]
                                    · nlinarith only [hdp0, hdp1, htmLe, htn]
                                  linarith only [htan, hce, hct, hterm, hgtmM.2]
                                have hsws1M := ivSqrt_mem (ivW0_mem (ivPoint_mem s1) hws1)
                                have hswt1M := ivSqrt_mem (ivW0_mem (ivPoint_mem t1) hwt1)
                                have hWs_le : evalInt (ivSqrt ws1).lo + evalInt ls * (s - evalInt s1) ≤
                                    Real.sqrt (W0 s) := by
                                  have hlin := hW_lin hs1R hs1 hs2
                                    (slope_spec (ivW0_mem (ivPoint_mem s2) hws2) (ivW0pLo_le hwps) hls)
                                  linarith only [hlin, hsws1M.1]
                                have hWt_le : evalInt (ivSqrt wt1).lo + evalInt lt * (σ - evalInt t1) ≤
                                    Real.sqrt (W0 σ) := by
                                  have hlin := hW_lin ht1R ht1 ht2
                                    (slope_spec (ivW0_mem (ivPoint_mem t2) hwt2) (ivW0pLo_le hwpt) hlt)
                                  linarith only [hlin, hswt1M.1]
                                have hWs_nn : 0 ≤ evalInt (ivSqrt ws1).lo + evalInt ls * (s - evalInt s1) := by
                                  have h0 := h11.1
                                  have h1 := h21.1
                                  have hs12R : 0 < evalInt s2 - evalInt s1 :=
                                    sub_pos.mpr (evalInt_strictMono hs12)
                                  set lam := (s - evalInt s1) / (evalInt s2 - evalInt s1)
                                  have hlam0 : 0 ≤ lam := div_nonneg (by linarith only [hs1]) (le_of_lt hs12R)
                                  have hlam1 : lam ≤ 1 := (div_le_one hs12R).mpr (by linarith only [hs2])
                                  have hlin : evalInt (ivSqrt ws1).lo + evalInt ls * (s - evalInt s1) =
                                      (1 - lam) * (evalInt (ivSqrt ws1).lo + evalInt ls * (evalInt s1 - evalInt s1)) +
                                      lam * (evalInt (ivSqrt ws1).lo + evalInt ls * (evalInt s2 - evalInt s1)) := by
                                    dsimp only [lam]; field_simp [ne_of_gt hs12R]; ring
                                  rw [hlin]; nlinarith only [h0, h1, hlam0, hlam1]
                                have hWt_nn : 0 ≤ evalInt (ivSqrt wt1).lo + evalInt lt * (σ - evalInt t1) := by
                                  have h0 := h11.2.1
                                  have h1 := h12.2.1
                                  have ht12R : 0 < evalInt t2 - evalInt t1 :=
                                    sub_pos.mpr (evalInt_strictMono ht12)
                                  set mu := (σ - evalInt t1) / (evalInt t2 - evalInt t1)
                                  have hmu0 : 0 ≤ mu := div_nonneg (by linarith only [ht1]) (le_of_lt ht12R)
                                  have hmu1 : mu ≤ 1 := (div_le_one ht12R).mpr (by linarith only [ht2])
                                  have hlin : evalInt (ivSqrt wt1).lo + evalInt lt * (σ - evalInt t1) =
                                      (1 - mu) * (evalInt (ivSqrt wt1).lo + evalInt lt * (evalInt t1 - evalInt t1)) +
                                      mu * (evalInt (ivSqrt wt1).lo + evalInt lt * (evalInt t2 - evalInt t1)) := by
                                    dsimp only [mu]; field_simp [ne_of_gt ht12R]; ring
                                  rw [hlin]; nlinarith only [h0, h1, hmu0, hmu1]
                                have hprod_le :
                                    (evalInt (ivSqrt ws1).lo + evalInt ls * (s - evalInt s1)) *
                                    (evalInt (ivSqrt wt1).lo + evalInt lt * (σ - evalInt t1)) ≤
                                    Real.sqrt (W0 s * W0 σ) := by
                                  rw [Real.sqrt_mul (W0_nonneg hsPos)]
                                  exact mul_le_mul hWs_le hWt_le hWt_nn (Real.sqrt_nonneg _)
                                have hF0 : F0 s σ =
                                    alpha0 * (G (s + σ) - G s - G σ) +
                                    beta0 * Real.sqrt (W0 s * W0 σ) := by
                                  unfold F0
                                  have hα := alpha0_eq
                                  rw [hα]; ring
                                rw [hF0]
                                have haP := alpha0_pos
                                have hbP := beta0_pos
                                dsimp only [B] at hBpos
                                nlinarith only [hBpos, hgSum_le, hGs_le, hGt_le, hprod_le, haP, hbP]

lemma checkBoxTree_sound
    (hG_tan : ∀ {u u0}, 0 < u → 0 < u0 → G u ≤ G u0 + Gp u0 * (u - u0))
    (hG_sec : ∀ {a b u}, 0 < a → a < b → a ≤ u → u ≤ b →
      ((b - u) * G a + (u - a) * G b) / (b - a) ≤ G u)
    (hW_lin : ∀ {u1 u2 L u}, 0 < u1 → u1 ≤ u → u ≤ u2 →
      2 * Real.sqrt (W0 u2) * L ≤ W0pBound u1 u2 →
      Real.sqrt (W0 u1) + L * (u - u1) ≤ Real.sqrt (W0 u)) :
    ∀ (t : BoxTree) (s1 s2 t1 t2 : Int), checkBoxTree t s1 s2 t1 t2 = true →
      ∀ s σ, evalInt s1 ≤ s → s ≤ evalInt s2 → evalInt t1 ≤ σ → σ ≤ evalInt t2 →
        s ≤ σ → σ ≤ 32 * s → 0 < F0 s σ := by
  intro t
  induction t with
  | prune =>
    intro s1 s2 t1 t2 h s σ hs1 hs2 ht1 ht2 hsσ hσ32
    unfold checkBoxTree at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | h32
    · have := evalInt_strictMono hlt; linarith
    · have := evalInt_strictMono h32
      rw [evalInt_mul_int] at this; norm_num at this; linarith
  | leaf =>
    intro s1 s2 t1 t2 h s σ hs1 hs2 ht1 ht2 _ _
    exact checkBoxLeaf_sound hG_tan hG_sec hW_lin h hs1 hs2 ht1 ht2
  | splitS m l r ihl ihr =>
    intro s1 s2 t1 t2 h s σ hs1 hs2 ht1 ht2 hsσ hσ32
    unfold checkBoxTree at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
    rcases le_or_gt s (evalInt m) with hsm | hms
    · exact ihl s1 m t1 t2 hl s σ hs1 hsm ht1 ht2 hsσ hσ32
    · exact ihr m s2 t1 t2 hr s σ (le_of_lt hms) hs2 ht1 ht2 hsσ hσ32
  | splitT m l r ihl ihr =>
    intro s1 s2 t1 t2 h s σ hs1 hs2 ht1 ht2 hsσ hσ32
    unfold checkBoxTree at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
    rcases le_or_gt σ (evalInt m) with htm | hmt
    · exact ihl s1 s2 t1 m hl s σ hs1 hs2 ht1 htm hsσ hσ32
    · exact ihr s1 s2 m t2 hr s σ hs1 hs2 (le_of_lt hmt) ht2 hsσ hσ32
  | splitST ms mt ll lr rl rr ihll ihlr ihrl ihrr =>
    intro s1 s2 t1 t2 h s σ hs1 hs2 ht1 ht2 hsσ hσ32
    unfold checkBoxTree at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hll⟩, hlr⟩, hrl⟩, hrr⟩
    rcases le_or_gt s (evalInt ms) with hsm | hms
    · rcases le_or_gt σ (evalInt mt) with htm | hmt
      · exact ihll s1 ms t1 mt hll s σ hs1 hsm ht1 htm hsσ hσ32
      · exact ihlr s1 ms mt t2 hlr s σ hs1 hsm (le_of_lt hmt) ht2 hsσ hσ32
    · rcases le_or_gt σ (evalInt mt) with htm | hmt
      · exact ihrl ms s2 t1 mt hrl s σ (le_of_lt hms) hs2 ht1 htm hsσ hσ32
      · exact ihrr ms s2 mt t2 hrr s σ (le_of_lt hms) hs2 (le_of_lt hmt) ht2 hsσ hσ32

theorem cert_compact_box
    (hG_tan : ∀ {u u0}, 0 < u → 0 < u0 → G u ≤ G u0 + Gp u0 * (u - u0))
    (hG_sec : ∀ {a b u}, 0 < a → a < b → a ≤ u → u ≤ b →
      ((b - u) * G a + (u - a) * G b) / (b - a) ≤ G u)
    (hW_lin : ∀ {u1 u2 L u}, 0 < u1 → u1 ≤ u → u ≤ u2 →
      2 * Real.sqrt (W0 u2) * L ≤
        2 * Real.exp (2 * u1) * (-Real.log (1 - q0 u2)) +
        (if 0 ≤ Real.log ((1 - q0 u1) / q0 u1)
         then 2 * tau0 * Real.exp (-u2) * (1 - Real.exp (-u1)) * Real.log ((1 - q0 u1) / q0 u1)
         else 2 * tau0 * Real.exp (-u1) * (1 - Real.exp (-u2)) * Real.log ((1 - q0 u1) / q0 u1)) →
      Real.sqrt (W0 u1) + L * (u - u1) ≤ Real.sqrt (W0 u)) :
    ∀ s σ, (1 : ℝ) / 16384 ≤ s → s ≤ 3 / 2 → (1 : ℝ) / 512 ≤ σ → σ ≤ 7 →
      s ≤ σ → σ ≤ 32 * s → 0 < F0 s σ := by
  intro s σ hs1 hs2 ht1 ht2 hsσ hσ32
  have hs1' : evalInt 67108864 = (1 : ℝ) / 16384 := by unfold evalInt S; norm_num
  have hs2' : evalInt 1649267441664 = (3 : ℝ) / 2 := by unfold evalInt S; norm_num
  have ht1' : evalInt 2147483648 = (1 : ℝ) / 512 := by unfold evalInt S; norm_num
  have ht2' : evalInt 7696581394432 = (7 : ℝ) := by unfold evalInt S; norm_num
  exact checkBoxTree_sound hG_tan hG_sec hW_lin mainBoxTree
    67108864 1649267441664 2147483648 7696581394432 checkBoxTree_ok
    s σ (hs1' ▸ hs1) (hs2' ▸ hs2) (ht1' ▸ ht1) (ht2' ▸ ht2) hsσ hσ32

end Ws48
