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
public import Erdos390.Stage4ShellsCertEdge

/-!
# Stage 4.2 Certificate Kernel Algorithms & Soundness Primitives (`Erdos390Stage4ShellsCertAlgo`)

Fast, zero-axiom kernel-decidable arithmetic primitives and their real-valued soundness theorems
for Stage 4.2 micro-shell certificates:

1. Directed integer rounding (`divFloorZ`, `divCeilZ`, `divCeilN`) and `O(log N)` balanced binary
   trees (`BTree`, `unpackPoly`) avoiding `O(N)` kernel list indexing.
2. Kronecker big-`Nat` polynomial packing (`W = 116` bits/coefficient) for exact `P_1..P_4`,
   `Q_lo_2..4`, and `Q_hi_2..4` convolution tables in `< 2.5s` per cell.
3. Exact common-denominator integer B-spline interval evaluators (`evalS3Int`, `evalH34Int`)
   bridging directly to `S3_bspline` and `H34_bspline` via `cubic_chord_error_le`.
4. Kronecker big-`Nat` `118 × 118` matrix multiplication (`matMulKronecker`) for `Eq_mat`
   in `~0.1s` per cell.
5. 10-step ceiling repeated squaring (`pow1024Ceil`) and exact rational target/error bounds
   (`rstarLoS6`, `rstarHiS6`, `errFQHiS6`).
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertAlgo

open scoped BigOperators
open Finset Erdos390Stage4ShellsCore Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom
open Erdos390Stage4ShellsCertEdge

/-! ### Section 1: Directed Integer Rounding and Balanced Binary Trees (`BTree`) -/

/-- Exact floor division `⌊a / d⌋` for `a : ℤ`, `d : ℕ` (`d > 0`). -/
def divFloorZ (a : ℤ) (d : ℕ) : ℤ := a / (d : ℤ)

/-- Exact ceiling division `⌈a / d⌉` for `a : ℤ`, `d : ℕ` (`d > 0`). -/
def divCeilZ (a : ℤ) (d : ℕ) : ℤ := (a + (d : ℤ) - 1) / (d : ℤ)

/-- Exact ceiling division `⌈a / d⌉` for `a d : ℕ` (`d > 0`). -/
def divCeilN (a d : ℕ) : ℕ := (a + d - 1) / d

lemma divFloorZ_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ((divFloorZ a d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_z : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm : (a / (d : ℤ)) * (d : ℤ) ≤ a := Int.ediv_mul_le a hd_z.ne'
  have hmR : ((divFloorZ a d : ℤ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
    unfold divFloorZ; exact_mod_cast hm
  exact (le_div_iff₀ hd_r).mpr hmR

lemma le_divCeilZ (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((divCeilZ a d : ℤ) : ℝ) := by
  have hd_z : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm : a ≤ ((a + (d : ℤ) - 1) / (d : ℤ)) * (d : ℤ) := by
    have hrem : (a + (d : ℤ) - 1) % (d : ℤ) ≤ (d : ℤ) - 1 := by
      have hlt := Int.emod_lt_of_pos (a + (d : ℤ) - 1) hd_z
      omega
    have heq := Int.mul_ediv_add_emod (a + (d : ℤ) - 1) (d : ℤ)
    linarith
  have hmR : (a : ℝ) ≤ ((divCeilZ a d : ℤ) : ℝ) * (d : ℝ) := by
    unfold divCeilZ; exact_mod_cast hm
  exact (div_le_iff₀ hd_r).mpr hmR

lemma divFloorN_le (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm : (a / d) * d ≤ a := Nat.div_mul_le_self a d
  have hmR : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast hm
  exact (le_div_iff₀ hd_r).mpr hmR

lemma le_divCeilN (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((divCeilN a d : ℕ) : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm : a ≤ divCeilN a d * d := by
    unfold divCeilN
    have hrem : (a + d - 1) % d ≤ d - 1 := by
      have := Nat.mod_lt (a + d - 1) hd; omega
    have heq := Nat.div_add_mod (a + d - 1) d
    have hcomm : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
    omega
  have hmR : (a : ℝ) ≤ ((divCeilN a d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hm
  exact (div_le_iff₀ hd_r).mpr hmR

/-- Complete balanced binary tree for `O(log N)` lookups in Lean kernel `decide`. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

/-- `O(d)` lookup in a depth-`d` `BTree`. -/
def BTree.get {α : Type} : ℕ → BTree α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, i =>
    let half := 1 <<< d
    if i < half then BTree.get d l i else BTree.get d r (i - half)
  | _, .leaf v, _ => v
  | 0, .node l _, _ => BTree.get 0 l 0

/-- Build a depth-`d` `BTree` directly from a function `f : ℕ → α`. -/
def BTree.ofFn {α : Type} (f : ℕ → α) : ℕ → ℕ → BTree α
  | 0, base => .leaf (f base)
  | d + 1, base => .node (BTree.ofFn f d base) (BTree.ofFn f d (base + (1 <<< d)))

/-- Build a depth-`d` `BTree` from a `List α` in a single `O(2^d)` pass. -/
def BTree.ofListAux {α : Type} (defv : α) : ℕ → List α → BTree α × List α
  | 0, [] => (.leaf defv, [])
  | 0, x :: xs => (.leaf x, xs)
  | d + 1, xs =>
    let (l, xs1) := BTree.ofListAux defv d xs
    let (r, xs2) := BTree.ofListAux defv d xs1
    (.node l r, xs2)

/-- Top-level `O(2^d)` list-to-`BTree` converter. -/
def BTree.ofList {α : Type} (defv : α) (d : ℕ) (xs : List α) : BTree α :=
  (BTree.ofListAux defv d xs).1

/-- Divide-and-conquer unpacking of a `W`-bit-packed big-`Nat` polynomial into a depth-`d` `BTree`. -/
def unpackPoly (W : ℕ) : ℕ → ℕ → BTree ℕ
  | 0, p => .leaf p
  | d + 1, p =>
    let sh := W * (1 <<< d)
    .node (unpackPoly W d (p % (1 <<< sh))) (unpackPoly W d (p >>> sh))

lemma one_shiftLeft_eq (k : ℕ) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul]

lemma BTree.get_ofFn {α : Type} (f : ℕ → α) (d base i : ℕ) (hi : i < 2 ^ d) :
    BTree.get d (BTree.ofFn f d base) i = f (base + i) := by
  induction d generalizing base i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [BTree.ofFn, BTree.get]
  | succ d ih =>
    simp only [BTree.ofFn, BTree.get, one_shiftLeft_eq]
    split_ifs with h
    · exact ih base i h
    · have hi' : i - 2 ^ d < 2 ^ d := by
        rw [Nat.pow_succ] at hi; omega
      rw [ih (base + 2 ^ d) (i - 2 ^ d) hi']
      congr 1; omega

private lemma BTree.ofListAux_spec {α : Type} (defv : α) (d : ℕ) (xs : List α) :
    (∀ i < 2 ^ d, BTree.get d (BTree.ofListAux defv d xs).1 i = xs.getD i defv) ∧
    (BTree.ofListAux defv d xs).2 = xs.drop (2 ^ d) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨fun i hi => ?_, by simp [BTree.ofListAux]⟩
      have hi0 : i = 0 := by omega
      subst hi0; simp [BTree.ofListAux, BTree.get]
    | cons x tl =>
      refine ⟨fun i hi => ?_, by simp [BTree.ofListAux]⟩
      have hi0 : i = 0 := by omega
      subst hi0; simp [BTree.ofListAux, BTree.get]
  | succ d ih =>
    have ih1 := ih xs
    have ih2 := ih (BTree.ofListAux defv d xs).2
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [BTree.ofListAux, BTree.get, one_shiftLeft_eq]
      split_ifs with h
      · exact ih1.1 i h
      · have hi' : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
        rw [ih2.1 (i - 2 ^ d) hi', ih1.2]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega
    · change (BTree.ofListAux defv d (BTree.ofListAux defv d xs).2).2 = xs.drop (2 ^ (d + 1))
      rw [ih2.2, ih1.2, List.drop_drop, Nat.pow_succ, Nat.mul_two]

lemma BTree.get_ofList {α : Type} (defv : α) (d : ℕ) (xs : List α) {i : ℕ} (hi : i < 2 ^ d) :
    BTree.get d (BTree.ofList defv d xs) i = xs.getD i defv :=
  (BTree.ofListAux_spec defv d xs).1 i hi

lemma BTree.get_unpackPoly (W d p i : ℕ) (hi : i < 2 ^ d) (hp : p < 2 ^ (W * 2 ^ d)) :
    BTree.get d (unpackPoly W d p) i = (p >>> (W * i)) % (2 ^ W) := by
  induction d generalizing p i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [unpackPoly, BTree.get, Nat.mul_zero, Nat.shiftRight_zero]
    rw [Nat.pow_zero, Nat.mul_one] at hp
    exact (Nat.mod_eq_of_lt hp).symm
  | succ d ih =>
    simp only [unpackPoly, BTree.get, one_shiftLeft_eq]
    have hsh_pos : 0 < 2 ^ (W * 2 ^ d) := Nat.pos_of_ne_zero (by positivity)
    split_ifs with h
    · have hlt_lo : p % 2 ^ (W * 2 ^ d) < 2 ^ (W * 2 ^ d) := Nat.mod_lt p hsh_pos
      rw [ih (p % 2 ^ (W * 2 ^ d)) i h hlt_lo, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : W * i + W ≤ W * 2 ^ d := by
        have : i + 1 ≤ 2 ^ d := by omega
        calc W * i + W = W * (i + 1) := by ring
          _ ≤ W * 2 ^ d := Nat.mul_le_mul_left W this
      have hpow_split : 2 ^ (W * 2 ^ d) = (2 ^ W * 2 ^ (W * 2 ^ d - (W * i + W))) * 2 ^ (W * i) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have h1 : (p % ((2 ^ W * 2 ^ (W * 2 ^ d - (W * i + W))) * 2 ^ (W * i))) / 2 ^ (W * i) % 2 ^ W =
          (p / 2 ^ (W * i)) % 2 ^ W := by
        rw [Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      rwa [hpow_split]
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      have hlt_hi : p >>> (W * 2 ^ d) < 2 ^ (W * 2 ^ d) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul hsh_pos, ← Nat.pow_add]
        have heq : W * 2 ^ d + W * 2 ^ d = W * 2 ^ (d + 1) := by rw [Nat.pow_succ]; ring
        rwa [heq]
      rw [ih (p >>> (W * 2 ^ d)) (i - 2 ^ d) hi' hlt_hi]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2
      have : W * 2 ^ d + W * (i - 2 ^ d) = W * i := by
        have hge : 2 ^ d ≤ i := Nat.le_of_not_lt h
        calc W * 2 ^ d + W * (i - 2 ^ d) = W * (2 ^ d + (i - 2 ^ d)) := by rw [Nat.mul_add]
          _ = W * i := by rw [Nat.add_sub_of_le hge]
      rw [this]

/-! ### Section 2: Kronecker Big-`Nat` Polynomial Packing and `P`/`Q` Builders -/

/-- Bit width per polynomial coefficient (`2^116 > 5 * (708 * 350000)^4`). -/
def W_POLY : ℕ := 116

/-- Base `2^116` for Kronecker polynomial packing. -/
def B_POLY : ℕ := 1 <<< W_POLY

/-- Truncation modulus `2^(1000 * 116)` keeping coefficients `t < 1000`. -/
def M1000_POLY : ℕ := 1 <<< (1000 * W_POLY)

/-- Bitmask `2^(1000 * 116) - 1` for fast `Nat.land` truncation to coefficients `t < 1000`. -/
def MASK1000_POLY : ℕ := M1000_POLY - 1

private lemma land_MASK1000_POLY (x : ℕ) :
    Nat.land x MASK1000_POLY = x % 2 ^ (W_POLY * 1000) := by
  have hM : MASK1000_POLY = 2 ^ (W_POLY * 1000) - 1 := by
    unfold MASK1000_POLY M1000_POLY
    rw [one_shiftLeft_eq, Nat.mul_comm]
  have hland : ∀ k : ℕ, Nat.land x (2 ^ k - 1) = x % 2 ^ k := fun k =>
    Nat.and_two_pow_sub_one_eq_mod x k
  rw [hM, hland]

/-- Extract coefficient `t` from a `W_POLY`-bit-packed big-`Nat` polynomial. -/
def getCoeff (p t : ℕ) : ℕ := (p >>> (W_POLY * t)) % B_POLY

/-- Mathematical specification of `W`-bit-packed polynomial with `M` terms. -/
def packPoly (W M : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range M, f t * 2 ^ (W * t)

lemma packPoly_lt (W M : ℕ) (f : ℕ → ℕ) (hf : ∀ t < M, f t < 2 ^ W) :
    packPoly W M f < 2 ^ (W * M) := by
  induction M with
  | zero => simp [packPoly]
  | succ M ih =>
    unfold packPoly
    rw [Finset.sum_range_succ]
    have h1 : ∑ t ∈ Finset.range M, f t * 2 ^ (W * t) < 2 ^ (W * M) :=
      ih (fun t ht => hf t (Nat.lt_succ_of_lt ht))
    have h2 : f M ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (hf M (Nat.lt_succ_self M))
    have h3 : f M * 2 ^ (W * M) ≤ (2 ^ W - 1) * 2 ^ (W * M) := Nat.mul_le_mul_right _ h2
    have hpow : 2 ^ W * 2 ^ (W * M) = 2 ^ (W * (M + 1)) := by
      rw [← Nat.pow_add]; congr 1; ring
    have h4 : (2 ^ W - 1) * 2 ^ (W * M) + 2 ^ (W * M) = 2 ^ (W * (M + 1)) := by
      have hpos : 1 ≤ 2 ^ W := Nat.one_le_two_pow
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos), hpow]
    omega

lemma packPoly_coeff (W M : ℕ) (f : ℕ → ℕ) (hf : ∀ t < M, f t < 2 ^ W) {t : ℕ} (ht : t < M) :
    (packPoly W M f >>> (W * t)) % (2 ^ W) = f t := by
  have hsplit : packPoly W M f =
      packPoly W t f + f t * 2 ^ (W * t) +
        2 ^ (W * (t + 1)) * ∑ k ∈ Finset.range (M - (t + 1)), f (t + 1 + k) * 2 ^ (W * k) := by
    unfold packPoly
    have h1 : M = (t + 1) + (M - (t + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (W * (t + 1))) (f (t + 1 + k)), Nat.mul_assoc,
      ← Nat.pow_add]
    congr 2; ring
  have hlo : packPoly W t f < 2 ^ (W * t) := packPoly_lt W t f (fun k hk => hf k (by omega))
  set hi := ∑ k ∈ Finset.range (M - (t + 1)), f (t + 1 + k) * 2 ^ (W * k)
  have hpow : 2 ^ (W * (t + 1)) = 2 ^ (W * t) * 2 ^ W := by
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have hrew : packPoly W M f = packPoly W t f + (f t + 2 ^ W * hi) * 2 ^ (W * t) := by
    rw [hsplit, hpow]; ring
  rw [Nat.shiftRight_eq_div_pow, hrew, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf t ht)]

lemma packPoly_add (W M : ℕ) (f g : ℕ → ℕ) :
    packPoly W M f + packPoly W M g = packPoly W M (fun t => f t + g t) := by
  unfold packPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

lemma packPoly_smul (W M c : ℕ) (f : ℕ → ℕ) :
    c * packPoly W M f = packPoly W M (fun t => c * f t) := by
  unfold packPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

lemma packPoly_shift_mod (W M s : ℕ) (f : ℕ → ℕ) (hf : ∀ t < M, f t < 2 ^ W) :
    (packPoly W M f <<< (W * s)) % (2 ^ (W * M)) =
      packPoly W M (fun t => if s ≤ t then f (t - s) else 0) := by
  rw [Nat.shiftLeft_eq]
  have hmul : packPoly W M f * 2 ^ (W * s) =
      ∑ t ∈ Finset.range M, f t * 2 ^ (W * (t + s)) := by
    unfold packPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; ring
  by_cases hsM : M ≤ s
  · have hdvd : 2 ^ (W * M) ∣ packPoly W M f * 2 ^ (W * s) := by
      have h1 : 2 ^ (W * M) ∣ 2 ^ (W * s) := Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left W hsM)
      exact dvd_mul_of_dvd_right h1 _
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    symm
    unfold packPoly
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_lt : t < M := Finset.mem_range.mp ht
    dsimp only; rw [ite_eq_right (by omega), zero_mul]
  · push Not at hsM
    have hsplit : ∑ t ∈ Finset.range M, f t * 2 ^ (W * (t + s)) =
        (∑ t ∈ Finset.range (M - s), f t * 2 ^ (W * (t + s))) +
        2 ^ (W * M) * (∑ k ∈ Finset.range s, f (M - s + k) * 2 ^ (W * k)) := by
      have hM : M = (M - s) + s := by omega
      conv_lhs => rw [hM, Finset.sum_range_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (W * M)) (f (M - s + k)), Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      have : M - s + k + s = M + k := by omega
      rw [this, Nat.mul_add]
    have hlow_eq : ∑ t ∈ Finset.range (M - s), f t * 2 ^ (W * (t + s)) =
        packPoly W M (fun t => if s ≤ t then f (t - s) else 0) := by
      unfold packPoly
      have hM : M = s + (M - s) := by omega
      conv_rhs => rw [hM, Finset.sum_range_add]
      have hz : ∑ t ∈ Finset.range s, (if s ≤ t then f (t - s) else 0) * 2 ^ (W * t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have := Finset.mem_range.mp ht; rw [ite_eq_right (by omega), zero_mul]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.add_comm k s]
    have hlow_lt : packPoly W M (fun t => if s ≤ t then f (t - s) else 0) < 2 ^ (W * M) := by
      refine packPoly_lt W M _ fun t ht => ?_
      split_ifs with h
      · exact hf (t - s) (by omega)
      · exact Nat.pos_of_ne_zero (by positivity)
    rw [hmul, hsplit, hlow_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]

lemma packPoly_single_mod (W M c s : ℕ) (_hc : c < 2 ^ W) :
    (if s < M then c <<< (W * s) else 0) =
      packPoly W M (fun t => if t = s then c else 0) := by
  unfold packPoly
  by_cases hs : s < M
  · rw [ite_eq_left hs, Nat.shiftLeft_eq]
    have hrew : ∀ t ∈ Finset.range M, (if t = s then c else 0) * 2 ^ (W * t) =
        if t = s then c * 2 ^ (W * s) else 0 := fun t _ => by
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.range M) s,
      ite_eq_left (Finset.mem_range.mpr hs)]
  · rw [ite_eq_right hs]
    symm
    refine Finset.sum_eq_zero fun t ht => ?_
    have := Finset.mem_range.mp ht
    dsimp only; rw [ite_eq_right (by omega), zero_mul]

/-- Exact integer version of `polyP` (for `a : ℕ → ℕ` at scale `10^4`). -/
def polyP_nat (a : ℕ → ℕ) (r u t : ℕ) : ℕ :=
  ∑ l ∈ (listsOfLen (Finset.range u) r).filter (fun l => l.sum = t), (l.map a).prod

/-- Exact integer version of `polyQ_lo` (for `a : ℕ → ℕ` at scale `10^4`). -/
def polyQ_lo_nat (a : ℕ → ℕ) (r u0 t : ℕ) : ℕ :=
  ∑ bi ∈ Finset.Ico (max 228 u0) 708,
    if bi ≤ t then a bi * polyP_nat a (r - 1) bi (t - bi) else 0

/-- Exact integer version of `polyQ_hi` (for `a : ℕ → ℕ` at scale `10^4`). -/
def polyQ_hi_nat (a : ℕ → ℕ) (r u0 t : ℕ) : ℕ :=
  ∑ bi ∈ Finset.Ico (max 228 u0) 708,
    if bi ≤ t then a bi * polyP_nat a (r - 1) (bi + 1) (t - bi) else 0

lemma polyP_nat_cast (a : ℕ → ℕ) (r u t : ℕ) :
    ((polyP_nat a r u t : ℕ) : ℝ) / (10000 : ℝ) ^ r =
      polyP (fun q => (a q : ℝ) / 10000) r u t := by
  unfold polyP_nat polyP
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlen : l.length = r := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
  rw [← hlen]
  clear hl hlen
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [← ih]; ring

lemma polyQ_lo_nat_cast (a : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (u0 t : ℕ) :
    ((polyQ_lo_nat a r u0 t : ℕ) : ℝ) / (10000 : ℝ) ^ r =
      polyQ_lo (fun q => (a q : ℝ) / 10000) r u0 t := by
  unfold polyQ_lo_nat polyQ_lo
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun bi _ => ?_
  split_ifs with h
  · have hpow : (10000 : ℝ) ^ r = 10000 * (10000 : ℝ) ^ (r - 1) := by
      cases r with | zero => omega | succ r' => simp [pow_succ']
    rw [hpow, ← polyP_nat_cast a (r - 1) bi (t - bi)]
    ring
  · simp

lemma polyQ_hi_nat_cast (a : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (u0 t : ℕ) :
    ((polyQ_hi_nat a r u0 t : ℕ) : ℝ) / (10000 : ℝ) ^ r =
      polyQ_hi (fun q => (a q : ℝ) / 10000) r u0 t := by
  unfold polyQ_hi_nat polyQ_hi
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun bi _ => ?_
  split_ifs with h
  · have hpow : (10000 : ℝ) ^ r = 10000 * (10000 : ℝ) ^ (r - 1) := by
      cases r with | zero => omega | succ r' => simp [pow_succ']
    rw [hpow, ← polyP_nat_cast a (r - 1) (bi + 1) (t - bi)]
    ring
  · simp

private lemma card_listsOfLen_range (u r : ℕ) :
    (listsOfLen (Finset.range u) r).card = u ^ r := by
  induction r with
  | zero => simp [listsOfLen]
  | succ r ih =>
    have hbi : listsOfLen (Finset.range u) (r + 1) =
        (Finset.range u).biUnion (fun x => (listsOfLen (Finset.range u) r).image (x :: ·)) := rfl
    rw [hbi, Finset.card_biUnion]
    · have h1 : ∀ x ∈ Finset.range u,
          ((listsOfLen (Finset.range u) r).image (x :: ·)).card = (listsOfLen (Finset.range u) r).card :=
        fun x _ => Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, ih, pow_succ']
    · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro l hl1 hl2
      rcases Finset.mem_image.mp hl1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨_, _, h2⟩
      exact hne (List.cons.inj h2).1.symm

lemma polyP_nat_le (a : ℕ → ℕ) {r u : ℕ} (hu : u ≤ 708) (ha : ∀ q < 708, a q ≤ 350000) (t : ℕ) :
    polyP_nat a r u t ≤ (708 * 350000) ^ r := by
  unfold polyP_nat
  have hsub : (listsOfLen (Finset.range u) r).filter (fun l => l.sum = t) ⊆
      listsOfLen (Finset.range u) r := Finset.filter_subset _ _
  calc ∑ l ∈ (listsOfLen (Finset.range u) r).filter (fun l => l.sum = t), (l.map a).prod
      ≤ ∑ l ∈ listsOfLen (Finset.range u) r, (l.map a).prod :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ _l ∈ listsOfLen (Finset.range u) r, 350000 ^ r := by
        refine Finset.sum_le_sum fun l hl => ?_
        rcases mem_listsOfLen.mp hl with ⟨hlen, hel⟩
        have hprod : ∀ xs : List ℕ, (∀ q ∈ xs, q < 708) → (xs.map a).prod ≤ 350000 ^ xs.length := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons y ys ih =>
            intro hxs; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            exact Nat.mul_le_mul (ha y (hxs y (by simp))) (ih (fun q hq => hxs q (by simp [hq])))
        rw [← hlen]
        exact hprod l (fun q hq => lt_of_lt_of_le (Finset.mem_range.mp (hel q hq)) hu)
    _ = u ^ r * 350000 ^ r := by rw [Finset.sum_const, smul_eq_mul, card_listsOfLen_range]
    _ ≤ 708 ^ r * 350000 ^ r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu r)
    _ = (708 * 350000) ^ r := (Nat.mul_pow 708 350000 r).symm

lemma polyQ_lo_nat_le (a : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (ha : ∀ q < 708, a q ≤ 350000) (u0 t : ℕ) :
    polyQ_lo_nat a r u0 t ≤ (708 * 350000) ^ r := by
  unfold polyQ_lo_nat
  calc ∑ bi ∈ Finset.Ico (max 228 u0) 708, (if bi ≤ t then a bi * polyP_nat a (r - 1) bi (t - bi) else 0)
      ≤ ∑ _bi ∈ Finset.Ico (max 228 u0) 708, (350000 * (708 * 350000) ^ (r - 1)) := by
        refine Finset.sum_le_sum fun bi hbi => ?_
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        split_ifs
        · exact Nat.mul_le_mul (ha bi hbi_lt) (polyP_nat_le a (by omega) ha _)
        · exact Nat.zero_le _
    _ = (Finset.Ico (max 228 u0) 708).card * (350000 * (708 * 350000) ^ (r - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 708 * (350000 * (708 * 350000) ^ (r - 1)) :=
        Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
    _ = (708 * 350000) ^ r := by
        cases r with | zero => omega | succ r' => simp [pow_succ']; ring

lemma polyQ_hi_nat_le (a : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (ha : ∀ q < 708, a q ≤ 350000) (u0 t : ℕ) :
    polyQ_hi_nat a r u0 t ≤ (708 * 350000) ^ r := by
  unfold polyQ_hi_nat
  calc ∑ bi ∈ Finset.Ico (max 228 u0) 708, (if bi ≤ t then a bi * polyP_nat a (r - 1) (bi + 1) (t - bi) else 0)
      ≤ ∑ _bi ∈ Finset.Ico (max 228 u0) 708, (350000 * (708 * 350000) ^ (r - 1)) := by
        refine Finset.sum_le_sum fun bi hbi => ?_
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        split_ifs
        · exact Nat.mul_le_mul (ha bi hbi_lt) (polyP_nat_le a (by omega) ha _)
        · exact Nat.zero_le _
    _ = (Finset.Ico (max 228 u0) 708).card * (350000 * (708 * 350000) ^ (r - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 708 * (350000 * (708 * 350000) ^ (r - 1)) :=
        Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
    _ = (708 * 350000) ^ r := by
        cases r with | zero => omega | succ r' => simp [pow_succ']; ring

/-- Polynomial generating function `∑ q < u, a q * X ^ q` in `Polynomial ℕ`. -/
noncomputable def polyGen1 (a : ℕ → ℕ) (u : ℕ) : Polynomial ℕ :=
  ∑ q ∈ Finset.range u, Polynomial.C (a q) * Polynomial.X ^ q

private lemma polyGen1_pow_coeff (a : ℕ → ℕ) (r u t : ℕ) :
    ((polyGen1 a u) ^ r).coeff t = polyP_nat a r u t := by
  induction r generalizing t with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one, polyP_nat, listsOfLen]
    by_cases ht : t = 0
    · subst ht
      simp only [ite_true, Finset.filter_singleton, List.sum_nil, Finset.sum_singleton,
        List.map_nil, List.prod_nil]
    · rw [ite_eq_right ht, Finset.filter_singleton, ite_eq_right (by simp [Ne.symm ht]), Finset.sum_empty]
  | succ r ih =>
    rw [pow_succ', Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcoeff1 : ∀ k : ℕ, (polyGen1 a u).coeff k = if k < u then a k else 0 := by
      intro k
      unfold polyGen1
      rw [Polynomial.finsetSum_coeff]
      have hrew : ∀ q ∈ Finset.range u,
          (Polynomial.C (a q) * Polynomial.X ^ q).coeff k = if q = k then a q else 0 := by
        intro q _
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases h : q = k
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.range u) k]
      simp only [Finset.mem_range]
    have hlhs : ∑ k ∈ Finset.range (t + 1), (polyGen1 a u).coeff k * ((polyGen1 a u) ^ r).coeff (t - k) =
        ∑ k ∈ Finset.range u, if k ≤ t then a k * polyP_nat a r u (t - k) else 0 := by
      have h1 : ∀ k ∈ Finset.range (t + 1),
          (polyGen1 a u).coeff k * ((polyGen1 a u) ^ r).coeff (t - k) =
          if k < u then a k * polyP_nat a r u (t - k) else 0 := fun k _ => by
        rw [hcoeff1 k, ih (t - k)]; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hlhs]
    -- Now expand `polyP_nat a (r + 1) u t` by head element `k ∈ range u`.
    unfold polyP_nat
    have hbi : (listsOfLen (Finset.range u) (r + 1)).filter (fun l => l.sum = t) =
        (Finset.range u).biUnion (fun k =>
          if k ≤ t then
            ((listsOfLen (Finset.range u) r).filter (fun l => l.sum = t - k)).image (k :: ·)
          else ∅) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hl, hsum⟩
        have hbi0 : listsOfLen (Finset.range u) (r + 1) =
            (Finset.range u).biUnion (fun x => (listsOfLen (Finset.range u) r).image (x :: ·)) := rfl
        rw [hbi0, Finset.mem_biUnion] at hl
        rcases hl with ⟨k, hk, hl'⟩
        rcases Finset.mem_image.mp hl' with ⟨tl, htl, rfl⟩
        refine ⟨k, Finset.mem_range.mp hk, ?_⟩
        simp only [List.sum_cons] at hsum
        rw [ite_eq_left (by omega), Finset.mem_image]
        exact ⟨tl, Finset.mem_filter.mpr ⟨htl, by omega⟩, rfl⟩
      · rintro ⟨k, hk, hl⟩
        split_ifs at hl with hkt
        · rcases Finset.mem_image.mp hl with ⟨tl, htl, rfl⟩
          rcases Finset.mem_filter.mp htl with ⟨htl1, htl2⟩
          refine ⟨?_, by simp only [List.sum_cons]; omega⟩
          have hbi0 : listsOfLen (Finset.range u) (r + 1) =
              (Finset.range u).biUnion (fun x => (listsOfLen (Finset.range u) r).image (x :: ·)) := rfl
          rw [hbi0, Finset.mem_biUnion]
          exact ⟨k, Finset.mem_range.mpr hk, Finset.mem_image.mpr ⟨tl, htl1, rfl⟩⟩
        · simp at hl
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hkt
      · rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
        simp only [List.map_cons, List.prod_cons, ← Finset.mul_sum]
      · simp
    · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro l hl1 hl2
      split_ifs at hl1 hl2
      · rcases Finset.mem_image.mp hl1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hl2 with ⟨_, _, h2⟩
        exact hne (List.cons.inj h2).1.symm
      all_goals simp at hl1 hl2

private lemma polyP_nat_step (a : ℕ → ℕ) (u t : ℕ) :
    polyP_nat a 1 (u + 1) t = polyP_nat a 1 u t + (if t = u then a u else 0) ∧
    polyP_nat a 2 (u + 1) t =
      polyP_nat a 2 u t + (if u ≤ t then 2 * a u * polyP_nat a 1 u (t - u) else 0) +
      (if t = 2 * u then a u ^ 2 else 0) ∧
    polyP_nat a 3 (u + 1) t =
      polyP_nat a 3 u t + (if u ≤ t then 3 * a u * polyP_nat a 2 u (t - u) else 0) +
      (if 2 * u ≤ t then 3 * a u ^ 2 * polyP_nat a 1 u (t - 2 * u) else 0) +
      (if t = 3 * u then a u ^ 3 else 0) ∧
    polyP_nat a 4 (u + 1) t =
      polyP_nat a 4 u t + (if u ≤ t then 4 * a u * polyP_nat a 3 u (t - u) else 0) +
      (if 2 * u ≤ t then 6 * a u ^ 2 * polyP_nat a 2 u (t - 2 * u) else 0) +
      (if 3 * u ≤ t then 4 * a u ^ 3 * polyP_nat a 1 u (t - 3 * u) else 0) +
      (if t = 4 * u then a u ^ 4 else 0) := by
  have hstep : polyGen1 a (u + 1) = polyGen1 a u + Polynomial.C (a u) * Polynomial.X ^ u := by
    unfold polyGen1; rw [Finset.sum_range_succ]
  have hmulX : ∀ (P : Polynomial ℕ) (c s : ℕ),
      (Polynomial.C c * P * Polynomial.X ^ s).coeff t = if s ≤ t then c * P.coeff (t - s) else 0 := by
    intro P c s
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
  have hCX : ∀ (c s : ℕ),
      (Polynomial.C c * Polynomial.X ^ s).coeff t = if t = s then c else 0 := fun c s =>
    Polynomial.coeff_C_mul_X_pow c s t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← polyGen1_pow_coeff, ← polyGen1_pow_coeff, pow_one, pow_one, hstep,
      Polynomial.coeff_add, hCX]
  · rw [← polyGen1_pow_coeff, ← polyGen1_pow_coeff, ← polyGen1_pow_coeff, hstep]
    have hbin : (polyGen1 a u + Polynomial.C (a u) * Polynomial.X ^ u) ^ 2 =
        (polyGen1 a u) ^ 2 + Polynomial.C (2 * a u) * (polyGen1 a u) ^ 1 * Polynomial.X ^ u +
        Polynomial.C (a u ^ 2) * Polynomial.X ^ (2 * u) := by
      simp only [map_mul, map_pow, map_ofNat]
      have h2 : (Polynomial.X : Polynomial ℕ) ^ (2 * u) = (Polynomial.X ^ u) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
      rw [h2]; ring
    rw [hbin, Polynomial.coeff_add, Polynomial.coeff_add, hmulX, hCX]
  · rw [← polyGen1_pow_coeff, ← polyGen1_pow_coeff, ← polyGen1_pow_coeff, ← polyGen1_pow_coeff, hstep]
    have hbin : (polyGen1 a u + Polynomial.C (a u) * Polynomial.X ^ u) ^ 3 =
        (polyGen1 a u) ^ 3 + Polynomial.C (3 * a u) * (polyGen1 a u) ^ 2 * Polynomial.X ^ u +
        Polynomial.C (3 * a u ^ 2) * (polyGen1 a u) ^ 1 * Polynomial.X ^ (2 * u) +
        Polynomial.C (a u ^ 3) * Polynomial.X ^ (3 * u) := by
      simp only [map_mul, map_pow, map_ofNat]
      have h2 : (Polynomial.X : Polynomial ℕ) ^ (2 * u) = (Polynomial.X ^ u) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
      have h3 : (Polynomial.X : Polynomial ℕ) ^ (3 * u) = (Polynomial.X ^ u) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
      rw [h2, h3]; ring
    rw [hbin, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, hmulX, hmulX, hCX]
  · rw [← polyGen1_pow_coeff, ← polyGen1_pow_coeff, ← polyGen1_pow_coeff, ← polyGen1_pow_coeff,
      ← polyGen1_pow_coeff, hstep]
    have hbin : (polyGen1 a u + Polynomial.C (a u) * Polynomial.X ^ u) ^ 4 =
        (polyGen1 a u) ^ 4 + Polynomial.C (4 * a u) * (polyGen1 a u) ^ 3 * Polynomial.X ^ u +
        Polynomial.C (6 * a u ^ 2) * (polyGen1 a u) ^ 2 * Polynomial.X ^ (2 * u) +
        Polynomial.C (4 * a u ^ 3) * (polyGen1 a u) ^ 1 * Polynomial.X ^ (3 * u) +
        Polynomial.C (a u ^ 4) * Polynomial.X ^ (4 * u) := by
      simp only [map_mul, map_pow, map_ofNat]
      have h2 : (Polynomial.X : Polynomial ℕ) ^ (2 * u) = (Polynomial.X ^ u) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
      have h3 : (Polynomial.X : Polynomial ℕ) ^ (3 * u) = (Polynomial.X ^ u) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
      have h4 : (Polynomial.X : Polynomial ℕ) ^ (4 * u) = (Polynomial.X ^ u) ^ 4 := by rw [← pow_mul, Nat.mul_comm]
      rw [h2, h3, h4]; ring
    rw [hbin, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, hmulX, hmulX, hmulX, hCX]

/-- Fast single-pass big-`Nat` Kronecker builder for `(P_1(u), P_2(u), P_3(u), P_4(u))` (`u = 0..708`). -/
def buildPListAux (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, p1, p2, p3, p4, acc => ((p1, p2, p3, p4) :: acc).reverse
  | n + 1, u, p1, p2, p3, p4, acc =>
    let au := a u
    let au2 := au * au
    let au3 := au2 * au
    let au4 := au2 * au2
    let s1 := W_POLY * u
    let np1 := p1 + (if u < 1000 then au <<< s1 else 0)
    let np2 := Nat.land (p2 + Nat.land ((p1 * (2 * au)) <<< s1) MASK1000_POLY +
      (if 2 * u < 1000 then au2 <<< (2 * s1) else 0)) MASK1000_POLY
    let np3 := Nat.land (p3 + Nat.land ((p2 * (3 * au)) <<< s1) MASK1000_POLY +
      Nat.land ((p1 * (3 * au2)) <<< (2 * s1)) MASK1000_POLY +
      (if 3 * u < 1000 then au3 <<< (3 * s1) else 0)) MASK1000_POLY
    let np4 := Nat.land (p4 + Nat.land ((p3 * (4 * au)) <<< s1) MASK1000_POLY +
      Nat.land ((p2 * (6 * au2)) <<< (2 * s1)) MASK1000_POLY +
      Nat.land ((p1 * (4 * au3)) <<< (3 * s1)) MASK1000_POLY +
      (if 4 * u < 1000 then au4 <<< (4 * s1) else 0)) MASK1000_POLY
    buildPListAux a n (u + 1) np1 np2 np3 np4 ((p1, p2, p3, p4) :: acc)

/-- Top-level Kronecker `P` table builder (`length = 709`). -/
def buildPList (a : ℕ → ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  buildPListAux a 708 0 0 0 0 0 []

/-- Fast reverse-pass big-`Nat` Kronecker builder for `Q_lo` (`u0 = 0..708`). -/
def buildQLoAux (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, q2, q3, q4, acc => (q2, q3, q4) :: acc
  | bi + 1, q2, q3, q4, acc =>
    let (nq2, nq3, nq4) :=
      if 228 ≤ bi then
        let abi := a bi
        let (p1, p2, p3, _) := BTree.get 10 pTree bi
        let sh := W_POLY * bi
        (Nat.land (q2 + Nat.land ((p1 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
         Nat.land (q3 + Nat.land ((p2 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
         Nat.land (q4 + Nat.land ((p3 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY)
      else (q2, q3, q4)
    buildQLoAux a pTree bi nq2 nq3 nq4 ((q2, q3, q4) :: acc)

/-- Top-level Kronecker `Q_lo` table builder (`length = 709`). -/
def buildQLoList (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  buildQLoAux a pTree 708 0 0 0 []

/-- Fast reverse-pass big-`Nat` Kronecker builder for `Q_hi` (`u0 = 0..708`). -/
def buildQHiAux (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, q2, q3, q4, acc => (q2, q3, q4) :: acc
  | bi + 1, q2, q3, q4, acc =>
    let (nq2, nq3, nq4) :=
      if 228 ≤ bi then
        let abi := a bi
        let (p1, p2, p3, _) := BTree.get 10 pTree (bi + 1)
        let sh := W_POLY * bi
        (Nat.land (q2 + Nat.land ((p1 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
         Nat.land (q3 + Nat.land ((p2 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
         Nat.land (q4 + Nat.land ((p3 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY)
      else (q2, q3, q4)
    buildQHiAux a pTree bi nq2 nq3 nq4 ((q2, q3, q4) :: acc)

/-- Top-level Kronecker `Q_hi` table builder (`length = 709`). -/
def buildQHiList (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  buildQHiAux a pTree 708 0 0 0 []

private lemma bound_708_350000_pow (r : ℕ) (hr : r ≤ 4) :
    20 * (708 * 350000) ^ r < 2 ^ W_POLY := by
  have h1 : (708 * 350000) ^ r ≤ (708 * 350000) ^ 4 :=
    Nat.pow_le_pow_right (by norm_num) hr
  have h2 : 20 * (708 * 350000) ^ 4 < 2 ^ W_POLY := by
    unfold W_POLY; norm_num
  omega

private lemma buildPListAux_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) :
    ∀ (n u : ℕ) (_hn : u + n ≤ 708) (acc : List (ℕ × ℕ × ℕ × ℕ)),
      acc.length = u →
      (∀ k < u, acc.reverse.getD k (0, 0, 0, 0) =
        (packPoly W_POLY 1000 (polyP_nat a 1 k),
         packPoly W_POLY 1000 (polyP_nat a 2 k),
         packPoly W_POLY 1000 (polyP_nat a 3 k),
         packPoly W_POLY 1000 (polyP_nat a 4 k))) →
      let res := buildPListAux a n u
        (packPoly W_POLY 1000 (polyP_nat a 1 u))
        (packPoly W_POLY 1000 (polyP_nat a 2 u))
        (packPoly W_POLY 1000 (polyP_nat a 3 u))
        (packPoly W_POLY 1000 (polyP_nat a 4 u)) acc
      res.length = u + n + 1 ∧
      ∀ k ≤ u + n, res.getD k (0, 0, 0, 0) =
        (packPoly W_POLY 1000 (polyP_nat a 1 k),
         packPoly W_POLY 1000 (polyP_nat a 2 k),
         packPoly W_POLY 1000 (polyP_nat a 3 k),
         packPoly W_POLY 1000 (polyP_nat a 4 k)) := by
  intro n
  induction n with
  | zero =>
    intro u _ acc hlen hacc
    dsimp only [buildPListAux]
    rw [List.length_reverse, List.length_cons, hlen, Nat.add_zero]
    refine ⟨rfl, fun k hk => ?_⟩
    rw [List.reverse_cons]
    by_cases hku : k < u
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hlen]; exact hku)]
      simpa only [List.getD_eq_getElem?_getD] using hacc k hku
    · have hkeq : k = u := by omega
      subst hkeq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse, hlen]),
        List.length_reverse, hlen, Nat.sub_self]
      simp
  | succ n ih =>
    intro u hn acc hlen hacc
    have hu708 : u < 708 := by omega
    have hau : a u ≤ 350000 := ha u hu708
    set p1 := packPoly W_POLY 1000 (polyP_nat a 1 u)
    set p2 := packPoly W_POLY 1000 (polyP_nat a 2 u)
    set p3 := packPoly W_POLY 1000 (polyP_nat a 3 u)
    set p4 := packPoly W_POLY 1000 (polyP_nat a 4 u)
    have hp_lt' : ∀ r k c : ℕ, k + r ≤ 4 → c ≤ 6 → ∀ t < 1000,
        c * a u ^ k * polyP_nat a r u t < 2 ^ W_POLY := by
      intro r k c hkr hc t _
      have h1 := polyP_nat_le a (r := r) (u := u) (by omega) ha t
      have h2 : a u ^ k ≤ (708 * 350000) ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : c * a u ^ k * polyP_nat a r u t ≤ 6 * (708 * 350000) ^ (k + r) := by
        rw [Nat.pow_add]
        calc c * a u ^ k * polyP_nat a r u t
            ≤ 6 * (708 * 350000) ^ k * (708 * 350000) ^ r :=
              Nat.mul_le_mul (Nat.mul_le_mul hc h2) h1
          _ = 6 * ((708 * 350000) ^ k * (708 * 350000) ^ r) := by ring
      have := bound_708_350000_pow (k + r) hkr; omega
    have ha_pow_lt : ∀ k ≤ 4, a u ^ k < 2 ^ W_POLY := fun k hk => by
      have h1 : a u ^ k ≤ (708 * 350000) ^ k := Nat.pow_le_pow_left (by omega) k
      have h2 := bound_708_350000_pow k hk; omega
    have hp_next_lt : ∀ r ≤ 4, packPoly W_POLY 1000 (polyP_nat a r (u + 1)) < 2 ^ (W_POLY * 1000) := by
      intro r hr
      refine packPoly_lt W_POLY 1000 _ fun t _ => ?_
      have h1 := polyP_nat_le a (r := r) (u := u + 1) (by omega) ha t
      have h2 := bound_708_350000_pow r hr; omega
    have hnp1 : p1 + (if u < 1000 then a u <<< (W_POLY * u) else 0) =
        packPoly W_POLY 1000 (polyP_nat a 1 (u + 1)) := by
      rw [packPoly_single_mod W_POLY 1000 (a u) u (by simpa using ha_pow_lt 1 (by omega)),
        packPoly_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(polyP_nat_step a u t).1]
    have hnp2 : Nat.land (p2 + Nat.land ((p1 * (2 * a u)) <<< (W_POLY * u)) MASK1000_POLY +
        (if 2 * u < 1000 then (a u * a u) <<< (2 * (W_POLY * u)) else 0)) MASK1000_POLY =
        packPoly W_POLY 1000 (polyP_nat a 2 (u + 1)) := by
      have hsq : a u * a u = a u ^ 2 := by ring
      have hs2 : 2 * (W_POLY * u) = W_POLY * (2 * u) := by ring
      rw [land_MASK1000_POLY, land_MASK1000_POLY, Nat.mul_comm p1, hsq, hs2, packPoly_smul,
        packPoly_shift_mod W_POLY 1000 u _ (fun t ht => by simpa using hp_lt' 1 1 2 (by omega) (by omega) t ht),
        packPoly_single_mod W_POLY 1000 (a u ^ 2) (2 * u) (ha_pow_lt 2 (by omega)),
        packPoly_add, packPoly_add]
      have heq : packPoly W_POLY 1000 (fun t => (polyP_nat a 2 u t +
          if u ≤ t then 2 * a u * polyP_nat a 1 u (t - u) else 0) +
          if t = 2 * u then a u ^ 2 else 0) =
          packPoly W_POLY 1000 (polyP_nat a 2 (u + 1)) :=
        Finset.sum_congr rfl fun t _ => by rw [(polyP_nat_step a u t).2.1]
      rw [heq, Nat.mod_eq_of_lt (hp_next_lt 2 (by omega))]
    have hnp3 : Nat.land (p3 + Nat.land ((p2 * (3 * a u)) <<< (W_POLY * u)) MASK1000_POLY +
        Nat.land ((p1 * (3 * (a u * a u))) <<< (2 * (W_POLY * u))) MASK1000_POLY +
        (if 3 * u < 1000 then (a u * a u * a u) <<< (3 * (W_POLY * u)) else 0)) MASK1000_POLY =
        packPoly W_POLY 1000 (polyP_nat a 3 (u + 1)) := by
      have hsq : a u * a u = a u ^ 2 := by ring
      have hcu : a u * a u * a u = a u ^ 3 := by ring
      have hs2 : 2 * (W_POLY * u) = W_POLY * (2 * u) := by ring
      have hs3 : 3 * (W_POLY * u) = W_POLY * (3 * u) := by ring
      rw [land_MASK1000_POLY, land_MASK1000_POLY, land_MASK1000_POLY,
        Nat.mul_comm p2, Nat.mul_comm p1, hcu, hsq, hs2, hs3, packPoly_smul, packPoly_smul,
        packPoly_shift_mod W_POLY 1000 u _ (fun t ht => by simpa using hp_lt' 2 1 3 (by omega) (by omega) t ht),
        packPoly_shift_mod W_POLY 1000 (2 * u) _ (fun t ht => hp_lt' 1 2 3 (by omega) (by omega) t ht),
        packPoly_single_mod W_POLY 1000 (a u ^ 3) (3 * u) (ha_pow_lt 3 (by omega)),
        packPoly_add, packPoly_add, packPoly_add]
      have heq : packPoly W_POLY 1000 (fun t => ((polyP_nat a 3 u t +
          if u ≤ t then 3 * a u * polyP_nat a 2 u (t - u) else 0) +
          if 2 * u ≤ t then 3 * a u ^ 2 * polyP_nat a 1 u (t - 2 * u) else 0) +
          if t = 3 * u then a u ^ 3 else 0) =
          packPoly W_POLY 1000 (polyP_nat a 3 (u + 1)) :=
        Finset.sum_congr rfl fun t _ => by rw [(polyP_nat_step a u t).2.2.1]
      rw [heq, Nat.mod_eq_of_lt (hp_next_lt 3 (by omega))]
    have hnp4 : Nat.land (p4 + Nat.land ((p3 * (4 * a u)) <<< (W_POLY * u)) MASK1000_POLY +
        Nat.land ((p2 * (6 * (a u * a u))) <<< (2 * (W_POLY * u))) MASK1000_POLY +
        Nat.land ((p1 * (4 * (a u * a u * a u))) <<< (3 * (W_POLY * u))) MASK1000_POLY +
        (if 4 * u < 1000 then ((a u * a u) * (a u * a u)) <<< (4 * (W_POLY * u)) else 0)) MASK1000_POLY =
        packPoly W_POLY 1000 (polyP_nat a 4 (u + 1)) := by
      have hsq : a u * a u = a u ^ 2 := by ring
      have hcu : a u * a u * a u = a u ^ 3 := by ring
      have hqu : (a u * a u) * (a u * a u) = a u ^ 4 := by ring
      have hs2 : 2 * (W_POLY * u) = W_POLY * (2 * u) := by ring
      have hs3 : 3 * (W_POLY * u) = W_POLY * (3 * u) := by ring
      have hs4 : 4 * (W_POLY * u) = W_POLY * (4 * u) := by ring
      rw [land_MASK1000_POLY, land_MASK1000_POLY, land_MASK1000_POLY, land_MASK1000_POLY,
        Nat.mul_comm p3, Nat.mul_comm p2, Nat.mul_comm p1,
        hqu, hcu, hsq, hs2, hs3, hs4, packPoly_smul, packPoly_smul, packPoly_smul,
        packPoly_shift_mod W_POLY 1000 u _ (fun t ht => by simpa using hp_lt' 3 1 4 (by omega) (by omega) t ht),
        packPoly_shift_mod W_POLY 1000 (2 * u) _ (fun t ht => hp_lt' 2 2 6 (by omega) (by omega) t ht),
        packPoly_shift_mod W_POLY 1000 (3 * u) _ (fun t ht => hp_lt' 1 3 4 (by omega) (by omega) t ht),
        packPoly_single_mod W_POLY 1000 (a u ^ 4) (4 * u) (ha_pow_lt 4 (by omega)),
        packPoly_add, packPoly_add, packPoly_add, packPoly_add]
      have heq : packPoly W_POLY 1000 (fun t => (((polyP_nat a 4 u t +
          if u ≤ t then 4 * a u * polyP_nat a 3 u (t - u) else 0) +
          if 2 * u ≤ t then 6 * a u ^ 2 * polyP_nat a 2 u (t - 2 * u) else 0) +
          if 3 * u ≤ t then 4 * a u ^ 3 * polyP_nat a 1 u (t - 3 * u) else 0) +
          if t = 4 * u then a u ^ 4 else 0) =
          packPoly W_POLY 1000 (polyP_nat a 4 (u + 1)) :=
        Finset.sum_congr rfl fun t _ => by rw [(polyP_nat_step a u t).2.2.2]
      rw [heq, Nat.mod_eq_of_lt (hp_next_lt 4 (by omega))]
    dsimp only [buildPListAux]
    rw [hnp1, hnp2, hnp3, hnp4]
    have hacc' : ∀ k < u + 1, ((p1, p2, p3, p4) :: acc).reverse.getD k (0, 0, 0, 0) =
        (packPoly W_POLY 1000 (polyP_nat a 1 k),
         packPoly W_POLY 1000 (polyP_nat a 2 k),
         packPoly W_POLY 1000 (polyP_nat a 3 k),
         packPoly W_POLY 1000 (polyP_nat a 4 k)) := by
      intro k hk
      rw [List.reverse_cons]
      by_cases hku : k < u
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hlen]; exact hku)]
        simpa only [List.getD_eq_getElem?_getD] using hacc k hku
      · have hkeq : k = u := by omega
        subst hkeq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse, hlen]),
          List.length_reverse, hlen, Nat.sub_self]
        simp [p1, p2, p3, p4]
    have hrec := ih (u + 1) (by omega) ((p1, p2, p3, p4) :: acc) (by simp [hlen]) hacc'
    have hadd : u + 1 + n = u + (n + 1) := by omega
    rwa [hadd] at hrec

theorem buildPList_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) {u : ℕ} (hu : u ≤ 708) :
    BTree.get 10 (BTree.ofList (0, 0, 0, 0) 10 (buildPList a)) u =
      (packPoly W_POLY 1000 (polyP_nat a 1 u),
       packPoly W_POLY 1000 (polyP_nat a 2 u),
       packPoly W_POLY 1000 (polyP_nat a 3 u),
       packPoly W_POLY 1000 (polyP_nat a 4 u)) := by
  rw [BTree.get_ofList _ 10 _ (by omega)]
  have hzero : ∀ r, 1 ≤ r → packPoly W_POLY 1000 (polyP_nat a r 0) = 0 := by
    intro r hr
    unfold packPoly
    refine Finset.sum_eq_zero fun t _ => ?_
    have hz : polyP_nat a r 0 t = 0 := by
      unfold polyP_nat
      refine Finset.sum_eq_zero fun l hl => ?_
      rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨hlen, hel⟩
      cases l with
      | nil => simp at hlen; omega
      | cons x xs => have := hel x (by simp); simp at this
    rw [hz, zero_mul]
  have h := buildPListAux_spec a ha 708 0 (by omega) [] rfl (fun _ hk => by omega)
  have h0 : buildPList a = buildPListAux a 708 0
      (packPoly W_POLY 1000 (polyP_nat a 1 0))
      (packPoly W_POLY 1000 (polyP_nat a 2 0))
      (packPoly W_POLY 1000 (polyP_nat a 3 0))
      (packPoly W_POLY 1000 (polyP_nat a 4 0)) [] := by
    unfold buildPList
    rw [hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega), hzero 4 (by omega)]
  rw [h0]
  exact h.2 u (by omega)

private lemma polyQ_lo_nat_step (a : ℕ → ℕ) {r bi : ℕ} (hbi : bi < 708) (t : ℕ) :
    polyQ_lo_nat a r bi t =
      polyQ_lo_nat a r (bi + 1) t +
        if 228 ≤ bi then (if bi ≤ t then a bi * polyP_nat a (r - 1) bi (t - bi) else 0) else 0 := by
  unfold polyQ_lo_nat
  by_cases h228 : 228 ≤ bi
  · rw [ite_eq_left h228]
    have h1 : max 228 bi = bi := by omega
    have h2 : max 228 (bi + 1) = bi + 1 := by omega
    rw [h1, h2, Finset.sum_eq_sum_Ico_succ_bot (by omega : bi < 708), Nat.add_comm]
  · rw [ite_eq_right h228, add_zero]
    have h1 : max 228 bi = 228 := by omega
    have h2 : max 228 (bi + 1) = 228 := by omega
    rw [h1, h2]

private lemma polyQ_hi_nat_step (a : ℕ → ℕ) {r bi : ℕ} (hbi : bi < 708) (t : ℕ) :
    polyQ_hi_nat a r bi t =
      polyQ_hi_nat a r (bi + 1) t +
        if 228 ≤ bi then (if bi ≤ t then a bi * polyP_nat a (r - 1) (bi + 1) (t - bi) else 0) else 0 := by
  unfold polyQ_hi_nat
  by_cases h228 : 228 ≤ bi
  · rw [ite_eq_left h228]
    have h1 : max 228 bi = bi := by omega
    have h2 : max 228 (bi + 1) = bi + 1 := by omega
    rw [h1, h2, Finset.sum_eq_sum_Ico_succ_bot (by omega : bi < 708), Nat.add_comm]
  · rw [ite_eq_right h228, add_zero]
    have h1 : max 228 bi = 228 := by omega
    have h2 : max 228 (bi + 1) = 228 := by omega
    rw [h1, h2]

private lemma buildQLoAux_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000)
    (pTree : BTree (ℕ × ℕ × ℕ × ℕ))
    (hpTree : ∀ u ≤ 708, BTree.get 10 pTree u =
      (packPoly W_POLY 1000 (polyP_nat a 1 u),
       packPoly W_POLY 1000 (polyP_nat a 2 u),
       packPoly W_POLY 1000 (polyP_nat a 3 u),
       packPoly W_POLY 1000 (polyP_nat a 4 u))) :
    ∀ (u : ℕ) (_hu : u ≤ 708) (acc : List (ℕ × ℕ × ℕ)),
      (∀ k, u < k → k ≤ 708 → acc.getD (k - (u + 1)) (0, 0, 0) =
        (packPoly W_POLY 1000 (polyQ_lo_nat a 2 k),
         packPoly W_POLY 1000 (polyQ_lo_nat a 3 k),
         packPoly W_POLY 1000 (polyQ_lo_nat a 4 k))) →
      let res := buildQLoAux a pTree u
        (packPoly W_POLY 1000 (polyQ_lo_nat a 2 u))
        (packPoly W_POLY 1000 (polyQ_lo_nat a 3 u))
        (packPoly W_POLY 1000 (polyQ_lo_nat a 4 u)) acc
      ∀ k ≤ 708, res.getD k (0, 0, 0) =
        (packPoly W_POLY 1000 (polyQ_lo_nat a 2 k),
         packPoly W_POLY 1000 (polyQ_lo_nat a 3 k),
         packPoly W_POLY 1000 (polyQ_lo_nat a 4 k)) := by
  intro u
  induction u with
  | zero =>
    intro _ acc hacc
    dsimp only [buildQLoAux]
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      simpa only [List.getD_cons_succ, Nat.add_sub_cancel] using hacc (k' + 1) (by omega) hk
  | succ bi ih =>
    intro hbi acc hacc
    have hstep_r : ∀ r, 2 ≤ r → r ≤ 4 →
        (if 228 ≤ bi then
          Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a r (bi + 1)) +
            Nat.land ((packPoly W_POLY 1000 (polyP_nat a (r - 1) bi) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
         else packPoly W_POLY 1000 (polyQ_lo_nat a r (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_lo_nat a r bi) := by
      intro r hr2 hr4
      split_ifs with h228
      · have hlt_term : ∀ t < 1000, a bi * polyP_nat a (r - 1) bi t < 2 ^ W_POLY := fun t _ => by
          have h1 := polyP_nat_le a (r := r - 1) (u := bi) (by omega) ha t
          have h2 : a bi ≤ 350000 := ha bi (by omega)
          have h3 : a bi * polyP_nat a (r - 1) bi t ≤ (708 * 350000) ^ r := by
            have hpow : (708 * 350000) ^ r = 708 * (350000 * (708 * 350000) ^ (r - 1)) := by
              cases r with | zero => omega | succ r' => simp [pow_succ']; ring
            have := Nat.mul_le_mul h2 h1
            rw [hpow]; omega
          have := bound_708_350000_pow r hr4; omega
        rw [land_MASK1000_POLY, land_MASK1000_POLY, Nat.mul_comm _ (a bi),
          packPoly_smul, packPoly_shift_mod W_POLY 1000 bi _ hlt_term, packPoly_add]
        have heq : packPoly W_POLY 1000 (fun t => polyQ_lo_nat a r (bi + 1) t +
            if bi ≤ t then a bi * polyP_nat a (r - 1) bi (t - bi) else 0) =
            packPoly W_POLY 1000 (polyQ_lo_nat a r bi) :=
          Finset.sum_congr rfl fun t _ => by rw [polyQ_lo_nat_step a (bi := bi) (by omega) t, ite_eq_left h228]
        rw [heq, Nat.mod_eq_of_lt]
        refine packPoly_lt W_POLY 1000 _ fun t _ => ?_
        have h1 := polyQ_lo_nat_le a (r := r) (by omega) ha bi t
        have h2 := bound_708_350000_pow r hr4; omega
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [polyQ_lo_nat_step a (bi := bi) (by omega) t, ite_eq_right h228, add_zero]
    have hp_bi := hpTree bi (by omega)
    have h2 : (if 228 ≤ bi then
        Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a 2 (bi + 1)) +
          Nat.land ((packPoly W_POLY 1000 (polyP_nat a 1 bi) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
        else packPoly W_POLY 1000 (polyQ_lo_nat a 2 (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_lo_nat a 2 bi) := hstep_r 2 (by omega) (by omega)
    have h3 : (if 228 ≤ bi then
        Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a 3 (bi + 1)) +
          Nat.land ((packPoly W_POLY 1000 (polyP_nat a 2 bi) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
        else packPoly W_POLY 1000 (polyQ_lo_nat a 3 (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_lo_nat a 3 bi) := hstep_r 3 (by omega) (by omega)
    have h4 : (if 228 ≤ bi then
        Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a 4 (bi + 1)) +
          Nat.land ((packPoly W_POLY 1000 (polyP_nat a 3 bi) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
        else packPoly W_POLY 1000 (polyQ_lo_nat a 4 (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_lo_nat a 4 bi) := hstep_r 4 (by omega) (by omega)
    have htriple :
        (if 228 ≤ bi then
          let abi := a bi
          let (p1, p2, p3, _) := BTree.get 10 pTree bi
          let sh := W_POLY * bi
          (Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a 2 (bi + 1)) + Nat.land ((p1 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
           Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a 3 (bi + 1)) + Nat.land ((p2 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
           Nat.land (packPoly W_POLY 1000 (polyQ_lo_nat a 4 (bi + 1)) + Nat.land ((p3 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY)
         else (packPoly W_POLY 1000 (polyQ_lo_nat a 2 (bi + 1)),
               packPoly W_POLY 1000 (polyQ_lo_nat a 3 (bi + 1)),
               packPoly W_POLY 1000 (polyQ_lo_nat a 4 (bi + 1)))) =
        (packPoly W_POLY 1000 (polyQ_lo_nat a 2 bi),
         packPoly W_POLY 1000 (polyQ_lo_nat a 3 bi),
         packPoly W_POLY 1000 (polyQ_lo_nat a 4 bi)) := by
      by_cases h228 : 228 ≤ bi
      · rw [ite_eq_left h228] at h2 h3 h4
        rw [ite_eq_left h228, hp_bi]; dsimp only
        rw [h2, h3, h4]
      · rw [ite_eq_right h228] at h2 h3 h4
        rw [ite_eq_right h228, h2, h3, h4]
    have hstep_call :
        buildQLoAux a pTree (bi + 1)
          (packPoly W_POLY 1000 (polyQ_lo_nat a 2 (bi + 1)))
          (packPoly W_POLY 1000 (polyQ_lo_nat a 3 (bi + 1)))
          (packPoly W_POLY 1000 (polyQ_lo_nat a 4 (bi + 1))) acc =
        buildQLoAux a pTree bi
          (packPoly W_POLY 1000 (polyQ_lo_nat a 2 bi))
          (packPoly W_POLY 1000 (polyQ_lo_nat a 3 bi))
          (packPoly W_POLY 1000 (polyQ_lo_nat a 4 bi))
          ((packPoly W_POLY 1000 (polyQ_lo_nat a 2 (bi + 1)),
            packPoly W_POLY 1000 (polyQ_lo_nat a 3 (bi + 1)),
            packPoly W_POLY 1000 (polyQ_lo_nat a 4 (bi + 1))) :: acc) := by
      conv_lhs => unfold buildQLoAux
      rw [htriple]
    intro res k hk
    dsimp only [res]
    rw [hstep_call]
    refine ih (by omega) _ (fun k' hk1 hk2 => ?_) k hk
    by_cases hkeq : k' = bi + 1
    · subst hkeq; simp
    · have hkgt : bi + 1 < k' := by omega
      have hsub : k' - (bi + 1) = (k' - (bi + 2)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
      exact hacc k' hkgt hk2

theorem buildQLoList_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) {u0 : ℕ} (hu0 : u0 ≤ 708) :
    let pTree := BTree.ofList (0, 0, 0, 0) 10 (buildPList a)
    BTree.get 10 (BTree.ofList (0, 0, 0) 10 (buildQLoList a pTree)) u0 =
      (packPoly W_POLY 1000 (polyQ_lo_nat a 2 u0),
       packPoly W_POLY 1000 (polyQ_lo_nat a 3 u0),
       packPoly W_POLY 1000 (polyQ_lo_nat a 4 u0)) := by
  intro pTree
  rw [BTree.get_ofList _ 10 _ (by omega)]
  have hzero : ∀ r, packPoly W_POLY 1000 (polyQ_lo_nat a r 708) = 0 := by
    intro r; unfold packPoly polyQ_lo_nat; simp
  have h0 : buildQLoList a pTree = buildQLoAux a pTree 708
      (packPoly W_POLY 1000 (polyQ_lo_nat a 2 708))
      (packPoly W_POLY 1000 (polyQ_lo_nat a 3 708))
      (packPoly W_POLY 1000 (polyQ_lo_nat a 4 708)) [] := by
    unfold buildQLoList; rw [hzero 2, hzero 3, hzero 4]
  rw [h0]
  exact buildQLoAux_spec a ha pTree (fun u hu => buildPList_spec a ha hu) 708 le_rfl []
    (fun k hk1 hk2 => by omega) u0 hu0

private lemma buildQHiAux_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000)
    (pTree : BTree (ℕ × ℕ × ℕ × ℕ))
    (hpTree : ∀ u ≤ 708, BTree.get 10 pTree u =
      (packPoly W_POLY 1000 (polyP_nat a 1 u),
       packPoly W_POLY 1000 (polyP_nat a 2 u),
       packPoly W_POLY 1000 (polyP_nat a 3 u),
       packPoly W_POLY 1000 (polyP_nat a 4 u))) :
    ∀ (u : ℕ) (_hu : u ≤ 708) (acc : List (ℕ × ℕ × ℕ)),
      (∀ k, u < k → k ≤ 708 → acc.getD (k - (u + 1)) (0, 0, 0) =
        (packPoly W_POLY 1000 (polyQ_hi_nat a 2 k),
         packPoly W_POLY 1000 (polyQ_hi_nat a 3 k),
         packPoly W_POLY 1000 (polyQ_hi_nat a 4 k))) →
      let res := buildQHiAux a pTree u
        (packPoly W_POLY 1000 (polyQ_hi_nat a 2 u))
        (packPoly W_POLY 1000 (polyQ_hi_nat a 3 u))
        (packPoly W_POLY 1000 (polyQ_hi_nat a 4 u)) acc
      ∀ k ≤ 708, res.getD k (0, 0, 0) =
        (packPoly W_POLY 1000 (polyQ_hi_nat a 2 k),
         packPoly W_POLY 1000 (polyQ_hi_nat a 3 k),
         packPoly W_POLY 1000 (polyQ_hi_nat a 4 k)) := by
  intro u
  induction u with
  | zero =>
    intro _ acc hacc
    dsimp only [buildQHiAux]
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      simpa only [List.getD_cons_succ, Nat.add_sub_cancel] using hacc (k' + 1) (by omega) hk
  | succ bi ih =>
    intro hbi acc hacc
    have hstep_r : ∀ r, 2 ≤ r → r ≤ 4 →
        (if 228 ≤ bi then
          Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a r (bi + 1)) +
            Nat.land ((packPoly W_POLY 1000 (polyP_nat a (r - 1) (bi + 1)) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
         else packPoly W_POLY 1000 (polyQ_hi_nat a r (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_hi_nat a r bi) := by
      intro r hr2 hr4
      split_ifs with h228
      · have hlt_term : ∀ t < 1000, a bi * polyP_nat a (r - 1) (bi + 1) t < 2 ^ W_POLY := fun t _ => by
          have h1 := polyP_nat_le a (r := r - 1) (u := bi + 1) (by omega) ha t
          have h2 : a bi ≤ 350000 := ha bi (by omega)
          have h3 : a bi * polyP_nat a (r - 1) (bi + 1) t ≤ (708 * 350000) ^ r := by
            have hpow : (708 * 350000) ^ r = 708 * (350000 * (708 * 350000) ^ (r - 1)) := by
              cases r with | zero => omega | succ r' => simp [pow_succ']; ring
            have := Nat.mul_le_mul h2 h1
            rw [hpow]; omega
          have := bound_708_350000_pow r hr4; omega
        rw [land_MASK1000_POLY, land_MASK1000_POLY, Nat.mul_comm _ (a bi),
          packPoly_smul, packPoly_shift_mod W_POLY 1000 bi _ hlt_term, packPoly_add]
        have heq : packPoly W_POLY 1000 (fun t => polyQ_hi_nat a r (bi + 1) t +
            if bi ≤ t then a bi * polyP_nat a (r - 1) (bi + 1) (t - bi) else 0) =
            packPoly W_POLY 1000 (polyQ_hi_nat a r bi) :=
          Finset.sum_congr rfl fun t _ => by rw [polyQ_hi_nat_step a (bi := bi) (by omega) t, ite_eq_left h228]
        rw [heq, Nat.mod_eq_of_lt]
        refine packPoly_lt W_POLY 1000 _ fun t _ => ?_
        have h1 := polyQ_hi_nat_le a (r := r) (by omega) ha bi t
        have h2 := bound_708_350000_pow r hr4; omega
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [polyQ_hi_nat_step a (bi := bi) (by omega) t, ite_eq_right h228, add_zero]
    have hp_bi := hpTree (bi + 1) (by omega)
    have h2 : (if 228 ≤ bi then
        Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a 2 (bi + 1)) +
          Nat.land ((packPoly W_POLY 1000 (polyP_nat a 1 (bi + 1)) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
        else packPoly W_POLY 1000 (polyQ_hi_nat a 2 (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_hi_nat a 2 bi) := hstep_r 2 (by omega) (by omega)
    have h3 : (if 228 ≤ bi then
        Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a 3 (bi + 1)) +
          Nat.land ((packPoly W_POLY 1000 (polyP_nat a 2 (bi + 1)) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
        else packPoly W_POLY 1000 (polyQ_hi_nat a 3 (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_hi_nat a 3 bi) := hstep_r 3 (by omega) (by omega)
    have h4 : (if 228 ≤ bi then
        Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a 4 (bi + 1)) +
          Nat.land ((packPoly W_POLY 1000 (polyP_nat a 3 (bi + 1)) * a bi) <<< (W_POLY * bi)) MASK1000_POLY) MASK1000_POLY
        else packPoly W_POLY 1000 (polyQ_hi_nat a 4 (bi + 1))) =
        packPoly W_POLY 1000 (polyQ_hi_nat a 4 bi) := hstep_r 4 (by omega) (by omega)
    have htriple :
        (if 228 ≤ bi then
          let abi := a bi
          let (p1, p2, p3, _) := BTree.get 10 pTree (bi + 1)
          let sh := W_POLY * bi
          (Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a 2 (bi + 1)) + Nat.land ((p1 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
           Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a 3 (bi + 1)) + Nat.land ((p2 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY,
           Nat.land (packPoly W_POLY 1000 (polyQ_hi_nat a 4 (bi + 1)) + Nat.land ((p3 * abi) <<< sh) MASK1000_POLY) MASK1000_POLY)
         else (packPoly W_POLY 1000 (polyQ_hi_nat a 2 (bi + 1)),
               packPoly W_POLY 1000 (polyQ_hi_nat a 3 (bi + 1)),
               packPoly W_POLY 1000 (polyQ_hi_nat a 4 (bi + 1)))) =
        (packPoly W_POLY 1000 (polyQ_hi_nat a 2 bi),
         packPoly W_POLY 1000 (polyQ_hi_nat a 3 bi),
         packPoly W_POLY 1000 (polyQ_hi_nat a 4 bi)) := by
      by_cases h228 : 228 ≤ bi
      · rw [ite_eq_left h228] at h2 h3 h4
        rw [ite_eq_left h228, hp_bi]; dsimp only
        rw [h2, h3, h4]
      · rw [ite_eq_right h228] at h2 h3 h4
        rw [ite_eq_right h228, h2, h3, h4]
    have hstep_call :
        buildQHiAux a pTree (bi + 1)
          (packPoly W_POLY 1000 (polyQ_hi_nat a 2 (bi + 1)))
          (packPoly W_POLY 1000 (polyQ_hi_nat a 3 (bi + 1)))
          (packPoly W_POLY 1000 (polyQ_hi_nat a 4 (bi + 1))) acc =
        buildQHiAux a pTree bi
          (packPoly W_POLY 1000 (polyQ_hi_nat a 2 bi))
          (packPoly W_POLY 1000 (polyQ_hi_nat a 3 bi))
          (packPoly W_POLY 1000 (polyQ_hi_nat a 4 bi))
          ((packPoly W_POLY 1000 (polyQ_hi_nat a 2 (bi + 1)),
            packPoly W_POLY 1000 (polyQ_hi_nat a 3 (bi + 1)),
            packPoly W_POLY 1000 (polyQ_hi_nat a 4 (bi + 1))) :: acc) := by
      conv_lhs => unfold buildQHiAux
      rw [htriple]
    intro res k hk
    dsimp only [res]
    rw [hstep_call]
    refine ih (by omega) _ (fun k' hk1 hk2 => ?_) k hk
    by_cases hkeq : k' = bi + 1
    · subst hkeq; simp
    · have hkgt : bi + 1 < k' := by omega
      have hsub : k' - (bi + 1) = (k' - (bi + 2)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
      exact hacc k' hkgt hk2

theorem buildQHiList_spec (a : ℕ → ℕ) (ha : ∀ q < 708, a q ≤ 350000) {u0 : ℕ} (hu0 : u0 ≤ 708) :
    let pTree := BTree.ofList (0, 0, 0, 0) 10 (buildPList a)
    BTree.get 10 (BTree.ofList (0, 0, 0) 10 (buildQHiList a pTree)) u0 =
      (packPoly W_POLY 1000 (polyQ_hi_nat a 2 u0),
       packPoly W_POLY 1000 (polyQ_hi_nat a 3 u0),
       packPoly W_POLY 1000 (polyQ_hi_nat a 4 u0)) := by
  intro pTree
  rw [BTree.get_ofList _ 10 _ (by omega)]
  have hzero : ∀ r, packPoly W_POLY 1000 (polyQ_hi_nat a r 708) = 0 := by
    intro r; unfold packPoly polyQ_hi_nat; simp
  have h0 : buildQHiList a pTree = buildQHiAux a pTree 708
      (packPoly W_POLY 1000 (polyQ_hi_nat a 2 708))
      (packPoly W_POLY 1000 (polyQ_hi_nat a 3 708))
      (packPoly W_POLY 1000 (polyQ_hi_nat a 4 708)) [] := by
    unfold buildQHiList; rw [hzero 2, hzero 3, hzero 4]
  rw [h0]
  exact buildQHiAux_spec a ha pTree (fun u hu => buildPList_spec a ha hu) 708 le_rfl []
    (fun k hk1 hk2 => by omega) u0 hu0

/-! ### Section 3: Exact Integer B-Spline Interval Evaluators (`evalS3Int`, `evalH34Int`) -/

/-- Common integer denominator for `evalS3Int`: `24 * 4096 * 24 * 1200^3 * 10^16`. -/
def D_S3 : ℕ := 40768634880000000000000000000000
def C2_MUL_S3 : ℕ := 10616832000000000000
def C3_MUL_S3 : ℕ := 2304000000

/-- Common integer denominator for `evalH34Int`: `8 * 256 * 24 * 1200^2 * 10^12`. -/
def D_H34 : ℕ := 70778880000000000000000
def C2_MUL_H34 : ℕ := 6144000000

/-- Integer coefficient lookup on `[0, 1000)` with `0` outside. -/
def coeffZInt (f : ℕ → ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k ∧ k < 1000 then (f k.toNat : ℤ) else 0

/-- Single unit-cell `[n, n+1]` interval enclosure `(lo_S6, hi_S6)` for `S3_bspline` on `[u/16, v/16]`. -/
def evalS3CellInt (c2 c3 c4 : ℕ → ℕ) (n u v : ℤ) : ℤ × ℤ :=
  let su := u - 16 * n
  let sv := v - 16 * n
  let du := 16 - su
  let dv := 16 - sv
  let c20 := coeffZInt c2 (n - 145)
  let c21 := coeffZInt c2 (n - 144)
  let fu2 := (c20 * du + c21 * su) * (C2_MUL_S3 : ℤ)
  let fv2 := (c20 * dv + c21 * sv) * (C2_MUL_S3 : ℤ)
  let c30 := coeffZInt c3 (n - 218)
  let c31 := coeffZInt c3 (n - 217)
  let c32 := coeffZInt c3 (n - 216)
  let fu3 := (c30 * du * du + c31 * (256 + 2 * su * du) + c32 * su * su) * (4 * (C3_MUL_S3 : ℤ))
  let fv3 := (c30 * dv * dv + c31 * (256 + 2 * sv * dv) + c32 * sv * sv) * (4 * (C3_MUL_S3 : ℤ))
  let d3 := Int.natAbs (c30 - 2 * c31 + c32)
  let err3 : ℤ := (d3 : ℤ) * (v - u) * (v - u) * (C3_MUL_S3 : ℤ)
  let c40 := coeffZInt c4 (n - 291)
  let c41 := coeffZInt c4 (n - 290)
  let c42 := coeffZInt c4 (n - 289)
  let c43 := coeffZInt c4 (n - 288)
  let fu4 := (c40 * du * du * du + c41 * (3 * su * su * su - 96 * su * su + 16384) +
    c42 * (-3 * su * su * su + 48 * su * su + 768 * su + 4096) + c43 * su * su * su) * 4
  let fv4 := (c40 * dv * dv * dv + c41 * (3 * sv * sv * sv - 96 * sv * sv + 16384) +
    c42 * (-3 * sv * sv * sv + 48 * sv * sv + 768 * sv + 4096) + c43 * sv * sv * sv) * 4
  let d4 := max (Int.natAbs (c40 - 2 * c41 + c42)) (Int.natAbs (c41 - 2 * c42 + c43))
  let err4 : ℤ := 48 * (d4 : ℤ) * (v - u) * (v - u)
  let fu := fu2 + fu3 + fu4
  let fv := fv2 + fv3 + fv4
  let err := err3 + err4
  (divFloorZ ((min fu fv - err) * 1000000) D_S3,
   divCeilZ ((max fu fv + err) * 1000000) D_S3)

/-- Recursive sweep across integer unit cells `n ∈ [n_lo, n_lo + count)` for `S3`. -/
def evalS3RangeAux (c2 c3 c4 : ℕ → ℕ) (xlo xhi : ℤ) : ℕ → ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, _, acc => acc
  | k + 1, n, (blo, bhi) =>
    let u := max xlo (16 * n)
    let v := min xhi (16 * (n + 1))
    let (nlo, nhi) :=
      if u ≤ v then
        let (lo_c, hi_c) := evalS3CellInt c2 c3 c4 n u v
        (min blo lo_c, max bhi hi_c)
      else (blo, bhi)
    evalS3RangeAux c2 c3 c4 xlo xhi k (n + 1) (nlo, nhi)

/-- Full interval enclosure `(lo_S6, hi_S6)` for `S3_bspline` on `[xlo/16, xhi/16]` (`xlo ≤ xhi`). -/
def evalS3Int (c2 c3 c4 : ℕ → ℕ) (xlo xhi : ℤ) : ℤ × ℤ :=
  let n_lo := xlo / 16
  let n_hi := xhi / 16
  let cnt := Int.toNat (n_hi - n_lo + 1)
  evalS3RangeAux c2 c3 c4 xlo xhi cnt n_lo (10 ^ 18, -(10 ^ 18))

/-- Single unit-cell `[n, n+1]` interval enclosure `(lo_S6, hi_S6)` for `H34_bspline` on `[u/16, v/16]`. -/
def evalH34CellInt (g2 g3 : ℕ → ℕ) (n u v : ℤ) : ℤ × ℤ :=
  let su := u - 16 * n
  let sv := v - 16 * n
  let du := 16 - su
  let dv := 16 - sv
  let c20 := coeffZInt g2 (n - 145)
  let c21 := coeffZInt g2 (n - 144)
  let fu2 := (c20 * du + c21 * su) * (C2_MUL_H34 : ℤ)
  let fv2 := (c20 * dv + c21 * sv) * (C2_MUL_H34 : ℤ)
  let c30 := coeffZInt g3 (n - 218)
  let c31 := coeffZInt g3 (n - 217)
  let c32 := coeffZInt g3 (n - 216)
  let fu3 := (c30 * du * du + c31 * (256 + 2 * su * du) + c32 * su * su) * 4
  let fv3 := (c30 * dv * dv + c31 * (256 + 2 * sv * dv) + c32 * sv * sv) * 4
  let d3 := Int.natAbs (c30 - 2 * c31 + c32)
  let err : ℤ := (d3 : ℤ) * (v - u) * (v - u)
  let fu := fu2 + fu3
  let fv := fv2 + fv3
  (divFloorZ ((min fu fv - err) * 1000000) D_H34,
   divCeilZ ((max fu fv + err) * 1000000) D_H34)

/-- Recursive sweep across integer unit cells `n ∈ [n_lo, n_lo + count)` for `H34`. -/
def evalH34RangeAux (g2 g3 : ℕ → ℕ) (xlo xhi : ℤ) : ℕ → ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, _, acc => acc
  | k + 1, n, (blo, bhi) =>
    let u := max xlo (16 * n)
    let v := min xhi (16 * (n + 1))
    let (nlo, nhi) :=
      if u ≤ v then
        let (lo_c, hi_c) := evalH34CellInt g2 g3 n u v
        (min blo lo_c, max bhi hi_c)
      else (blo, bhi)
    evalH34RangeAux g2 g3 xlo xhi k (n + 1) (nlo, nhi)

/-- Full interval enclosure `(lo_S6, hi_S6)` for `H34_bspline` on `[xlo/16, xhi/16]` (`xlo ≤ xhi`). -/
def evalH34Int (g2 g3 : ℕ → ℕ) (xlo xhi : ℤ) : ℤ × ℤ :=
  let n_lo := xlo / 16
  let n_hi := xhi / 16
  let cnt := Int.toNat (n_hi - n_lo + 1)
  evalH34RangeAux g2 g3 xlo xhi cnt n_lo (10 ^ 18, -(10 ^ 18))

private lemma coeffZInt_cast (f : ℕ → ℕ) (sc : ℝ) (k : ℤ) :
    ((coeffZInt f k : ℤ) : ℝ) / sc = coeffZ 1000 (fun t => (f t : ℝ) / sc) k := by
  unfold coeffZInt coeffZ
  norm_cast
  split_ifs <;> simp

lemma evalS3CellInt_sound (c2 c3 c4 : ℕ → ℕ) (n u v : ℤ) {y : ℝ}
    (hnu : 16 * n ≤ u) (_huv : u ≤ v) (hvn : v ≤ 16 * (n + 1))
    (hy_lo : (u : ℝ) / 16 ≤ y) (hy_hi : y ≤ (v : ℝ) / 16) :
    let res := evalS3CellInt c2 c3 c4 n u v
    let S := S3_bspline (fun t => (c2 t : ℝ) / 10 ^ 8)
      (fun t => (c3 t : ℝ) / 10 ^ 12) (fun t => (c4 t : ℝ) / 10 ^ 16) y
    ((res.1 : ℤ) : ℝ) / 1000000 ≤ S ∧ S ≤ ((res.2 : ℤ) : ℝ) / 1000000 := by
  intro res S
  set a : ℝ := ((u - 16 * n : ℤ) : ℝ) / 16
  set b : ℝ := ((v - 16 * n : ℤ) : ℝ) / 16
  set s : ℝ := y - (n : ℝ)
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    have : (0 : ℝ) ≤ ((u - 16 * n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ u - 16 * n)
    linarith
  have has : a ≤ s := by dsimp only [a, s]; push_cast; linarith
  have hsb : s ≤ b := by dsimp only [b, s]; push_cast; linarith
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    have : ((v - 16 * n : ℤ) : ℝ) ≤ 16 := by exact_mod_cast (by omega : v - 16 * n ≤ 16)
    linarith
  have hs0 : 0 ≤ s := le_trans ha0 has
  have hs1 : s ≤ 1 := le_trans hsb hb1
  -- Express `S3_bspline` on `[n, n+1]` as a single cubic polynomial `p * t^3 + q * t^2 + r * t + u0`.
  set k20 : ℝ := ((coeffZInt c2 (n - 145) : ℤ) : ℝ)
  set k21 : ℝ := ((coeffZInt c2 (n - 144) : ℤ) : ℝ)
  set k30 : ℝ := ((coeffZInt c3 (n - 218) : ℤ) : ℝ)
  set k31 : ℝ := ((coeffZInt c3 (n - 217) : ℤ) : ℝ)
  set k32 : ℝ := ((coeffZInt c3 (n - 216) : ℤ) : ℝ)
  set k40 : ℝ := ((coeffZInt c4 (n - 291) : ℤ) : ℝ)
  set k41 : ℝ := ((coeffZInt c4 (n - 290) : ℤ) : ℝ)
  set k42 : ℝ := ((coeffZInt c4 (n - 289) : ℤ) : ℝ)
  set k43 : ℝ := ((coeffZInt c4 (n - 288) : ℤ) : ℝ)
  set f2s : ℝ := 1 / (2 * 1200 * 10 ^ 8 : ℝ)
  set f3s : ℝ := 1 / (6 * 1200 ^ 2 * 10 ^ 12 : ℝ)
  set f4s : ℝ := 1 / (24 * 1200 ^ 3 * 10 ^ 16 : ℝ)
  set d3 : ℝ := k30 - 2 * k31 + k32
  set d4a : ℝ := k40 - 2 * k41 + k42
  set d4b : ℝ := k41 - 2 * k42 + k43
  set p : ℝ := f4s * ((d4b - d4a) / 6)
  set q : ℝ := f3s * (d3 / 2) + f4s * (d4a / 2)
  set r : ℝ := f2s * (k21 - k20) + f3s * (k31 - k30) + f4s * ((k42 - k40) / 2)
  set u0 : ℝ := f2s * k20 + f3s * ((k30 + k31) / 2) + f4s * ((k40 + 4 * k41 + k42) / 6)
  have hspec : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      S3_bspline (fun j => (c2 j : ℝ) / 10 ^ 8) (fun j => (c3 j : ℝ) / 10 ^ 12)
        (fun j => (c4 j : ℝ) / 10 ^ 16) ((n : ℝ) + t) =
      p * t ^ 3 + q * t ^ 2 + r * t + u0 := by
    intro t ht0 ht1
    unfold S3_bspline
    have e2 : ∀ j : ℕ, (n : ℝ) + t - 144 - (j : ℝ) = ((n - 144 : ℤ) : ℝ) + t - (j : ℝ) := fun j => by push_cast; ring
    have e3 : ∀ j : ℕ, (n : ℝ) + t - 216 - (j : ℝ) = ((n - 216 : ℤ) : ℝ) + t - (j : ℝ) := fun j => by push_cast; ring
    have e4 : ∀ j : ℕ, (n : ℝ) + t - 288 - (j : ℝ) = ((n - 288 : ℤ) : ℝ) + t - (j : ℝ) := fun j => by push_cast; ring
    simp_rw [e2, e3, e4]
    rw [bspline_sum_unit_two 1000 _ (n - 144) ht0 ht1,
      bspline_sum_unit_three 1000 _ (n - 216) ht0 ht1,
      bspline_sum_unit_four 1000 _ (n - 288) ht0 ht1]
    have hidx : (n - 144 - 1 : ℤ) = n - 145 ∧ (n - 216 - 2 : ℤ) = n - 218 ∧
        (n - 216 - 1 : ℤ) = n - 217 ∧ (n - 288 - 3 : ℤ) = n - 291 ∧
        (n - 288 - 2 : ℤ) = n - 290 ∧ (n - 288 - 1 : ℤ) = n - 289 := by omega
    rw [hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.1, hidx.2.2.2.2.1, hidx.2.2.2.2.2]
    rw [← coeffZInt_cast c2 (10 ^ 8), ← coeffZInt_cast c2 (10 ^ 8),
      ← coeffZInt_cast c3 (10 ^ 12), ← coeffZInt_cast c3 (10 ^ 12), ← coeffZInt_cast c3 (10 ^ 12),
      ← coeffZInt_cast c4 (10 ^ 16), ← coeffZInt_cast c4 (10 ^ 16),
      ← coeffZInt_cast c4 (10 ^ 16), ← coeffZInt_cast c4 (10 ^ 16)]
    dsimp only [p, q, r, u0, d3, d4a, d4b, f2s, f3s, f4s, k20, k21, k30, k31, k32, k40, k41, k42, k43]
    ring
  set D2 : ℝ := f3s * |d3| + f4s * max |d4a| |d4b|
  have hD2_nn : 0 ≤ D2 := by positivity
  have hconv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |6 * p * t + 2 * q| ≤ D2 := by
    intro t ht0 ht1
    have heq : 6 * p * t + 2 * q = f3s * d3 + f4s * ((1 - t) * d4a + t * d4b) := by
      dsimp only [p, q]; ring
    rw [heq]
    have h4 : |(1 - t) * d4a + t * d4b| ≤ max |d4a| |d4b| := by
      calc |(1 - t) * d4a + t * d4b|
          ≤ |(1 - t) * d4a| + |t * d4b| := abs_add_le _ _
        _ = (1 - t) * |d4a| + t * |d4b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * max |d4a| |d4b| + t * max |d4a| |d4b| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max |d4a| |d4b| := by ring
    have hf3s : 0 ≤ f3s := by dsimp only [f3s]; positivity
    have hf4s : 0 ≤ f4s := by dsimp only [f4s]; positivity
    calc |f3s * d3 + f4s * ((1 - t) * d4a + t * d4b)|
        ≤ |f3s * d3| + |f4s * ((1 - t) * d4a + t * d4b)| := abs_add_le _ _
      _ = f3s * |d3| + f4s * |(1 - t) * d4a + t * d4b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hf3s, abs_of_nonneg hf4s]
      _ ≤ D2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hf4s)
  have hchord := cubic_chord_error_le (p := p) (q := q) (r := r) (u := u0) (D2 := D2)
    has hsb hD2_nn (hconv a ha0 (le_trans has hs1)) (hconv b (le_trans hs0 hsb) hb1) (hconv s hs0 hs1)
  have hS_eq : S = p * s ^ 3 + q * s ^ 2 + r * s + u0 := by
    have hy : y = (n : ℝ) + s := by dsimp only [s]; ring
    dsimp only [S]; rw [hy, hspec s hs0 hs1]
  -- Match integer numerators `fu, fv, err` with `g a`, `g b`, `(D2 / 8) * (b - a)^2` times `D_S3`!
  set su_z := u - 16 * n
  set sv_z := v - 16 * n
  set du_z := 16 - su_z
  set dv_z := 16 - sv_z
  set fu_z : ℤ :=
    (coeffZInt c2 (n - 145) * du_z + coeffZInt c2 (n - 144) * su_z) * (C2_MUL_S3 : ℤ) +
    (coeffZInt c3 (n - 218) * du_z * du_z + coeffZInt c3 (n - 217) * (256 + 2 * su_z * du_z) +
      coeffZInt c3 (n - 216) * su_z * su_z) * (4 * (C3_MUL_S3 : ℤ)) +
    (coeffZInt c4 (n - 291) * du_z * du_z * du_z +
      coeffZInt c4 (n - 290) * (3 * su_z * su_z * su_z - 96 * su_z * su_z + 16384) +
      coeffZInt c4 (n - 289) * (-3 * su_z * su_z * su_z + 48 * su_z * su_z + 768 * su_z + 4096) +
      coeffZInt c4 (n - 288) * su_z * su_z * su_z) * 4
  set fv_z : ℤ :=
    (coeffZInt c2 (n - 145) * dv_z + coeffZInt c2 (n - 144) * sv_z) * (C2_MUL_S3 : ℤ) +
    (coeffZInt c3 (n - 218) * dv_z * dv_z + coeffZInt c3 (n - 217) * (256 + 2 * sv_z * dv_z) +
      coeffZInt c3 (n - 216) * sv_z * sv_z) * (4 * (C3_MUL_S3 : ℤ)) +
    (coeffZInt c4 (n - 291) * dv_z * dv_z * dv_z +
      coeffZInt c4 (n - 290) * (3 * sv_z * sv_z * sv_z - 96 * sv_z * sv_z + 16384) +
      coeffZInt c4 (n - 289) * (-3 * sv_z * sv_z * sv_z + 48 * sv_z * sv_z + 768 * sv_z + 4096) +
      coeffZInt c4 (n - 288) * sv_z * sv_z * sv_z) * 4
  set err_z : ℤ :=
    ((Int.natAbs (coeffZInt c3 (n - 218) - 2 * coeffZInt c3 (n - 217) + coeffZInt c3 (n - 216)) : ℤ) *
      (v - u) * (v - u) * (C3_MUL_S3 : ℤ)) +
    (48 * ((max (Int.natAbs (coeffZInt c4 (n - 291) - 2 * coeffZInt c4 (n - 290) + coeffZInt c4 (n - 289)))
      (Int.natAbs (coeffZInt c4 (n - 290) - 2 * coeffZInt c4 (n - 289) + coeffZInt c4 (n - 288))) : ℕ) : ℤ) *
      (v - u) * (v - u))
  have hga : p * a ^ 3 + q * a ^ 2 + r * a + u0 = (fu_z : ℝ) / (D_S3 : ℝ) := by
    dsimp only [p, q, r, u0, a, d3, d4a, d4b, f2s, f3s, f4s, fu_z, du_z, su_z,
      k20, k21, k30, k31, k32, k40, k41, k42, k43, D_S3, C2_MUL_S3, C3_MUL_S3]
    push_cast; ring
  have hgb : p * b ^ 3 + q * b ^ 2 + r * b + u0 = (fv_z : ℝ) / (D_S3 : ℝ) := by
    dsimp only [p, q, r, u0, b, d3, d4a, d4b, f2s, f3s, f4s, fv_z, dv_z, sv_z,
      k20, k21, k30, k31, k32, k40, k41, k42, k43, D_S3, C2_MUL_S3, C3_MUL_S3]
    push_cast; ring
  have herr_eq : (D2 / 8) * (b - a) ^ 2 = (err_z : ℝ) / (D_S3 : ℝ) := by
    have hba : b - a = ((v - u : ℤ) : ℝ) / 16 := by dsimp only [a, b]; push_cast; ring
    dsimp only [err_z, D2, f3s, f4s, D_S3, C3_MUL_S3, d3, d4a, d4b, k30, k31, k32, k40, k41, k42, k43]
    rw [hba]; push_cast; ring
  have hDS3_pos : (0 : ℝ) < (D_S3 : ℝ) := by unfold D_S3; norm_num
  have hmin_cast : min ((fu_z : ℝ) / (D_S3 : ℝ)) ((fv_z : ℝ) / (D_S3 : ℝ)) =
      ((min fu_z fv_z : ℤ) : ℝ) / (D_S3 : ℝ) := by
    rcases le_total fu_z fv_z with h | h
    · have hR : (fu_z : ℝ) ≤ (fv_z : ℝ) := by exact_mod_cast h
      rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right hR hDS3_pos.le)]
    · have hR : (fv_z : ℝ) ≤ (fu_z : ℝ) := by exact_mod_cast h
      rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right hR hDS3_pos.le)]
  have hmax_cast : max ((fu_z : ℝ) / (D_S3 : ℝ)) ((fv_z : ℝ) / (D_S3 : ℝ)) =
      ((max fu_z fv_z : ℤ) : ℝ) / (D_S3 : ℝ) := by
    rcases le_total fu_z fv_z with h | h
    · have hR : (fu_z : ℝ) ≤ (fv_z : ℝ) := by exact_mod_cast h
      rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right hR hDS3_pos.le)]
    · have hR : (fv_z : ℝ) ≤ (fu_z : ℝ) := by exact_mod_cast h
      rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right hR hDS3_pos.le)]
  dsimp only at hchord
  rw [← hS_eq, hga, hgb, herr_eq, hmin_cast, hmax_cast, ← sub_div, ← add_div] at hchord
  have hres1 : res.1 = divFloorZ ((min fu_z fv_z - err_z) * 1000000) D_S3 := rfl
  have hres2 : res.2 = divCeilZ ((max fu_z fv_z + err_z) * 1000000) D_S3 := rfl
  constructor
  · rw [hres1]
    have hfl := divFloorZ_le ((min fu_z fv_z - err_z) * 1000000) (d := D_S3) (by unfold D_S3; omega)
    have hfl' : ((divFloorZ ((min fu_z fv_z - err_z) * 1000000) D_S3 : ℤ) : ℝ) / 1000000 ≤
        (((min fu_z fv_z : ℤ) : ℝ) - (err_z : ℝ)) / (D_S3 : ℝ) := by
      have : (((min fu_z fv_z - err_z) * 1000000 : ℤ) : ℝ) / (D_S3 : ℝ) / 1000000 =
          (((min fu_z fv_z : ℤ) : ℝ) - (err_z : ℝ)) / (D_S3 : ℝ) := by push_cast; ring
      linarith [div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)]
    exact le_trans hfl' hchord.1
  · rw [hres2]
    have hcl := le_divCeilZ ((max fu_z fv_z + err_z) * 1000000) (d := D_S3) (by unfold D_S3; omega)
    have hcl' : (((max fu_z fv_z : ℤ) : ℝ) + (err_z : ℝ)) / (D_S3 : ℝ) ≤
        ((divCeilZ ((max fu_z fv_z + err_z) * 1000000) D_S3 : ℤ) : ℝ) / 1000000 := by
      have : (((max fu_z fv_z + err_z) * 1000000 : ℤ) : ℝ) / (D_S3 : ℝ) / 1000000 =
          (((max fu_z fv_z : ℤ) : ℝ) + (err_z : ℝ)) / (D_S3 : ℝ) := by push_cast; ring
      linarith [div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)]
    exact le_trans hchord.2 hcl'

private lemma evalS3RangeAux_spec (c2 c3 c4 : ℕ → ℕ) (xlo xhi : ℤ) :
    ∀ (cnt : ℕ) (n0 : ℤ) (acc : ℤ × ℤ),
      let res := evalS3RangeAux c2 c3 c4 xlo xhi cnt n0 acc
      (res.1 ≤ acc.1 ∧ acc.2 ≤ res.2) ∧
      ∀ n : ℤ, n0 ≤ n → n < n0 + (cnt : ℤ) →
        let u := max xlo (16 * n)
        let v := min xhi (16 * (n + 1))
        u ≤ v → res.1 ≤ (evalS3CellInt c2 c3 c4 n u v).1 ∧
          (evalS3CellInt c2 c3 c4 n u v).2 ≤ res.2 := by
  intro cnt
  induction cnt with
  | zero =>
    intro n0 acc
    exact ⟨⟨le_rfl, le_rfl⟩, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    intro n0 ⟨blo, bhi⟩
    dsimp only [evalS3RangeAux]
    set u0 := max xlo (16 * n0)
    set v0 := min xhi (16 * (n0 + 1))
    set acc1 : ℤ × ℤ :=
      if u0 ≤ v0 then
        (min blo (evalS3CellInt c2 c3 c4 n0 u0 v0).1,
         max bhi (evalS3CellInt c2 c3 c4 n0 u0 v0).2)
      else (blo, bhi)
    have hih := ih (n0 + 1) acc1
    have hacc1_le : acc1.1 ≤ blo ∧ bhi ≤ acc1.2 := by
      dsimp only [acc1]; split_ifs
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨le_rfl, le_rfl⟩
    refine ⟨⟨le_trans hih.1.1 hacc1_le.1, le_trans hacc1_le.2 hih.1.2⟩, fun n hn1 hn2 huv => ?_⟩
    by_cases hneq : n = n0
    · subst hneq
      have h1 : acc1.1 ≤ (evalS3CellInt c2 c3 c4 n u0 v0).1 ∧
          (evalS3CellInt c2 c3 c4 n u0 v0).2 ≤ acc1.2 := by
        dsimp only [acc1]; rw [ite_eq_left huv]; exact ⟨min_le_right _ _, le_max_right _ _⟩
      exact ⟨le_trans hih.1.1 h1.1, le_trans h1.2 hih.1.2⟩
    · exact hih.2 n (by omega) (by push_cast at hn2; omega) huv

theorem evalS3Int_sound (c2 c3 c4 : ℕ → ℕ) (xlo xhi : ℤ) {y : ℝ}
    (hy_lo : (xlo : ℝ) / 16 ≤ y) (hy_hi : y ≤ (xhi : ℝ) / 16) :
    let res := evalS3Int c2 c3 c4 xlo xhi
    let S := S3_bspline (fun t => (c2 t : ℝ) / 10 ^ 8)
      (fun t => (c3 t : ℝ) / 10 ^ 12) (fun t => (c4 t : ℝ) / 10 ^ 16) y
    ((res.1 : ℤ) : ℝ) / 1000000 ≤ S ∧ S ≤ ((res.2 : ℤ) : ℝ) / 1000000 := by
  intro res S
  have hxle : xlo ≤ xhi := by
    have : (xlo : ℝ) ≤ (xhi : ℝ) := by linarith
    exact_mod_cast this
  set n : ℤ := Int.floor y
  have hn_le : (n : ℝ) ≤ y := Int.floor_le y
  have hy_lt : y < (n : ℝ) + 1 := Int.lt_floor_add_one y
  have hn_lo : xlo / 16 ≤ n := by
    have h1 : ((xlo / 16 : ℤ) : ℝ) ≤ (xlo : ℝ) / 16 := divFloorZ_le xlo (d := 16) (by omega)
    exact Int.le_floor.mpr (le_trans h1 hy_lo)
  have hn_hi : n ≤ xhi / 16 := by
    have h1 : (n : ℝ) ≤ (xhi : ℝ) / 16 := le_trans hn_le hy_hi
    have h2 : 16 * (n : ℝ) ≤ (xhi : ℝ) := by linarith
    have h3 : 16 * n ≤ xhi := by exact_mod_cast h2
    omega
  set u := max xlo (16 * n)
  set v := min xhi (16 * (n + 1))
  have hnu : 16 * n ≤ u := le_max_right _ _
  have hvn : v ≤ 16 * (n + 1) := min_le_right _ _
  have hy_u : (u : ℝ) / 16 ≤ y := by
    have : (u : ℝ) = max (xlo : ℝ) (16 * (n : ℝ)) := by dsimp only [u]; push_cast; rfl
    rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact max_le (by linarith) (by linarith)
  have hy_v : y ≤ (v : ℝ) / 16 := by
    have : (v : ℝ) = min (xhi : ℝ) (16 * ((n : ℝ) + 1)) := by dsimp only [v]; push_cast; rfl
    rw [this, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact le_min (by linarith) (by linarith)
  have huv : u ≤ v := by
    have : (u : ℝ) ≤ (v : ℝ) := by linarith
    exact_mod_cast this
  have hcell := evalS3CellInt_sound c2 c3 c4 n u v hnu huv hvn hy_u hy_v
  have hrange := (evalS3RangeAux_spec c2 c3 c4 xlo xhi (Int.toNat (xhi / 16 - xlo / 16 + 1))
    (xlo / 16) (10 ^ 18, -(10 ^ 18))).2 n hn_lo (by omega) huv
  have hr1 : ((res.1 : ℤ) : ℝ) / 1000000 ≤ (((evalS3CellInt c2 c3 c4 n u v).1 : ℤ) : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrange.1) (by norm_num)
  have hr2 : (((evalS3CellInt c2 c3 c4 n u v).2 : ℤ) : ℝ) / 1000000 ≤ ((res.2 : ℤ) : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrange.2) (by norm_num)
  exact ⟨le_trans hr1 hcell.1, le_trans hcell.2 hr2⟩

lemma evalH34CellInt_sound (g2 g3 : ℕ → ℕ) (n u v : ℤ) {y : ℝ}
    (hnu : 16 * n ≤ u) (_huv : u ≤ v) (hvn : v ≤ 16 * (n + 1))
    (hy_lo : (u : ℝ) / 16 ≤ y) (hy_hi : y ≤ (v : ℝ) / 16) :
    let res := evalH34CellInt g2 g3 n u v
    let H := H34_bspline (fun t => (g2 t : ℝ) / 10 ^ 8) (fun t => (g3 t : ℝ) / 10 ^ 12) y
    ((res.1 : ℤ) : ℝ) / 1000000 ≤ H ∧ H ≤ ((res.2 : ℤ) : ℝ) / 1000000 := by
  intro res H
  set a : ℝ := ((u - 16 * n : ℤ) : ℝ) / 16
  set b : ℝ := ((v - 16 * n : ℤ) : ℝ) / 16
  set s : ℝ := y - (n : ℝ)
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    have : (0 : ℝ) ≤ ((u - 16 * n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ u - 16 * n)
    linarith
  have has : a ≤ s := by dsimp only [a, s]; push_cast; linarith
  have hsb : s ≤ b := by dsimp only [b, s]; push_cast; linarith
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    have : ((v - 16 * n : ℤ) : ℝ) ≤ 16 := by exact_mod_cast (by omega : v - 16 * n ≤ 16)
    linarith
  have hs0 : 0 ≤ s := le_trans ha0 has
  have hs1 : s ≤ 1 := le_trans hsb hb1
  set k20 : ℝ := ((coeffZInt g2 (n - 145) : ℤ) : ℝ)
  set k21 : ℝ := ((coeffZInt g2 (n - 144) : ℤ) : ℝ)
  set k30 : ℝ := ((coeffZInt g3 (n - 218) : ℤ) : ℝ)
  set k31 : ℝ := ((coeffZInt g3 (n - 217) : ℤ) : ℝ)
  set k32 : ℝ := ((coeffZInt g3 (n - 216) : ℤ) : ℝ)
  set f2s : ℝ := 1 / (6 * 1200 * 10 ^ 8 : ℝ)
  set f3s : ℝ := 1 / (24 * 1200 ^ 2 * 10 ^ 12 : ℝ)
  set d3 : ℝ := k30 - 2 * k31 + k32
  set q : ℝ := f3s * (d3 / 2)
  set r : ℝ := f2s * (k21 - k20) + f3s * (k31 - k30)
  set u0 : ℝ := f2s * k20 + f3s * ((k30 + k31) / 2)
  have hspec : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      H34_bspline (fun j => (g2 j : ℝ) / 10 ^ 8) (fun j => (g3 j : ℝ) / 10 ^ 12) ((n : ℝ) + t) =
      0 * t ^ 3 + q * t ^ 2 + r * t + u0 := by
    intro t ht0 ht1
    unfold H34_bspline
    have e2 : ∀ j : ℕ, (n : ℝ) + t - 144 - (j : ℝ) = ((n - 144 : ℤ) : ℝ) + t - (j : ℝ) := fun j => by push_cast; ring
    have e3 : ∀ j : ℕ, (n : ℝ) + t - 216 - (j : ℝ) = ((n - 216 : ℤ) : ℝ) + t - (j : ℝ) := fun j => by push_cast; ring
    simp_rw [e2, e3]
    rw [bspline_sum_unit_two 1000 _ (n - 144) ht0 ht1,
      bspline_sum_unit_three 1000 _ (n - 216) ht0 ht1]
    have hidx : (n - 144 - 1 : ℤ) = n - 145 ∧ (n - 216 - 2 : ℤ) = n - 218 ∧
        (n - 216 - 1 : ℤ) = n - 217 := by omega
    rw [hidx.1, hidx.2.1, hidx.2.2]
    rw [← coeffZInt_cast g2 (10 ^ 8), ← coeffZInt_cast g2 (10 ^ 8),
      ← coeffZInt_cast g3 (10 ^ 12), ← coeffZInt_cast g3 (10 ^ 12), ← coeffZInt_cast g3 (10 ^ 12)]
    dsimp only [q, r, u0, d3, f2s, f3s, k20, k21, k30, k31, k32]; ring
  set D2 : ℝ := f3s * |d3|
  have hD2_nn : 0 ≤ D2 := by positivity
  have hconv : ∀ t : ℝ, |6 * (0 : ℝ) * t + 2 * q| ≤ D2 := fun t => by
    have hf3s : 0 ≤ f3s := by dsimp only [f3s]; positivity
    have heq : 6 * (0 : ℝ) * t + 2 * q = f3s * d3 := by dsimp only [q]; ring
    rw [heq, abs_mul, abs_of_nonneg hf3s]
  have hchord := cubic_chord_error_le (p := 0) (q := q) (r := r) (u := u0) (D2 := D2)
    has hsb hD2_nn (hconv a) (hconv b) (hconv s)
  have hH_eq : H = 0 * s ^ 3 + q * s ^ 2 + r * s + u0 := by
    have hy : y = (n : ℝ) + s := by dsimp only [s]; ring
    dsimp only [H]; rw [hy, hspec s hs0 hs1]
  set su_z := u - 16 * n
  set sv_z := v - 16 * n
  set du_z := 16 - su_z
  set dv_z := 16 - sv_z
  set fu_z : ℤ :=
    (coeffZInt g2 (n - 145) * du_z + coeffZInt g2 (n - 144) * su_z) * (C2_MUL_H34 : ℤ) +
    (coeffZInt g3 (n - 218) * du_z * du_z + coeffZInt g3 (n - 217) * (256 + 2 * su_z * du_z) +
      coeffZInt g3 (n - 216) * su_z * su_z) * 4
  set fv_z : ℤ :=
    (coeffZInt g2 (n - 145) * dv_z + coeffZInt g2 (n - 144) * sv_z) * (C2_MUL_H34 : ℤ) +
    (coeffZInt g3 (n - 218) * dv_z * dv_z + coeffZInt g3 (n - 217) * (256 + 2 * sv_z * dv_z) +
      coeffZInt g3 (n - 216) * sv_z * sv_z) * 4
  set err_z : ℤ :=
    (Int.natAbs (coeffZInt g3 (n - 218) - 2 * coeffZInt g3 (n - 217) + coeffZInt g3 (n - 216)) : ℤ) *
      (v - u) * (v - u)
  have hga : 0 * a ^ 3 + q * a ^ 2 + r * a + u0 = (fu_z : ℝ) / (D_H34 : ℝ) := by
    dsimp only [q, r, u0, a, d3, f2s, f3s, fu_z, du_z, su_z, k20, k21, k30, k31, k32, D_H34, C2_MUL_H34]
    push_cast; ring
  have hgb : 0 * b ^ 3 + q * b ^ 2 + r * b + u0 = (fv_z : ℝ) / (D_H34 : ℝ) := by
    dsimp only [q, r, u0, b, d3, f2s, f3s, fv_z, dv_z, sv_z, k20, k21, k30, k31, k32, D_H34, C2_MUL_H34]
    push_cast; ring
  have herr_eq : (D2 / 8) * (b - a) ^ 2 = (err_z : ℝ) / (D_H34 : ℝ) := by
    have hba : b - a = ((v - u : ℤ) : ℝ) / 16 := by dsimp only [a, b]; push_cast; ring
    dsimp only [err_z, D2, f3s, D_H34, d3, k30, k31, k32]
    rw [hba]; push_cast; ring
  have hDH_pos : (0 : ℝ) < (D_H34 : ℝ) := by unfold D_H34; norm_num
  have hmin_cast : min ((fu_z : ℝ) / (D_H34 : ℝ)) ((fv_z : ℝ) / (D_H34 : ℝ)) =
      ((min fu_z fv_z : ℤ) : ℝ) / (D_H34 : ℝ) := by
    rcases le_total fu_z fv_z with h | h
    · have hR : (fu_z : ℝ) ≤ (fv_z : ℝ) := by exact_mod_cast h
      rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right hR hDH_pos.le)]
    · have hR : (fv_z : ℝ) ≤ (fu_z : ℝ) := by exact_mod_cast h
      rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right hR hDH_pos.le)]
  have hmax_cast : max ((fu_z : ℝ) / (D_H34 : ℝ)) ((fv_z : ℝ) / (D_H34 : ℝ)) =
      ((max fu_z fv_z : ℤ) : ℝ) / (D_H34 : ℝ) := by
    rcases le_total fu_z fv_z with h | h
    · have hR : (fu_z : ℝ) ≤ (fv_z : ℝ) := by exact_mod_cast h
      rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right hR hDH_pos.le)]
    · have hR : (fv_z : ℝ) ≤ (fu_z : ℝ) := by exact_mod_cast h
      rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right hR hDH_pos.le)]
  dsimp only at hchord
  rw [← hH_eq, hga, hgb, herr_eq, hmin_cast, hmax_cast, ← sub_div, ← add_div] at hchord
  have hres1 : res.1 = divFloorZ ((min fu_z fv_z - err_z) * 1000000) D_H34 := rfl
  have hres2 : res.2 = divCeilZ ((max fu_z fv_z + err_z) * 1000000) D_H34 := rfl
  constructor
  · rw [hres1]
    have hfl := divFloorZ_le ((min fu_z fv_z - err_z) * 1000000) (d := D_H34) (by unfold D_H34; omega)
    have hfl' : ((divFloorZ ((min fu_z fv_z - err_z) * 1000000) D_H34 : ℤ) : ℝ) / 1000000 ≤
        (((min fu_z fv_z : ℤ) : ℝ) - (err_z : ℝ)) / (D_H34 : ℝ) := by
      have : (((min fu_z fv_z - err_z) * 1000000 : ℤ) : ℝ) / (D_H34 : ℝ) / 1000000 =
          (((min fu_z fv_z : ℤ) : ℝ) - (err_z : ℝ)) / (D_H34 : ℝ) := by push_cast; ring
      linarith [div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)]
    exact le_trans hfl' hchord.1
  · rw [hres2]
    have hcl := le_divCeilZ ((max fu_z fv_z + err_z) * 1000000) (d := D_H34) (by unfold D_H34; omega)
    have hcl' : (((max fu_z fv_z : ℤ) : ℝ) + (err_z : ℝ)) / (D_H34 : ℝ) ≤
        ((divCeilZ ((max fu_z fv_z + err_z) * 1000000) D_H34 : ℤ) : ℝ) / 1000000 := by
      have : (((max fu_z fv_z + err_z) * 1000000 : ℤ) : ℝ) / (D_H34 : ℝ) / 1000000 =
          (((max fu_z fv_z : ℤ) : ℝ) + (err_z : ℝ)) / (D_H34 : ℝ) := by push_cast; ring
      linarith [div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)]
    exact le_trans hchord.2 hcl'

private lemma evalH34RangeAux_spec (g2 g3 : ℕ → ℕ) (xlo xhi : ℤ) :
    ∀ (cnt : ℕ) (n0 : ℤ) (acc : ℤ × ℤ),
      let res := evalH34RangeAux g2 g3 xlo xhi cnt n0 acc
      (res.1 ≤ acc.1 ∧ acc.2 ≤ res.2) ∧
      ∀ n : ℤ, n0 ≤ n → n < n0 + (cnt : ℤ) →
        let u := max xlo (16 * n)
        let v := min xhi (16 * (n + 1))
        u ≤ v → res.1 ≤ (evalH34CellInt g2 g3 n u v).1 ∧
          (evalH34CellInt g2 g3 n u v).2 ≤ res.2 := by
  intro cnt
  induction cnt with
  | zero =>
    intro n0 acc
    exact ⟨⟨le_rfl, le_rfl⟩, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    intro n0 ⟨blo, bhi⟩
    dsimp only [evalH34RangeAux]
    set u0 := max xlo (16 * n0)
    set v0 := min xhi (16 * (n0 + 1))
    set acc1 : ℤ × ℤ :=
      if u0 ≤ v0 then
        (min blo (evalH34CellInt g2 g3 n0 u0 v0).1,
         max bhi (evalH34CellInt g2 g3 n0 u0 v0).2)
      else (blo, bhi)
    have hih := ih (n0 + 1) acc1
    have hacc1_le : acc1.1 ≤ blo ∧ bhi ≤ acc1.2 := by
      dsimp only [acc1]; split_ifs
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨le_rfl, le_rfl⟩
    refine ⟨⟨le_trans hih.1.1 hacc1_le.1, le_trans hacc1_le.2 hih.1.2⟩, fun n hn1 hn2 huv => ?_⟩
    by_cases hneq : n = n0
    · subst hneq
      have h1 : acc1.1 ≤ (evalH34CellInt g2 g3 n u0 v0).1 ∧
          (evalH34CellInt g2 g3 n u0 v0).2 ≤ acc1.2 := by
        dsimp only [acc1]; rw [ite_eq_left huv]; exact ⟨min_le_right _ _, le_max_right _ _⟩
      exact ⟨le_trans hih.1.1 h1.1, le_trans h1.2 hih.1.2⟩
    · exact hih.2 n (by omega) (by push_cast at hn2; omega) huv

theorem evalH34Int_sound (g2 g3 : ℕ → ℕ) (xlo xhi : ℤ) {y : ℝ}
    (hy_lo : (xlo : ℝ) / 16 ≤ y) (hy_hi : y ≤ (xhi : ℝ) / 16) :
    let res := evalH34Int g2 g3 xlo xhi
    let H := H34_bspline (fun t => (g2 t : ℝ) / 10 ^ 8) (fun t => (g3 t : ℝ) / 10 ^ 12) y
    ((res.1 : ℤ) : ℝ) / 1000000 ≤ H ∧ H ≤ ((res.2 : ℤ) : ℝ) / 1000000 := by
  intro res H
  have hxle : xlo ≤ xhi := by
    have : (xlo : ℝ) ≤ (xhi : ℝ) := by linarith
    exact_mod_cast this
  set n : ℤ := Int.floor y
  have hn_le : (n : ℝ) ≤ y := Int.floor_le y
  have hy_lt : y < (n : ℝ) + 1 := Int.lt_floor_add_one y
  have hn_lo : xlo / 16 ≤ n := by
    have h1 : ((xlo / 16 : ℤ) : ℝ) ≤ (xlo : ℝ) / 16 := divFloorZ_le xlo (d := 16) (by omega)
    exact Int.le_floor.mpr (le_trans h1 hy_lo)
  have hn_hi : n ≤ xhi / 16 := by
    have h1 : (n : ℝ) ≤ (xhi : ℝ) / 16 := le_trans hn_le hy_hi
    have h2 : 16 * (n : ℝ) ≤ (xhi : ℝ) := by linarith
    have h3 : 16 * n ≤ xhi := by exact_mod_cast h2
    omega
  set u := max xlo (16 * n)
  set v := min xhi (16 * (n + 1))
  have hnu : 16 * n ≤ u := le_max_right _ _
  have hvn : v ≤ 16 * (n + 1) := min_le_right _ _
  have hy_u : (u : ℝ) / 16 ≤ y := by
    have : (u : ℝ) = max (xlo : ℝ) (16 * (n : ℝ)) := by dsimp only [u]; push_cast; rfl
    rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact max_le (by linarith) (by linarith)
  have hy_v : y ≤ (v : ℝ) / 16 := by
    have : (v : ℝ) = min (xhi : ℝ) (16 * ((n : ℝ) + 1)) := by dsimp only [v]; push_cast; rfl
    rw [this, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact le_min (by linarith) (by linarith)
  have huv : u ≤ v := by
    have : (u : ℝ) ≤ (v : ℝ) := by linarith
    exact_mod_cast this
  have hcell := evalH34CellInt_sound g2 g3 n u v hnu huv hvn hy_u hy_v
  have hrange := (evalH34RangeAux_spec g2 g3 xlo xhi (Int.toNat (xhi / 16 - xlo / 16 + 1))
    (xlo / 16) (10 ^ 18, -(10 ^ 18))).2 n hn_lo (by omega) huv
  have hr1 : ((res.1 : ℤ) : ℝ) / 1000000 ≤ (((evalH34CellInt g2 g3 n u v).1 : ℤ) : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrange.1) (by norm_num)
  have hr2 : (((evalH34CellInt g2 g3 n u v).2 : ℤ) : ℝ) / 1000000 ≤ ((res.2 : ℤ) : ℝ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrange.2) (by norm_num)
  exact ⟨le_trans hr1 hcell.1, le_trans hcell.2 hr2⟩

/-! ### Section 4: Kronecker Big-`Nat` `118 × 118` Matrix Multiplication -/

/-- Bit width per entry in `118 × 118` Kronecker matmul (`118 * 4.2e11 * 1e5 < 5e18 < 2^64`). -/
def W_MAT : ℕ := 64
def B_MAT : ℕ := 1 <<< W_MAT

/-- Parameterized Kronecker row packer avoiding literal `List.range 118` unfolding in proofs. -/
def packRowN (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldl (fun acc u => acc + (f u <<< (W_MAT * u))) 0

/-- Pack row `f : ℕ → ℕ` (`u < 118`) as `∑_{u < 118} f u * 2^(64 * u)`. -/
def packRow118 (f : ℕ → ℕ) : ℕ := packRowN 118 f

/-- Parameterized Kronecker column packer avoiding literal `List.range 118` unfolding in proofs. -/
def packColAllN (n : ℕ) (Fp : ℕ → ℕ → ℕ) : ℕ :=
  (List.range n).foldl (fun acc j =>
    let col_j := (List.range n).foldl (fun c u => c + (Fp u j <<< (W_MAT * (n - 1 - u)))) 0
    acc + (col_j <<< (W_MAT * (2 * n * j)))) 0

/-- Pack reversed column `j` of `F` across all `j < 118` into one big `Nat` with stride `236` slots. -/
def packColAll118 (Fp : ℕ → ℕ → ℕ) : ℕ := packColAllN 118 Fp

/-- Kronecker row product: entry `j` is `((RP_i * FP_all) >>> (64 * (236 * j + 117))) % 2^64`. -/
def kroneckerRowDot (RP_i FP_all : ℕ) (j : ℕ) : ℕ :=
  ((RP_i * FP_all) >>> (W_MAT * (236 * j + 117))) % B_MAT

private lemma foldl_range_add_eq_sum (n : ℕ) (g : ℕ → ℕ) (init : ℕ) :
    (List.range n).foldl (fun acc u => acc + g u) init = init + ∑ u ∈ Finset.range n, g u := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, Nat.add_assoc]

private lemma packRowN_eq (n : ℕ) (f : ℕ → ℕ) :
    packRowN n f = ∑ u ∈ Finset.range n, f u * 2 ^ (W_MAT * u) := by
  unfold packRowN
  rw [foldl_range_add_eq_sum, zero_add]
  refine Finset.sum_congr rfl fun u _ => Nat.shiftLeft_eq _ _

private lemma packColAllN_eq (n : ℕ) (Fp : ℕ → ℕ → ℕ) :
    packColAllN n Fp =
      ∑ c ∈ Finset.range n, (∑ v ∈ Finset.range n, Fp v c * 2 ^ (W_MAT * (n - 1 - v))) *
        2 ^ (W_MAT * (2 * n * c)) := by
  unfold packColAllN
  rw [foldl_range_add_eq_sum, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.shiftLeft_eq, foldl_range_add_eq_sum, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Nat.shiftLeft_eq _ _

private lemma kronecker_coeff_mul_eq (n W : ℕ) (hn : 1 ≤ n) (Rp : ℕ → ℕ) (Fp : ℕ → ℕ → ℕ) :
    let coeff : ℕ → ℕ := fun slot =>
      let c := slot / (2 * n)
      let m := slot % (2 * n)
      if c < n then
        ∑ u ∈ Finset.range n, if u ≤ m ∧ m ≤ n - 1 + u then Rp u * Fp (n - 1 + u - m) c else 0
      else 0
    (∑ u ∈ Finset.range n, Rp u * 2 ^ (W * u)) *
      (∑ c ∈ Finset.range n, (∑ v ∈ Finset.range n, Fp v c * 2 ^ (W * (n - 1 - v))) *
        2 ^ (W * (2 * n * c))) =
      packPoly W (2 * n * n) coeff := by
  intro coeff
  rw [Finset.mul_sum]
  have hblock : ∀ c ∈ Finset.range n,
      (∑ u ∈ Finset.range n, Rp u * 2 ^ (W * u)) *
        ((∑ v ∈ Finset.range n, Fp v c * 2 ^ (W * (n - 1 - v))) * 2 ^ (W * (2 * n * c))) =
      ∑ m ∈ Finset.range (2 * n), coeff (2 * n * c + m) * 2 ^ (W * (2 * n * c + m)) := by
    intro c hc
    have hcn : c < n := Finset.mem_range.mp hc
    rw [← Nat.mul_assoc, Finset.sum_mul]
    have h1 : ∑ u ∈ Finset.range n,
        Rp u * 2 ^ (W * u) * (∑ v ∈ Finset.range n, Fp v c * 2 ^ (W * (n - 1 - v))) =
        ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
          (Rp u * Fp v c) * 2 ^ (W * (u + (n - 1 - v))) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.mul_add, Nat.pow_add]; ring
    rw [h1, Finset.sum_mul]
    have h2 : ∑ u ∈ Finset.range n,
        (∑ v ∈ Finset.range n, Rp u * Fp v c * 2 ^ (W * (u + (n - 1 - v)))) *
          2 ^ (W * (2 * n * c)) =
        ∑ u ∈ Finset.range n, ∑ m ∈ Finset.range (2 * n),
          (if u ≤ m ∧ m ≤ n - 1 + u then Rp u * Fp (n - 1 + u - m) c else 0) *
            2 ^ (W * (2 * n * c + m)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hun : u < n := Finset.mem_range.mp hu
      rw [Finset.sum_mul]
      have hrhs : ∑ m ∈ Finset.range (2 * n),
          (if u ≤ m ∧ m ≤ n - 1 + u then Rp u * Fp (n - 1 + u - m) c else 0) *
            2 ^ (W * (2 * n * c + m)) =
          ∑ m ∈ (Finset.range (2 * n)).filter (fun m => u ≤ m ∧ m ≤ n - 1 + u),
            Rp u * Fp (n - 1 + u - m) c * 2 ^ (W * (2 * n * c + m)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
      rw [hrhs]
      refine Finset.sum_bij (fun v _ => u + (n - 1 - v))
        (fun v hv => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hv; omega),
           by have := Finset.mem_range.mp hv; omega⟩)
        (fun v1 hv1 v2 hv2 heq => by
          have := Finset.mem_range.mp hv1; have := Finset.mem_range.mp hv2; omega)
        (fun m hm => by
          rcases Finset.mem_filter.mp hm with ⟨_, hm1, hm2⟩
          exact ⟨n - 1 + u - m, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun v hv => by
          have hvn : v < n := Finset.mem_range.mp hv
          have hv_eq : n - 1 + u - (u + (n - 1 - v)) = v := by omega
          have hexp : W * (u + (n - 1 - v)) + W * (2 * n * c) = W * (2 * n * c + (u + (n - 1 - v))) := by
            rw [← Nat.mul_add, Nat.add_comm]
          rw [hv_eq, Nat.mul_assoc, ← Nat.pow_add, hexp])
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2n : m < 2 * n := Finset.mem_range.mp hm
    rw [← Finset.sum_mul]
    congr 1
    dsimp only [coeff]
    have h2n_pos : 0 < 2 * n := by omega
    have hdiv : (2 * n * c + m) / (2 * n) = c := by
      rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt hm2n, Nat.add_zero]
    have hmod : (2 * n * c + m) % (2 * n) = m := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm2n]
    rw [hdiv, hmod, ite_eq_left hcn]
  rw [Finset.sum_congr rfl hblock]
  unfold packPoly
  rw [← Finset.sum_product']
  have h2n_pos : 0 < 2 * n := by omega
  refine Finset.sum_bij (fun p _ => 2 * n * p.1 + p.2)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1' := Finset.mem_range.mp h1; have h2' := Finset.mem_range.mp h2
      have hle : 2 * n * p.1 + 2 * n ≤ 2 * n * n := by
        calc 2 * n * p.1 + 2 * n = 2 * n * (p.1 + 1) := by ring
          _ ≤ 2 * n * n := Nat.mul_le_mul_left _ h1'
      exact Finset.mem_range.mpr (by omega))
    (fun p1 hp1 p2 hp2 heq => by
      rcases Finset.mem_product.mp hp1 with ⟨_, h1b⟩
      rcases Finset.mem_product.mp hp2 with ⟨_, h2b⟩
      have h1b' := Finset.mem_range.mp h1b; have h2b' := Finset.mem_range.mp h2b
      have hfst : p1.1 = p2.1 := by
        have e1 : (2 * n * p1.1 + p1.2) / (2 * n) = p1.1 := by
          rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt h1b', Nat.add_zero]
        have e2 : (2 * n * p2.1 + p2.2) / (2 * n) = p2.1 := by
          rw [Nat.mul_add_div h2n_pos, Nat.div_eq_of_lt h2b', Nat.add_zero]
        rw [← e1, heq, e2]
      have hsnd : p1.2 = p2.2 := by
        have e1 : (2 * n * p1.1 + p1.2) % (2 * n) = p1.2 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1b']
        have e2 : (2 * n * p2.1 + p2.2) % (2 * n) = p2.2 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2b']
        rw [← e1, heq, e2]
      exact Prod.ext hfst hsnd)
    (fun slot hslot => by
      have hs := Finset.mem_range.mp hslot
      have hq : slot / (2 * n) < n := Nat.div_lt_of_lt_mul hs
      have hr : slot % (2 * n) < 2 * n := Nat.mod_lt slot h2n_pos
      exact ⟨(slot / (2 * n), slot % (2 * n)),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr hr⟩,
        Nat.div_add_mod slot (2 * n)⟩)
    (fun _ _ => rfl)

theorem kroneckerRowDot_spec (Rp : ℕ → ℕ) (Fp : ℕ → ℕ → ℕ)
    (hRp : ∀ u < 118, Rp u ≤ 500000000000) (hFp : ∀ u < 118, ∀ j < 118, Fp u j ≤ 100000)
    {j : ℕ} (hj : j < 118) :
    kroneckerRowDot (packRow118 Rp) (packColAll118 Fp) j =
      ∑ u ∈ Finset.range 118, Rp u * Fp u j := by
  let coeff : ℕ → ℕ := fun slot =>
    let c := slot / (2 * 118)
    let m := slot % (2 * 118)
    if c < 118 then
      ∑ u ∈ Finset.range 118, if u ≤ m ∧ m ≤ 118 - 1 + u then Rp u * Fp (118 - 1 + u - m) c else 0
    else 0
  have hcoeff_lt : ∀ slot < 2 * 118 * 118, coeff slot < 2 ^ W_MAT := by
    intro slot _
    dsimp only [coeff]
    split_ifs with hc
    · calc ∑ u ∈ Finset.range 118, (if u ≤ slot % (2 * 118) ∧ slot % (2 * 118) ≤ 118 - 1 + u then
              Rp u * Fp (118 - 1 + u - slot % (2 * 118)) (slot / (2 * 118)) else 0)
          ≤ ∑ _u ∈ Finset.range 118, (500000000000 * 100000) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu118 : u < 118 := Finset.mem_range.mp hu
            split_ifs with hm
            · exact Nat.mul_le_mul (hRp u hu118) (hFp (118 - 1 + u - slot % (2 * 118)) (by omega) _ hc)
            · exact Nat.zero_le _
        _ < 2 ^ W_MAT := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, W_MAT]; norm_num
    · unfold W_MAT; norm_num
  have hprod : packRow118 Rp * packColAll118 Fp = packPoly W_MAT (2 * 118 * 118) coeff := by
    rw [packRow118, packColAll118, packRowN_eq, packColAllN_eq]
    exact kronecker_coeff_mul_eq 118 W_MAT (by omega) Rp Fp
  unfold kroneckerRowDot B_MAT
  rw [one_shiftLeft_eq, hprod,
    packPoly_coeff W_MAT (2 * 118 * 118) coeff hcoeff_lt (t := 236 * j + 117) (by omega)]
  dsimp only [coeff]
  have hdiv : (236 * j + 117) / (2 * 118) = j := by omega
  have hmod : (236 * j + 117) % (2 * 118) = 117 := by omega
  rw [hdiv, hmod, ite_eq_left hj]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu118 : u < 118 := Finset.mem_range.mp hu
  rw [ite_eq_left (by omega)]
  have : 118 - 1 + u - 117 = u := by omega
  rw [this]

/-! ### Section 5: 10-Step Ceiling Repeated Squaring & Exact Rational Bounds -/

/-- Compute `⌈(num / den)^1024 * 10^9⌉` via 10 ceiling squarings at scale `10^9`. -/
def pow1024Ceil (num den : ℕ) : ℕ :=
  let step := fun v => divCeilN (v * v) 1000000000
  let v0 := divCeilN (num * 1000000000) den
  let v1 := step v0
  let v2 := step v1
  let v3 := step v2
  let v4 := step v3
  let v5 := step v4
  let v6 := step v5
  let v7 := step v6
  let v8 := step v7
  let v9 := step v8
  step v9

theorem pow1024Ceil_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    ((num : ℝ) / (den : ℝ)) ^ 1024 ≤ ((pow1024Ceil num den : ℕ) : ℝ) / 1000000000 := by
  have hstep : ∀ (x : ℝ) (v : ℕ), 0 ≤ x → x ≤ (v : ℝ) / 1000000000 →
      x ^ 2 ≤ ((divCeilN (v * v) 1000000000 : ℕ) : ℝ) / 1000000000 := by
    intro x v hx hv
    have hsq : x ^ 2 ≤ ((v : ℝ) / 1000000000) ^ 2 := by nlinarith
    have hcl := le_divCeilN (v * v) (by norm_num : 0 < 1000000000)
    have hcl' : ((v * v : ℕ) : ℝ) / 1000000000 / 1000000000 ≤
        ((divCeilN (v * v) 1000000000 : ℕ) : ℝ) / 1000000000 :=
      div_le_div_of_nonneg_right hcl (by norm_num)
    have heq : ((v : ℝ) / 1000000000) ^ 2 = ((v * v : ℕ) : ℝ) / 1000000000 / 1000000000 := by
      push_cast; ring
    linarith
  have h0 : (num : ℝ) / (den : ℝ) ≤ ((divCeilN (num * 1000000000) den : ℕ) : ℝ) / 1000000000 := by
    have hcl := le_divCeilN (num * 1000000000) hden
    have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000000)
    have heq : ((num * 1000000000 : ℕ) : ℝ) / (den : ℝ) / 1000000000 = (num : ℝ) / (den : ℝ) := by
      push_cast; ring
    linarith
  have hnn : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  have h1 := hstep _ _ hnn h0
  have h2 := hstep _ _ (by positivity) h1
  have h3 := hstep _ _ (by positivity) h2
  have h4 := hstep _ _ (by positivity) h3
  have h5 := hstep _ _ (by positivity) h4
  have h6 := hstep _ _ (by positivity) h5
  have h7 := hstep _ _ (by positivity) h6
  have h8 := hstep _ _ (by positivity) h7
  have h9 := hstep _ _ (by positivity) h8
  have h10 := hstep _ _ (by positivity) h9
  unfold pow1024Ceil
  convert h10 using 1
  ring

/-- Exact floor/ceil scale-`10^6` bounds for `RstarQ q (m / 2400)`. -/
def rstarLoS6 (q m : ℕ) : ℤ :=
  if q < 348 then
    divFloorZ ((2400 * (2400 - 2 * (m : ℤ))) * 1000000) (m * (2400 - m))
  else
    divFloorZ (2370 * 1000000) m

def rstarHiS6 (q m : ℕ) : ℤ :=
  if q < 348 then
    divCeilZ ((2400 * (2400 - 2 * (m : ℤ))) * 1000000) (m * (2400 - m))
  else
    divCeilZ (2370 * 1000000) m

/-- Exact ceil scale-`10^6` bound for `ErrFQ q`. -/
def errFQHiS6 (q : ℕ) : ℕ :=
  if q < 348 then
    divCeilN ((330 * (72 + q) + 36 * (1128 - q)) * 1000000) (5 * (72 + q) * (1128 - q)) + 100
  else
    divCeilN (126 * 1000000) (5 * (72 + q)) + 100

lemma rstarBoundsS6_sound {q m : ℕ} (hm0 : 0 < m) (hm1 : m < 2400) :
    let val := if q < 348 then Rstar1 ((m : ℝ) / 2400) else Rstar3 ((m : ℝ) / 2400)
    ((rstarLoS6 q m : ℤ) : ℝ) / 1000000 ≤ val ∧ val ≤ ((rstarHiS6 q m : ℤ) : ℝ) / 1000000 := by
  intro val
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h2400m_pos : (0 : ℝ) < (2400 - (m : ℝ)) := by
    have : (m : ℝ) < 2400 := by exact_mod_cast hm1
    linarith
  by_cases hq : q < 348
  · have hd : 0 < m * (2400 - m) := Nat.mul_pos hm0 (by omega)
    have hval : val = (((2400 * (2400 - 2 * (m : ℤ))) * 1000000 : ℤ) : ℝ) /
        ((m * (2400 - m) : ℕ) : ℝ) / 1000000 := by
      dsimp only [val]; rw [ite_eq_left hq]; unfold Rstar1
      have hcast : ((2400 - m : ℕ) : ℝ) = 2400 - (m : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      push_cast; rw [hcast]
      field_simp [hm_pos.ne', h2400m_pos.ne']; ring
    simp only [rstarLoS6, rstarHiS6, ite_eq_left hq]
    rw [hval]
    exact ⟨div_le_div_of_nonneg_right (divFloorZ_le _ hd) (by norm_num),
           div_le_div_of_nonneg_right (le_divCeilZ _ hd) (by norm_num)⟩
  · have hval : val = ((2370 * 1000000 : ℤ) : ℝ) / (m : ℝ) / 1000000 := by
      dsimp only [val]; rw [ite_eq_right hq]; unfold Rstar3
      push_cast; field_simp [hm_pos.ne']; ring
    simp only [rstarLoS6, rstarHiS6, ite_eq_right hq]
    rw [hval]
    exact ⟨div_le_div_of_nonneg_right (divFloorZ_le _ hm0) (by norm_num),
           div_le_div_of_nonneg_right (le_divCeilZ _ hm0) (by norm_num)⟩

lemma errFQHiS6_sound {q : ℕ} (hq : q < 708) :
    let b : ℝ := (72 + (q : ℝ)) / 1200
    (if q < 348 then ((55 / 1000 : ℝ) * b / (1 - b) + (6 / 1000 : ℝ)) / b
     else (21 / 1000 : ℝ) / b) + 1 / 10000 ≤
      ((errFQHiS6 q : ℕ) : ℝ) / 1000000 := by
  intro b
  have hb_pos : (0 : ℝ) < 72 + (q : ℝ) := by positivity
  have h1mb_pos : (0 : ℝ) < 1128 - (q : ℝ) := by
    have : (q : ℝ) < 708 := by exact_mod_cast hq
    linarith
  by_cases hq348 : q < 348
  · simp only [ite_eq_left hq348, errFQHiS6]
    have hd : 0 < 5 * (72 + q) * (1128 - q) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hcl := div_le_div_of_nonneg_right
      (le_divCeilN ((330 * (72 + q) + 36 * (1128 - q)) * 1000000) hd) (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq : ((55 / 1000 : ℝ) * b / (1 - b) + (6 / 1000 : ℝ)) / b =
        (((330 * (72 + q) + 36 * (1128 - q)) * 1000000 : ℕ) : ℝ) /
          ((5 * (72 + q) * (1128 - q) : ℕ) : ℝ) / 1000000 := by
      dsimp only [b]
      have hcast : ((1128 - q : ℕ) : ℝ) = 1128 - (q : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have h1mb_eq : 1 - (72 + (q : ℝ)) / 1200 = (1128 - (q : ℝ)) / 1200 := by ring
      rw [h1mb_eq]
      push_cast; rw [hcast]
      field_simp [hb_pos.ne', h1mb_pos.ne']; ring
    rw [heq]; push_cast at hcl ⊢; linarith
  · simp only [ite_eq_right hq348, errFQHiS6]
    have hd : 0 < 5 * (72 + q) := Nat.mul_pos (by omega) (by omega)
    have hcl := div_le_div_of_nonneg_right (le_divCeilN (126 * 1000000) hd) (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq : (21 / 1000 : ℝ) / b =
        ((126 * 1000000 : ℕ) : ℝ) / ((5 * (72 + q) : ℕ) : ℝ) / 1000000 := by
      dsimp only [b]; push_cast; field_simp [hb_pos.ne']; ring
    rw [heq]; push_cast at hcl ⊢; linarith

end Erdos390Stage4ShellsCertAlgo
