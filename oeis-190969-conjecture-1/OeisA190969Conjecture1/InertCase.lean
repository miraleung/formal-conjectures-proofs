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

public import OeisA190969Conjecture1.Defs
public import Mathlib

/-!
# Small Primes, Quadratic Extension `Quad7`, Clausen Identity, and Inert Case
-/

@[expose] public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace OeisA190969

namespace Conjecture1Proof

open Polynomial Finset

/- Module 0: Small primes `p = 3, 5, 7` -/

lemma zmod_inv_pow_eq {n : ℕ} {x y : ZMod n} (h : x * y = 1) (k : ℕ) : (x ^ k)⁻¹ = y ^ k := by
  have hk : x ^ k * y ^ k = 1 := by rw [← mul_pow, h, one_pow]
  have hu : IsUnit (x ^ k) := ⟨⟨x ^ k, y ^ k, hk, by rw [mul_comm]; exact hk⟩, rfl⟩
  have h1 := ZMod.mul_inv_of_unit (x ^ k) hu
  calc (x ^ k)⁻¹ = 1 * (x ^ k)⁻¹ := (one_mul _).symm
    _ = (y ^ k * x ^ k) * (x ^ k)⁻¹ := by rw [mul_comm (y ^ k), hk]
    _ = y ^ k * (x ^ k * (x ^ k)⁻¹) := by ring
    _ = y ^ k := by rw [h1, mul_one]

lemma sMod_3 : sMod 3 2 = 0 := by
  unfold sMod
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hinv : ∀ k, ((-4096 : ZMod (3 ^ 2)) ^ k)⁻¹ = 8 ^ k := zmod_inv_pow_eq (by decide)
  simp only [hinv]
  decide

lemma sMod_5 : sMod 5 2 = 0 := by
  unfold sMod
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hinv : ∀ k, ((-4096 : ZMod (5 ^ 2)) ^ k)⁻¹ = 19 ^ k := zmod_inv_pow_eq (by decide)
  simp only [hinv]
  decide

lemma sMod_7 : sMod 7 2 = 0 := by
  unfold sMod
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hinv : ∀ k, ((-4096 : ZMod (7 ^ 2)) ^ k)⁻¹ = 27 ^ k := zmod_inv_pow_eq (by decide)
  simp only [hinv]
  decide

/- Module 1A: Quadratic extension `Quad7 R = R[s]/(s^2 + 7)` -/

@[ext]
structure Quad7 (R : Type*) where
  re : R
  im : R

namespace Quad7

variable {R : Type*}

instance [Zero R] : Zero (Quad7 R) := ⟨⟨0, 0⟩⟩
instance [One R] [Zero R] : One (Quad7 R) := ⟨⟨1, 0⟩⟩
instance [Add R] : Add (Quad7 R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance [Neg R] : Neg (Quad7 R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance [Sub R] : Sub (Quad7 R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance [CommRing R] : Mul (Quad7 R) :=
  ⟨fun x y => ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance [NatCast R] [Zero R] : NatCast (Quad7 R) := ⟨fun n => ⟨n, 0⟩⟩
instance [IntCast R] [Zero R] : IntCast (Quad7 R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re [Zero R] : (0 : Quad7 R).re = 0 := rfl
@[simp] lemma zero_im [Zero R] : (0 : Quad7 R).im = 0 := rfl
@[simp] lemma one_re [One R] [Zero R] : (1 : Quad7 R).re = 1 := rfl
@[simp] lemma one_im [One R] [Zero R] : (1 : Quad7 R).im = 0 := rfl
@[simp] lemma add_re [Add R] (x y : Quad7 R) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im [Add R] (x y : Quad7 R) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re [Neg R] (x : Quad7 R) : (-x).re = -x.re := rfl
@[simp] lemma neg_im [Neg R] (x : Quad7 R) : (-x).im = -x.im := rfl
@[simp] lemma sub_re [Sub R] (x y : Quad7 R) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im [Sub R] (x y : Quad7 R) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re [CommRing R] (x y : Quad7 R) :
    (x * y).re = x.re * y.re - 7 * x.im * y.im := rfl
@[simp] lemma mul_im [CommRing R] (x y : Quad7 R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re [NatCast R] [Zero R] (n : ℕ) : (n : Quad7 R).re = n := rfl
@[simp] lemma natCast_im [NatCast R] [Zero R] (n : ℕ) : (n : Quad7 R).im = 0 := rfl
@[simp] lemma intCast_re [IntCast R] [Zero R] (n : ℤ) : (n : Quad7 R).re = n := rfl
@[simp] lemma intCast_im [IntCast R] [Zero R] (n : ℤ) : (n : Quad7 R).im = 0 := rfl

instance [CommRing R] : CommRing (Quad7 R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

def ofBase [Zero R] (r : R) : Quad7 R := ⟨r, 0⟩

@[simp] lemma ofBase_re [Zero R] (r : R) : (ofBase r).re = r := rfl
@[simp] lemma ofBase_im [Zero R] (r : R) : (ofBase r).im = 0 := rfl

def ofBaseHom [CommRing R] : R →+* Quad7 R where
  toFun := ofBase
  map_one' := rfl
  map_mul' x y := by ext <;> simp [ofBase]
  map_zero' := rfl
  map_add' x y := by ext <;> simp [ofBase]

@[simp] lemma ofNat_re [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : Quad7 R)).re = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := Quad7 R), ← Nat.cast_ofNat (R := R), natCast_re]
@[simp] lemma ofNat_im [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : Quad7 R)).im = 0 := by
  rw [← Nat.cast_ofNat (R := Quad7 R), natCast_im]

@[simp] lemma ofBase_mul [CommRing R] (x y : R) : ofBase x * ofBase y = ofBase (x * y) := by
  ext <;> simp
@[simp] lemma ofBase_pow [CommRing R] (x : R) (n : ℕ) : (ofBase x) ^ n = ofBase (x ^ n) := by
  change (ofBaseHom x) ^ n = ofBaseHom (x ^ n); exact (map_pow ofBaseHom x n).symm
@[simp] lemma ofBase_neg [CommRing R] (x : R) : -ofBase x = ofBase (-x) := by ext <;> simp
@[simp] lemma ofBase_natCast [CommRing R] (n : ℕ) : ofBase (n : R) = (n : Quad7 R) := by ext <;> simp
@[simp] lemma ofBase_ofNat [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    ofBase (OfNat.ofNat n : R) = (OfNat.ofNat n : Quad7 R) := by ext <;> simp

def map {S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Quad7 R →+* Quad7 S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_ofNat]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def conj [CommRing R] : Quad7 R →+* Quad7 R where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

def s [CommRing R] : Quad7 R := ⟨0, 1⟩

@[simp] lemma s_re [CommRing R] : (s : Quad7 R).re = 0 := rfl
@[simp] lemma s_im [CommRing R] : (s : Quad7 R).im = 1 := rfl

lemma s_sq [CommRing R] : (s : Quad7 R) ^ 2 = ofBase (-7) := by
  ext <;> simp [sq, s, ofBase]

end Quad7

/- Module 1B: Legendre polynomial `P_m(u)`, Pfaff, Reflection, and Clausen identity -/

/-- `P_m(u) = ∑_{k=0}^m (-1)^k C(m,k) C(m+k,k) u^k` in `R[X]`. -/
noncomputable def legPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ k ∈ range (m + 1), C ((-1 : R) ^ k * (m.choose k : R) * ((m + k).choose k : R)) * X ^ k

/-- `H_m(u) = ∑_{k=0}^m C(m,k) C(m+k,k) C(2k,k) (-u(1-u))^k` in `R[X]`. -/
noncomputable def clausenPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ k ∈ range (m + 1),
    C ((m.choose k : R) * ((m + k).choose k : R) * ((2 * k).choose k : R)) *
      (-X * (1 - X)) ^ k

/-- `h_m(w) = ∑_{k=0}^m C(m,k) C(m+k,k) C(2k,k) w^k` in `R[X]`. -/
noncomputable def clausenInner (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ k ∈ range (m + 1),
    C ((m.choose k : R) * ((m + k).choose k : R) * ((2 * k).choose k : R)) * X ^ k

lemma legPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (legPoly R m).map f = legPoly S m := by
  unfold legPoly
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]

lemma clausenPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (clausenPoly R m).map f = clausenPoly S m := by
  unfold clausenPoly
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

lemma coeff_legPoly (R : Type*) [CommRing R] (m k : ℕ) :
    (legPoly R m).coeff k =
      if k ≤ m then (-1 : R) ^ k * (m.choose k : R) * ((m + k).choose k : R) else 0 := by
  unfold legPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range (m + 1)) k]
  simp

lemma coeff_clausenInner (R : Type*) [CommRing R] (m k : ℕ) :
    (clausenInner R m).coeff k =
      if k ≤ m then (m.choose k : R) * ((m + k).choose k : R) * ((2 * k).choose k : R) else 0 := by
  unfold clausenInner
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range (m + 1)) k]
  simp

lemma clausenPoly_eq_comp (R : Type*) [CommRing R] (m : ℕ) :
    clausenPoly R m = (clausenInner R m).comp (-X * (1 - X)) := by
  unfold clausenPoly clausenInner
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comp, pow_comp]

lemma natDegree_legPoly_le (R : Type*) [CommRing R] (m : ℕ) :
    (legPoly R m).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_legPoly, if_neg (by omega)]

lemma eval_zero_legPoly (R : Type*) [CommRing R] (m : ℕ) :
    (legPoly R m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_legPoly]
  simp

/-- Exact Pfaff identity in `R[X]`: `P_m(u) = ∑_{k=0}^m C(m,k)^2 (-u)^k (1-u)^(m-k)`. -/
lemma legPoly_eq_pfaff (R : Type*) [CommRing R] (m : ℕ) :
    legPoly R m = ∑ k ∈ range (m + 1), C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k) := by
  -- Expand `(1 - X)^(m - k)` via binomial theorem and use Vandermonde (`Nat.add_choose_eq`)
  have hexp : ∀ k ∈ range (m + 1),
      C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k) =
      ∑ j ∈ range (m - k + 1),
        C ((m.choose k : R) ^ 2 * ((m - k).choose j : R)) * (-X) ^ (k + j) := by
    intro k _
    have h1 : (1 - X : R[X]) ^ (m - k) =
        ∑ j ∈ range (m - k + 1), (-X) ^ j * C (((m - k).choose j : R)) := by
      have := add_pow (-X : R[X]) (1 : R[X]) (m - k)
      rw [show (-X : R[X]) + 1 = 1 - X by ring] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [one_pow, mul_comm]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, map_mul]
    ring
  rw [Finset.sum_congr rfl hexp]
  -- Compare coefficients of `X^n` on both sides
  ext n
  rw [coeff_legPoly, finsetSum_coeff]
  simp_rw [finsetSum_coeff]
  have hterm : ∀ k j : ℕ,
      (C ((m.choose k : R) ^ 2 * ((m - k).choose j : R)) * (-X) ^ (k + j)).coeff n =
      if k + j = n then (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose j : R) else 0 := by
    intro k j
    rw [show (-X : R[X]) ^ (k + j) = C ((-1 : R) ^ (k + j)) * X ^ (k + j) by
      rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← map_pow]]
    rw [← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : k + j = n
    · rw [if_pos h.symm, if_pos h, h]; ring
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  simp_rw [hterm]
  by_cases hn : n ≤ m
  · rw [if_pos hn]
    -- Inner sum over `j` picks out `j = n - k` when `k ≤ n`
    have hinner : ∀ k ∈ range (m + 1),
        (∑ j ∈ range (m - k + 1),
          if k + j = n then (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose j : R) else 0) =
        if k ≤ n then (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose (n - k) : R) else 0 := by
      intro k hk
      rw [mem_range] at hk
      by_cases hkn : k ≤ n
      · rw [if_pos hkn]
        rw [Finset.sum_eq_single (n - k)]
        · rw [if_pos (by omega)]
        · intro j _ hj; rw [if_neg (by omega)]
        · intro hmem; exfalso; apply hmem; rw [mem_range]; omega
      · rw [if_neg hkn]
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_filter]
    have hfilt : (range (m + 1)).filter (· ≤ n) = range (n + 1) := by
      ext k; simp only [mem_filter, mem_range]; omega
    rw [hfilt]
    -- Now use `C(m, k) * C(m - k, n - k) = C(m, n) * C(n, k)` and Vandermonde!
    have hstep : ∀ k ∈ range (n + 1),
        (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose (n - k) : R) =
        (-1 : R) ^ n * (m.choose n : R) * ((m.choose k : R) * (n.choose (n - k) : R)) := by
      intro k hk
      rw [mem_range] at hk
      have hkn : k ≤ n := by omega
      have hid : m.choose k * (m - k).choose (n - k) = m.choose n * n.choose k :=
        (Nat.choose_mul (n := m) hkn).symm
      have hsym : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
      rw [hsym]
      have hcast : ((m.choose k * (m - k).choose (n - k) : ℕ) : R) =
          ((m.choose n * n.choose k : ℕ) : R) := congr_arg Nat.cast hid
      push_cast at hcast
      calc (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose (n - k) : R)
          = (-1 : R) ^ n * (m.choose k : R) * ((m.choose k : R) * ((m - k).choose (n - k) : R)) := by ring
        _ = (-1 : R) ^ n * (m.choose k : R) * ((m.choose n : R) * (n.choose k : R)) := by rw [hcast]
        _ = (-1 : R) ^ n * (m.choose n : R) * ((m.choose k : R) * (n.choose k : R)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hvand : ∑ k ∈ range (n + 1), (m.choose k : R) * (n.choose (n - k) : R) =
        ((m + n).choose n : R) := by
      have hv := Nat.add_choose_eq m n n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j) n] at hv
      have hcast : ((∑ k ∈ range (n + 1), m.choose k * n.choose (n - k) : ℕ) : R) =
          (((m + n).choose n : ℕ) : R) := congr_arg Nat.cast hv.symm
      simpa [Nat.cast_sum, Nat.cast_mul] using hcast
    rw [hvand]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [if_neg (by omega)]

/-- Reflection symmetry: `P_m(1 - u) = (-1)^m P_m(u)` in `R[X]`. -/
lemma legPoly_comp_one_sub (R : Type*) [CommRing R] (m : ℕ) :
    (legPoly R m).comp (1 - X) = C ((-1 : R) ^ m) * legPoly R m := by
  rw [legPoly_eq_pfaff R m, Polynomial.sum_comp]
  have h1 : ∀ k ∈ range (m + 1),
      (C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k)).comp (1 - X) =
      C ((-1 : R) ^ m) * (C ((m.choose (m - k) : R) ^ 2) * (-X) ^ (m - k) * (1 - X) ^ k) := by
    intro k hk
    rw [mem_range] at hk
    have hkm : k ≤ m := by omega
    rw [mul_comp, mul_comp, C_comp, pow_comp, pow_comp, neg_comp, sub_comp, one_comp, X_comp]
    rw [show (1 : R[X]) - (1 - X) = X by ring]
    rw [show (-(1 - X) : R[X]) = C (-1 : R) * (1 - X) by simp]
    rw [mul_pow, ← map_pow]
    rw [show (X : R[X]) ^ (m - k) = C ((-1 : R) ^ (m - k)) * (-X) ^ (m - k) by
      rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        ← mul_pow]; simp]
    rw [Nat.choose_symm hkm]
    have hpow : (-1 : R) ^ k * (-1 : R) ^ (m - k) = (-1 : R) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    calc C ((m.choose k : R) ^ 2) * (C ((-1 : R) ^ k) * (1 - X) ^ k) *
          (C ((-1 : R) ^ (m - k)) * (-X) ^ (m - k))
        = (C ((-1 : R) ^ k) * C ((-1 : R) ^ (m - k))) *
            (C ((m.choose k : R) ^ 2) * (-X) ^ (m - k) * (1 - X) ^ k) := by ring
      _ = C ((-1 : R) ^ m) *
            (C ((m.choose k : R) ^ 2) * (-X) ^ (m - k) * (1 - X) ^ k) := by
          rw [← map_mul, hpow]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_range_reflect (fun k => C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have : m + 1 - 1 - k = m - k := by omega
  have h2 : m - (m - k) = k := by omega
  rw [this, h2]

/- Helper lemma for coefficients of `(a * X^2 + b * X + c) * P` -/
lemma coeff_X_mul_poly {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ n => simp

/-- Exact 2nd-order Legendre ODE: `u(1-u) P'' + (1-2u) P' + m(m+1) P = 0`. -/
lemma legPoly_ode (m : ℕ) :
    (X * (1 - X) : ℚ[X]) * derivative (derivative (legPoly ℚ m)) +
      (1 - 2 * X) * derivative (legPoly ℚ m) +
      C ((m : ℚ) * ((m : ℚ) + 1)) * legPoly ℚ m = 0 := by
  ext k
  have h1 : ((X * (1 - X) : ℚ[X]) * derivative (derivative (legPoly ℚ m))).coeff k =
      ((k + 1 : ℚ) * (k : ℚ)) * (legPoly ℚ m).coeff (k + 1) -
      ((k : ℚ) * ((k : ℚ) - 1)) * (legPoly ℚ m).coeff k := by
    have : (X * (1 - X) : ℚ[X]) = X - X ^ 2 := by ring
    rw [this, sub_mul, coeff_sub, coeff_X_mul_poly, coeff_X_pow_mul']
    cases k with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [coeff_derivative]; ring
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.reduceLeDiff,
          coeff_derivative]
        have : j + 1 + 1 - 2 = j := by omega
        rw [this]; push_cast; ring
  have h2 : ((1 - 2 * X : ℚ[X]) * derivative (legPoly ℚ m)).coeff k =
      (k + 1 : ℚ) * (legPoly ℚ m).coeff (k + 1) -
      2 * (k : ℚ) * (legPoly ℚ m).coeff k := by
    rw [sub_mul, one_mul, coeff_sub, show (2 : ℚ[X]) * X * derivative (legPoly ℚ m) =
        C 2 * (X * derivative (legPoly ℚ m)) by simp [map_ofNat]; ring, coeff_C_mul, coeff_X_mul_poly]
    cases k with
    | zero => simp [coeff_derivative]
    | succ n => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, coeff_derivative]; push_cast; ring
  simp only [coeff_add, coeff_C_mul, coeff_zero, h1, h2]
  set c := fun j => (legPoly ℚ m).coeff j
  have hcomb : ((k + 1 : ℚ) ^ 2) * c (k + 1) =
      ((k : ℚ) * ((k : ℚ) + 1) - (m : ℚ) * ((m : ℚ) + 1)) * c k := by
    by_cases hk : k + 1 ≤ m
    · have hk0 : k ≤ m := by omega
      simp only [c, coeff_legPoly, if_pos hk, if_pos hk0]
      have hch1 : ((m.choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
          (m.choose k : ℚ) * ((m : ℚ) - (k : ℚ)) := by
        have := Nat.choose_succ_right_eq m k
        have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℚ) =
            ((m.choose k * (m - k) : ℕ) : ℚ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk0] at hcast
        push_cast at hcast ⊢; linarith
      have hch2 : (((m + (k + 1)).choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
          (((m + k).choose k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) := by
        have := Nat.add_one_mul_choose_eq (m + k) k
        have hcast : (((m + k + 1) * (m + k).choose k : ℕ) : ℚ) =
            ((((m + k + 1).choose (k + 1)) * (k + 1) : ℕ) : ℚ) := by
          exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        have heq : m + (k + 1) = m + k + 1 := by omega
        rw [heq]; push_cast at hcast ⊢; linarith
      calc ((k + 1 : ℚ) ^ 2) * ((-1 : ℚ) ^ (k + 1) * (m.choose (k + 1) : ℚ) *
              ((m + (k + 1)).choose (k + 1) : ℚ))
          = (-1 : ℚ) ^ (k + 1) * ((m.choose (k + 1) : ℚ) * (k + 1 : ℚ)) *
              (((m + (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (k + 1) * ((m.choose k : ℚ) * ((m : ℚ) - (k : ℚ))) *
              (((m + k).choose k : ℚ) * ((m : ℚ) + (k : ℚ) + 1)) := by rw [hch1, hch2]
        _ = ((k : ℚ) * ((k : ℚ) + 1) - (m : ℚ) * ((m : ℚ) + 1)) *
              ((-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ)) := by
            rw [pow_succ]; ring
    · by_cases hk0 : k ≤ m
      · have hkm : k = m := by omega
        subst hkm
        simp only [c, coeff_legPoly, if_neg (by omega : ¬ (k + 1 ≤ k)), if_pos le_rfl]
        ring
      · simp only [c, coeff_legPoly, if_neg hk, if_neg hk0]; ring
  linear_combination hcomb

/-- Exact 3rd-order Clausen ODE operator on `ℚ[X]`. -/
noncomputable def clausenOp (m : ℕ) (y : ℚ[X]) : ℚ[X] :=
  let lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
  let w : ℚ[X] := X * (1 - X)
  let o2u : ℚ[X] := 1 - 2 * X
  w ^ 2 * derivative (derivative (derivative y)) +
    3 * w * o2u * derivative (derivative y) +
    (1 + C (4 * lam - 6) * w) * derivative y +
    C (2 * lam) * o2u * y

lemma clausenOp_sub (m : ℕ) (y₁ y₂ : ℚ[X]) :
    clausenOp m (y₁ - y₂) = clausenOp m y₁ - clausenOp m y₂ := by
  unfold clausenOp
  simp only [map_sub]
  ring

/-- `P_m(u)^2` satisfies the 3rd-order Clausen ODE. -/
lemma clausenOp_legPoly_sq (m : ℕ) : clausenOp m (legPoly ℚ m ^ 2) = 0 := by
  set P := legPoly ℚ m
  set lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
  set w : ℚ[X] := X * (1 - X)
  set o2u : ℚ[X] := 1 - 2 * X
  have hode : w * derivative (derivative P) + o2u * derivative P + C lam * P = 0 :=
    legPoly_ode m
  have hw' : derivative w = o2u := by
    simp only [w, o2u, derivative_mul, derivative_X, derivative_sub, derivative_one]
    ring
  have ho2u' : derivative o2u = -2 := by
    simp only [o2u, derivative_sub, derivative_one, derivative_mul, derivative_ofNat,
      zero_mul, zero_add, derivative_X]
    ring
  have hode' : w * derivative (derivative (derivative P)) +
      2 * o2u * derivative (derivative P) + (C lam - 2) * derivative P = 0 := by
    have := congr_arg derivative hode
    simp only [map_zero, map_add, derivative_mul, derivative_C, zero_mul, zero_add, hw', ho2u'] at this
    linear_combination this
  have hy1 : derivative (P ^ 2) = 2 * P * derivative P := by
    rw [derivative_pow]; simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
  have hy2 : derivative (derivative (P ^ 2)) =
      2 * (derivative P) ^ 2 + 2 * P * derivative (derivative P) := by
    rw [hy1]; simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add]; ring
  have hy3 : derivative (derivative (derivative (P ^ 2))) =
      6 * derivative P * derivative (derivative P) +
      2 * P * derivative (derivative (derivative P)) := by
    rw [hy2]
    simp only [map_add, derivative_mul, derivative_pow, derivative_ofNat, zero_mul, zero_add,
      Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    ring
  unfold clausenOp
  dsimp only
  rw [hy3, hy2, hy1]
  have hsq : o2u ^ 2 = 1 - 4 * w := by simp only [w, o2u]; ring
  have hC : (C (4 * lam - 6) : ℚ[X]) = 4 * C lam - 6 := by simp [map_sub, map_mul, map_ofNat]
  have hC2 : (C (2 * lam) : ℚ[X]) = 2 * C lam := by simp [map_mul, map_ofNat]
  rw [hC, hC2]
  linear_combination
    (2 * w * P) * hode'
    + (6 * w * derivative P + 2 * o2u * P) * hode
    - (2 * derivative P * P) * hsq

/-- The inner polynomial `h_m(w)` satisfies the compact 3rd-order hypergeometric ODE. -/
lemma clausenInner_ode (m : ℕ) :
    let lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
    let h := clausenInner ℚ m
    X ^ 2 * (1 + 4 * X) * derivative (derivative (derivative h)) +
      3 * X * (1 + 6 * X) * derivative (derivative h) +
      (1 + C (12 - 4 * lam) * X) * derivative h -
      C (2 * lam) * h = 0 := by
  intro lam h
  ext k
  have hX1 : ∀ P : ℚ[X], (X * P).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
    intro P; cases k with | zero => simp | succ n => simp
  have hX2 : ∀ P : ℚ[X], (X ^ 2 * P).coeff k = if 2 ≤ k then P.coeff (k - 2) else 0 := by
    intro P; rw [coeff_X_pow_mul']
  have hX3 : ∀ P : ℚ[X], (X ^ 3 * P).coeff k = if 3 ≤ k then P.coeff (k - 3) else 0 := by
    intro P; rw [coeff_X_pow_mul']
  have hd1 : ∀ j, (derivative h).coeff j = (j + 1 : ℚ) * h.coeff (j + 1) := fun j => by
    rw [coeff_derivative]; ring
  have hd2 : ∀ j, (derivative (derivative h)).coeff j =
      (j + 2 : ℚ) * (j + 1 : ℚ) * h.coeff (j + 2) := fun j => by
    rw [coeff_derivative, coeff_derivative]; push_cast; ring
  have hd3 : ∀ j, (derivative (derivative (derivative h))).coeff j =
      (j + 3 : ℚ) * (j + 2 : ℚ) * (j + 1 : ℚ) * h.coeff (j + 3) := fun j => by
    rw [coeff_derivative, coeff_derivative, coeff_derivative]; push_cast; ring
  have hexp :
      X ^ 2 * (1 + 4 * X) * derivative (derivative (derivative h)) +
        3 * X * (1 + 6 * X) * derivative (derivative h) +
        (1 + C (12 - 4 * lam) * X) * derivative h - C (2 * lam) * h =
      (X ^ 2 * derivative (derivative (derivative h)) +
        C 3 * (X * derivative (derivative h)) + derivative h) +
      (C 4 * (X ^ 3 * derivative (derivative (derivative h))) +
        C 18 * (X ^ 2 * derivative (derivative h)) +
        C (12 - 4 * lam) * (X * derivative h) - C (2 * lam) * h) := by
    simp only [map_ofNat]; ring
  rw [hexp]
  have hA : (X ^ 2 * derivative (derivative (derivative h)) +
      C 3 * (X * derivative (derivative h)) + derivative h).coeff k =
      ((k + 1 : ℚ) ^ 3) * h.coeff (k + 1) := by
    simp only [coeff_add, coeff_C_mul, hX2, hX1, hd1, hd2, hd3]
    rcases k with _ | _ | j
    · simp
    · simp; ring
    · simp only [Nat.reduceLeDiff, ↓reduceIte,
        show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
      push_cast; ring
  have hB : (C 4 * (X ^ 3 * derivative (derivative (derivative h))) +
      C 18 * (X ^ 2 * derivative (derivative h)) +
      C (12 - 4 * lam) * (X * derivative h) - C (2 * lam) * h).coeff k =
      2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) * h.coeff k := by
    simp only [coeff_sub, coeff_add, coeff_C_mul, hX3, hX2, hX1, hd1, hd2, hd3]
    rcases k with _ | _ | _ | j
    · simp
    · simp; ring
    · simp; ring
    · simp only [Nat.reduceLeDiff, ↓reduceIte,
        show j + 3 - 3 = j by omega, show j + 3 - 2 = j + 1 by omega,
        show j + 3 - 1 = j + 2 by omega]
      push_cast; ring
  rw [coeff_add, hA, hB, coeff_zero]
  -- Binomial ratio for `h.coeff k = C(m,k) C(m+k,k) C(2k,k)`
  by_cases hk : k + 1 ≤ m
  · have hk0 : k ≤ m := by omega
    simp only [h, coeff_clausenInner, if_pos hk, if_pos hk0]
    have hch1 : ((m.choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
        (m.choose k : ℚ) * ((m : ℚ) - (k : ℚ)) := by
      have := Nat.choose_succ_right_eq m k
      have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℚ) =
          ((m.choose k * (m - k) : ℕ) : ℚ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk0] at hcast
      push_cast at hcast ⊢; linarith
    have hch2 : (((m + (k + 1)).choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
        (((m + k).choose k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) := by
      have := Nat.add_one_mul_choose_eq (m + k) k
      have hcast : (((m + k + 1) * (m + k).choose k : ℕ) : ℚ) =
          ((((m + k + 1).choose (k + 1)) * (k + 1) : ℕ) : ℚ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul] at hcast
      rw [show m + (k + 1) = m + k + 1 by omega]; push_cast at hcast ⊢; linarith
    have hch3 : (((2 * (k + 1)).choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
        (((2 * k).choose k : ℚ)) * (2 * (2 * (k : ℚ) + 1)) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      -- (2k+2) * C(2k+1, k) = C(2k+2, k+1) * (k+1)
      have h2 := Nat.choose_succ_right_eq (2 * k + 1) k
      -- C(2k+1, k+1) * (k+1) = C(2k+1, k) * (k+1)
      have h3 := Nat.add_one_mul_choose_eq (2 * k) k
      -- (2k+1) * C(2k, k) = C(2k+1, k+1) * (k+1)
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1; omega
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have hstep1 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; exact h1.symm
        have hstep2 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
          rw [← hsym]; exact h3.symm
        have hk1 : k + 1 ≠ 0 := by omega
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
        calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1)
            = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by rw [hstep1]; ring
          _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [hstep2]
          _ = 2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by ring
      have hcast : (((2 * (k + 1)).choose (k + 1) * (k + 1) : ℕ) : ℚ) =
          ((2 * (2 * k + 1) * (2 * k).choose k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    calc ((k + 1 : ℚ) ^ 3) * ((m.choose (k + 1) : ℚ) * ((m + (k + 1)).choose (k + 1) : ℚ) *
            ((2 * (k + 1)).choose (k + 1) : ℚ)) +
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ))
        = ((m.choose (k + 1) : ℚ) * (k + 1 : ℚ)) *
            (((m + (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ)) *
            (((2 * (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ)) +
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by ring
      _ = ((m.choose k : ℚ) * ((m : ℚ) - (k : ℚ))) *
            (((m + k).choose k : ℚ) * ((m : ℚ) + (k : ℚ) + 1)) *
            (((2 * k).choose k : ℚ) * (2 * (2 * (k : ℚ) + 1))) +
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by
          rw [hch1, hch2, hch3]
      _ = 0 := by simp only [lam]; ring
  · by_cases hk0 : k ≤ m
    · have hkm : k = m := by omega
      subst hkm
      simp only [h, coeff_clausenInner, if_neg (by omega : ¬ (k + 1 ≤ k)), if_pos le_rfl, lam]
      ring
    · simp only [h, coeff_clausenInner, if_neg hk, if_neg hk0]; ring

/-- `clausenPoly ℚ m` satisfies the 3rd-order Clausen ODE. -/
lemma clausenOp_clausenPoly (m : ℕ) : clausenOp m (clausenPoly ℚ m) = 0 := by
  rw [clausenPoly_eq_comp]
  set h := clausenInner ℚ m
  set lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
  set u1u : ℚ[X] := X * (1 - X)
  set w : ℚ[X] := -X * (1 - X)
  set o2u : ℚ[X] := 1 - 2 * X
  have hw_eq : w = -u1u := by simp only [w, u1u]; ring
  have hw' : derivative w = -o2u := by
    simp only [w, o2u, derivative_mul, derivative_neg, derivative_X, derivative_sub, derivative_one]
    ring
  have ho2u' : derivative o2u = -2 := by
    simp only [o2u, derivative_sub, derivative_one, derivative_mul, derivative_ofNat,
      zero_mul, zero_add, derivative_X]
    ring
  have ho2u_sq : o2u ^ 2 = 1 + 4 * w := by simp only [w, o2u]; ring
  have h1 : derivative (h.comp w) = (derivative h).comp w * (-o2u) := by
    rw [derivative_comp, hw']; ring
  have h2 : derivative (derivative (h.comp w)) =
      (derivative (derivative h)).comp w * (1 + 4 * w) + 2 * (derivative h).comp w := by
    rw [h1, derivative_mul, derivative_comp, hw', map_neg, ho2u']
    linear_combination (derivative (derivative h)).comp w * ho2u_sq
  have h3 : derivative (derivative (derivative (h.comp w))) =
      (-o2u) * ((derivative (derivative (derivative h))).comp w * (1 + 4 * w) +
        6 * (derivative (derivative h)).comp w) := by
    rw [h2, map_add, derivative_mul, derivative_comp, hw', derivative_mul, derivative_ofNat,
      zero_mul, zero_add, derivative_comp, hw', map_add, derivative_one, zero_add,
      derivative_mul, derivative_ofNat, zero_mul, zero_add, hw']
    ring
  have hinner := congr_arg (fun P : ℚ[X] => P.comp w) (clausenInner_ode m)
  simp only [zero_comp, sub_comp, add_comp, mul_comp, pow_comp, C_comp, one_comp, X_comp,
    ofNat_comp] at hinner
  unfold clausenOp
  dsimp only
  change u1u ^ 2 * derivative (derivative (derivative (h.comp w))) +
      3 * u1u * o2u * derivative (derivative (h.comp w)) +
      (1 + C (4 * lam - 6) * u1u) * derivative (h.comp w) +
      C (2 * lam) * o2u * h.comp w = 0
  rw [h3, h2, h1]
  have hC1 : (C (4 * lam - 6) : ℚ[X]) = 4 * C lam - 6 := by simp [map_sub, map_mul, map_ofNat]
  have hC2 : (C (12 - 4 * lam) : ℚ[X]) = 12 - 4 * C lam := by simp [map_sub, map_mul, map_ofNat]
  have hC3 : (C (2 * lam) : ℚ[X]) = 2 * C lam := by simp [map_mul, map_ofNat]
  rw [hC2, hC3] at hinner
  rw [hC1, hC3]
  have hu1u : u1u = -w := by rw [hw_eq]; ring
  rw [hu1u]
  linear_combination (-o2u) * hinner

/-- Uniqueness for the 3rd-order Clausen ODE over `ℚ`: if `D(0) = 0` then `D = 0`. -/
lemma clausenOp_unique (m : ℕ) (D : ℚ[X]) (hode : clausenOp m D = 0) (h0 : D.coeff 0 = 0) :
    D = 0 := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simpa using h0
    | succ n =>
      have hcoeff := congr_arg (fun P : ℚ[X] => P.coeff n) hode
      rw [coeff_zero] at hcoeff
      set lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
      have hlow : ∀ j ≤ n, D.coeff j = 0 := fun j hj => by
        simpa using ih j (by omega)
      have hd1 : ∀ j ≤ n, (derivative D).coeff j = if j = n then (n + 1 : ℚ) * D.coeff (n + 1) else 0 := by
        intro j hj
        rw [coeff_derivative]
        split_ifs with hjn
        · subst hjn; ring
        · rw [hlow (j + 1) (by omega)]; ring
      have hd2 : ∀ j, j + 1 ≤ n → (derivative (derivative D)).coeff j =
          if j + 1 = n then (n + 1 : ℚ) * (n : ℚ) * D.coeff (n + 1) else 0 := by
        intro j hj
        rw [coeff_derivative, coeff_derivative]
        split_ifs with hjn
        · have hj1 : j + 1 + 1 = n + 1 := by omega
          have hjq : (j : ℚ) + 1 = n := by exact_mod_cast hjn
          rw [hj1]; push_cast; rw [hjq]; ring
        · rw [hlow (j + 2) (by omega)]; ring
      have hd3 : ∀ j, j + 2 ≤ n → (derivative (derivative (derivative D))).coeff j =
          if j + 2 = n then (n + 1 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * D.coeff (n + 1) else 0 := by
        intro j hj
        rw [coeff_derivative, coeff_derivative, coeff_derivative]
        split_ifs with hjn
        · have hj1 : j + 1 + 1 + 1 = n + 1 := by omega
          have hjq : (j : ℚ) = (n : ℚ) - 2 := by
            have : (j : ℚ) + 2 = n := by exact_mod_cast hjn
            linarith
          rw [hj1]; push_cast; rw [hjq]; ring
        · rw [hlow (j + 3) (by omega)]; ring
      have hX : ∀ (r : ℕ) (P : ℚ[X]), (X ^ r * P).coeff n = if r ≤ n then P.coeff (n - r) else 0 :=
        fun r P => coeff_X_pow_mul' P r n
      have hexp : clausenOp m D =
          (X ^ 2 - C 2 * X ^ 3 + X ^ 4) * derivative (derivative (derivative D)) +
          (C 3 * X - C 9 * X ^ 2 + C 6 * X ^ 3) * derivative (derivative D) +
          (1 + C (4 * lam - 6) * X - C (4 * lam - 6) * X ^ 2) * derivative D +
          (C (2 * lam) - C (4 * lam) * X) * D := by
        unfold clausenOp
        have hc4l : (C (4 * lam) : ℚ[X]) = 2 * C (2 * lam) := by simp [map_mul, map_ofNat]; ring
        simp only [map_ofNat]
        rw [hc4l]; ring
      rw [hexp] at hcoeff
      have ht3 : ((X ^ 2 - C 2 * X ^ 3 + X ^ 4) * derivative (derivative (derivative D))).coeff n =
          (n + 1 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * D.coeff (n + 1) := by
        rw [add_mul, sub_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul, hX 2, hX 3, hX 4]
        rcases n with _ | _ | j
        · simp
        · simp
        · have h2 : 2 ≤ j + 2 := by omega
          rw [if_pos h2, hd3 (j + 2 - 2) (by omega), if_pos (by omega)]
          have h3 : (if 3 ≤ j + 2 then (derivative (derivative (derivative D))).coeff (j + 2 - 3) else 0) = 0 := by
            split_ifs with h
            · rw [hd3 (j + 2 - 3) (by omega), if_neg (by omega)]
            · rfl
          have h4 : (if 4 ≤ j + 2 then (derivative (derivative (derivative D))).coeff (j + 2 - 4) else 0) = 0 := by
            split_ifs with h
            · rw [hd3 (j + 2 - 4) (by omega), if_neg (by omega)]
            · rfl
          rw [h3, h4]; ring
      have ht2 : ((C 3 * X - C 9 * X ^ 2 + C 6 * X ^ 3) * derivative (derivative D)).coeff n =
          3 * (n + 1 : ℚ) * (n : ℚ) * D.coeff (n + 1) := by
        rw [add_mul, sub_mul, coeff_add, coeff_sub, mul_assoc, mul_assoc, mul_assoc,
          coeff_C_mul, coeff_C_mul, coeff_C_mul,
          show (X : ℚ[X]) * derivative (derivative D) = X ^ 1 * derivative (derivative D) by simp,
          hX 1, hX 2, hX 3]
        rcases n with _ | j
        · simp
        · rw [if_pos (by omega : 1 ≤ j + 1), hd2 (j + 1 - 1) (by omega), if_pos (by omega)]
          have h2 : (if 2 ≤ j + 1 then (derivative (derivative D)).coeff (j + 1 - 2) else 0) = 0 := by
            split_ifs with h
            · rw [hd2 (j + 1 - 2) (by omega), if_neg (by omega)]
            · rfl
          have h3 : (if 3 ≤ j + 1 then (derivative (derivative D)).coeff (j + 1 - 3) else 0) = 0 := by
            split_ifs with h
            · rw [hd2 (j + 1 - 3) (by omega), if_neg (by omega)]
            · rfl
          rw [h2, h3]; ring
      have ht1 : ((1 + C (4 * lam - 6) * X - C (4 * lam - 6) * X ^ 2) * derivative D).coeff n =
          (n + 1 : ℚ) * D.coeff (n + 1) := by
        rw [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, mul_assoc, mul_assoc,
          coeff_C_mul, coeff_C_mul,
          show (X : ℚ[X]) * derivative D = X ^ 1 * derivative D by simp,
          hX 1, hX 2, hd1 n le_rfl, if_pos rfl]
        have h1 : (if 1 ≤ n then (derivative D).coeff (n - 1) else 0) = 0 := by
          split_ifs with h
          · rw [hd1 (n - 1) (by omega), if_neg (by omega)]
          · rfl
        have h2 : (if 2 ≤ n then (derivative D).coeff (n - 2) else 0) = 0 := by
          split_ifs with h
          · rw [hd1 (n - 2) (by omega), if_neg (by omega)]
          · rfl
        rw [h1, h2]; ring
      have ht0 : ((C (2 * lam) - C (4 * lam) * X) * D).coeff n = 0 := by
        rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul,
          show (X : ℚ[X]) * D = X ^ 1 * D by simp, hX 1, hlow n le_rfl]
        split_ifs with h
        · rw [hlow (n - 1) (by omega)]; ring
        · ring
      simp only [coeff_add, ht3, ht2, ht1, ht0] at hcoeff
      have hne : ((n + 1 : ℚ) ^ 3) ≠ 0 := by positivity
      have : ((n + 1 : ℚ) ^ 3) * D.coeff (n + 1) = 0 := by linarith
      simpa using (mul_eq_zero.mp this).resolve_left hne

/-- Exact Clausen polynomial identity in `ℚ[X]`: `P_m(u)^2 = H_m(u)`. -/
lemma clausen_identity_rat (m : ℕ) : legPoly ℚ m ^ 2 = clausenPoly ℚ m := by
  have hdiff : legPoly ℚ m ^ 2 - clausenPoly ℚ m = 0 := by
    apply clausenOp_unique m
    · rw [clausenOp_sub, clausenOp_legPoly_sq, clausenOp_clausenPoly, sub_self]
    · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow,
        eval_zero_legPoly, clausenPoly_eq_comp, eval_comp]
      have h0 : (-X * (1 - X) : ℚ[X]).eval 0 = 0 := by simp
      rw [h0, ← coeff_zero_eq_eval_zero, coeff_clausenInner]
      simp
  exact sub_eq_zero.mp hdiff

/-- Exact Clausen polynomial identity in ANY `CommRing R`! -/
lemma clausen_identity (R : Type*) [CommRing R] (m : ℕ) :
    legPoly R m ^ 2 = clausenPoly R m := by
  -- Lift from `ℤ[X]` via `ℤ ↪ ℚ`!
  have hz : legPoly ℤ m ^ 2 = clausenPoly ℤ m := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, legPoly_map, clausenPoly_map]
    exact clausen_identity_rat m
  have hR := congr_arg (Polynomial.map (Int.castRingHom R)) hz
  rw [Polynomial.map_pow, legPoly_map, clausenPoly_map] at hR
  exact hR

/- Module 1C: Reduction of `sMod p 2` to `P_m(u_1)^2 - P_m(u_2)^2` in `Quad7 (ZMod (p^2))` -/

lemma binet_a {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (n : ℕ) :
    let inv2 : R := ↑h2.unit⁻¹
    let α : Quad7 R := ⟨5 * inv2, inv2⟩
    let β : Quad7 R := ⟨5 * inv2, -inv2⟩
    Quad7.ofBase (a n : R) * Quad7.s = α ^ n - β ^ n := by
  intro inv2 α β
  have h2inv : (2 : R) * inv2 = 1 := h2.mul_val_inv
  have hsum : α + β = Quad7.ofBase (5 : R) := by
    ext
    · simp only [α, β, Quad7.add_re, Quad7.ofBase_re]
      linear_combination 5 * h2inv
    · simp [α, β]
  have hprod : α * β = Quad7.ofBase (8 : R) := by
    ext
    · simp only [α, β, Quad7.mul_re, Quad7.ofBase_re]
      linear_combination (8 + 16 * inv2) * h2inv
    · simp [α, β]; ring
  have hrec : ∀ k, Quad7.ofBase (a k : R) * Quad7.s = α ^ k - β ^ k ∧
      Quad7.ofBase (a (k + 1) : R) * Quad7.s = α ^ (k + 1) - β ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · ext <;> simp [a]
      · ext
        · simp [a, α, β]
        · simp only [a, Int.cast_one, Quad7.mul_im, Quad7.ofBase_re, Quad7.ofBase_im,
            Quad7.s_re, Quad7.s_im, zero_add, pow_one, Quad7.sub_im, α, β]
          linear_combination -h2inv
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have ha : (a (k + 2) : R) = 5 * (a (k + 1) : R) - 8 * (a k : R) := by
        simp [a]
      have hof : Quad7.ofBase (a (k + 2) : R) =
          Quad7.ofBase (5 : R) * Quad7.ofBase (a (k + 1) : R) -
          Quad7.ofBase (8 : R) * Quad7.ofBase (a k : R) := by
        rw [ha]; ext <;> simp
      rw [hof, sub_mul, mul_assoc, mul_assoc, ih.2, ih.1, ← hsum, ← hprod]
      ring
  exact (hrec n).1

lemma prime_dvd_centralBinom_of_gt {p k : ℕ} (hp : p.Prime) (hk1 : p / 2 < k) (hk2 : k < p) :
    p ∣ (2 * k).choose k := by
  have h1 : p ≤ 2 * k := by omega
  have h2 : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]; omega
  have h3 : p ∣ (2 * k).factorial := by
    rw [hp.dvd_factorial]; exact h1
  have hfac := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at hfac
  have hdvd : p ∣ (2 * k).choose k * k.factorial * k.factorial := by
    rw [hfac]; exact h3
  rcases hp.dvd_mul.mp hdvd with h | h
  · rcases hp.dvd_mul.mp h with h' | h'
    · exact h'
    · exact absurd h' h2
  · exact absurd h h2

/-- Key binomial congruence mod `p^2`:
    `(-1)^k C(m,k) C(m+k,k) * 16^k ≡ C(2k,k)^2 (mod p^2)` for `p = 2m + 1` and `k ≤ m`. -/
lemma binom_congr_mod_sq {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ (p - 1) / 2) :
    let m := (p - 1) / 2
    ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2))) *
      (16 : ZMod (p ^ 2)) ^ k = ((2 * k).choose k : ZMod (p ^ 2)) ^ 2 := by
  intro m
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  -- Prove by multiplying both sides by `(k!)^2` (which is a unit in `ZMod (p^2)` since `k < p`)!
  have hkf_cop : Nat.Coprime (k.factorial ^ 2) (p ^ 2) := by
    apply Nat.Coprime.pow
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  have hkf_unit : IsUnit ((k.factorial : ZMod (p ^ 2)) ^ 2) := by
    rw [← Nat.cast_pow]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hkf_cop
  apply hkf_unit.mul_right_cancel
  -- Express both sides as products over `j ∈ range k`!
  have hL : ∀ n ≤ m,
      ((m.choose n : ℤ) * ((m + n).choose n : ℤ) * (n.factorial : ℤ) ^ 2) * (-4 : ℤ) ^ n =
      ∏ j ∈ range n, ((2 * (j : ℤ) + 1) ^ 2 - (p : ℤ) ^ 2) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn0 : n ≤ m := by omega
      have hch1 : (m.choose (n + 1) : ℤ) * (n + 1 : ℤ) = (m.choose n : ℤ) * ((m : ℤ) - n) := by
        have := Nat.choose_succ_right_eq m n
        have hcast : ((m.choose (n + 1) * (n + 1) : ℕ) : ℤ) =
            ((m.choose n * (m - n) : ℕ) : ℤ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn0] at hcast
        push_cast at hcast ⊢; linarith
      have hch2 : ((m + (n + 1)).choose (n + 1) : ℤ) * (n + 1 : ℤ) =
          ((m + n).choose n : ℤ) * ((m : ℤ) + n + 1) := by
        have := Nat.add_one_mul_choose_eq (m + n) n
        have hcast : (((m + n + 1) * (m + n).choose n : ℕ) : ℤ) =
            ((((m + n + 1).choose (n + 1)) * (n + 1) : ℕ) : ℤ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        rw [show m + (n + 1) = m + n + 1 by omega]; push_cast at hcast ⊢; linarith
      rw [Finset.prod_range_succ, ← ih hn0, Nat.factorial_succ, pow_succ (-4 : ℤ) n]
      have hpz : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hp_odd.symm
      calc ((m.choose (n + 1) : ℤ) * ((m + (n + 1)).choose (n + 1) : ℤ) *
              (((n + 1) * n.factorial : ℕ) : ℤ) ^ 2) * ((-4 : ℤ) ^ n * -4)
          = ((m.choose (n + 1) : ℤ) * (n + 1 : ℤ)) *
              (((m + (n + 1)).choose (n + 1) : ℤ) * (n + 1 : ℤ)) *
              (n.factorial : ℤ) ^ 2 * (-4 : ℤ) ^ n * (-4) := by push_cast; ring
        _ = ((m.choose n : ℤ) * ((m : ℤ) - n)) *
              (((m + n).choose n : ℤ) * ((m : ℤ) + n + 1)) *
              (n.factorial : ℤ) ^ 2 * (-4 : ℤ) ^ n * (-4) := by rw [hch1, hch2]
        _ = (m.choose n : ℤ) * ((m + n).choose n : ℤ) * (n.factorial : ℤ) ^ 2 * (-4 : ℤ) ^ n *
              ((2 * (n : ℤ) + 1) ^ 2 - (p : ℤ) ^ 2) := by rw [hpz]; ring
  have hR : ∀ n,
      ((2 * n).choose n : ℤ) * (n.factorial : ℤ) = 2 ^ n * ∏ j ∈ range n, (2 * (j : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnat : (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
        have h1 := Nat.add_one_mul_choose_eq (2 * n + 1) n
        have h3 := Nat.add_one_mul_choose_eq (2 * n) n
        have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
          rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]; congr 1; omega
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
        have hs1 : (2 * (n + 1)).choose (n + 1) * (n + 1) = (2 * n + 2) * (2 * n + 1).choose n := by
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; exact h1.symm
        have hs2 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
          rw [← hsym]; exact h3.symm
        calc (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1)
            = (2 * n + 2) * ((2 * n + 1).choose n * (n + 1)) := by rw [hs1]; ring
          _ = (2 * n + 2) * ((2 * n + 1) * (2 * n).choose n) := by rw [hs2]
          _ = 2 * (2 * n + 1) * (2 * n).choose n * (n + 1) := by ring
      have hcast : (((2 * (n + 1)).choose (n + 1) * (n + 1) : ℕ) : ℤ) =
          ((2 * (2 * n + 1) * (2 * n).choose n : ℕ) : ℤ) := by exact_mod_cast hnat
      rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
      calc ((2 * (n + 1)).choose (n + 1) : ℤ) * (((n + 1) * n.factorial : ℕ) : ℤ)
          = (((2 * (n + 1)).choose (n + 1) * (n + 1) : ℕ) : ℤ) * (n.factorial : ℤ) := by
            push_cast; ring
        _ = ((2 * (2 * n + 1) * (2 * n).choose n : ℕ) : ℤ) * (n.factorial : ℤ) := by rw [hcast]
        _ = 2 * (2 * (n : ℤ) + 1) * (((2 * n).choose n : ℤ) * (n.factorial : ℤ)) := by
            push_cast; ring
        _ = 2 * (2 * (n : ℤ) + 1) * (2 ^ n * ∏ j ∈ range n, (2 * (j : ℤ) + 1)) := by rw [ih]
        _ = 2 ^ n * 2 * ((∏ j ∈ range n, (2 * (j : ℤ) + 1)) * (2 * (n : ℤ) + 1)) := by ring
  have hLz := congr_arg (Int.cast : ℤ → ZMod (p ^ 2)) (hL k hk)
  have hRz := congr_arg (Int.cast : ℤ → ZMod (p ^ 2)) (hR k)
  push_cast at hLz hRz
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hprod_eq :
      ∏ j ∈ range k, ((2 * (j : ZMod (p ^ 2)) + 1) ^ 2 - (p : ZMod (p ^ 2)) ^ 2) =
      (∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hp2_zero, sub_zero]
  rw [hprod_eq] at hLz
  have h16 : (16 : ZMod (p ^ 2)) ^ k = (-4 : ZMod (p ^ 2)) ^ k * (-4 : ZMod (p ^ 2)) ^ k := by
    rw [← mul_pow]; norm_num
  have hm4 : (-4 : ZMod (p ^ 2)) ^ k = (-1 : ZMod (p ^ 2)) ^ k * (4 : ZMod (p ^ 2)) ^ k := by
    rw [← mul_pow]; norm_num
  have h4 : (4 : ZMod (p ^ 2)) ^ k = (2 : ZMod (p ^ 2)) ^ k * (2 : ZMod (p ^ 2)) ^ k := by
    rw [← mul_pow]; norm_num
  have hsq1 : ((-1 : ZMod (p ^ 2)) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
        (16 : ZMod (p ^ 2)) ^ k * (k.factorial : ZMod (p ^ 2)) ^ 2
      = ((-1 : ZMod (p ^ 2)) ^ k) ^ 2 * ((4 : ZMod (p ^ 2)) ^ k *
          ((m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
            (k.factorial : ZMod (p ^ 2)) ^ 2 * (-4 : ZMod (p ^ 2)) ^ k)) := by
        rw [h16, hm4]; ring
    _ = (4 : ZMod (p ^ 2)) ^ k * (∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := by
        rw [hsq1, one_mul, hLz]
    _ = ((2 : ZMod (p ^ 2)) ^ k * ∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := by
        rw [h4]; ring
    _ = (((2 * k).choose k : ZMod (p ^ 2)) * (k.factorial : ZMod (p ^ 2))) ^ 2 := by rw [hRz]
    _ = ((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * (k.factorial : ZMod (p ^ 2)) ^ 2 := by ring

/-- Master reduction mod `p^2`: for any odd prime `p`,
    `sMod p 2 * s = P_m(u_1)^2 - P_m(u_2)^2` in `Quad7 (ZMod (p^2))`. -/
lemma sMod_mul_s_eq_legPoly_sq_diff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    let inv32 : ZMod (p ^ 2) := (32 : ZMod (p ^ 2))⁻¹
    let u₁ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, -3 * inv32⟩
    let u₂ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, 3 * inv32⟩
    Quad7.ofBase (sMod p 2) * Quad7.s =
      (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2 -
      (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2 := by
  intro m inv32 u₁ u₂
  have h2cop : Nat.Coprime 2 (p ^ 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_right 2
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr h2cop
  have h2inv : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 h2u
  have h32u : IsUnit (32 : ZMod (p ^ 2)) := by
    have : (32 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 5 := by norm_num
    rw [this]; exact h2u.pow 5
  have h32inv : (32 : ZMod (p ^ 2)) * inv32 = 1 := ZMod.mul_inv_of_unit 32 h32u
  have h4096u : IsUnit (-4096 : ZMod (p ^ 2)) := by
    have : (-4096 : ZMod (p ^ 2)) = -(2 : ZMod (p ^ 2)) ^ 12 := by norm_num
    rw [this]; exact (h2u.pow 12).neg
  have h4096inv : (-4096 : ZMod (p ^ 2)) * (-4096 : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (-4096) h4096u
  -- Express `u₁, u₂` in terms of `α, β`
  set inv2 : ZMod (p ^ 2) := ↑h2u.unit⁻¹
  have h2inv' : (2 : ZMod (p ^ 2)) * inv2 = 1 := h2u.mul_val_inv
  set α : Quad7 (ZMod (p ^ 2)) := ⟨5 * inv2, inv2⟩
  set β : Quad7 (ZMod (p ^ 2)) := ⟨5 * inv2, -inv2⟩
  -- Check `u₁ * (1 - u₁) = α^4 * (16 * (-4096)⁻¹)` and `u₂ * (1 - u₂) = β^4 * (16 * (-4096)⁻¹)`!
  have hinv2_eq : inv2 = 16 * inv32 := by
    have h2_16 : (2 : ZMod (p ^ 2)) * (16 * inv32) = 1 := by linear_combination h32inv
    calc inv2 = inv2 * ((2 : ZMod (p ^ 2)) * (16 * inv32)) := by rw [h2_16, mul_one]
      _ = (2 * inv2) * (16 * inv32) := by ring
      _ = 16 * inv32 := by rw [h2inv', one_mul]
  have hinv4096_eq : 16 * (-4096 : ZMod (p ^ 2))⁻¹ = -(16 * inv32) ^ 8 := by
    have hmul : (-4096 : ZMod (p ^ 2)) * (-(16 * inv32) ^ 8) = 16 := by
      have h216 : (2 : ZMod (p ^ 2)) * (16 * inv32) = 1 := by linear_combination h32inv
      have h8 : (2 : ZMod (p ^ 2)) ^ 8 * (16 * inv32) ^ 8 = 1 := by
        rw [← mul_pow, h216, one_pow]
      calc (-4096 : ZMod (p ^ 2)) * (-(16 * inv32) ^ 8)
          = 16 * ((2 : ZMod (p ^ 2)) ^ 8 * (16 * inv32) ^ 8) := by ring
        _ = 16 := by rw [h8, mul_one]
    calc 16 * (-4096 : ZMod (p ^ 2))⁻¹
        = ((-4096 : ZMod (p ^ 2)) * (-(16 * inv32) ^ 8)) * (-4096 : ZMod (p ^ 2))⁻¹ := by
          rw [hmul]
      _ = (-4096 * (-4096 : ZMod (p ^ 2))⁻¹) * (-(16 * inv32) ^ 8) := by ring
      _ = -(16 * inv32) ^ 8 := by rw [h4096inv, one_mul]
  have hz1 : u₁ * (1 - u₁) = α ^ 4 * Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹) := by
    rw [hinv4096_eq]
    have hα : α = ⟨5 * (16 * inv32), 16 * inv32⟩ := by rw [← hinv2_eq]
    rw [hα]
    have h2t : (2 : ZMod (p ^ 2)) * (16 * inv32) = 1 := by linear_combination h32inv
    have h2_2 : (4 : ZMod (p ^ 2)) * (16 * inv32) ^ 2 = 1 := by
      linear_combination (1 + 2 * (16 * inv32)) * h2t
    have h2_4 : (16 : ZMod (p ^ 2)) * (16 * inv32) ^ 4 = 1 := by
      linear_combination (1 + 4 * (16 * inv32) ^ 2) * h2_2
    have h2_8 : (256 : ZMod (p ^ 2)) * (16 * inv32) ^ 8 = 1 := by
      linear_combination (1 + 16 * (16 * inv32) ^ 4) * h2_4
    -- Note `32 * inv32 = 1`, `inv32 = (16 * inv32)^5`
    set t := 16 * inv32
    have h2t' : 2 * t = 1 := h2t
    have hinv32_pow : inv32 = t ^ 5 := by
      have h5 : (32 : ZMod (p ^ 2)) * t ^ 5 = 1 := by
        rw [show (32 : ZMod (p ^ 2)) * t ^ 5 = (2 * t) ^ 5 by ring, h2t', one_pow]
      calc inv32 = inv32 * ((32 : ZMod (p ^ 2)) * t ^ 5) := by rw [h5, mul_one]
        _ = (32 * inv32) * t ^ 5 := by ring
        _ = t ^ 5 := by rw [h32inv, one_mul]
    have h1 : (1 : ZMod (p ^ 2)) = 32 * t ^ 5 := by
      rw [show (32 : ZMod (p ^ 2)) * t ^ 5 = (2 * t) ^ 5 by ring, h2t', one_pow]
    have h2 : (1 : ZMod (p ^ 2)) = 4 * t ^ 2 := by
      rw [show (4 : ZMod (p ^ 2)) * t ^ 2 = (2 * t) ^ 2 by ring, h2t', one_pow]
    have hα4 : (⟨5 * t, t⟩ : Quad7 (ZMod (p ^ 2))) ^ 4 = ⟨-376 * t ^ 4, 360 * t ^ 4⟩ := by
      ext <;> simp only [pow_succ, pow_zero, one_mul, Quad7.mul_re, Quad7.mul_im] <;> ring
    rw [hα4]
    ext
    · simp only [u₁, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.mul_re, Quad7.ofBase_re, Quad7.ofBase_im]
      rw [hinv32_pow]
      calc t ^ 5 * (1 - t ^ 5) - 7 * (-3 * t ^ 5) * (0 - -3 * t ^ 5)
          = t ^ 5 * 1 + 62 * t ^ 10 := by ring
        _ = t ^ 5 * (32 * t ^ 5) + 62 * t ^ 10 := by rw [← h1]
        _ = 94 * t ^ 10 * 1 := by ring
        _ = 94 * t ^ 10 * (4 * t ^ 2) := by rw [← h2]
        _ = -376 * t ^ 4 * -t ^ 8 - 7 * (360 * t ^ 4) * 0 := by ring
    · simp only [u₁, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.mul_im, Quad7.ofBase_re, Quad7.ofBase_im]
      rw [hinv32_pow]
      calc t ^ 5 * (0 - -3 * t ^ 5) + -3 * t ^ 5 * (1 - t ^ 5)
          = -3 * t ^ 5 * 1 + 6 * t ^ 10 := by ring
        _ = -3 * t ^ 5 * (32 * t ^ 5) + 6 * t ^ 10 := by rw [← h1]
        _ = -90 * t ^ 10 * 1 := by ring
        _ = -90 * t ^ 10 * (4 * t ^ 2) := by rw [← h2]
        _ = -376 * t ^ 4 * 0 + 360 * t ^ 4 * -t ^ 8 := by ring
  have hz2 : u₂ * (1 - u₂) = β ^ 4 * Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹) := by
    have hconj := congr_arg Quad7.conj hz1
    have hcu1 : Quad7.conj u₁ = u₂ := by ext <;> simp [u₁, u₂, Quad7.conj]
    have hcα : Quad7.conj α = β := by ext <;> simp [α, β, Quad7.conj]
    have hcb : Quad7.conj (Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹)) =
        Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹) := by ext <;> simp [Quad7.conj]
    simpa [map_mul, map_sub, map_one, map_pow, hcu1, hcα, hcb] using hconj
  -- Now evaluate `P_m(u_i)^2 = H_m(u_i)` via `clausen_identity`!
  have hclaus := clausen_identity (Quad7 (ZMod (p ^ 2))) m
  have heval1 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2 =
      ∑ k ∈ range (m + 1),
        Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
          α ^ (4 * k) := by
    rw [← eval_pow, hclaus, clausenPoly, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hkm : k ≤ m := by omega
    rw [eval_mul, eval_C, eval_pow, eval_mul, eval_neg, eval_X, eval_sub, eval_one, eval_X]
    have hneg : (-u₁ * (1 - u₁)) ^ k = Quad7.ofBase ((-1 : ZMod (p ^ 2)) ^ k) * (u₁ * (1 - u₁)) ^ k := by
      rw [show -u₁ * (1 - u₁) = Quad7.ofBase (-1 : ZMod (p ^ 2)) * (u₁ * (1 - u₁)) by
        ext <;> simp, mul_pow, Quad7.ofBase_pow]
    rw [hneg, hz1, mul_pow, ← pow_mul, Quad7.ofBase_pow]
    have hbc := binom_congr_mod_sq hp hp2 hkm
    have hinv_pow : ((-4096 : ZMod (p ^ 2))⁻¹) ^ k = ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹ :=
      (zmod_inv_pow_eq h4096inv k).symm
    rw [← Quad7.ofBase_natCast, ← Quad7.ofBase_natCast, ← Quad7.ofBase_natCast,
      Quad7.ofBase_mul, Quad7.ofBase_mul]
    rw [mul_pow, hinv_pow]
    calc Quad7.ofBase ((m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
              ((2 * k).choose k : ZMod (p ^ 2))) *
            (Quad7.ofBase ((-1 : ZMod (p ^ 2)) ^ k) *
              (α ^ (4 * k) * Quad7.ofBase ((16 : ZMod (p ^ 2)) ^ k *
                ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹)))
        = Quad7.ofBase (((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) *
              ((m + k).choose k : ZMod (p ^ 2)) * (16 : ZMod (p ^ 2)) ^ k) *
            ((2 * k).choose k : ZMod (p ^ 2)) * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * α ^ (4 * k) := by
          simp only [← Quad7.ofBase_mul]; ring
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 *
            ((2 * k).choose k : ZMod (p ^ 2)) * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * α ^ (4 * k) := by
          rw [hbc]
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 *
            ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * α ^ (4 * k) := by
          congr 1; apply congr_arg Quad7.ofBase; ring
  have heval2 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2 =
      ∑ k ∈ range (m + 1),
        Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
          β ^ (4 * k) := by
    have hconj := congr_arg Quad7.conj heval1
    have hcu1 : Quad7.conj u₁ = u₂ := by ext <;> simp [u₁, u₂, Quad7.conj]
    have hcα : Quad7.conj α = β := by ext <;> simp [α, β, Quad7.conj]
    have hleg_conj : (legPoly (Quad7 (ZMod (p ^ 2))) m).map Quad7.conj =
        legPoly (Quad7 (ZMod (p ^ 2))) m := legPoly_map Quad7.conj m
    have hlhs : Quad7.conj ((legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2) =
        (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2 := by
      rw [map_pow, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hleg_conj, hcu1]
    rw [hlhs, map_sum] at hconj
    rw [hconj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcb : ∀ r : ZMod (p ^ 2), Quad7.conj (Quad7.ofBase r) = Quad7.ofBase r := fun r => by
      ext <;> simp [Quad7.conj]
    rw [map_mul, map_pow, hcb, hcα]
  rw [heval1, heval2, ← Finset.sum_sub_distrib]
  -- Now rewrite LHS `Quad7.ofBase (sMod p 2) * Quad7.s` as a sum over `range p`, and drop `k > m`!
  unfold sMod
  change Quad7.ofBaseHom (∑ k ∈ range p,
      (a (4 * k) : ZMod (p ^ 2)) * ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 *
        ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * Quad7.s = _
  rw [map_sum, Finset.sum_mul]
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hmlt : m + 1 ≤ p := by omega
  rw [← Finset.sum_subset (Finset.range_mono hmlt)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hbin := binet_a h2u (4 * k)
    dsimp only at hbin
    calc Quad7.ofBaseHom ((a (4 * k) : ZMod (p ^ 2)) * ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 *
            ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * Quad7.s
        = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            (Quad7.ofBase (a (4 * k) : ZMod (p ^ 2)) * Quad7.s) := by
          change Quad7.ofBase _ * _ = _
          rw [← mul_assoc, Quad7.ofBase_mul]
          congr 2; ring
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            (α ^ (4 * k) - β ^ (4 * k)) := by rw [hbin]
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            α ^ (4 * k) -
          Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            β ^ (4 * k) := by ring
  · intro k hk hkm
    rw [mem_range] at hk hkm
    have hdvd : p ∣ (2 * k).choose k := prime_dvd_centralBinom_of_gt hp (by omega) hk
    obtain ⟨c, hc⟩ := hdvd
    have hcube : ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 = 0 := by
      have : p ^ 2 ∣ ((2 * k).choose k) ^ 3 := ⟨p * c ^ 3, by rw [hc]; ring⟩
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact this
    rw [hcube, mul_zero, zero_mul, map_zero, zero_mul]

/- Module 2: Inert Case (`¬ IsSquare (-7 : ZMod p)`) -/

section InertCase

/-- In `ZMod p`, `(-1)^k C(m,k) C(m+k,k) = C(m,k)^2` for `p = 2m + 1` and `k ≤ m`. -/
lemma binom_pfaff_mod_p {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ (p - 1) / 2) :
    let m := (p - 1) / 2
    (-1 : ZMod p) ^ k * (m.choose k : ZMod p) * ((m + k).choose k : ZMod p) =
      (m.choose k : ZMod p) ^ 2 := by
  intro m
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  -- Prove `(-1)^k * C(m+k, k) = C(m, k)` in `ZMod p` by induction on `k`!
  suffices h : ∀ n ≤ m, (-1 : ZMod p) ^ n * ((m + n).choose n : ZMod p) = (m.choose n : ZMod p) by
    calc (-1 : ZMod p) ^ k * (m.choose k : ZMod p) * ((m + k).choose k : ZMod p)
        = (m.choose k : ZMod p) * ((-1 : ZMod p) ^ k * ((m + k).choose k : ZMod p)) := by ring
      _ = (m.choose k : ZMod p) * (m.choose k : ZMod p) := by rw [h k hk]
      _ = (m.choose k : ZMod p) ^ 2 := by ring
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hn0 : n ≤ m := by omega
    have hnz : (n + 1 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ n + 1 := (ZMod.natCast_eq_zero_iff (n + 1) p).mp (by exact_mod_cast h0)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    apply mul_right_cancel₀ hnz
    have hch1 : ((m.choose (n + 1) : ZMod p)) * (n + 1 : ZMod p) =
        (m.choose n : ZMod p) * ((m : ZMod p) - n) := by
      have := Nat.choose_succ_right_eq m n
      have hcast : ((m.choose (n + 1) * (n + 1) : ℕ) : ZMod p) =
          ((m.choose n * (m - n) : ℕ) : ZMod p) := congr_arg Nat.cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn0] at hcast
      push_cast at hcast ⊢; exact hcast
    have hch2 : (((m + (n + 1)).choose (n + 1) : ZMod p)) * (n + 1 : ZMod p) =
        (((m + n).choose n : ZMod p)) * ((m : ZMod p) + n + 1) := by
      have := Nat.add_one_mul_choose_eq (m + n) n
      have hcast : (((m + n + 1) * (m + n).choose n : ℕ) : ZMod p) =
          ((((m + n + 1).choose (n + 1)) * (n + 1) : ℕ) : ZMod p) := congr_arg Nat.cast this
      rw [Nat.cast_mul, Nat.cast_mul] at hcast
      rw [show m + (n + 1) = m + n + 1 by omega]; push_cast at hcast ⊢; linear_combination -hcast
    have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
      rw [ZMod.natCast_self] at this
      push_cast at this; exact this
    rw [hch1, pow_succ, mul_assoc, hch2]
    have hih : (-1 : ZMod p) ^ n * ((m + n).choose n : ZMod p) = (m.choose n : ZMod p) := ih hn0
    linear_combination (-(m : ZMod p) - n - 1) * hih - (m.choose n : ZMod p) * h2m

/-- The mod-`p` Landen ODE operator: `r(1 - r^2) y'' + (1 - 3r^2) y' - r y`. -/
noncomputable def landenOp (p : ℕ) (y : (ZMod p)[X]) : (ZMod p)[X] :=
  X * (1 - X ^ 2) * derivative (derivative y) + (1 - 3 * X ^ 2) * derivative y - X * y

lemma landenOp_sub (p : ℕ) (y₁ y₂ : (ZMod p)[X]) :
    landenOp p (y₁ - y₂) = landenOp p y₁ - landenOp p y₂ := by
  unfold landenOp; simp only [map_sub]; ring

/-- Uniqueness for the mod-`p` Landen ODE on polynomials of degree `< p` with `D(0) = 0`. -/
lemma landenOp_unique {p : ℕ} (hp : p.Prime) (D : (ZMod p)[X])
    (hode : landenOp p D = 0) (hdeg : D.natDegree < p) (h0 : D.coeff 0 = 0) : D = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  ext k
  by_cases hkp : k < p
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => simpa using h0
      | succ n =>
        have hnp : n + 1 < p := hkp
        have hcoeff := congr_arg (fun P : (ZMod p)[X] => P.coeff n) hode
        rw [coeff_zero] at hcoeff
        have hlow : ∀ j ≤ n, D.coeff j = 0 := fun j hj => by
          simpa using ih j (by omega) (by omega)
        have hd1 : ∀ j ≤ n, (derivative D).coeff j =
            if j = n then (n + 1 : ZMod p) * D.coeff (n + 1) else 0 := by
          intro j hj
          rw [coeff_derivative]
          split_ifs with hjn
          · subst hjn; ring
          · rw [hlow (j + 1) (by omega)]; ring
        have hd2 : ∀ j, j + 1 ≤ n → (derivative (derivative D)).coeff j =
            if j + 1 = n then (n + 1 : ZMod p) * (n : ZMod p) * D.coeff (n + 1) else 0 := by
          intro j hj
          rw [coeff_derivative, coeff_derivative]
          split_ifs with hjn
          · have hj1 : j + 1 + 1 = n + 1 := by omega
            have hjz : (j : ZMod p) + 1 = (n : ZMod p) := by
              have := congr_arg (Nat.cast : ℕ → ZMod p) hjn
              push_cast at this; exact this
            rw [hj1]; push_cast; rw [hjz]; ring
          · rw [hlow (j + 2) (by omega)]; ring
        have hexp : landenOp p D =
            (X - X ^ 3) * derivative (derivative D) + (1 - C 3 * X ^ 2) * derivative D - X * D := by
          unfold landenOp; simp only [map_ofNat]; ring
        rw [hexp] at hcoeff
        have ht2 : ((X - X ^ 3) * derivative (derivative D)).coeff n =
            (n + 1 : ZMod p) * (n : ZMod p) * D.coeff (n + 1) := by
          rw [sub_mul, coeff_sub, show (X : (ZMod p)[X]) * derivative (derivative D) =
              X ^ 1 * derivative (derivative D) by simp, coeff_X_pow_mul', coeff_X_pow_mul']
          rcases n with _ | j
          · simp
          · rw [if_pos (by omega : 1 ≤ j + 1), hd2 (j + 1 - 1) (by omega), if_pos (by omega)]
            have h3 : (if 3 ≤ j + 1 then (derivative (derivative D)).coeff (j + 1 - 3) else 0) = 0 := by
              split_ifs with h
              · rw [hd2 (j + 1 - 3) (by omega), if_neg (by omega)]
              · rfl
            rw [h3]; ring
        have ht1 : ((1 - C 3 * X ^ 2) * derivative D).coeff n =
            (n + 1 : ZMod p) * D.coeff (n + 1) := by
          rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
            hd1 n le_rfl, if_pos rfl]
          have h2 : (if 2 ≤ n then (derivative D).coeff (n - 2) else 0) = 0 := by
            split_ifs with h
            · rw [hd1 (n - 2) (by omega), if_neg (by omega)]
            · rfl
          rw [h2]; ring
        have ht0 : (X * D).coeff n = 0 := by
          rw [show (X : (ZMod p)[X]) * D = X ^ 1 * D by simp, coeff_X_pow_mul']
          split_ifs with h
          · rw [hlow (n - 1) (by omega)]
          · rfl
        rw [coeff_sub, coeff_add, ht2, ht1, ht0] at hcoeff
        have hnz : ((n + 1 : ZMod p) ^ 2) ≠ 0 := by
          apply pow_ne_zero
          intro h0'
          have hdvd : p ∣ n + 1 := (ZMod.natCast_eq_zero_iff (n + 1) p).mp (by exact_mod_cast h0')
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hmul : ((n + 1 : ZMod p) ^ 2) * D.coeff (n + 1) = 0 := by linear_combination hcoeff
        simpa using (mul_eq_zero.mp hmul).resolve_left hnz
  · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `P_m(r^2)` satisfies `landenOp p` in `(ZMod p)[X]`. -/
lemma landenOp_legPoly_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    landenOp p ((legPoly (ZMod p) ((p - 1) / 2)).comp (X ^ 2)) = 0 := by
  set m := (p - 1) / 2
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hodeZ : (X * (1 - X) : ℤ[X]) * derivative (derivative (legPoly ℤ m)) +
      (1 - 2 * X) * derivative (legPoly ℤ m) +
      C ((m : ℤ) * ((m : ℤ) + 1)) * legPoly ℤ m = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero, ← Polynomial.derivative_map,
      Polynomial.map_ofNat, legPoly_map]
    simp only [eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact legPoly_ode m
  have hodeP : 4 * X * (1 - X) * derivative (derivative (legPoly (ZMod p) m)) +
      4 * (1 - 2 * X) * derivative (legPoly (ZMod p) m) -
      legPoly (ZMod p) m = 0 := by
    have hm := congr_arg (Polynomial.map (Int.castRingHom (ZMod p))) hodeZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero, ← Polynomial.derivative_map,
      Polynomial.map_ofNat, legPoly_map] at hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hm
    have h4m : (4 : ZMod p) * ((m : ZMod p) * ((m : ZMod p) + 1)) = -1 := by
      have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
        have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
        rw [ZMod.natCast_self] at this; push_cast at this; exact this
      linear_combination (2 * (m : ZMod p) + 1) * h2m
    have hC4m : (4 : (ZMod p)[X]) * C ((m : ZMod p) * ((m : ZMod p) + 1)) = -1 := by
      rw [show (4 : (ZMod p)[X]) = C 4 by simp [map_ofNat], ← map_mul, h4m]; simp
    linear_combination 4 * hm - legPoly (ZMod p) m * hC4m
  set P := legPoly (ZMod p) m
  have hd1 : derivative (P.comp (X ^ 2)) = 2 * X * (derivative P).comp (X ^ 2) := by
    rw [derivative_comp, derivative_pow]; simp [map_ofNat]
  have hd2 : derivative (derivative (P.comp (X ^ 2))) =
      2 * (derivative P).comp (X ^ 2) + 4 * X ^ 2 * (derivative (derivative P)).comp (X ^ 2) := by
    rw [hd1, derivative_mul, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
      mul_one, derivative_comp, derivative_pow]
    simp [map_ofNat]; ring
  have hcomp := congr_arg (fun Q : (ZMod p)[X] => Q.comp (X ^ 2)) hodeP
  simp only [zero_comp, sub_comp, add_comp, mul_comp, one_comp, X_comp, ofNat_comp] at hcomp
  unfold landenOp
  rw [hd2, hd1]
  linear_combination X * hcomp

/-- Mod-`p` Landen identity: `∑ c_k (4r)^k (1+r)^(2m-2k) = P_m(r^2)` in `(ZMod p)[X]`. -/
lemma landen_poly_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    ∑ k ∈ range (m + 1),
      C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k) =
    (legPoly (ZMod p) m).comp (X ^ 2) := by
  intro m
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  set L : (ZMod p)[X] := ∑ k ∈ range (m + 1),
    C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)
  set R : (ZMod p)[X] := (legPoly (ZMod p) m).comp (X ^ 2)
  -- Show `(1 + X) * landenOp p L = 0`, hence `landenOp p L = 0`!
  have hLode : landenOp p L = 0 := by
    have h1X_ne : (1 + X : (ZMod p)[X]) ≠ 0 := by
      intro h; have := congr_arg (fun Q => Q.coeff 0) h; simp at this
    apply (mul_eq_zero.mp _).resolve_left h1X_ne
    -- Compute `(1 + X) * landenOp p f_k` for `f_k = (C 4 * X)^k * (1 + X)^(2*m - 2*k)`!
    let f : ℕ → (ZMod p)[X] := fun k => (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)
    have hfk_ode : ∀ k ≤ m,
        (1 + X) * landenOp p (f k) =
        (1 - X) * ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2) * f (k - 1)) -
          C ((2 * (k : ZMod p) + 1) ^ 2) * f k) := by
      intro k hk
      set n := 2 * m - 2 * k
      have hn_cast : (n : ZMod p) = -(2 * (k : ZMod p) + 1) := by
        have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
          have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
          rw [ZMod.natCast_self] at this; push_cast at this; exact this
        have : n + 2 * k = 2 * m := by omega
        have hcast : ((n + 2 * k : ℕ) : ZMod p) = ((2 * m : ℕ) : ZMod p) := by rw [this]
        push_cast at hcast
        linear_combination hcast + h2m
      have hd1X : ∀ r : ℕ, derivative ((1 + X : (ZMod p)[X]) ^ r) =
          C (r : ZMod p) * (1 + X) ^ (r - 1) := by
        intro r
        cases r with
        | zero => simp
        | succ r =>
          rw [derivative_pow, map_add, derivative_one, derivative_X, zero_add, mul_one]
      have hd4X : ∀ r : ℕ, derivative ((C 4 * X : (ZMod p)[X]) ^ r) =
          C (4 * (r : ZMod p)) * (C 4 * X) ^ (r - 1) := by
        intro r
        cases r with
        | zero => simp
        | succ r =>
          rw [derivative_pow, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
          simp only [Nat.add_sub_cancel, map_mul, Nat.cast_succ, map_natCast, map_add, map_one]; ring
      -- Split on whether `n ≥ 2`, `n = 1`, or `n = 0` (actually `n = 2*(m-k)` is ALWAYS even, so `n = 0` or `n ≥ 2`!)
      have hn_even : n = 0 ∨ 2 ≤ n := by omega
      rcases hn_even with hn0 | hn2
      · -- `k = m`, `n = 0`, `f k = (C 4 * X)^m`, `(2k+1 : ZMod p) = 0`, `4k^2 = 1`!
        have hkm : k = m := by omega
        subst hkm
        have h2m1 : (2 * (m : ZMod p) + 1 : ZMod p) = 0 := by
          have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
          rw [ZMod.natCast_self] at this; push_cast at this; exact this
        have h4m2 : (4 * (m : ZMod p) ^ 2 : ZMod p) = 1 := by
          linear_combination (2 * (m : ZMod p) - 1) * h2m1
        have hmpos : m ≠ 0 := by
          have hp3 := hp.two_le; omega
        have hf_eq : f m = (C 4 * X) ^ m := by simp [f]
        have hfm1_eq : f (m - 1) = (C 4 * X) ^ (m - 1) * (1 + X) ^ 2 := by
          simp only [f, show 2 * m - 2 * (m - 1) = 2 by omega]
        rw [if_neg hmpos, h2m1, zero_pow two_ne_zero, map_zero, zero_mul, sub_zero,
          h4m2, map_one, one_mul, hfm1_eq, hf_eq]
        -- Case split `m = 1` vs `m ≥ 2`
        rcases Nat.eq_or_lt_of_le (show 1 ≤ m by omega) with hm1 | hm2
        · -- `p = 3`, `m = 1`!
          have hp3 : p = 3 := by omega
          subst hp3
          have hm1' : m = 1 := hm1.symm
          rw [hm1']
          unfold landenOp
          simp only [pow_one, Nat.sub_self, pow_zero, one_mul, derivative_mul, derivative_C,
            zero_mul, zero_add, derivative_X, mul_one]
          have h3z : (3 : ZMod 3) = 0 := by exact_mod_cast ZMod.natCast_self 3
          have hC4 : (C 4 : (ZMod 3)[X]) = 1 := by
            rw [show (4 : ZMod 3) = 3 + 1 by ring, h3z, zero_add, map_one]
          rw [hC4]
          have h30 : (3 : (ZMod 3)[X]) = 0 := by
            rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) by simp [map_ofNat], h3z, map_zero]
          rw [h30]; ring
        · -- `m ≥ 2`: write `m = (m - 2) + 2`!
          have hm_sub : (C 4 * X : (ZMod p)[X]) ^ m = (C 4 * X) ^ (m - 2) * (C 4 * X) ^ 2 := by
            rw [← pow_add, show m - 2 + 2 = m by omega]
          have hm1_sub : (C 4 * X : (ZMod p)[X]) ^ (m - 1) = (C 4 * X) ^ (m - 2) * (C 4 * X) := by
            rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
          have hd1 : derivative ((C 4 * X : (ZMod p)[X]) ^ m) =
              C (4 * (m : ZMod p)) * ((C 4 * X) ^ (m - 2) * (C 4 * X)) := by
            rw [hd4X, hm1_sub]
          have hd2 : derivative (derivative ((C 4 * X : (ZMod p)[X]) ^ m)) =
              C (16 * (m : ZMod p) * ((m : ZMod p) - 1)) * (C 4 * X) ^ (m - 2) := by
            rw [hd4X, derivative_mul, derivative_C, zero_mul, zero_add, hd4X]
            rw [show m - 1 - 1 = m - 2 by omega, ← mul_assoc, ← map_mul]
            congr 2
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
          unfold landenOp
          rw [hd2, hd1, hm_sub, hm1_sub]
          have hc1 : (4 * (m : ZMod p) : ZMod p) = -2 := by linear_combination 2 * h2m1
          have hc2 : (16 * (m : ZMod p) * ((m : ZMod p) - 1) : ZMod p) = 12 := by
            linear_combination (8 * (m : ZMod p) - 12) * h2m1
          rw [hc1, hc2]
          simp only [map_neg, map_ofNat]; ring
      · -- `n ≥ 2`! Handle `k = 0`, `k = 1`, `k ≥ 2`!
        have hn_sub : (1 + X : (ZMod p)[X]) ^ n = (1 + X) ^ (n - 2) * (1 + X) ^ 2 := by
          rw [← pow_add, show n - 2 + 2 = n by omega]
        have hn1_sub : (1 + X : (ZMod p)[X]) ^ (n - 1) = (1 + X) ^ (n - 2) * (1 + X) := by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        have hf_eq : f k = (C 4 * X) ^ k * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) := by
          simp only [f]; rw [← hn_sub]
        rcases k with _ | _ | j
        · -- `k = 0`!
          have hn_eq : n = 2 * m := by simp [n]
          simp only [↓reduceIte, zero_sub, Nat.cast_zero, mul_zero, zero_add, one_pow, map_one,
            one_mul, pow_zero] at *
          have hd1 : derivative (f 0) = C (n : ZMod p) * ((1 + X) ^ (n - 2) * (1 + X)) := by
            simp only [f, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, ← hn_eq]
            rw [hd1X, hn1_sub]
          have hd2 : derivative (derivative (f 0)) =
              C ((n : ZMod p) * ((n : ZMod p) - 1)) * (1 + X) ^ (n - 2) := by
            simp only [f, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, ← hn_eq]
            rw [hd1X, derivative_mul, derivative_C, zero_mul, zero_add, hd1X,
              show n - 1 - 1 = n - 2 by omega, ← mul_assoc, ← map_mul]
            congr 2; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          unfold landenOp
          rw [hd2, hd1, hf_eq, hn_cast]
          simp only [map_mul, map_sub, map_neg, map_one]; ring
        · -- `k = 1`!
          have hf0_eq : f 0 = (1 + X) ^ (n - 2) * (1 + X) ^ 4 := by
            simp only [f, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
            rw [← pow_add, show n - 2 + 4 = 2 * m by omega]
          have hd1 : derivative (f 1) =
              C 4 * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) +
              C (n : ZMod p) * (C 4 * X) * ((1 + X) ^ (n - 2) * (1 + X)) := by
            simp only [f, pow_one]
            rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
              mul_one, hd1X]
            change C 4 * (1 + X) ^ n + C 4 * X * (C (n : ZMod p) * (1 + X) ^ (n - 1)) = _
            rw [hn_sub, hn1_sub]; ring
          have hd2 : derivative (derivative (f 1)) =
              C (8 * (n : ZMod p)) * ((1 + X) ^ (n - 2) * (1 + X)) +
              C ((n : ZMod p) * ((n : ZMod p) - 1)) * (C 4 * X) * (1 + X) ^ (n - 2) := by
            simp only [f, pow_one]
            rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
              mul_one, hd1X]
            change derivative (C 4 * (1 + X) ^ n + C 4 * X * (C (n : ZMod p) * (1 + X) ^ (n - 1))) = _
            rw [map_add, derivative_mul, derivative_C, zero_mul, zero_add, hd1X,
              derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
              mul_one, derivative_mul, derivative_C, zero_mul, zero_add, hd1X,
              show n - 1 - 1 = n - 2 by omega, hn1_sub]
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
            simp only [map_mul, map_sub, map_one, map_ofNat]; ring
          unfold landenOp
          rw [if_neg (by omega), show 1 - 1 = 0 by rfl, hd2, hd1, hf_eq, hf0_eq, hn_cast]
          push_cast
          simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat]
          ring
        · -- `k = j + 2 ≥ 2`!
          set k := j + 2
          have hf_k : f k = (C 4 * X) ^ j * (C 4 * X) ^ 2 * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) := by
            simp only [f, k]; rw [pow_add, hn_sub]
          have hf_km1 : f (k - 1) = (C 4 * X) ^ j * (C 4 * X) * ((1 + X) ^ (n - 2) * (1 + X) ^ 4) := by
            simp only [f, k, show j + 2 - 1 = j + 1 by omega, show 2 * m - 2 * (j + 1) = n - 2 + 4 by omega]
            rw [pow_succ, pow_add]
          have hd1 : derivative (f k) =
              C (4 * (k : ZMod p)) * ((C 4 * X) ^ j * (C 4 * X)) * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) +
              C (n : ZMod p) * ((C 4 * X) ^ j * (C 4 * X) ^ 2) * ((1 + X) ^ (n - 2) * (1 + X)) := by
            simp only [f]
            rw [derivative_mul, hd4X, hd1X]
            have hk1 : (C 4 * X : (ZMod p)[X]) ^ (k - 1) = (C 4 * X) ^ j * (C 4 * X) := by
              rw [show k - 1 = j + 1 by omega, pow_succ]
            have hk2 : (C 4 * X : (ZMod p)[X]) ^ k = (C 4 * X) ^ j * (C 4 * X) ^ 2 := by
              rw [show k = j + 2 by rfl, pow_add]
            rw [hk1, hk2, hn_sub, hn1_sub]; ring
          have hd2 : derivative (derivative (f k)) =
              C (16 * (k : ZMod p) * ((k : ZMod p) - 1)) * (C 4 * X) ^ j *
                ((1 + X) ^ (n - 2) * (1 + X) ^ 2) +
              C (8 * (k : ZMod p) * (n : ZMod p)) * ((C 4 * X) ^ j * (C 4 * X)) *
                ((1 + X) ^ (n - 2) * (1 + X)) +
              C ((n : ZMod p) * ((n : ZMod p) - 1)) * ((C 4 * X) ^ j * (C 4 * X) ^ 2) *
                (1 + X) ^ (n - 2) := by
            simp only [f]
            rw [derivative_mul, hd4X, hd1X, map_add, derivative_mul, derivative_mul, derivative_C,
              zero_mul, zero_add, hd4X, hd1X, derivative_mul, hd4X, derivative_mul, derivative_C,
              zero_mul, zero_add, hd1X]
            rw [show k - 1 - 1 = j by omega, show n - 1 - 1 = n - 2 by omega]
            have hk1 : (C 4 * X : (ZMod p)[X]) ^ (k - 1) = (C 4 * X) ^ j * (C 4 * X) := by
              rw [show k - 1 = j + 1 by omega, pow_succ]
            have hk2 : (C 4 * X : (ZMod p)[X]) ^ k = (C 4 * X) ^ j * (C 4 * X) ^ 2 := by
              rw [show k = j + 2 by rfl, pow_add]
            rw [hk1, hk2, hn_sub, hn1_sub]
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
            simp only [map_mul, map_sub, map_one, map_ofNat]; ring
          unfold landenOp
          rw [if_neg (by omega : k ≠ 0), hd2, hd1, hf_k, hf_km1, hn_cast]
          simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat]
          ring
    -- Linearity of `landenOp p` over `Finset.sum` and scalar `C c * ·`
    have hL_sum : (1 + X) * landenOp p L =
        ∑ k ∈ range (m + 1), C ((legPoly (ZMod p) m).coeff k) * ((1 + X) * landenOp p (f k)) := by
      have hlin : ∀ (s : Finset ℕ) (g : ℕ → (ZMod p)[X]),
          landenOp p (∑ k ∈ s, g k) = ∑ k ∈ s, landenOp p (g k) := by
        intro s g
        unfold landenOp
        simp only [map_sum, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hsc : ∀ (c : ZMod p) (Q : (ZMod p)[X]),
          landenOp p (C c * Q) = C c * landenOp p Q := by
        intro c Q
        unfold landenOp
        simp only [derivative_mul, derivative_C, zero_mul, zero_add]
        ring
      have hLf : L = ∑ k ∈ range (m + 1), C ((legPoly (ZMod p) m).coeff k) * f k := by
        refine Finset.sum_congr rfl fun k _ => by simp only [f]; ring
      rw [hLf, hlin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hsc]; ring
    rw [hL_sum]
    rw [Finset.sum_congr rfl fun k hk => by rw [hfk_ode k (by rw [mem_range] at hk; omega)]]
    rw [show (∑ k ∈ range (m + 1), C ((legPoly (ZMod p) m).coeff k) *
          ((1 - X) * ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2) * f (k - 1)) -
            C ((2 * (k : ZMod p) + 1) ^ 2) * f k))) =
        (1 - X) * (∑ k ∈ range (m + 1),
          ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff k) * f (k - 1)) -
            C ((2 * (k : ZMod p) + 1) ^ 2 * (legPoly (ZMod p) m).coeff k) * f k)) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp only [map_mul] <;> ring]
    -- Show the telescoping sum is `0`!
    suffices htel : ∑ k ∈ range (m + 1),
        ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff k) * f (k - 1)) -
          C ((2 * (k : ZMod p) + 1) ^ 2 * (legPoly (ZMod p) m).coeff k) * f k) = 0 by
      rw [htel, mul_zero]
    rw [Finset.sum_sub_distrib]
    -- Shift the first sum: `k = j + 1` for `j ∈ range m`!
    have hshift : ∑ k ∈ range (m + 1),
        (if k = 0 then (0 : (ZMod p)[X]) else C (4 * (k : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff k) * f (k - 1)) =
        ∑ j ∈ range m, C (4 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff (j + 1)) * f j := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    rw [hshift, Finset.sum_range_succ]
    -- The `k = m` term of the second sum vanishes because `(2m + 1 : ZMod p) = 0`!
    have h2m1 : (2 * (m : ZMod p) + 1 : ZMod p) = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
      rw [ZMod.natCast_self] at this; push_cast at this; exact this
    rw [h2m1, zero_pow two_ne_zero, zero_mul, map_zero, zero_mul, add_zero]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    -- Use the Legendre coeff recurrence mod `p`: `4(j+1)^2 c_{j+1} = (2j+1)^2 c_j`!
    have hrec : 4 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff (j + 1) =
        (2 * (j : ZMod p) + 1) ^ 2 * (legPoly (ZMod p) m).coeff j := by
      have hrat := congr_arg (fun Q : ℚ[X] => Q.coeff j) (legPoly_ode m)
      -- Even cleaner: prove directly in `ZMod p` from `Nat.choose_succ_right_eq` and `Nat.add_one_mul_choose_eq`!
      have hj1 : j + 1 ≤ m := by omega
      have hj0 : j ≤ m := by omega
      rw [coeff_legPoly, if_pos hj1, coeff_legPoly, if_pos hj0]
      have hch1 : ((m.choose (j + 1) : ZMod p)) * (j + 1 : ZMod p) =
          (m.choose j : ZMod p) * ((m : ZMod p) - j) := by
        have := Nat.choose_succ_right_eq m j
        have hcast : ((m.choose (j + 1) * (j + 1) : ℕ) : ZMod p) =
            ((m.choose j * (m - j) : ℕ) : ZMod p) := congr_arg Nat.cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj0] at hcast
        push_cast at hcast ⊢; exact hcast
      have hch2 : (((m + (j + 1)).choose (j + 1) : ZMod p)) * (j + 1 : ZMod p) =
          (((m + j).choose j : ZMod p)) * ((m : ZMod p) + j + 1) := by
        have := Nat.add_one_mul_choose_eq (m + j) j
        have hcast : (((m + j + 1) * (m + j).choose j : ℕ) : ZMod p) =
            ((((m + j + 1).choose (j + 1)) * (j + 1) : ℕ) : ZMod p) := congr_arg Nat.cast this
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        rw [show m + (j + 1) = m + j + 1 by omega]; push_cast at hcast ⊢; linear_combination -hcast
      have h4m : (4 : ZMod p) * ((m : ZMod p) - j) * ((m : ZMod p) + j + 1) =
          -(2 * (j : ZMod p) + 1) ^ 2 := by
        linear_combination (2 * (m : ZMod p) + 1) * h2m1
      push_cast
      calc 4 * ((j : ZMod p) + 1) ^ 2 *
            ((-1 : ZMod p) ^ (j + 1) * (m.choose (j + 1) : ZMod p) *
              ((m + (j + 1)).choose (j + 1) : ZMod p))
          = 4 * (-1 : ZMod p) ^ (j + 1) *
              ((m.choose (j + 1) : ZMod p) * ((j : ZMod p) + 1)) *
              (((m + (j + 1)).choose (j + 1) : ZMod p) * ((j : ZMod p) + 1)) := by ring
        _ = 4 * (-1 : ZMod p) ^ (j + 1) *
              ((m.choose j : ZMod p) * ((m : ZMod p) - j)) *
              (((m + j).choose j : ZMod p) * ((m : ZMod p) + j + 1)) := by rw [hch1, hch2]
        _ = -(4 * ((m : ZMod p) - j) * ((m : ZMod p) + j + 1)) *
              ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) * ((m + j).choose j : ZMod p)) := by
            rw [pow_succ]; ring
        _ = (2 * (j : ZMod p) + 1) ^ 2 *
              ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) * ((m + j).choose j : ZMod p)) := by
            rw [h4m]; ring
    rw [hrec, sub_self]
  -- Now apply `landenOp_unique` to `L - R`!
  have hdiff : L - R = 0 := by
    apply landenOp_unique hp
    · rw [landenOp_sub, hLode, landenOp_legPoly_sq hp hp2, sub_self]
    · have hLdeg : L.natDegree ≤ 2 * m := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro k hk
        rw [mem_range] at hk
        calc (C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)).natDegree
            ≤ (C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k).natDegree +
              ((1 + X : (ZMod p)[X]) ^ (2 * m - 2 * k)).natDegree := natDegree_mul_le
          _ ≤ ((C ((legPoly (ZMod p) m).coeff k)).natDegree + ((C 4 * X : (ZMod p)[X]) ^ k).natDegree) +
              (2 * m - 2 * k) * (1 + X : (ZMod p)[X]).natDegree :=
              add_le_add natDegree_mul_le natDegree_pow_le
          _ ≤ (0 + k * (C 4 * X : (ZMod p)[X]).natDegree) + (2 * m - 2 * k) * 1 := by
              have h1X : (1 + X : (ZMod p)[X]).natDegree ≤ 1 := by
                calc (1 + X : (ZMod p)[X]).natDegree ≤ max (1 : (ZMod p)[X]).natDegree X.natDegree :=
                      natDegree_add_le _ _
                  _ ≤ 1 := by simp
              exact add_le_add (add_le_add (by simp) natDegree_pow_le) (Nat.mul_le_mul_left _ h1X)
          _ ≤ (0 + k * 1) + (2 * m - 2 * k) * 1 := by
              have h4X : (C 4 * X : (ZMod p)[X]).natDegree ≤ 1 := by
                calc (C 4 * X : (ZMod p)[X]).natDegree ≤ (C 4 : (ZMod p)[X]).natDegree + X.natDegree :=
                      natDegree_mul_le
                  _ ≤ 1 := by simp
              exact add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ h4X)) le_rfl
          _ ≤ 2 * m := by omega
      have hRdeg : R.natDegree ≤ 2 * m := by
        calc R.natDegree ≤ (legPoly (ZMod p) m).natDegree * (X ^ 2 : (ZMod p)[X]).natDegree :=
              natDegree_comp_le
          _ ≤ m * 2 := Nat.mul_le_mul (natDegree_legPoly_le (ZMod p) m) (by simp)
          _ = 2 * m := by omega
      have hsub : (L - R).natDegree ≤ 2 * m := by
        simpa using natDegree_sub_le_of_le hLdeg hRdeg
      omega
    · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
      have hL0 : L.eval 0 = 1 := by
        simp only [L, eval_finsetSum]
        rw [Finset.sum_eq_single 0]
        · simp [coeff_legPoly]
        · intro k _ hk0
          simp [zero_pow hk0]
        · intro h; simp at h
      have hR0 : R.eval 0 = 1 := by
        simp [R, eval_comp, eval_zero_legPoly]
      rw [hL0, hR0, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Frobenius on `Quad7 (ZMod p)` in the inert case (`¬ IsSquare (-7 : ZMod p)`): `z^p = conj z`. -/
lemma quad7_pow_prime_inert {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (_hp7 : p ≠ 7)
    (hinert : ¬ IsSquare (-7 : ZMod p)) (z : Quad7 (ZMod p)) :
    z ^ p = Quad7.conj z := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (Quad7 (ZMod p)) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have hre := congr_arg Quad7.re h
      simp only [Quad7.natCast_re, Quad7.zero_re] at hre
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro hdvd
      ext
      · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
      · simp
  have hsp : (Quad7.s : Quad7 (ZMod p)) ^ p = -Quad7.s := by
    have hm : 2 * ((p - 1) / 2) + 1 = p := by
      have := hp.eq_two_or_odd.resolve_left hp2
      omega
    have hleg : legendreSym p (-7 : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa using hinert
    have heuler := legendreSym.eq_pow p (-7 : ℤ)
    rw [hleg] at heuler
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    have hpow7 : (-7 : ZMod p) ^ ((p - 1) / 2) = -1 := by
      rw [← hdiv]; simpa using heuler.symm
    calc (Quad7.s : Quad7 (ZMod p)) ^ p
        = (Quad7.s ^ 2) ^ ((p - 1) / 2) * Quad7.s := by
          rw [← pow_mul, ← pow_succ, hm]
      _ = (Quad7.ofBase (-7 : ZMod p)) ^ ((p - 1) / 2) * Quad7.s := by rw [Quad7.s_sq]
      _ = Quad7.ofBase ((-7 : ZMod p) ^ ((p - 1) / 2)) * Quad7.s := by rw [Quad7.ofBase_pow]
      _ = Quad7.ofBase (-1 : ZMod p) * Quad7.s := by rw [hpow7]
      _ = -Quad7.s := by ext <;> simp
  have hdecomp : z = Quad7.ofBase z.re + Quad7.ofBase z.im * Quad7.s := by
    ext <;> simp
  rw [hdecomp, add_pow_char, mul_pow, hsp]
  have hbase : ∀ x : ZMod p, (Quad7.ofBase x) ^ p = Quad7.ofBase x := fun x => by
    rw [Quad7.ofBase_pow, ZMod.pow_card]
  rw [hbase, hbase]
  ext <;> simp [Quad7.conj]

/-- Full Inert Case: for any prime `p ≠ 2, 7` with `¬ IsSquare (-7 : ZMod p)`, `sMod p 2 = 0`. -/
lemma sMod_inert {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hinert : ¬ IsSquare (-7 : ZMod p)) : sMod p 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  set inv32p : ZMod p := (32 : ZMod p)⁻¹
  set u₁p : Quad7 (ZMod p) := ⟨inv32p, -3 * inv32p⟩
  set u₂p : Quad7 (ZMod p) := ⟨inv32p, 3 * inv32p⟩
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have h7p : (7 : ZMod p) ≠ 0 := by
    intro h; exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 7 p).mp (by exact_mod_cast h)))
  have h32ne : (32 : ZMod p) ≠ 0 := by
    rw [show (32 : ZMod p) = 2 ^ 5 by norm_num]; exact pow_ne_zero 5 h2p
  have h32p : (32 : ZMod p) * inv32p = 1 := mul_inv_cancel₀ h32ne
  set inv8p : ZMod p := 4 * inv32p
  set r : Quad7 (ZMod p) := ⟨3 * inv8p, -inv8p⟩
  set rbar : Quad7 (ZMod p) := ⟨3 * inv8p, inv8p⟩
  have hr_sq : r ^ 2 = u₁p := by
    ext
    · simp only [r, u₁p, inv8p, sq, Quad7.mul_re]
      linear_combination inv32p * h32p
    · simp only [r, u₁p, inv8p, sq, Quad7.mul_im]
      linear_combination (-3 * inv32p) * h32p
  have h1_u1_eq : 1 - u₁p = -(4 * u₁p) ^ 2 := by
    ext
    · simp only [u₁p, Quad7.sub_re, Quad7.one_re, Quad7.neg_re, sq, Quad7.mul_re,
        Quad7.mul_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-1 - 31 * inv32p) * h32p
    · simp only [u₁p, Quad7.sub_im, Quad7.one_im, Quad7.neg_im, sq, Quad7.mul_re,
        Quad7.mul_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-3 * inv32p) * h32p
  have hu2_mul : u₂p * (1 - u₁p) = -u₁p := by
    ext
    · simp only [u₁p, u₂p, Quad7.mul_re, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.neg_re]
      linear_combination (-2 * inv32p) * h32p
    · simp only [u₁p, u₂p, Quad7.mul_im, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.neg_im]
      ring
  have h4r_eq : (1 - u₂p) * (1 + r) ^ 2 = 4 * r := by
    ext
    · simp only [u₂p, r, inv8p, sq, Quad7.mul_re, Quad7.mul_im, Quad7.add_re, Quad7.add_im,
        Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-64 * inv32p ^ 2 - 7 * inv32p - 1) * h32p
    · simp only [u₂p, r, inv8p, sq, Quad7.mul_re, Quad7.mul_im, Quad7.add_re, Quad7.add_im,
        Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-5 * inv32p) * h32p
  -- Relation 1 from Pfaff + Frobenius: `u₁p * P_m(u₁p) = (-1)^m * u₂p * P_m(u₂p)`!
  have hrel1 : u₁p * (legPoly (Quad7 (ZMod p)) m).eval u₁p =
      Quad7.ofBase ((-1 : ZMod p) ^ m) * u₂p * (legPoly (Quad7 (ZMod p)) m).eval u₂p := by
    have hpfaff : (legPoly (Quad7 (ZMod p)) m).eval u₁p =
        (1 - u₁p) ^ m * (legPoly (Quad7 (ZMod p)) m).eval u₂p := by
      conv_lhs => rw [legPoly_eq_pfaff, eval_finsetSum]
      conv_rhs => unfold legPoly; rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hkm : k ≤ m := by omega
      rw [eval_mul, eval_mul, eval_C, eval_pow, eval_neg, eval_X, eval_pow, eval_sub, eval_one,
        eval_X, eval_mul, eval_C, eval_pow, eval_X]
      rw [← hu2_mul, mul_pow]
      have hbc := congr_arg Quad7.ofBaseHom (binom_pfaff_mod_p hp hp2 hkm)
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at hbc
      have hpow_add : (1 - u₁p) ^ k * (1 - u₁p) ^ (m - k) = (1 - u₁p) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [← hbc, ← hpow_add]
      ring
    have hu1_frob : u₁p * (1 - u₁p) ^ m = Quad7.ofBase ((-1 : ZMod p) ^ m) * u₂p := by
      have h4 : (4 : Quad7 (ZMod p)) * u₁p * (1 - u₁p) ^ m =
          (4 : Quad7 (ZMod p)) * (Quad7.ofBase ((-1 : ZMod p) ^ m) * u₂p) := by
        have h1 : (1 - u₁p) ^ m = Quad7.ofBase ((-1 : ZMod p) ^ m) * (4 * u₁p) ^ (2 * m) := by
          rw [h1_u1_eq, show -(4 * u₁p) ^ 2 = Quad7.ofBase (-1 : ZMod p) * (4 * u₁p) ^ 2 by
            ext <;> simp, mul_pow, ← pow_mul, Quad7.ofBase_pow]
        rw [h1]
        have hmul : 4 * u₁p * (Quad7.ofBase ((-1 : ZMod p) ^ m) * (4 * u₁p) ^ (2 * m)) =
            Quad7.ofBase ((-1 : ZMod p) ^ m) * (4 * u₁p) ^ p := by
          have hpowp : (4 * u₁p) ^ p = (4 * u₁p) ^ (2 * m) * (4 * u₁p) := by
            rw [← pow_succ]
            exact congr_arg (fun e => (4 * u₁p) ^ e) hp_odd.symm
          rw [hpowp]; ring
        rw [hmul, quad7_pow_prime_inert hp hp2 hp7 hinert]
        have hconj4u1 : Quad7.conj (4 * u₁p) = 4 * u₂p := by
          rw [map_mul, map_ofNat]
          have : Quad7.conj u₁p = u₂p := by ext <;> simp [u₁p, u₂p, Quad7.conj]
          rw [this]
        rw [hconj4u1]; ring
      have h4u : IsUnit (4 : Quad7 (ZMod p)) := by
        have h4p : IsUnit (4 : ZMod p) := isUnit_iff_ne_zero.mpr (by
          rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2p)
        have h4m := h4p.map Quad7.ofBaseHom
        rwa [map_ofNat] at h4m
      exact h4u.mul_left_cancel (by linear_combination h4)
    rw [hpfaff, ← mul_assoc, hu1_frob]
  -- Relation 2 from mod-`p` Landen + reflection + Frobenius:
  have hrel2 : (1 + r) * (legPoly (Quad7 (ZMod p)) m).eval u₁p =
      Quad7.ofBase ((-1 : ZMod p) ^ m) * (1 + rbar) * (legPoly (Quad7 (ZMod p)) m).eval u₂p := by
    have hland := congr_arg (Polynomial.map Quad7.ofBaseHom) (landen_poly_mod_p hp hp2)
    have hland_eval := congr_arg (Polynomial.eval r) hland
    rw [Polynomial.map_sum] at hland_eval
    have hR_eval : ((legPoly (ZMod p) m).comp (X ^ 2)).map Quad7.ofBaseHom =
        (legPoly (Quad7 (ZMod p)) m).comp (X ^ 2) := by
      rw [Polynomial.map_comp, legPoly_map, Polynomial.map_pow, Polynomial.map_X]
    rw [hR_eval, eval_comp, eval_pow, eval_X, hr_sq] at hland_eval
    have hL_eval : (∑ k ∈ range (m + 1),
          (C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)).map
            Quad7.ofBaseHom).eval r =
        (1 + r) ^ (2 * m) * (legPoly (Quad7 (ZMod p)) m).eval (1 - u₂p) := by
      rw [eval_finsetSum]
      conv_rhs => unfold legPoly; rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hkm : k ≤ m := by omega
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_add, Polynomial.map_one, Polynomial.map_ofNat, eval_mul, eval_pow, eval_C,
        eval_X, eval_add, eval_one, eval_ofNat, map_ofNat]
      rw [← h4r_eq, mul_pow, ← pow_mul]
      have hpow_add : (1 + r) ^ (2 * k) * (1 + r) ^ (2 * m - 2 * k) = (1 + r) ^ (2 * m) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [coeff_legPoly, if_pos hkm]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [← hpow_add]
      ring
    rw [hL_eval] at hland_eval
    have hrefl := congr_arg (Polynomial.eval u₂p) (legPoly_comp_one_sub (Quad7 (ZMod p)) m)
    rw [eval_comp, eval_sub, eval_one, eval_X, eval_mul, eval_C] at hrefl
    rw [hrefl] at hland_eval
    have hmul := congr_arg (fun z => (1 + r) * z) hland_eval.symm
    have hpow_p : (1 + r) * (1 + r) ^ (2 * m) = 1 + rbar := by
      have hp' : (1 + r) ^ p = (1 + r) * (1 + r) ^ (2 * m) := by
        rw [← pow_succ']
        exact congr_arg (fun e => (1 + r) ^ e) hp_odd.symm
      rw [← hp', quad7_pow_prime_inert hp hp2 hp7 hinert]
      ext <;> simp [r, rbar, Quad7.conj]
    have hneg1 : ((-1 : Quad7 (ZMod p)) ^ m) = Quad7.ofBase ((-1 : ZMod p) ^ m) := by
      rw [show (-1 : Quad7 (ZMod p)) = Quad7.ofBase (-1 : ZMod p) by ext <;> simp, Quad7.ofBase_pow]
    rw [hneg1] at hmul
    calc (1 + r) * (legPoly (Quad7 (ZMod p)) m).eval u₁p
        = ((1 + r) * (1 + r) ^ (2 * m)) * (Quad7.ofBase ((-1 : ZMod p) ^ m) *
            (legPoly (Quad7 (ZMod p)) m).eval u₂p) := by linear_combination hmul
      _ = Quad7.ofBase ((-1 : ZMod p) ^ m) * (1 + rbar) *
            (legPoly (Quad7 (ZMod p)) m).eval u₂p := by rw [hpow_p]; ring
  have hdet_mul : (u₂p * (1 + r) - u₁p * (1 + rbar)) *
      (Quad7.ofBase ((-1 : ZMod p) ^ m) * (legPoly (Quad7 (ZMod p)) m).eval u₂p) = 0 := by
    linear_combination (1 + r) * hrel1.symm - u₁p * hrel2.symm
  have hdet_val : u₂p * (1 + r) - u₁p * (1 + rbar) = Quad7.ofBase (8 * inv32p) * Quad7.s := by
    ext
    · simp only [u₁p, u₂p, r, rbar, inv8p, Quad7.sub_re, Quad7.mul_re, Quad7.add_re, Quad7.add_im,
        Quad7.one_re, Quad7.one_im, Quad7.ofBase_re, Quad7.ofBase_im, Quad7.s_re, Quad7.s_im]
      ring
    · simp only [u₁p, u₂p, r, rbar, inv8p, Quad7.sub_im, Quad7.mul_im, Quad7.add_re, Quad7.add_im,
        Quad7.one_re, Quad7.one_im, Quad7.ofBase_re, Quad7.ofBase_im, Quad7.s_re, Quad7.s_im]
      linear_combination (2 * inv32p) * h32p
  rw [hdet_val] at hdet_mul
  have hunit_s : IsUnit (Quad7.s : Quad7 (ZMod p)) := by
    refine ⟨⟨Quad7.s, Quad7.ofBase (-(7 : ZMod p)⁻¹) * Quad7.s, ?_, ?_⟩, rfl⟩
    · ext <;> simp [mul_inv_cancel₀ h7p]
    · ext <;> simp [mul_inv_cancel₀ h7p]
  have hunit_8 : IsUnit (Quad7.ofBase (8 * inv32p) : Quad7 (ZMod p)) := by
    have h8u : IsUnit (8 * inv32p : ZMod p) := isUnit_iff_ne_zero.mpr (by
      intro h0
      have : (32 : ZMod p) * inv32p = 0 := by linear_combination 4 * h0
      rw [h32p] at this; exact one_ne_zero this)
    exact h8u.map Quad7.ofBaseHom
  have hunit_neg1 : IsUnit (Quad7.ofBase ((-1 : ZMod p) ^ m) : Quad7 (ZMod p)) :=
    (isUnit_one.neg.pow m).map Quad7.ofBaseHom
  have hPm2_zero : (legPoly (Quad7 (ZMod p)) m).eval u₂p = 0 := by
    have h1 : Quad7.ofBase ((-1 : ZMod p) ^ m) * (legPoly (Quad7 (ZMod p)) m).eval u₂p = 0 := by
      apply (hunit_8.mul hunit_s).mul_left_cancel
      rw [mul_zero]; linear_combination hdet_mul
    apply hunit_neg1.mul_left_cancel
    rw [mul_zero]; exact h1
  have hPm1_zero : (legPoly (Quad7 (ZMod p)) m).eval u₁p = 0 := by
    have hconj := congr_arg Quad7.conj hPm2_zero
    have hleg_conj : (legPoly (Quad7 (ZMod p)) m).map Quad7.conj =
        legPoly (Quad7 (ZMod p)) m := legPoly_map Quad7.conj m
    have hcu2 : Quad7.conj u₂p = u₁p := by ext <;> simp [u₁p, u₂p, Quad7.conj]
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hleg_conj, hcu2] at hconj
    exact hconj
  have hred := sMod_mul_s_eq_legPoly_sq_diff hp hp2
  dsimp only at hred
  set red : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set redQ : Quad7 (ZMod (p ^ 2)) →+* Quad7 (ZMod p) := Quad7.map red
  have hred_sq_zero : ∀ z : Quad7 (ZMod (p ^ 2)), redQ z = 0 → z ^ 2 = 0 := by
    intro z hz
    have hre0 : red z.re = 0 := congr_arg Quad7.re hz
    have him0 : red z.im = 0 := congr_arg Quad7.im hz
    have hp_dvd : ∀ x : ZMod (p ^ 2), red x = 0 → ∃ y : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * y := by
      intro x hx
      have hdvd : p ∣ x.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have : red (x.val : ZMod (p ^ 2)) = (x.val : ZMod p) := map_natCast red x.val
        rw [ZMod.natCast_zmod_val] at this
        exact this.symm.trans hx
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(c : ZMod (p ^ 2)), ?_⟩
      rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
    obtain ⟨a, ha⟩ := hp_dvd z.re hre0
    obtain ⟨b, hb⟩ := hp_dvd z.im him0
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    ext
    · simp only [sq, Quad7.mul_re, Quad7.zero_re, ha, hb]
      linear_combination (a ^ 2 - 7 * b ^ 2) * hp2z
    · simp only [sq, Quad7.mul_im, Quad7.zero_im, ha, hb]
      linear_combination (2 * a * b) * hp2z
  have hred_inv32 : red (32 : ZMod (p ^ 2))⁻¹ = inv32p := by
    have h2cop : Nat.Coprime 2 (p ^ 2) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_right 2
    have h32u : IsUnit (32 : ZMod (p ^ 2)) := by
      rw [show (32 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 5 by norm_num]
      exact ((ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr h2cop).pow 5
    have hmul := congr_arg red (ZMod.mul_inv_of_unit 32 h32u)
    rw [map_mul, map_ofNat, map_one] at hmul
    apply mul_left_cancel₀ h32ne
    rw [hmul, h32p]
  have hred_u1 : redQ ⟨(32 : ZMod (p ^ 2))⁻¹, -3 * (32 : ZMod (p ^ 2))⁻¹⟩ = u₁p := by
    ext <;> simp [redQ, Quad7.map, u₁p, hred_inv32, map_ofNat]
  have hred_u2 : redQ ⟨(32 : ZMod (p ^ 2))⁻¹, 3 * (32 : ZMod (p ^ 2))⁻¹⟩ = u₂p := by
    ext <;> simp [redQ, Quad7.map, u₂p, hred_inv32, map_ofNat]
  have hsq1 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval
      ⟨(32 : ZMod (p ^ 2))⁻¹, -3 * (32 : ZMod (p ^ 2))⁻¹⟩ ^ 2 = 0 := by
    apply hred_sq_zero
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, legPoly_map, hred_u1]
    exact hPm1_zero
  have hsq2 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval
      ⟨(32 : ZMod (p ^ 2))⁻¹, 3 * (32 : ZMod (p ^ 2))⁻¹⟩ ^ 2 = 0 := by
    apply hred_sq_zero
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, legPoly_map, hred_u2]
    exact hPm2_zero
  rw [hsq1, hsq2, sub_self] at hred
  have him := congr_arg Quad7.im hred
  simpa using him

end InertCase

end Conjecture1Proof

end OeisA190969
