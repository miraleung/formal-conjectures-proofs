/-
Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer.
Portions adapted from OpenAI (ten-proofs, CompactnessAndDegeneracy.lean,
git blob 0e973d50014e8c800af597ef699ef29b81e42fc6, Apache-2.0).
Lean v4.35.0-rc2 module split and Formal Conjectures packaging by Mira Leung.
See NOTICE for upstream attribution details.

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

public import Erdos566.Part2
public import Mathlib

/-!
# Erdős Problem 566 — Part3

Hypercube Fourier analysis, Krawtchouk spectral estimates, hypergraph containers, and `Erdos566.original_statement_false`.
-/

@[expose] public section

open Finset SimpleGraph

open Finset

namespace Erdos566.CubeFourier

noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

def bitSign (a b : Bool) : ℝ := if a && b then -1 else 1

def character {n : ℕ} (b x : Word n) : ℝ := ∏ i, bitSign (b i) (x i)

theorem bitSign_comm (a b : Bool) : bitSign a b = bitSign b a := by
  cases a <;> cases b <;> rfl

theorem bitSign_mul_xor (a b c : Bool) :
    bitSign a (b ^^ c) = bitSign a b * bitSign a c := by
  cases a <;> cases b <;> cases c <;> norm_num [bitSign]

theorem bitSign_sq (a b : Bool) : bitSign a b ^ 2 = 1 := by
  cases a <;> cases b <;> norm_num [bitSign]

theorem bitSign_inner (a b : Bool) :
    (∑ x : Bool, bitSign a x * bitSign b x) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.univ_bool, bitSign]

theorem character_comm {n : ℕ} (a b : Word n) : character a b = character b a := by
  apply Finset.prod_congr rfl
  intro i _
  exact bitSign_comm _ _

theorem character_mul_xor {n : ℕ} (a b c : Word n) :
    character a (fun i => b i ^^ c i) = character a b * character a c := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact bitSign_mul_xor _ _ _

theorem character_sq {n : ℕ} (a b : Word n) : character a b ^ 2 = 1 := by
  unfold character
  rw [← Finset.prod_pow]
  simp only [bitSign_sq, Finset.prod_const_one]

theorem character_zero {n : ℕ} (x : Word n) : character (fun _ => false) x = 1 := by
  simp [character, bitSign]

theorem character_orthogonality {n : ℕ} (a b : Word n) :
    (∑ x : Word n, character a x * character b x) =
      if a = b then (2 : ℝ) ^ n else 0 := by
  classical
  have hterm (x : Word n) : character a x * character b x =
      ∏ i, bitSign (a i) (x i) * bitSign (b i) (x i) := by
    unfold character
    rw [Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i z => bitSign (a i) z * bitSign (b i) z)]
  simp_rw [bitSign_inner]
  by_cases hab : a = b
  · subst b
    simp
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem character_dual_orthogonality {n : ℕ} (x y : Word n) :
    (∑ b : Word n, character b x * character b y) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  simp_rw [character_comm]
  exact character_orthogonality x y

def transform {n : ℕ} (f : Word n → ℝ) (b : Word n) : ℝ :=
  ∑ x, f x * character b x

theorem transform_zero {n : ℕ} (f : Word n → ℝ) :
    transform f (fun _ => false) = ∑ x, f x := by
  simp [transform, character_zero]

theorem transform_pair {n : ℕ} (f g : Word n → ℝ) :
    (∑ b, transform f b * transform g b) =
      (2 : ℝ) ^ n * ∑ x, f x * g x := by
  classical
  calc
    (∑ b, transform f b * transform g b) =
        ∑ b, ∑ x, ∑ y, (f x * g y) * (character b x * character b y) := by
      apply Finset.sum_congr rfl
      intro b _
      unfold transform
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ y, (f x * g y) * (∑ b, character b x * character b y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = ∑ x, ∑ y, (f x * g y) * (if x = y then (2 : ℝ) ^ n else 0) := by
      simp_rw [character_dual_orthogonality]
    _ = (2 : ℝ) ^ n * ∑ x, f x * g x := by
      simp only [mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem parseval {n : ℕ} (f : Word n → ℝ) :
    (∑ b, transform f b ^ 2) = (2 : ℝ) ^ n * ∑ x, f x ^ 2 := by
  simpa only [pow_two] using transform_pair f f

def xorWord {n : ℕ} (x y : Word n) : Word n := fun i => x i ^^ y i

theorem xorWord_self_cancel {n : ℕ} (x y : Word n) :
    xorWord x (xorWord x y) = y := by
  funext i
  unfold xorWord
  cases x i <;> cases y i <;> rfl

def translation {n : ℕ} (x : Word n) : Word n ≃ Word n where
  toFun := xorWord x
  invFun := xorWord x
  left_inv := xorWord_self_cancel x
  right_inv := xorWord_self_cancel x

theorem transform_translate {n : ℕ} (f : Word n → ℝ) (z b : Word n) :
    (∑ x, f (xorWord z x) * character b x) = character b z * transform f b := by
  calc
    (∑ x, f (xorWord z x) * character b x) =
        ∑ y, f y * character b (xorWord z y) := by
      apply Fintype.sum_equiv (translation z)
      intro x
      change f (xorWord z x) * character b x =
        f (xorWord z x) * character b (xorWord z (xorWord z x))
      rw [xorWord_self_cancel]
    _ = character b z * transform f b := by
      have hcharacter (y : Word n) :
          character b (xorWord z y) = character b z * character b y :=
        character_mul_xor b z y
      simp_rw [hcharacter]
      unfold transform
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

def convolution {n : ℕ} (g f : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ z, g z * f (xorWord z x)

theorem transform_convolution {n : ℕ} (g f : Word n → ℝ) (b : Word n) :
    transform (convolution g f) b = transform g b * transform f b := by
  calc
    transform (convolution g f) b =
        ∑ x, ∑ z, (g z * f (xorWord z x)) * character b x := by
      unfold transform convolution
      simp_rw [Finset.sum_mul]
    _ = ∑ z, ∑ x, (g z * f (xorWord z x)) * character b x := by
      rw [Finset.sum_comm]
    _ =
        ∑ z, g z * (∑ x, f (xorWord z x) * character b x) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ z, g z * (character b z * transform f b) := by
      simp_rw [transform_translate]
    _ = transform g b * transform f b := by
      unfold transform
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring

def quadratic {n : ℕ} (g f : Word n → ℝ) : ℝ := ∑ x, f x * convolution g f x

theorem quadratic_fourier {n : ℕ} (g f : Word n → ℝ) :
    (2 : ℝ) ^ n * quadratic g f = ∑ b, transform g b * transform f b ^ 2 := by
  have h := transform_pair f (convolution g f)
  simp_rw [transform_convolution] at h
  calc
    (2 : ℝ) ^ n * quadratic g f =
        ∑ b, transform f b * (transform g b * transform f b) := h.symm
    _ = ∑ b, transform g b * transform f b ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem quadratic_lower_bound {n : ℕ} (g f : Word n → ℝ) (D bound : ℝ)
    (hbound : 0 ≤ bound)
    (hzero : transform g (fun _ => false) = D)
    (hspectrum : ∀ b : Word n, -bound ≤ transform g b) :
    D * (∑ x, f x) ^ 2 - bound * (2 : ℝ) ^ n * (∑ x, f x ^ 2) ≤
      (2 : ℝ) ^ n * quadratic g f := by
  classical
  have hpoint (b : Word n) :
      (if b = (fun _ => false) then D * (∑ x, f x) ^ 2 else 0) -
          bound * transform f b ^ 2 ≤ transform g b * transform f b ^ 2 := by
    by_cases hb : b = (fun _ => false)
    · subst b
      rw [if_pos rfl, hzero, transform_zero]
      nlinarith only [mul_nonneg hbound (sq_nonneg (∑ x, f x))]
    · rw [if_neg hb]
      have h := mul_le_mul_of_nonneg_right (hspectrum b) (sq_nonneg (transform f b))
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Word n)))
    (fun b _ => hpoint b)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  rw [← Finset.mul_sum, parseval] at hsum
  rw [quadratic_fourier]
  nlinarith only [hsum]

end

end Erdos566.CubeFourier

open Polynomial

namespace Erdos566.Krawtchouk

noncomputable section

def generating (negative positive : ℕ) : ℝ[X] :=
  (1 - X) ^ negative * (1 + X) ^ positive

theorem derivative_minus_power (a : ℕ) :
    (1 - X) * derivative ((1 - X : ℝ[X]) ^ a) =
      C (-(a : ℝ)) * (1 - X) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      simp only [map_neg] at ih
      rw [pow_succ, derivative_mul]
      simp only [derivative_sub, derivative_one, derivative_X, zero_sub,
        Nat.cast_add, Nat.cast_one, neg_add, map_add, map_neg, map_one]
      linear_combination (1 - X) * ih

theorem derivative_plus_power (a : ℕ) :
    (1 + X) * derivative ((1 + X : ℝ[X]) ^ a) =
      C (a : ℝ) * (1 + X) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ, derivative_mul]
      simp only [derivative_one, derivative_X, zero_add,
        Nat.cast_add, Nat.cast_one, map_add, map_one]
      linear_combination (1 + X) * ih

theorem generating_differential (a b : ℕ) :
    (1 - X ^ 2) * derivative (generating a b) =
      (C ((b : ℝ) - a) - C ((a : ℝ) + b) * X) * generating a b := by
  unfold generating
  rw [derivative_mul]
  simp only [map_sub, map_add]
  have ha := derivative_minus_power a
  simp only [map_neg] at ha
  linear_combination
    ((1 + X) * (1 + X) ^ b) * ha +
      ((1 - X) * (1 - X) ^ a) * derivative_plus_power b

theorem coeff_square_derivative (p : ℝ[X]) (k : ℕ) :
    (X ^ 2 * derivative p).coeff (k + 1) = p.coeff k * (k : ℝ) := by
  cases k with
  | zero => simp [coeff_X_pow_mul']
  | succ k =>
      have h := coeff_X_pow_mul (derivative p) 2 k
      simp [coeff_derivative, Nat.add_comm, Nat.add_left_comm]

theorem generating_coeff_zero (a b : ℕ) : (generating a b).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, generating]

theorem generating_coeff_one (a b : ℕ) :
    (generating a b).coeff 1 = (b : ℝ) - a := by
  have h := generating_differential a b
  have heq : derivative (generating a b) - X ^ 2 * derivative (generating a b) =
      C ((b : ℝ) - a) * generating a b -
        C ((a : ℝ) + b) * (X * generating a b) := by
    convert h using 1 <;> ring
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) heq
  simpa [coeff_X_pow_mul', coeff_X_mul, coeff_derivative, generating_coeff_zero] using hcoeff

theorem generating_coeff_recurrence (a b k : ℕ) :
    ((k : ℝ) + 2) * (generating a b).coeff (k + 2) =
      ((b : ℝ) - a) * (generating a b).coeff (k + 1) -
        ((a : ℝ) + b - k) * (generating a b).coeff k := by
  have h := generating_differential a b
  have heq : derivative (generating a b) - X ^ 2 * derivative (generating a b) =
      C ((b : ℝ) - a) * generating a b -
        C ((a : ℝ) + b) * (X * generating a b) := by
    convert h using 1 <;> ring
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (k + 1)) heq
  simp only [coeff_sub, coeff_derivative, coeff_square_derivative, coeff_C_mul,
    coeff_X_mul, Nat.cast_add, Nat.cast_one] at hcoeff
  linear_combination hcoeff

theorem generating_coeff_monic (a b k : ℕ) :
    ((k.factorial : ℕ) : ℝ) * (generating a b).coeff k =
      monic (a + b) ((b : ℝ) - a) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [monic, recurrence, generating_coeff_zero]
  | one => simp [monic, recurrence, generating_coeff_one]
  | more k ih0 ih1 =>
      have hrec := generating_coeff_recurrence a b k
      have hscaled := congrArg (fun x : ℝ => ((k + 1).factorial : ℝ) * x) hrec
      change ((k + 2).factorial : ℝ) * (generating a b).coeff (k + 2) =
        ((b : ℝ) - a) * monic (a + b) ((b : ℝ) - a) (k + 1) -
          ((k : ℝ) + 1) * ((a + b : ℕ) - (k : ℝ)) *
            monic (a + b) ((b : ℝ) - a) k
      rw [← ih0, ← ih1]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hscaled ⊢
      linear_combination hscaled

theorem generating_negative_inside (a b k : ℕ)
    (hkpos : 0 < k) (hk : 2 * k ≤ a + b + 1) (heven : Even k)
    (hnegative : (generating a b).coeff k < 0) :
    |(b : ℝ) - a| < 2 * Real.sqrt ((k : ℝ) * ((a : ℝ) + b - k + 1)) := by
  have hfactorial : (0 : ℝ) < (k.factorial : ℕ) := by
    exact_mod_cast Nat.factorial_pos k
  have hmonic : monic (a + b) ((b : ℝ) - a) k < 0 := by
    rw [← generating_coeff_monic]
    exact mul_neg_of_pos_of_neg hfactorial hnegative
  simpa only [Nat.cast_add] using negative_implies_inside (a + b) k
    ((b : ℝ) - a) hkpos hk heven hmonic

end

end Erdos566.Krawtchouk

open Finset Polynomial

namespace Erdos566.CubeFourier

noncomputable section

def weight {n : ℕ} (x : Word n) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

theorem weight_le {n : ℕ} (x : Word n) : weight x ≤ n := by
  simpa [weight] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i => x i = true)

theorem weight_eq_sum {n : ℕ} (x : Word n) :
    weight x = ∑ i, if x i then 1 else 0 := by
  unfold weight
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem weight_eq_ones {n : ℕ} (x : Word n) :
    weight x = (Erdos566.Retuned.booleanWordOnes x).card := rfl

theorem weight_class_card (n k : ℕ) :
    (Finset.univ.filter (fun x : Word n => weight x = k)).card = n.choose k := by
  classical
  have heq : (Finset.univ.filter (fun x : Word n => weight x = k)) =
      Erdos566.Retuned.booleanWordsOfWeight (Fin n) k := by
    ext x
    simp only [Erdos566.Retuned.booleanWordsOfWeight, Finset.mem_filter,
      Finset.mem_univ, true_and, weight_eq_ones]
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [heq]
  simpa using Erdos566.Retuned.booleanWordsOfWeight_card (Fin n) k

def coordinateFactor (b : Bool) : ℝ[X] := 1 + C (bitSign b true) * X

def productPolynomial {n : ℕ} (b : Word n) : ℝ[X] := ∏ i, coordinateFactor (b i)

theorem coordinateFactor_as_sum (b : Bool) :
    coordinateFactor b = ∑ x : Bool, C (bitSign b x) * X ^ (if x then 1 else 0) := by
  cases b <;> norm_num [coordinateFactor, bitSign, Fintype.univ_bool] <;> ring

theorem product_term {n : ℕ} (b x : Word n) :
    (∏ i, C (bitSign (b i) (x i)) * X ^ (if x i then 1 else 0)) =
      C (character b x) * X ^ weight x := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← weight_eq_sum]
  congr 1
  simp [character]

theorem productPolynomial_expansion {n : ℕ} (b : Word n) :
    productPolynomial b = ∑ x : Word n, C (character b x) * X ^ weight x := by
  unfold productPolynomial
  simp_rw [coordinateFactor_as_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact product_term b x

def sphereIndicator {n : ℕ} (k : ℕ) (x : Word n) : ℝ :=
  if weight x = k then 1 else 0

theorem productPolynomial_coefficient {n : ℕ} (b : Word n) (k : ℕ) :
    (productPolynomial b).coeff k = transform (sphereIndicator k) b := by
  rw [productPolynomial_expansion, finsetSum_coeff]
  unfold transform sphereIndicator
  apply Finset.sum_congr rfl
  intro x _
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hweight : weight x = k
  · simp [hweight]
  · simp [hweight, Ne.symm hweight]

theorem productPolynomial_generating {n : ℕ} (b : Word n) :
    productPolynomial b = Erdos566.Krawtchouk.generating (weight b) (n - weight b) := by
  classical
  have hfactor (i : Fin n) :
      coordinateFactor (b i) = if b i = true then (1 - X : ℝ[X]) else 1 + X := by
    cases b i <;> (norm_num [coordinateFactor, bitSign]; try ring)
  have hcount : weight b + (Finset.univ.filter (fun i => b i ≠ true)).card = n := by
    simpa [weight] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => b i = true))
  have hnegative : (Finset.univ.filter (fun i => b i ≠ true)).card = n - weight b := by
    omega
  unfold productPolynomial
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  rw [hnegative]
  rfl

theorem sphere_transform {n : ℕ} (b : Word n) (k : ℕ) :
    transform (sphereIndicator k) b =
      (Erdos566.Krawtchouk.generating (weight b) (n - weight b)).coeff k := by
  rw [← productPolynomial_coefficient, productPolynomial_generating]

theorem sphere_parseval (n k : ℕ) :
    (∑ b : Word n, transform (sphereIndicator k) b ^ 2) =
      (2 : ℝ) ^ n * (n.choose k : ℝ) := by
  rw [parseval]
  congr 1
  have hcount := weight_class_card n k
  unfold sphereIndicator
  simp only [ite_pow, one_pow, zero_pow (by norm_num : 2 ≠ 0)]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcount

theorem generating_coefficient_square_bound (n v k : ℕ) (_hv : v ≤ n) :
    (n.choose v : ℝ) *
        (Erdos566.Krawtchouk.generating v (n - v)).coeff k ^ 2 ≤
      (2 : ℝ) ^ n * (n.choose k : ℝ) := by
  classical
  let value : ℝ := (Erdos566.Krawtchouk.generating v (n - v)).coeff k
  have hpoint (b : Word n) :
      (if weight b = v then value ^ 2 else 0) ≤ transform (sphereIndicator k) b ^ 2 := by
    by_cases hb : weight b = v
    · rw [if_pos hb, sphere_transform, hb]
    · rw [if_neg hb]
      exact sq_nonneg _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Word n)))
    (fun b _ => hpoint b)
  rw [sphere_parseval] at hsum
  rw [← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [weight_class_card] at hsum
  exact hsum

def ballIndicator {n : ℕ} (k : ℕ) (x : Word n) : ℝ :=
  if weight x ≤ k then 1 else 0

theorem ballIndicator_eq_sum {n : ℕ} (k : ℕ) (x : Word n) :
    ballIndicator k x = ∑ j ∈ Finset.range (k + 1), sphereIndicator j x := by
  simp [ballIndicator, sphereIndicator, Finset.sum_ite_eq, Finset.mem_range]

theorem ball_transform_eq_sum {n : ℕ} (b : Word n) (k : ℕ) :
    transform (ballIndicator k) b =
      ∑ j ∈ Finset.range (k + 1), (productPolynomial b).coeff j := by
  calc
    transform (ballIndicator k) b =
        ∑ x : Word n, ∑ j ∈ Finset.range (k + 1), sphereIndicator j x * character b x := by
      unfold transform
      simp_rw [ballIndicator_eq_sum, Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (k + 1), transform (sphereIndicator j) b := by
      rw [Finset.sum_comm]
      rfl
    _ = ∑ j ∈ Finset.range (k + 1), (productPolynomial b).coeff j := by
      simp_rw [productPolynomial_coefficient]

theorem sum_coeff_one_sub_X (p : ℝ[X]) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((1 - X) * p).coeff j) = p.coeff k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul]
      ring

theorem weight_zero_iff {n : ℕ} (b : Word n) : weight b = 0 ↔ b = (fun _ => false) := by
  constructor
  · intro hz
    funext i
    cases hbit : b i with
    | false => rfl
    | true =>
        have hi : i ∈ Finset.univ.filter (fun i => b i = true) := by simp [hbit]
        have hp := Finset.card_pos.mpr ⟨i, hi⟩
        change 0 < weight b at hp
        omega
  · intro h
    subst b
    simp [weight]

theorem ball_transform_nontrivial {n : ℕ} (b : Word n) (k : ℕ)
    (hb : b ≠ (fun _ => false)) :
    transform (ballIndicator k) b =
      (Erdos566.Krawtchouk.generating (weight b - 1) (n - weight b)).coeff k := by
  have hpos : 0 < weight b := Nat.pos_of_ne_zero (fun h => hb ((weight_zero_iff b).mp h))
  have hfactor : productPolynomial b =
      (1 - X) * Erdos566.Krawtchouk.generating (weight b - 1) (n - weight b) := by
    rw [productPolynomial_generating]
    unfold Erdos566.Krawtchouk.generating
    have hp : (1 - X : ℝ[X]) ^ weight b = (1 - X) ^ (weight b - 1) * (1 - X) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hp]
    ring
  rw [ball_transform_eq_sum, hfactor, sum_coeff_one_sub_X]

end

end Erdos566.CubeFourier

namespace Erdos566.Spectrum

noncomputable section

def dimension (m : ℕ) : ℕ := 40000 * m
def radius (m : ℕ) : ℕ := 17200 * m
def reducedDimension (m : ℕ) : ℕ := dimension m - 1

theorem reducedDimension_cast (m : ℕ) (hm : 0 < m) :
    (reducedDimension m : ℝ) = 40000 * (m : ℝ) - 1 := by
  unfold reducedDimension dimension
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem radius_cast (m : ℕ) : (radius m : ℝ) = 17200 * (m : ℝ) := by
  norm_num [radius]

theorem radius_reduced_le (m : ℕ) (hm : 0 < m) :
    radius m ≤ reducedDimension m := by
  unfold radius reducedDimension dimension
  omega

theorem root_separation (m : ℕ) (hm : 0 < m) :
    2 * Real.sqrt ((radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1)) <
      (4951 : ℝ) / 5000 * reducedDimension m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN := reducedDimension_cast m hm
  have hk := radius_cast m
  have hcap : (radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1) =
      392160000 * (m : ℝ) ^ 2 := by rw [hN, hk]; ring
  have hnonnegative : 0 ≤ (radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1) := by
    rw [hcap]
    positivity
  have hsquare := Real.sq_sqrt hnonnegative
  have hsqrt := Real.sqrt_nonneg
    ((radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1))
  have hgap : (radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1) <
      ((4951 : ℝ) / 10000 * reducedDimension m) ^ 2 := by
    rw [hcap, hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show (0 : ℝ) ≤ m by positivity)]
  have hright : (0 : ℝ) < (4951 : ℝ) / 10000 * reducedDimension m := by
    rw [hN]
    nlinarith
  nlinarith

theorem negative_coefficient_index_bounds (m v : ℕ) (hm : 0 < m)
    (hv : v ≤ reducedDimension m)
    (hnegative :
      (Krawtchouk.generating v (reducedDimension m - v)).coeff (radius m) < 0) :
    (49 : ℝ) / 10000 ≤ (v : ℝ) / reducedDimension m ∧
      (v : ℝ) / reducedDimension m ≤ (9951 : ℝ) / 10000 := by
  have hkpos : 0 < radius m := by unfold radius; omega
  have hk : 2 * radius m ≤ v + (reducedDimension m - v) + 1 := by
    unfold radius reducedDimension dimension at *
    omega
  have heven : Even (radius m) := by unfold radius; exact ⟨8600 * m, by omega⟩
  have hroot := Krawtchouk.generating_negative_inside v (reducedDimension m - v)
    (radius m) hkpos hk heven hnegative
  rw [Nat.cast_sub hv] at hroot
  have hnormalized : |(reducedDimension m : ℝ) - 2 * v| <
      2 * Real.sqrt ((radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1)) := by
    have h1 : (reducedDimension m : ℝ) - 2 * v =
        ((reducedDimension m : ℝ) - v) - v := by ring
    have h2 : (radius m : ℝ) * ((reducedDimension m : ℝ) - radius m + 1) =
        (radius m : ℝ) * ((v : ℝ) + ((reducedDimension m : ℝ) - v) - radius m + 1) := by ring
    rw [h1, h2]
    exact hroot
  have hsep := root_separation m hm
  have hNpos : (0 : ℝ) < reducedDimension m := by
    rw [reducedDimension_cast m hm]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have habs := abs_lt.mp hnormalized
  constructor
  · apply (le_div_iff₀ hNpos).mpr
    linarith
  · apply (div_le_iff₀ hNpos).mpr
    linarith

theorem negative_coefficient_entropy_lower (m v : ℕ) (hm : 0 < m)
    (hv : v ≤ reducedDimension m)
    (hnegative :
      (Krawtchouk.generating v (reducedDimension m - v)).coeff (radius m) < 0) :
    (4464 : ℝ) / 100000 < Retuned.binaryEntropy ((v : ℝ) / reducedDimension m) := by
  obtain ⟨hlow, hhigh⟩ := negative_coefficient_index_bounds m v hm hv hnegative
  have hsmall : (4464 : ℝ) / 100000 < Retuned.binaryEntropy (49 / 10000) :=
    Erdos566.entropy_0049_bounds.1
  by_cases hhalf : (v : ℝ) / reducedDimension m ≤ (2 : ℝ)⁻¹
  · exact hsmall.trans_le (Retuned.binaryEntropy_mono_on_half (49 / 10000)
      ((v : ℝ) / reducedDimension m) (by norm_num) hlow hhalf)
  · have hcomp : (49 : ℝ) / 10000 ≤ 1 - (v : ℝ) / reducedDimension m := by linarith
    have hcompHalf : 1 - (v : ℝ) / reducedDimension m ≤ (2 : ℝ)⁻¹ := by linarith
    have hmono := Retuned.binaryEntropy_mono_on_half (49 / 10000)
      (1 - (v : ℝ) / reducedDimension m) (by norm_num) hcomp hcompHalf
    rw [Retuned.binaryEntropy_one_sub] at hmono
    exact hsmall.trans_le hmono

theorem radius_entropy_upper (m : ℕ) (hm : 1000 ≤ m) :
    Retuned.binaryEntropy ((radius m : ℝ) / reducedDimension m) < (98583 : ℝ) / 100000 := by
  have hmpos : 0 < m := by omega
  have hmR : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hN := reducedDimension_cast m hmpos
  have hNpos : (0 : ℝ) < reducedDimension m := by rw [hN]; nlinarith
  have htau : (0 : ℝ) < Erdos566.tau := by norm_num [Erdos566.tau]
  have hratio : (radius m : ℝ) = Erdos566.tau * ((reducedDimension m : ℝ) + 1) := by
    rw [hN, radius_cast]
    norm_num [Erdos566.tau]
    ring
  have hdelta : (radius m : ℝ) / reducedDimension m - Erdos566.tau =
      Erdos566.tau / reducedDimension m := by
    field_simp [hNpos.ne']
    nlinarith only [hratio]
  have hdeltaPos : 0 ≤ Erdos566.tau / reducedDimension m := by positivity
  have hdeltaSmall : Erdos566.tau / reducedDimension m ≤ 1 / (Erdos566.baseSize : ℝ) := by
    apply (div_le_iff₀ hNpos).mpr
    rw [hN]
    norm_num [Erdos566.tau, Erdos566.baseSize]
    nlinarith
  have hqzero : 0 ≤ (radius m : ℝ) / reducedDimension m := by positivity
  have hqone : (radius m : ℝ) / reducedDimension m ≤ 1 := by
    norm_num [Erdos566.baseSize, Erdos566.tau] at hdeltaSmall hdelta
    linarith
  have hmodulus := Retuned.abs_binaryEntropy_sub_le_binaryEntropy_abs_sub
    ((radius m : ℝ) / reducedDimension m) Erdos566.tau hqzero hqone
    htau.le (by norm_num [Erdos566.tau])
  rw [hdelta, abs_of_nonneg hdeltaPos] at hmodulus
  have hmono := Retuned.binaryEntropy_mono_on_half
    (Erdos566.tau / reducedDimension m) (1 / (Erdos566.baseSize : ℝ))
    hdeltaPos hdeltaSmall (by norm_num [Erdos566.baseSize])
  have hsmall := Retuned.base_entropy_small
  have hbase : Retuned.binaryEntropy Erdos566.tau < (98582 : ℝ) / 100000 :=
    Erdos566.entropy_43_bounds.2
  have hdiff := (abs_le.mp hmodulus).2
  norm_num [Erdos566.baseSize] at hsmall hmono
  linarith

theorem eventually_dimension_le_exp :
    ∀ᶠ m : ℕ in Filter.atTop,
      (dimension m : ℝ) + 1 ≤
        Real.exp ((dimension m : ℝ) * Real.log 2 / 100000) := by
  have hrate : (0 : ℝ) < (2 / 5 : ℝ) * Real.log 2 := by
    positivity
  have hlimit := Retuned.exp_mul_div_nat_succ_tendsto_atTop
    ((2 / 5 : ℝ) * Real.log 2) hrate
  have hlarge := (Filter.tendsto_atTop.1 hlimit) 40000
  filter_upwards [hlarge] with m hm
  have hden : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hproduct := (le_div_iff₀ hden).mp hm
  have hexponent : ((2 / 5 : ℝ) * Real.log 2) * m =
      (dimension m : ℝ) * Real.log 2 / 100000 := by
    norm_num [dimension]
    ring
  rw [hexponent] at hproduct
  norm_num [dimension] at hproduct ⊢
  linarith

theorem binEntropy_normalization (x : ℝ) :
    Real.binEntropy x = Retuned.binaryEntropy x * Real.log 2 := by
  unfold Retuned.binaryEntropy
  field_simp [Erdos566.log_two_pos.ne']

theorem coefficient_square_entropy_bound (n v k : ℕ) (hv : v ≤ n) (hk : k ≤ n)
    (lower upper : ℝ)
    (hlower : lower ≤ Retuned.binaryEntropy ((v : ℝ) / n))
    (hupper : Retuned.binaryEntropy ((k : ℝ) / n) ≤ upper) :
    (Krawtchouk.generating v (n - v)).coeff k ^ 2 ≤
      ((n : ℝ) + 1) * Real.exp ((1 + upper - lower) * n * Real.log 2) := by
  let value : ℝ := (Krawtchouk.generating v (n - v)).coeff k
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrate : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
  have hlowerExp :
      Real.exp (lower * n * Real.log 2) / ((n : ℝ) + 1) ≤ (n.choose v : ℝ) := by
    calc
      Real.exp (lower * n * Real.log 2) / ((n : ℝ) + 1) ≤
          Real.exp ((n : ℝ) * Real.binEntropy ((v : ℝ) / n)) / ((n : ℝ) + 1) := by
        apply div_le_div_of_nonneg_right ?_ hden.le
        apply Real.exp_le_exp.mpr
        rw [binEntropy_normalization]
        nlinarith [mul_le_mul_of_nonneg_right hlower hrate]
      _ ≤ (n.choose v : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          Retuned.exp_binary_entropy_div_le_choose n v hv
  have hupperExp : (n.choose k : ℝ) ≤ Real.exp (upper * n * Real.log 2) := by
    calc
      (n.choose k : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / n)) :=
        Retuned.choose_le_exp_binary_entropy n k hk
      _ ≤ Real.exp (upper * n * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        rw [binEntropy_normalization]
        nlinarith [mul_le_mul_of_nonneg_right hupper hrate]
  have htwo : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hbound : value ^ 2 * (Real.exp (lower * n * Real.log 2) / ((n : ℝ) + 1)) ≤
      Real.exp ((1 + upper) * n * Real.log 2) := by
    calc
      value ^ 2 * (Real.exp (lower * n * Real.log 2) / ((n : ℝ) + 1)) ≤
          value ^ 2 * (n.choose v : ℝ) :=
        mul_le_mul_of_nonneg_left hlowerExp (sq_nonneg value)
      _ ≤ (2 : ℝ) ^ n * (n.choose k : ℝ) := by
        simpa only [value, mul_comm] using CubeFourier.generating_coefficient_square_bound n v k hv
      _ ≤ (2 : ℝ) ^ n * Real.exp (upper * n * Real.log 2) :=
        mul_le_mul_of_nonneg_left hupperExp (by positivity)
      _ = Real.exp ((1 + upper) * n * Real.log 2) := by
        rw [htwo, ← Real.exp_add]
        congr 1
        ring
  rw [← mul_div_assoc] at hbound
  have hscaled := (div_le_iff₀ hden).mp hbound
  apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (lower * n * Real.log 2))).mp
  calc
    value ^ 2 * Real.exp (lower * n * Real.log 2) ≤
        Real.exp ((1 + upper) * n * Real.log 2) * ((n : ℝ) + 1) := hscaled
    _ = (((n : ℝ) + 1) * Real.exp ((1 + upper - lower) * n * Real.log 2)) *
        Real.exp (lower * n * Real.log 2) := by
      have hexp : Real.exp ((1 + upper) * n * Real.log 2) =
          Real.exp ((1 + upper - lower) * n * Real.log 2) *
            Real.exp (lower * n * Real.log 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring

def negativeBound (m : ℕ) : ℝ :=
  Real.exp ((4853 : ℝ) / 5000 * dimension m * Real.log 2)

theorem negativeBound_pos (m : ℕ) : 0 < negativeBound m := Real.exp_pos _

theorem negative_coefficient_lower (m v : ℕ) (hm : 1000 ≤ m)
    (hv : v ≤ reducedDimension m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (hnegative : (Krawtchouk.generating v (reducedDimension m - v)).coeff (radius m) < 0) :
    -negativeBound m ≤ (Krawtchouk.generating v (reducedDimension m - v)).coeff (radius m) := by
  have hmpos : 0 < m := by omega
  have hlow := negative_coefficient_entropy_lower m v hmpos hv hnegative
  have hupp := radius_entropy_upper m hm
  have hraw := coefficient_square_entropy_bound (reducedDimension m) v (radius m)
    hv (radius_reduced_le m hmpos) ((4464 : ℝ) / 100000) ((98583 : ℝ) / 100000)
    hlow.le hupp.le
  have hdim : (reducedDimension m : ℝ) + 1 = dimension m := by
    rw [reducedDimension_cast m hmpos]
    norm_num [dimension]
  have hdimle : (reducedDimension m : ℝ) ≤ dimension m := by
    exact_mod_cast (Nat.sub_le (dimension m) 1)
  have hnorm : (1 + (98583 : ℝ) / 100000 - 4464 / 100000) = 194119 / 100000 := by
    norm_num
  rw [hnorm, hdim] at hraw
  have hexp : Real.exp ((194119 : ℝ) / 100000 * reducedDimension m * Real.log 2) ≤
      Real.exp ((194119 : ℝ) / 100000 * dimension m * Real.log 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdimle (by norm_num)) Erdos566.log_two_pos.le
  have hsq : (Krawtchouk.generating v (reducedDimension m - v)).coeff (radius m) ^ 2 ≤
      negativeBound m ^ 2 := by
    calc
      (Krawtchouk.generating v (reducedDimension m - v)).coeff (radius m) ^ 2 ≤
          (dimension m : ℝ) *
            Real.exp ((194119 : ℝ) / 100000 * reducedDimension m * Real.log 2) := hraw
      _ ≤ (dimension m : ℝ) * Real.exp ((194119 : ℝ) / 100000 * dimension m * Real.log 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000) *
          Real.exp ((194119 : ℝ) / 100000 * dimension m * Real.log 2) := by
        apply mul_le_mul_of_nonneg_right (le_trans (by linarith) hpoly) (Real.exp_pos _).le
      _ = negativeBound m ^ 2 := by
        unfold negativeBound
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  nlinarith [negativeBound_pos m]

theorem spectrum_lower (m : ℕ) (hm : 1000 ≤ m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (b : CubeFourier.Word (dimension m)) :
    -negativeBound m ≤ CubeFourier.transform (CubeFourier.ballIndicator (radius m)) b := by
  by_cases hnegative : CubeFourier.transform (CubeFourier.ballIndicator (radius m)) b < 0
  · have hb : b ≠ (fun _ => false) := by
      intro heq
      rw [heq, CubeFourier.transform_zero] at hnegative
      have hnonnegative : (0 : ℝ) ≤ ∑ x : CubeFourier.Word (dimension m),
          CubeFourier.ballIndicator (radius m) x := by
        apply Finset.sum_nonneg
        intro x _
        unfold CubeFourier.ballIndicator
        split_ifs <;> norm_num
      linarith
    have hpositive : 0 < CubeFourier.weight b :=
      Nat.pos_of_ne_zero (fun h => hb ((CubeFourier.weight_zero_iff b).mp h))
    have hweight := CubeFourier.weight_le b
    have hv : CubeFourier.weight b - 1 ≤ reducedDimension m := by
      unfold reducedDimension
      omega
    have hdiff : reducedDimension m - (CubeFourier.weight b - 1) =
        dimension m - CubeFourier.weight b := by
      unfold reducedDimension
      omega
    rw [CubeFourier.ball_transform_nontrivial b (radius m) hb] at hnegative ⊢
    have hbound := negative_coefficient_lower m (CubeFourier.weight b - 1) hm hv hpoly
    rw [hdiff] at hbound
    exact hbound hnegative
  · have hn : 0 ≤ CubeFourier.transform (CubeFourier.ballIndicator (radius m)) b :=
      le_of_not_gt hnegative
    linarith [negativeBound_pos m]

theorem eventually_spectrum_lower :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ b : CubeFourier.Word (dimension m),
      -negativeBound m ≤ CubeFourier.transform (CubeFourier.ballIndicator (radius m)) b := by
  filter_upwards [eventually_dimension_le_exp, Filter.eventually_ge_atTop 1000] with m hpoly hm
  exact spectrum_lower m hm hpoly

def ballMass (m : ℕ) : ℝ :=
  CubeFourier.transform (CubeFourier.ballIndicator (radius m)) (fun _ : Fin (dimension m) => false)

theorem choose_le_ballMass (m : ℕ) : (Nat.choose (dimension m) (radius m) : ℝ) ≤ ballMass m := by
  classical
  have hsum : (∑ x : CubeFourier.Word (dimension m), CubeFourier.sphereIndicator (radius m) x) =
      (Nat.choose (dimension m) (radius m) : ℝ) := by
    unfold CubeFourier.sphereIndicator
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast CubeFourier.weight_class_card (dimension m) (radius m)
  rw [← hsum]
  unfold ballMass
  rw [CubeFourier.transform_zero]
  apply Finset.sum_le_sum
  intro x _
  unfold CubeFourier.sphereIndicator CubeFourier.ballIndicator
  by_cases hx : CubeFourier.weight x = radius m
  · simp [hx]
  · simp only [if_neg hx]
    split_ifs <;> norm_num

theorem ballMass_lower (m : ℕ) (hm : 0 < m) :
    Real.exp ((98581 : ℝ) / 100000 * dimension m * Real.log 2) /
        ((dimension m : ℝ) + 1) ≤ ballMass m := by
  have hk : radius m ≤ dimension m := by unfold radius dimension; omega
  have hM : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hratio : (radius m : ℝ) / dimension m = Erdos566.tau := by
    norm_num [radius, dimension, Erdos566.tau]
    field_simp
    norm_num
  have hbase : (98581 : ℝ) / 100000 ≤ Retuned.binaryEntropy Erdos566.tau :=
    Erdos566.entropy_43_bounds.1.le
  have hrate : 0 ≤ (dimension m : ℝ) * Real.log 2 := by positivity
  have hden : 0 < (dimension m : ℝ) + 1 := by positivity
  calc
    Real.exp ((98581 : ℝ) / 100000 * dimension m * Real.log 2) / ((dimension m : ℝ) + 1) ≤
        Real.exp ((dimension m : ℝ) * Real.binEntropy ((radius m : ℝ) / dimension m)) /
          ((dimension m : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right ?_ hden.le
      apply Real.exp_le_exp.mpr
      rw [hratio, binEntropy_normalization]
      nlinarith [mul_le_mul_of_nonneg_right hbase hrate]
    _ ≤ (Nat.choose (dimension m) (radius m) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Retuned.exp_binary_entropy_div_le_choose (dimension m) (radius m) hk
    _ ≤ ballMass m := choose_le_ballMass m

theorem ballMass_pos (m : ℕ) (hm : 0 < m) : 0 < ballMass m := by
  exact (div_pos (Real.exp_pos _) (by positivity)).trans_le (ballMass_lower m hm)

def spectralDecay (m : ℕ) : ℝ :=
  Real.exp (-((19 : ℝ) / 1250) * dimension m * Real.log 2)

theorem negativeBound_le_mass_decay (m : ℕ) (hm : 0 < m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000)) :
    negativeBound m ≤ ballMass m * spectralDecay m := by
  have hden : 0 < (dimension m : ℝ) + 1 := by positivity
  have hmiddle : negativeBound m ≤
      Real.exp ((97061 : ℝ) / 100000 * dimension m * Real.log 2) /
        ((dimension m : ℝ) + 1) := by
    apply (le_div_iff₀ hden).mpr
    calc
      negativeBound m * ((dimension m : ℝ) + 1) ≤
          negativeBound m * Real.exp ((dimension m : ℝ) * Real.log 2 / 100000) :=
        mul_le_mul_of_nonneg_left hpoly (negativeBound_pos m).le
      _ = Real.exp ((97061 : ℝ) / 100000 * dimension m * Real.log 2) := by
        unfold negativeBound
        rw [← Real.exp_add]
        congr 1
        ring
  calc
    negativeBound m ≤
        Real.exp ((97061 : ℝ) / 100000 * dimension m * Real.log 2) /
          ((dimension m : ℝ) + 1) := hmiddle
    _ = (Real.exp ((98581 : ℝ) / 100000 * dimension m * Real.log 2) /
        ((dimension m : ℝ) + 1)) * spectralDecay m := by
      unfold spectralDecay
      have hexp : Real.exp ((97061 : ℝ) / 100000 * dimension m * Real.log 2) =
          Real.exp ((98581 : ℝ) / 100000 * dimension m * Real.log 2) *
            Real.exp (-((19 : ℝ) / 1250) * dimension m * Real.log 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    _ ≤ ballMass m * spectralDecay m :=
      mul_le_mul_of_nonneg_right (ballMass_lower m hm) (Real.exp_pos _).le

theorem eventually_negativeBound_le_mass_decay :
    ∀ᶠ m : ℕ in Filter.atTop, negativeBound m ≤ ballMass m * spectralDecay m := by
  filter_upwards [eventually_dimension_le_exp, Filter.eventually_gt_atTop 0] with m hpoly hm
  exact negativeBound_le_mass_decay m hm hpoly

end

end Erdos566.Spectrum

open Finset

namespace Erdos566.CubeFourier

noncomputable section

def setIndicator {n : ℕ} (W : Finset (Word n)) (x : Word n) : ℝ :=
  if x ∈ W then 1 else 0

theorem sum_mul_indicator {n : ℕ} (W : Finset (Word n)) (f : Word n → ℝ) :
    (∑ x, f x * setIndicator W x) = ∑ x ∈ W, f x := by
  classical
  simp only [setIndicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter (fun x => x ∈ W)) = W := by ext x; simp
  rw [hset]

theorem sum_indicator {n : ℕ} (W : Finset (Word n)) :
    (∑ x, setIndicator W x) = (W.card : ℝ) := by
  simpa using sum_mul_indicator W (fun _ => 1)

theorem sum_indicator_sq {n : ℕ} (W : Finset (Word n)) :
    (∑ x, setIndicator W x ^ 2) = (W.card : ℝ) := by
  have hpoint (x : Word n) : setIndicator W x ^ 2 = setIndicator W x := by
    unfold setIndicator
    split_ifs <;> norm_num
  simp_rw [hpoint]
  exact sum_indicator W

theorem xorWord_comm {n : ℕ} (x y : Word n) : xorWord x y = xorWord y x := by
  funext i
  unfold xorWord
  cases x i <;> cases y i <;> rfl

theorem hammingDist_eq_weight_xor {n : ℕ} (x y : Word n) :
    hammingDist x y = weight (xorWord x y) := by
  unfold hammingDist weight xorWord
  congr 1

theorem convolution_change_variables {n : ℕ} (g f : Word n → ℝ) (x : Word n) :
    convolution g f x = ∑ y, g (xorWord y x) * f y := by
  unfold convolution
  apply Fintype.sum_equiv (translation x)
  intro z
  have hcancel : xorWord (xorWord x z) x = z := by
    rw [xorWord_comm, xorWord_self_cancel]
  change g z * f (xorWord z x) = g (xorWord (xorWord x z) x) * f (xorWord x z)
  rw [hcancel, xorWord_comm z x]

theorem convolution_indicator_count {n : ℕ} (W : Finset (Word n)) (k : ℕ) (x : Word n) :
    convolution (ballIndicator k) (setIndicator W) x =
      ((W.filter (fun y => hammingDist x y ≤ k)).card : ℝ) := by
  classical
  rw [convolution_change_variables, sum_mul_indicator]
  have hpoint (y : Word n) : ballIndicator k (xorWord y x) =
      if hammingDist x y ≤ k then (1 : ℝ) else 0 := by
    unfold ballIndicator
    rw [← hammingDist_eq_weight_xor, hammingDist_comm]
  simp_rw [hpoint]
  rw [← Finset.sum_filter]
  simp

theorem ballGraph_adj_iff {n k : ℕ} (x y : Word n) :
    (Retuned.ballGraph n k).Adj x y ↔ x ≠ y ∧ hammingDist x y ≤ k := by
  simp only [Retuned.ballGraph, SimpleGraph.fromRel_adj, hammingDist_comm, or_self]

theorem closed_ball_filter {n : ℕ} (W : Finset (Word n)) (k : ℕ) (x : Word n) (hx : x ∈ W) :
    W.filter (fun y => hammingDist x y ≤ k) =
      insert x (Erdos566.neighborsWithin (Retuned.ballGraph n k) W x) := by
  classical
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Erdos566.neighborsWithin,
    ballGraph_adj_iff]
  by_cases hxy : y = x
  · subst y
    simp [hx]
  · constructor
    · intro hy
      exact Or.inr ⟨hy.1, Ne.symm hxy, hy.2⟩
    · intro hy
      rcases hy with hy | hy
      · exact False.elim (hxy hy)
      · exact ⟨hy.1, hy.2.2⟩

theorem convolution_indicator_degree {n : ℕ} (W : Finset (Word n)) (k : ℕ) (x : Word n)
    (hx : x ∈ W) :
    convolution (ballIndicator k) (setIndicator W) x =
      (Erdos566.neighborsWithin (Retuned.ballGraph n k) W x).card + (1 : ℝ) := by
  classical
  rw [convolution_indicator_count, closed_ball_filter W k x hx]
  have hnot : x ∉ Erdos566.neighborsWithin (Retuned.ballGraph n k) W x := by
    simp [Erdos566.neighborsWithin]
  rw [Finset.card_insert_of_notMem hnot]
  push_cast
  rfl

theorem quadratic_indicator_degree_sum {n : ℕ} (W : Finset (Word n)) (k : ℕ) :
    quadratic (ballIndicator k) (setIndicator W) =
      (∑ x ∈ W, ((Erdos566.neighborsWithin (Retuned.ballGraph n k) W x).card : ℝ)) + W.card := by
  classical
  unfold quadratic
  simp_rw [mul_comm (setIndicator W _)]
  rw [sum_mul_indicator]
  calc
    (∑ x ∈ W, convolution (ballIndicator k) (setIndicator W) x) =
        ∑ x ∈ W, ((Erdos566.neighborsWithin (Retuned.ballGraph n k) W x).card + (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact convolution_indicator_degree W k x hx
    _ = _ := by simp [Finset.sum_add_distrib]

theorem exists_large_degree {n k : ℕ} (W : Finset (Word n)) (hW : W.Nonempty)
    (D bound : ℝ) (hbound : 0 ≤ bound)
    (hzero : transform (ballIndicator k) (fun _ : Fin n => false) = D)
    (hspectrum : ∀ b : Word n, -bound ≤ transform (ballIndicator k) b)
    (hlarge : 2 * bound * (2 : ℝ) ^ n ≤ D * W.card)
    (hloops : 4 * (2 : ℝ) ^ n ≤ D * W.card) :
    ∃ x ∈ W, (D / (4 * (2 : ℝ) ^ n)) * W.card ≤
      (Erdos566.neighborsWithin (Retuned.ballGraph n k) W x).card := by
  classical
  have hw : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr hW
  have hQ : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hquadratic := quadratic_lower_bound (ballIndicator k) (setIndicator W)
    D bound hbound hzero hspectrum
  rw [sum_indicator, sum_indicator_sq, quadratic_indicator_degree_sum] at hquadratic
  have hlargeScaled := mul_le_mul_of_nonneg_right hlarge hw.le
  have hloopsScaled := mul_le_mul_of_nonneg_right hloops hw.le
  let degree : Word n → ℕ := fun x =>
    (Erdos566.neighborsWithin (Retuned.ballGraph n k) W x).card
  obtain ⟨x, hx, hmax⟩ := W.exists_max_image degree hW
  have hsum : (∑ y ∈ W, (degree y : ℝ)) ≤ W.card * (degree x : ℝ) := by
    calc
      (∑ y ∈ W, (degree y : ℝ)) ≤ ∑ _y ∈ W, (degree x : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        exact_mod_cast hmax y hy
      _ = W.card * (degree x : ℝ) := by simp
  change D * (W.card : ℝ) ^ 2 - bound * (2 : ℝ) ^ n * W.card ≤
    (2 : ℝ) ^ n * ((∑ y ∈ W, (degree y : ℝ)) + W.card) at hquadratic
  have hdegreeScaled : D * (W.card : ℝ) ^ 2 ≤
      4 * (2 : ℝ) ^ n * W.card * (degree x : ℝ) := by
    have hsumScaled := mul_le_mul_of_nonneg_left hsum hQ.le
    nlinarith only [hquadratic, hlargeScaled, hloopsScaled, hsumScaled]
  have hdegree : D * (W.card : ℝ) ≤ 4 * (2 : ℝ) ^ n * (degree x : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hw).mp
    nlinarith only [hdegreeScaled]
  refine ⟨x, hx, ?_⟩
  change D / (4 * (2 : ℝ) ^ n) * W.card ≤ (degree x : ℝ)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hdegree]

end

end Erdos566.CubeFourier

open Finset

namespace Erdos566.Containers

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

structure State (V : Type*) where
  remaining : Finset V
  fingerprint : Finset V

def initial : State V := ⟨Finset.univ, ∅⟩

def step (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (independent : Finset V) (state : State V) : State V := by
  classical
  exact if threshold ≤ state.remaining.card then
    let vertex := select state.remaining
    if vertex ∈ independent then
      ⟨state.remaining \ insert vertex (Erdos566.neighborsWithin G state.remaining vertex),
        insert vertex state.fingerprint⟩
    else ⟨state.remaining.erase vertex, state.fingerprint⟩
  else state

def run (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (independent : Finset V) : ℕ → State V
  | 0 => initial
  | t + 1 => step G threshold select independent (run G threshold select independent t)

omit [Fintype V] in
theorem step_small (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (independent : Finset V) (state : State V) (hsmall : ¬ threshold ≤ state.remaining.card) :
    step G threshold select independent state = state := by
  classical
  simp only [step, hsmall, if_false]

theorem step_remaining_subset (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (independent : Finset V) (state : State V) :
    (step G threshold select independent state).remaining ⊆ state.remaining := by
  classical
  by_cases hactive : threshold ≤ state.remaining.card
  · by_cases hchosen : select state.remaining ∈ independent
    · simpa [step, hactive, hchosen] using
        (Finset.sdiff_subset : state.remaining \ insert (select state.remaining)
          (Erdos566.neighborsWithin G state.remaining (select state.remaining)) ⊆ state.remaining)
    · simpa [step, hactive, hchosen] using
        Finset.erase_subset (select state.remaining) state.remaining
  · simp [step, hactive]

omit [Fintype V] in
theorem step_fingerprint_subset (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (independent : Finset V) (state : State V) :
    state.fingerprint ⊆ (step G threshold select independent state).fingerprint := by
  classical
  by_cases hactive : threshold ≤ state.remaining.card
  · by_cases hchosen : select state.remaining ∈ independent
    · simp [step, hactive, hchosen]
    · simp [step, hactive, hchosen]
  · simp [step, hactive]

omit [Fintype V] in
theorem step_card_lt (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (independent : Finset V) (state : State V)
    (hactive : threshold ≤ state.remaining.card)
    (hselect : select state.remaining ∈ state.remaining) :
    (step G threshold select independent state).remaining.card < state.remaining.card := by
  classical
  unfold step
  simp only [hactive, if_true]
  split_ifs
  · have hsubset : state.remaining \ insert (select state.remaining)
          (Erdos566.neighborsWithin G state.remaining (select state.remaining)) ⊆
        state.remaining.erase (select state.remaining) := by
      intro vertex hvertex
      have hparts := Finset.mem_sdiff.mp hvertex
      exact Finset.mem_erase.mpr
        ⟨fun heq => hparts.2 (heq ▸ Finset.mem_insert_self _ _), hparts.1⟩
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_erase_of_mem hselect] at hcard
    have hpositive := Finset.card_pos.mpr ⟨select state.remaining, hselect⟩
    exact lt_of_le_of_lt hcard (by omega)
  · rw [Finset.card_erase_of_mem hselect]
    have hpositive := Finset.card_pos.mpr ⟨select state.remaining, hselect⟩
    omega

theorem active_card_bound (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (hselect : ∀ remaining : Finset V, threshold ≤ remaining.card → select remaining ∈ remaining)
    (independent : Finset V) (t : ℕ) :
    threshold ≤ (run G threshold select independent t).remaining.card →
      (run G threshold select independent t).remaining.card + t ≤ Fintype.card V := by
  classical
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
      intro hactive
      by_cases hprev : threshold ≤ (run G threshold select independent t).remaining.card
      · have hbound := ih hprev
        have hdrop := step_card_lt G threshold select independent
          (run G threshold select independent t) hprev (hselect _ hprev)
        change
          (step G threshold select independent
            (run G threshold select independent t)).remaining.card +
          (t + 1) ≤ Fintype.card V
        omega
      · have hfixed := step_small G threshold select independent
          (run G threshold select independent t) hprev
        change threshold ≤ (step G threshold select independent
          (run G threshold select independent t)).remaining.card at hactive
        rw [hfixed] at hactive
        exact False.elim (hprev hactive)

theorem run_stops (G : SimpleGraph V) (threshold : ℕ) (hthreshold : 0 < threshold)
    (select : Finset V → V)
    (hselect : ∀ remaining : Finset V, threshold ≤ remaining.card → select remaining ∈ remaining)
    (independent : Finset V) :
    (run G threshold select independent (Fintype.card V)).remaining.card < threshold := by
  by_contra hnot
  have hactive := le_of_not_gt hnot
  have hbound := active_card_bound G threshold select hselect independent (Fintype.card V) hactive
  omega

def Independent (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

omit [Fintype V] in
theorem step_fingerprint_subset_input (G : SimpleGraph V) (threshold : ℕ)
    (select : Finset V → V) (I : Finset V) (state : State V)
    (hF : state.fingerprint ⊆ I) :
    (step G threshold select I state).fingerprint ⊆ I := by
  classical
  by_cases hactive : threshold ≤ state.remaining.card
  · by_cases hchosen : select state.remaining ∈ I
    · simpa [step, hactive, hchosen] using (Finset.insert_subset_iff.mpr ⟨hchosen, hF⟩)
    · simpa [step, hactive, hchosen] using hF
  · simpa [step, hactive] using hF

omit [Fintype V] in
theorem step_covers (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (I : Finset V) (hI : Independent G I) (state : State V)
    (hcover : I ⊆ state.fingerprint ∪ state.remaining) :
    I ⊆ (step G threshold select I state).fingerprint ∪
      (step G threshold select I state).remaining := by
  classical
  by_cases hactive : threshold ≤ state.remaining.card
  · by_cases hchosen : select state.remaining ∈ I
    · simp only [step, hactive, hchosen, if_true]
      intro y hy
      rcases Finset.mem_union.mp (hcover hy) with hyF | hyW
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hyF)
      · by_cases heq : y = select state.remaining
        · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl heq))
        · apply Finset.mem_union_right
          apply Finset.mem_sdiff.mpr
          refine ⟨hyW, ?_⟩
          intro hclosed
          rcases Finset.mem_insert.mp hclosed with heq' | hadj
          · exact heq heq'
          · exact hI (select state.remaining) hchosen y hy
              ((Finset.mem_filter.mp hadj).2)
    · simp only [step, hactive, hchosen, if_true, if_false]
      intro y hy
      rcases Finset.mem_union.mp (hcover hy) with hyF | hyW
      · exact Finset.mem_union_left _ hyF
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun heq => hchosen (heq ▸ hy), hyW⟩)
  · simpa [step, hactive] using hcover

omit [Fintype V] in
theorem step_disjoint (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (_hselect : ∀ remaining : Finset V, threshold ≤ remaining.card → select remaining ∈ remaining)
    (I : Finset V) (state : State V) (hdisjoint : Disjoint state.fingerprint state.remaining) :
    Disjoint (step G threshold select I state).fingerprint
      (step G threshold select I state).remaining := by
  classical
  by_cases hactive : threshold ≤ state.remaining.card
  · by_cases hchosen : select state.remaining ∈ I
    · simp only [step, hactive, hchosen, if_true]
      apply Finset.disjoint_left.mpr
      intro y hyF hyW
      have hyW' := Finset.mem_sdiff.mp hyW
      rcases Finset.mem_insert.mp hyF with heq | hyF'
      · exact hyW'.2 (Finset.mem_insert.mpr (Or.inl heq))
      · exact Finset.disjoint_left.mp hdisjoint hyF' hyW'.1
    · simp only [step, hactive, hchosen, if_true, if_false]
      exact hdisjoint.mono_right (Finset.erase_subset _ _)
  · simpa [step, hactive] using hdisjoint

theorem run_fingerprint_subset_input (G : SimpleGraph V) (threshold : ℕ)
    (select : Finset V → V) (I : Finset V) (t : ℕ) :
    (run G threshold select I t).fingerprint ⊆ I := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih => exact step_fingerprint_subset_input G threshold select I _ ih

theorem run_covers (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (I : Finset V) (hI : Independent G I) (t : ℕ) :
    I ⊆ (run G threshold select I t).fingerprint ∪ (run G threshold select I t).remaining := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih => exact step_covers G threshold select I hI _ ih

theorem run_disjoint (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (hselect : ∀ remaining : Finset V, threshold ≤ remaining.card → select remaining ∈ remaining)
    (I : Finset V) (t : ℕ) :
    Disjoint (run G threshold select I t).fingerprint (run G threshold select I t).remaining := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih => exact step_disjoint G threshold select hselect I _ ih

theorem run_fingerprint_monotone (G : SimpleGraph V) (threshold : ℕ)
    (select : Finset V → V) (I : Finset V) :
    Monotone (fun t => (run G threshold select I t).fingerprint) := by
  apply monotone_nat_of_le_succ
  intro t
  exact step_fingerprint_subset G threshold select I _

omit [Fintype V] in
theorem recorded_step_bounds (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (I : Finset V) (state : State V) (rate : ℝ)
    (hactive : threshold ≤ state.remaining.card) (hchosen : select state.remaining ∈ I)
    (hselect : select state.remaining ∈ state.remaining)
    (hdisjoint : Disjoint state.fingerprint state.remaining)
    (hdegree : rate * state.remaining.card ≤
      (Erdos566.neighborsWithin G state.remaining (select state.remaining)).card) :
    (step G threshold select I state).fingerprint.card = state.fingerprint.card + 1 ∧
      ((step G threshold select I state).remaining.card : ℝ) ≤
        (1 - rate) * state.remaining.card := by
  classical
  let vertex := select state.remaining
  let neighbors := Erdos566.neighborsWithin G state.remaining vertex
  have hnotF : vertex ∉ state.fingerprint := by
    intro hmem
    exact Finset.disjoint_left.mp hdisjoint hmem hselect
  have hnotN : vertex ∉ neighbors := by simp [neighbors, Erdos566.neighborsWithin]
  have hsubset : insert vertex neighbors ⊆ state.remaining := by
    intro y hy
    rcases Finset.mem_insert.mp hy with heq | hy
    · exact heq ▸ hselect
    · exact (Finset.mem_filter.mp hy).1
  have hcardLe := Finset.card_le_card hsubset
  have hcard : ((state.remaining \ insert vertex neighbors).card : ℝ) =
      (state.remaining.card : ℝ) - ((insert vertex neighbors).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsubset, Nat.cast_sub hcardLe]
  rw [Finset.card_insert_of_notMem hnotN] at hcard
  push_cast at hcard
  constructor
  · simpa [step, hactive, hchosen, vertex] using Finset.card_insert_of_notMem hnotF
  · simpa only [step, hactive, hchosen, if_true] using
      (show ((state.remaining \ insert vertex neighbors).card : ℝ) ≤
        (1 - rate) * state.remaining.card by
        change rate * state.remaining.card ≤ (neighbors.card : ℝ) at hdegree
        nlinarith only [hcard, hdegree])

theorem run_exponential_bound (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (rate : ℝ) (_hrate : 0 < rate) (hrateOne : rate ≤ 1)
    (hselect : ∀ W : Finset V, threshold ≤ W.card → select W ∈ W)
    (hdegree : ∀ W : Finset V, threshold ≤ W.card →
      rate * W.card ≤ (Erdos566.neighborsWithin G W (select W)).card)
    (I : Finset V) (t : ℕ) :
    ((run G threshold select I t).remaining.card : ℝ) ≤
      Fintype.card V * Real.exp (-rate * (run G threshold select I t).fingerprint.card) := by
  classical
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
      let state := run G threshold select I t
      change ((step G threshold select I state).remaining.card : ℝ) ≤
        Fintype.card V * Real.exp (-rate * (step G threshold select I state).fingerprint.card)
      change (state.remaining.card : ℝ) ≤
        Fintype.card V * Real.exp (-rate * state.fingerprint.card) at ih
      by_cases hactive : threshold ≤ state.remaining.card
      · by_cases hchosen : select state.remaining ∈ I
        · have hrecord := recorded_step_bounds G threshold select I state rate hactive hchosen
            (hselect _ hactive) (run_disjoint G threshold select hselect I t) (hdegree _ hactive)
          have hF : ((step G threshold select I state).fingerprint.card : ℝ) =
              (state.fingerprint.card : ℝ) + 1 := by exact_mod_cast hrecord.1
          rw [hF]
          have hexp : 1 - rate ≤ Real.exp (-rate) := by
            have h := Real.add_one_le_exp (-rate)
            linarith
          have hexpId : Real.exp (-rate * ((state.fingerprint.card : ℝ) + 1)) =
              Real.exp (-rate) * Real.exp (-rate * state.fingerprint.card) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            ((step G threshold select I state).remaining.card : ℝ) ≤
                (1 - rate) * state.remaining.card := hrecord.2
            _ ≤ (1 - rate) * (Fintype.card V * Real.exp (-rate * state.fingerprint.card)) :=
              mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hrateOne)
            _ ≤ Real.exp (-rate) * (Fintype.card V * Real.exp (-rate * state.fingerprint.card)) :=
              mul_le_mul_of_nonneg_right hexp (by positivity)
            _ = Fintype.card V * Real.exp (-rate * ((state.fingerprint.card : ℝ) + 1)) := by
              rw [hexpId]
              ring
        · have hsubset := step_remaining_subset G threshold select I state
          have hcard :
              ((step G threshold select I state).remaining.card : ℝ) ≤ state.remaining.card := by
            exact_mod_cast Finset.card_le_card hsubset
          simpa [step, hactive, hchosen] using hcard.trans ih
      · simpa [step, hactive] using ih

theorem run_fingerprint_card_bound [Nonempty V]
    (G : SimpleGraph V) (threshold : ℕ) (hthreshold : 0 < threshold)
    (select : Finset V → V) (rate : ℝ) (hrate : 0 < rate) (hrateOne : rate ≤ 1)
    (hselect : ∀ W : Finset V, threshold ≤ W.card → select W ∈ W)
    (hdegree : ∀ W : Finset V, threshold ≤ W.card →
      rate * W.card ≤ (Erdos566.neighborsWithin G W (select W)).card)
    (I : Finset V) (t : ℕ) :
    ((run G threshold select I t).fingerprint.card : ℝ) ≤
      1 + Real.log (Fintype.card V) / rate := by
  classical
  have hQnat : 0 < Fintype.card V := Fintype.card_pos
  have hQ : (0 : ℝ) < Fintype.card V := by exact_mod_cast hQnat
  have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hQnat)
  induction t with
  | zero =>
      simp only [run, initial, Finset.card_empty, Nat.cast_zero]
      linarith [div_nonneg hlog hrate.le]
  | succ t ih =>
      let state := run G threshold select I t
      change ((step G threshold select I state).fingerprint.card : ℝ) ≤ _
      change (state.fingerprint.card : ℝ) ≤ _ at ih
      by_cases hactive : threshold ≤ state.remaining.card
      · by_cases hchosen : select state.remaining ∈ I
        · have hrecord := recorded_step_bounds G threshold select I state rate hactive hchosen
            (hselect _ hactive) (run_disjoint G threshold select hselect I t) (hdegree _ hactive)
          have hW : (1 : ℝ) ≤ state.remaining.card := by
            have hnat : 1 ≤ state.remaining.card := by omega
            exact_mod_cast hnat
          have hexponential := run_exponential_bound G threshold select rate hrate hrateOne
            hselect hdegree I t
          have hproduct : (1 : ℝ) ≤ Fintype.card V * Real.exp (-rate * state.fingerprint.card) :=
            hW.trans hexponential
          have hlogarithm := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hproduct
          rw [Real.log_one, Real.log_mul hQ.ne' (Real.exp_pos _).ne', Real.log_exp] at hlogarithm
          have hF : (state.fingerprint.card : ℝ) ≤ Real.log (Fintype.card V) / rate := by
            apply (le_div_iff₀ hrate).mpr
            nlinarith only [hlogarithm]
          rw [hrecord.1]
          push_cast
          linarith
        · simpa [step, hactive, hchosen] using ih
      · simpa [step, hactive] using ih

theorem run_replay (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (I : Finset V) (t : ℕ) (ht : t ≤ Fintype.card V) :
    run G threshold select (run G threshold select I (Fintype.card V)).fingerprint t =
      run G threshold select I t := by
  classical
  let F := (run G threshold select I (Fintype.card V)).fingerprint
  have hFI : F ⊆ I := run_fingerprint_subset_input G threshold select I _
  induction t with
  | zero => rfl
  | succ t ih =>
      have hprevious := ih (by omega)
      change step G threshold select F (run G threshold select F t) =
        step G threshold select I (run G threshold select I t)
      rw [hprevious]
      let state := run G threshold select I t
      change step G threshold select F state = step G threshold select I state
      by_cases hactive : threshold ≤ state.remaining.card
      · have hiff : select state.remaining ∈ F ↔ select state.remaining ∈ I := by
          constructor
          · exact fun h => hFI h
          · intro hchosen
            have hnext : select state.remaining ∈
                (run G threshold select I (t + 1)).fingerprint := by
              change select state.remaining ∈ (step G threshold select I state).fingerprint
              simp [step, hactive, hchosen]
            exact run_fingerprint_monotone G threshold select I ht hnext
        by_cases hchosen : select state.remaining ∈ I
        · have hchosenF := hiff.mpr hchosen
          simp [step, hactive, hchosen, hchosenF]
        · have hchosenF : select state.remaining ∉ F := fun h => hchosen (hiff.mp h)
          simp [step, hactive, hchosen, hchosenF]
      · simp [step, hactive]

def container (G : SimpleGraph V) (threshold : ℕ) (select : Finset V → V)
    (F : Finset V) : Finset V :=
  (run G threshold select F (Fintype.card V)).remaining

theorem independent_subset_container (G : SimpleGraph V) (threshold : ℕ)
    (select : Finset V → V) (I : Finset V) (hI : Independent G I) :
    I ⊆ (run G threshold select I (Fintype.card V)).fingerprint ∪
      container G threshold select (run G threshold select I (Fintype.card V)).fingerprint := by
  have hcover := run_covers G threshold select I hI (Fintype.card V)
  unfold container
  rw [run_replay G threshold select I (Fintype.card V) le_rfl]
  exact hcover

theorem container_card_lt (G : SimpleGraph V) (threshold : ℕ) (hthreshold : 0 < threshold)
    (select : Finset V → V)
    (hselect : ∀ remaining : Finset V, threshold ≤ remaining.card → select remaining ∈ remaining)
    (F : Finset V) : (container G threshold select F).card < threshold :=
  run_stops G threshold hthreshold select hselect F

def candidateFingerprints (limit : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (fun F => F.card ≤ limit)

theorem candidateFingerprints_card_le [Nonempty V] (limit : ℕ) :
    (candidateFingerprints (V := V) limit).card ≤
      (limit + 1) * Fintype.card V ^ limit := by
  classical
  have hsubset : candidateFingerprints (V := V) limit ⊆
      (Finset.range (limit + 1)).biUnion (fun k => (Finset.univ : Finset V).powersetCard k) := by
    intro F hF
    have hlimit : F.card ≤ limit := (Finset.mem_filter.mp hF).2
    apply Finset.mem_biUnion.mpr
    refine ⟨F.card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hQ : 1 ≤ Fintype.card V := Fintype.card_pos
  calc
    (candidateFingerprints (V := V) limit).card ≤
        ((Finset.range (limit + 1)).biUnion
          (fun k => (Finset.univ : Finset V).powersetCard k)).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ k ∈ Finset.range (limit + 1), ((Finset.univ : Finset V).powersetCard k).card :=
      Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (limit + 1), (Fintype.card V).choose k := by simp
    _ ≤ ∑ _k ∈ Finset.range (limit + 1), Fintype.card V ^ limit := by
      apply Finset.sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hQ (by
        have hk' := Finset.mem_range.mp hk
        omega))
    _ = (limit + 1) * Fintype.card V ^ limit := by simp

end

end Erdos566.Containers

namespace Erdos566.Spectrum

noncomputable section

def containerThreshold (m : ℕ) : ℕ := 2 ^ (39400 * m)
def degreeRate (m : ℕ) : ℝ := ballMass m / (4 * (2 : ℝ) ^ dimension m)
def fingerprintBound (m : ℕ) : ℝ :=
  1 + Real.log ((2 : ℝ) ^ dimension m) / degreeRate m

theorem power_two_as_exp (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) = Real.exp ((n : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

theorem cubeOrder_as_exp (m : ℕ) :
    (2 : ℝ) ^ dimension m = Real.exp ((dimension m : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem containerThreshold_as_exp (m : ℕ) :
    (containerThreshold m : ℝ) = Real.exp ((197 : ℝ) / 200 * dimension m * Real.log 2) := by
  unfold containerThreshold
  rw [power_two_as_exp]
  congr 1
  norm_num [dimension]
  ring

theorem containerThreshold_pos (m : ℕ) : 0 < containerThreshold m := by
  unfold containerThreshold
  positivity

theorem ballMass_upper (m : ℕ) : ballMass m ≤ (2 : ℝ) ^ dimension m := by
  unfold ballMass
  rw [CubeFourier.transform_zero]
  calc
    (∑ x : CubeFourier.Word (dimension m), CubeFourier.ballIndicator (radius m) x) ≤
        ∑ _x : CubeFourier.Word (dimension m), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      unfold CubeFourier.ballIndicator
      split_ifs <;> norm_num
    _ = (2 : ℝ) ^ dimension m := by simp [CubeFourier.Word]

theorem degreeRate_pos (m : ℕ) (hm : 0 < m) : 0 < degreeRate m :=
  div_pos (ballMass_pos m hm) (by positivity)

theorem degreeRate_le_one (m : ℕ) : degreeRate m ≤ 1 := by
  unfold degreeRate
  apply (div_le_one (by positivity)).mpr
  have hupper := ballMass_upper m
  nlinarith [show (0 : ℝ) < 2 ^ dimension m by positivity]

theorem ballMass_clean_lower (m : ℕ) (hm : 0 < m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000)) :
    Real.exp ((4929 : ℝ) / 5000 * dimension m * Real.log 2) ≤ ballMass m := by
  have hden : (0 : ℝ) < (dimension m : ℝ) + 1 := by positivity
  apply le_trans _ (ballMass_lower m hm)
  apply (le_div_iff₀ hden).mpr
  calc
    Real.exp ((4929 : ℝ) / 5000 * dimension m * Real.log 2) * ((dimension m : ℝ) + 1) ≤
        Real.exp ((4929 : ℝ) / 5000 * dimension m * Real.log 2) *
          Real.exp ((dimension m : ℝ) * Real.log 2 / 100000) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = Real.exp ((98581 : ℝ) / 100000 * dimension m * Real.log 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem decay_times_order (m : ℕ) (hm : 0 < m) :
    2 * (2 : ℝ) ^ dimension m * spectralDecay m ≤ containerThreshold m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [cubeOrder_as_exp, containerThreshold_as_exp]
  unfold spectralDecay
  have hleft : 2 * Real.exp ((dimension m : ℝ) * Real.log 2) *
      Real.exp (-((19 : ℝ) / 1250) * dimension m * Real.log 2) =
      Real.exp ((1 + (1 - (19 : ℝ) / 1250) * dimension m) * Real.log 2) := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
      ← Real.exp_add, ← Real.exp_add]
    simp only [Real.log_exp]
    congr 1
    ring
  rw [hleft]
  apply Real.exp_le_exp.mpr
  have hcoeff : 1 + (1 - (19 : ℝ) / 1250) * dimension m ≤
      (197 : ℝ) / 200 * dimension m := by
    norm_num [dimension]
    nlinarith
  exact mul_le_mul_of_nonneg_right hcoeff Erdos566.log_two_pos.le

theorem mass_times_threshold (m : ℕ) (hm : 0 < m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000)) :
    4 * (2 : ℝ) ^ dimension m ≤ ballMass m * containerThreshold m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmass := ballMass_clean_lower m hm hpoly
  rw [cubeOrder_as_exp, containerThreshold_as_exp]
  calc
    4 * Real.exp ((dimension m : ℝ) * Real.log 2) ≤
        Real.exp (((4929 : ℝ) / 5000 + 197 / 200) * dimension m * Real.log 2) := by
      have hfour : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
          Real.exp_add, Real.exp_log (by norm_num)]
        norm_num
      rw [hfour, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoeff : 2 + (dimension m : ℝ) ≤
          ((4929 : ℝ) / 5000 + 197 / 200) * dimension m := by
        norm_num [dimension]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcoeff Erdos566.log_two_pos.le]
    _ = Real.exp ((4929 : ℝ) / 5000 * dimension m * Real.log 2) *
        Real.exp ((197 : ℝ) / 200 * dimension m * Real.log 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ ballMass m * Real.exp ((197 : ℝ) / 200 * dimension m * Real.log 2) :=
      mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le

theorem exists_degree_in_large_set (m : ℕ) (hm : 1000 ≤ m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (W : Finset (CubeFourier.Word (dimension m)))
    (hW : containerThreshold m ≤ W.card) :
    ∃ x ∈ W, degreeRate m * W.card ≤
      (Erdos566.neighborsWithin (Retuned.ballGraph (dimension m) (radius m)) W x).card := by
  have hmpos : 0 < m := by omega
  have hmasspos := ballMass_pos m hmpos
  have hWreal : (containerThreshold m : ℝ) ≤ W.card := by exact_mod_cast hW
  have hnonempty : W.Nonempty := Finset.card_pos.mp
    ((containerThreshold_pos m).trans_le hW)
  have hdecay := negativeBound_le_mass_decay m hmpos hpoly
  have hmassW := mul_le_mul_of_nonneg_left hWreal hmasspos.le
  have hlarge : 2 * negativeBound m * (2 : ℝ) ^ dimension m ≤ ballMass m * W.card := by
    calc
      2 * negativeBound m * (2 : ℝ) ^ dimension m ≤
          2 * (ballMass m * spectralDecay m) * (2 : ℝ) ^ dimension m := by
        nlinarith [mul_le_mul_of_nonneg_right hdecay
          (show 0 ≤ 2 * (2 : ℝ) ^ dimension m by positivity)]
      _ = ballMass m * (2 * (2 : ℝ) ^ dimension m * spectralDecay m) := by ring
      _ ≤ ballMass m * containerThreshold m :=
        mul_le_mul_of_nonneg_left (decay_times_order m hmpos) hmasspos.le
      _ ≤ ballMass m * W.card := hmassW
  have hloops : 4 * (2 : ℝ) ^ dimension m ≤ ballMass m * W.card :=
    (mass_times_threshold m hmpos hpoly).trans hmassW
  exact CubeFourier.exists_large_degree W hnonempty (ballMass m) (negativeBound m)
    (negativeBound_pos m).le rfl (spectrum_lower m hm hpoly) hlarge hloops

def selectCube (m : ℕ) (W : Finset (CubeFourier.Word (dimension m))) :
    CubeFourier.Word (dimension m) := by
  classical
  exact if hW : W.Nonempty then
    Classical.choose (W.exists_max_image
      (fun x =>
        (Erdos566.neighborsWithin (Retuned.ballGraph (dimension m) (radius m)) W x).card) hW)
  else fun _ => false

theorem selectCube_mem (m : ℕ) (W : Finset (CubeFourier.Word (dimension m)))
    (hW : containerThreshold m ≤ W.card) : selectCube m W ∈ W := by
  classical
  have hnonempty : W.Nonempty := Finset.card_pos.mp ((containerThreshold_pos m).trans_le hW)
  simp only [selectCube, hnonempty, dif_pos]
  exact (Classical.choose_spec (W.exists_max_image
    (fun x => (Erdos566.neighborsWithin (Retuned.ballGraph (dimension m) (radius m)) W x).card)
    hnonempty)).1

theorem selectCube_degree (m : ℕ) (hm : 1000 ≤ m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (W : Finset (CubeFourier.Word (dimension m))) (hW : containerThreshold m ≤ W.card) :
    degreeRate m * W.card ≤
      (Erdos566.neighborsWithin
        (Retuned.ballGraph (dimension m) (radius m)) W (selectCube m W)).card := by
  classical
  obtain ⟨x, hx, hdegree⟩ := exists_degree_in_large_set m hm hpoly W hW
  have hnonempty : W.Nonempty := ⟨x, hx⟩
  have hmax := (Classical.choose_spec (W.exists_max_image
    (fun x => (Erdos566.neighborsWithin (Retuned.ballGraph (dimension m) (radius m)) W x).card)
    hnonempty)).2 x hx
  apply hdegree.trans
  simp only [selectCube, hnonempty, dif_pos]
  exact_mod_cast hmax

def cubeContainer (m : ℕ) (F : Finset (CubeFourier.Word (dimension m))) :
    Finset (CubeFourier.Word (dimension m)) :=
  Containers.container (Retuned.ballGraph (dimension m) (radius m))
    (containerThreshold m) (selectCube m) F

theorem cubeContainer_small (m : ℕ) (F : Finset (CubeFourier.Word (dimension m))) :
    (cubeContainer m F).card < containerThreshold m := by
  exact Containers.container_card_lt _ _ (containerThreshold_pos m) _ (selectCube_mem m) F

def fingerprintLimit (m : ℕ) : ℕ := ⌈fingerprintBound m⌉₊

theorem independent_container_cover (m : ℕ) (hm : 1000 ≤ m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (I : Finset (CubeFourier.Word (dimension m)))
    (hI : Containers.Independent (Retuned.ballGraph (dimension m) (radius m)) I) :
    ∃ F ∈ Containers.candidateFingerprints (fingerprintLimit m),
      F ⊆ I ∧ I ⊆ F ∪ cubeContainer m F := by
  classical
  let G := Retuned.ballGraph (dimension m) (radius m)
  let F := (Containers.run G (containerThreshold m) (selectCube m) I
    (Fintype.card (CubeFourier.Word (dimension m)))).fingerprint
  have hmpos : 0 < m := by omega
  have hbound := Containers.run_fingerprint_card_bound G (containerThreshold m)
    (containerThreshold_pos m) (selectCube m) (degreeRate m) (degreeRate_pos m hmpos)
    (degreeRate_le_one m) (selectCube_mem m) (selectCube_degree m hm hpoly) I
    (Fintype.card (CubeFourier.Word (dimension m)))
  have hFreal : (F.card : ℝ) ≤ fingerprintBound m := by
    simpa only [F, fingerprintBound, CubeFourier.Word, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hbound
  have hFcard : F.card ≤ fingerprintLimit m := by
    have h := hFreal.trans (Nat.le_ceil (fingerprintBound m))
    exact_mod_cast h
  refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hFcard⟩, ?_, ?_⟩
  · exact Containers.run_fingerprint_subset_input G (containerThreshold m) (selectCube m) I _
  · exact Containers.independent_subset_container G (containerThreshold m) (selectCube m) I hI

end

end Erdos566.Spectrum

open Finset MeasureTheory

namespace Erdos566.Retuned

noncomputable section

def sideEmbedding {dimension : ℕ} (side : Bool) :
    HammingWord dimension ↪ Bool × HammingWord dimension where
  toFun := fun word => (side, word)
  inj' := fun _ _ h => congrArg Prod.snd h

def containsWords {dimension : ℕ} (side : Bool) (W : Finset (HammingWord dimension)) :
    Set (Set (Bool × HammingWord dimension)) :=
  {retained | ∀ word ∈ W, (side, word) ∈ retained}

def retainedWords {dimension : ℕ} (side : Bool) (W : Finset (HammingWord dimension))
    (retained : Set (Bool × HammingWord dimension)) : Finset (HammingWord dimension) := by
  classical
  exact W.filter (fun word => (side, word) ∈ retained)

theorem containsWords_probability {dimension : ℕ} (side : Bool)
    (W : Finset (HammingWord dimension)) :
    (hammingRetentionMeasure dimension).real (containsWords side W) =
      hammingRetentionProbability dimension ^ W.card := by
  classical
  have hevent : containsWords side W =
      {retained : Set (Bool × HammingWord dimension) |
        ∀ vertex ∈ W.map (sideEmbedding side), vertex ∈ retained} := by
    ext retained
    constructor
    · intro h vertex hvertex
      obtain ⟨word, hword, rfl⟩ := Finset.mem_map.mp hvertex
      exact h word hword
    · intro h word hword
      exact h (side, word) (Finset.mem_map.mpr ⟨word, hword, rfl⟩)
  rw [hevent, hammingRetentionMeasure_real_contains_finset, Finset.card_map]

open Classical in
theorem power_retainedWords {dimension : ℕ} (side : Bool) (W : Finset (HammingWord dimension))
    (retained : Set (Bool × HammingWord dimension)) :
    (2 : ℝ) ^ (retainedWords side W retained).card =
      ∑ A ∈ W.powerset, if retained ∈ containsWords side A then (1 : ℝ) else 0 := by
  classical
  have heq : W.powerset.filter (fun A => retained ∈ containsWords side A) =
      (retainedWords side W retained).powerset := by
    ext A
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    change (A ⊆ W ∧ ∀ word ∈ A, (side, word) ∈ retained) ↔
      A ⊆ retainedWords side W retained
    constructor
    · rintro ⟨hAW, hretained⟩ word hword
      exact Finset.mem_filter.mpr ⟨hAW hword, hretained word hword⟩
    · intro hA
      constructor
      · intro word hword
        exact (Finset.mem_filter.mp (hA hword)).1
      · intro word hword
        exact (Finset.mem_filter.mp (hA hword)).2
  rw [← Finset.sum_filter, heq]
  simp

theorem retainedWords_exponential_moment {dimension : ℕ} (side : Bool)
    (W : Finset (HammingWord dimension)) :
    (∫ retained, (2 : ℝ) ^ (retainedWords side W retained).card
      ∂hammingRetentionMeasure dimension) =
      (1 + hammingRetentionProbability dimension) ^ W.card := by
  classical
  calc
    (∫ retained, (2 : ℝ) ^ (retainedWords side W retained).card
        ∂hammingRetentionMeasure dimension) =
        ∫ retained, ∑ A ∈ W.powerset,
          if retained ∈ containsWords side A then (1 : ℝ) else 0
          ∂hammingRetentionMeasure dimension := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (power_retainedWords side W)
    _ = ∑ A ∈ W.powerset, ∫ retained,
        (if retained ∈ containsWords side A then (1 : ℝ) else 0)
          ∂hammingRetentionMeasure dimension := by
      apply integral_finsetSum
      intro A hA
      exact hammingRetentionMeasure_integrable dimension _
    _ = ∑ A ∈ W.powerset, (hammingRetentionMeasure dimension).real (containsWords side A) := by
      apply Finset.sum_congr rfl
      intro A hA
      exact hammingRetentionMeasure_integral_event_indicator dimension _
    _ = ∑ A ∈ W.powerset, hammingRetentionProbability dimension ^ A.card := by
      simp_rw [containsWords_probability]
    _ = (1 + hammingRetentionProbability dimension) ^ W.card := by
      simpa using (Finset.prod_one_add (s := W)
        (f := fun _ => hammingRetentionProbability dimension)).symm

theorem retainedWords_tail {dimension : ℕ} (side : Bool) (W : Finset (HammingWord dimension))
    (limit threshold : ℕ) (hlimit : W.card ≤ limit) :
    (hammingRetentionMeasure dimension).real
        {retained | threshold ≤ (retainedWords side W retained).card} ≤
      Real.exp (hammingRetentionProbability dimension * limit - (threshold : ℝ) * Real.log 2) := by
  classical
  have hmarkov :
      (hammingRetentionMeasure dimension).real
          {retained | threshold ≤ (retainedWords side W retained).card} * (2 : ℝ) ^ threshold ≤
        ∫ retained, (2 : ℝ) ^ (retainedWords side W retained).card
          ∂hammingRetentionMeasure dimension := by
    rw [hammingRetentionMeasure_real_event_eq_sum,
      hammingRetentionMeasure_integral_eq_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro retained _
    have hnonneg : 0 ≤ (hammingRetentionMeasure dimension).real {retained} := ENNReal.toReal_nonneg
    by_cases hretained : threshold ≤ (retainedWords side W retained).card
    · simp only [Set.mem_ofPred_eq, hretained, if_true]
      apply mul_le_mul_of_nonneg_left _ hnonneg
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) hretained)
    · simp only [Set.mem_ofPred_eq, hretained, if_false, zero_mul]
      positivity
  rw [retainedWords_exponential_moment] at hmarkov
  have hp : 0 ≤ hammingRetentionProbability dimension :=
    (hammingRetentionProbability_pos dimension).le
  have hbase : 1 + hammingRetentionProbability dimension ≤
      Real.exp (hammingRetentionProbability dimension) := by
    have h := Real.add_one_le_exp (hammingRetentionProbability dimension)
    linarith
  have hmoment : (1 + hammingRetentionProbability dimension) ^ W.card ≤
      Real.exp (hammingRetentionProbability dimension * limit) := by
    calc
      (1 + hammingRetentionProbability dimension) ^ W.card ≤
          (Real.exp (hammingRetentionProbability dimension)) ^ W.card := by gcongr
      _ = Real.exp ((W.card : ℝ) * hammingRetentionProbability dimension) := by
        rw [Real.exp_nat_mul]
      _ ≤ Real.exp (hammingRetentionProbability dimension * limit) := by
        apply Real.exp_le_exp.mpr
        have hcard : (W.card : ℝ) ≤ limit := by exact_mod_cast hlimit
        nlinarith
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  apply (le_div_iff₀ (by positivity)).mpr
  exact hmarkov.trans hmoment

end

end Erdos566.Retuned

namespace Erdos566.Spectrum

noncomputable section

theorem eventually_polynomial_le_exp (constant : ℝ) (hconstant : 0 ≤ constant)
    (power : ℕ) (rate : ℝ) (hrate : 0 < rate) :
    ∀ᶠ m : ℕ in Filter.atTop,
      constant * ((m : ℝ) + 1) ^ power ≤ Real.exp (rate * m) := by
  have hlimit : Filter.Tendsto
      (fun m : ℕ => Real.exp (rate * m) / (m : ℝ) ^ power)
      Filter.atTop Filter.atTop := by
    have h := (tendsto_exp_mul_div_rpow_atTop (power : ℝ) rate hrate).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  have hlarge := (Filter.tendsto_atTop.1 hlimit) (constant * (2 : ℝ) ^ power)
  filter_upwards [hlarge, Filter.eventually_ge_atTop 1] with m hm hmone
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hmone
  have hmpos : (0 : ℝ) < m := by linarith
  have hscaled := (le_div_iff₀ (pow_pos hmpos power)).mp hm
  have hpower : ((m : ℝ) + 1) ^ power ≤ (2 * (m : ℝ)) ^ power := by
    gcongr
    linarith
  calc
    constant * ((m : ℝ) + 1) ^ power ≤ constant * (2 * (m : ℝ)) ^ power :=
      mul_le_mul_of_nonneg_left hpower hconstant
    _ = constant * (2 : ℝ) ^ power * (m : ℝ) ^ power := by rw [mul_pow]; ring
    _ ≤ Real.exp (rate * m) := hscaled

def cliqueSize (m : ℕ) : ℕ := 2 ^ (570 * m)

def fingerprintConstant : ℝ := 3 + 160000 * Real.log 2

theorem fingerprintBound_nonnegative (m : ℕ) (hm : 0 < m) : 0 ≤ fingerprintBound m := by
  unfold fingerprintBound
  have hQ : (1 : ℝ) ≤ 2 ^ dimension m := one_le_pow₀ (by norm_num)
  have hlog := Real.log_nonneg hQ
  exact add_nonneg (by norm_num) (div_nonneg hlog (degreeRate_pos m hm).le)

theorem fingerprintBound_upper (m : ℕ) (hm : 0 < m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000)) :
    fingerprintBound m ≤ 1 + 160000 * Real.log 2 * m * (2 : ℝ) ^ (568 * m) := by
  have hmass := ballMass_clean_lower m hm hpoly
  have hden : (0 : ℝ) < (2 : ℝ) ^ (39432 * m) := by positivity
  have hmassPower : (2 : ℝ) ^ (39432 * m) ≤ ballMass m := by
    convert hmass using 1
    have hexponent : (4929 : ℝ) / 5000 * dimension m * Real.log 2 =
        ((39432 * m : ℕ) : ℝ) * Real.log 2 := by
      norm_num [dimension]
      ring
    rw [hexponent, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hmasspos := ballMass_pos m hm
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ dimension m := by positivity
  have hQge : (1 : ℝ) ≤ (2 : ℝ) ^ dimension m := one_le_pow₀ (by norm_num)
  have hlog := Real.log_nonneg hQge
  have hsplit : (2 : ℝ) ^ dimension m = (2 : ℝ) ^ (39432 * m) * (2 : ℝ) ^ (568 * m) := by
    rw [← pow_add]
    congr 1
    unfold dimension
    omega
  calc
    fingerprintBound m = 1 + (4 * (2 : ℝ) ^ dimension m * Real.log ((2 : ℝ) ^ dimension m)) /
        ballMass m := by
      unfold fingerprintBound degreeRate
      field_simp
    _ ≤ 1 + (4 * (2 : ℝ) ^ dimension m * Real.log ((2 : ℝ) ^ dimension m)) /
        (2 : ℝ) ^ (39432 * m) := by
      gcongr
    _ = 1 + 160000 * Real.log 2 * m * (2 : ℝ) ^ (568 * m) := by
      rw [Real.log_pow, hsplit]
      norm_num [dimension]
      field_simp
      ring

def countingConstant : ℝ := fingerprintConstant * (1 + 40000 * Real.log 2)

theorem fingerprintConstant_pos : 0 < fingerprintConstant := by
  unfold fingerprintConstant
  positivity

theorem countingConstant_pos : 0 < countingConstant := by
  unfold countingConstant
  exact mul_pos fingerprintConstant_pos (by positivity)

theorem fingerprintLimit_upper (m : ℕ) (hm : 0 < m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000)) :
    (fingerprintLimit m : ℝ) + 1 ≤
      fingerprintConstant * ((m : ℝ) + 1) * (2 : ℝ) ^ (568 * m) := by
  have hceil := Nat.ceil_lt_add_one (fingerprintBound_nonnegative m hm)
  have hbound := fingerprintBound_upper m hm hpoly
  have hpower : (1 : ℝ) ≤ 2 ^ (568 * m) := one_le_pow₀ (by norm_num)
  have hmzero : (0 : ℝ) ≤ m := by positivity
  have hproduct : 1 ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (568 * m) := by
    nlinarith [mul_nonneg hmzero (sub_nonneg.mpr hpower)]
  have hpositive : 0 ≤ (160000 * Real.log 2) * (2 : ℝ) ^ (568 * m) := by positivity
  change (fingerprintLimit m : ℝ) < fingerprintBound m + 1 at hceil
  unfold fingerprintConstant
  nlinarith

theorem fingerprint_exponent_upper (m : ℕ) (hm : 0 < m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000)) :
    (fingerprintLimit m : ℝ) * (1 + (dimension m : ℝ) * Real.log 2) ≤
      countingConstant * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (568 * m) := by
  have hconstant := fingerprintConstant_pos
  have hlimit := fingerprintLimit_upper m hm hpoly
  have hL : (fingerprintLimit m : ℝ) ≤
      fingerprintConstant * ((m : ℝ) + 1) * (2 : ℝ) ^ (568 * m) := by linarith
  have hcoefficient : 1 + (dimension m : ℝ) * Real.log 2 ≤
      (1 + 40000 * Real.log 2) * ((m : ℝ) + 1) := by
    norm_num [dimension]
    nlinarith [Erdos566.log_two_pos]
  calc
    (fingerprintLimit m : ℝ) * (1 + (dimension m : ℝ) * Real.log 2) ≤
        (fingerprintConstant * ((m : ℝ) + 1) * (2 : ℝ) ^ (568 * m)) *
          ((1 + 40000 * Real.log 2) * ((m : ℝ) + 1)) := by
      exact mul_le_mul hL hcoefficient (by positivity) (by positivity)
    _ = countingConstant * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (568 * m) := by
      unfold countingConstant
      ring

theorem fingerprint_count_bound (m : ℕ) :
    ((Containers.candidateFingerprints
        (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)).card : ℝ) ≤
      Real.exp ((fingerprintLimit m : ℝ) * (1 + (dimension m : ℝ) * Real.log 2)) := by
  have hcount := Containers.candidateFingerprints_card_le
    (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)
  have hcountR :
      ((Containers.candidateFingerprints
          (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)).card : ℝ) ≤
        ((fingerprintLimit m : ℝ) + 1) * ((2 : ℝ) ^ dimension m) ^ fingerprintLimit m := by
    exact_mod_cast (by simpa [CubeFourier.Word] using hcount)
  have hfirst : (fingerprintLimit m : ℝ) + 1 ≤ Real.exp (fingerprintLimit m) :=
    Real.add_one_le_exp _
  have hpower : ((2 : ℝ) ^ dimension m) ^ fingerprintLimit m =
      Real.exp ((fingerprintLimit m : ℝ) * (dimension m : ℝ) * Real.log 2) := by
    rw [cubeOrder_as_exp, ← Real.exp_nat_mul]
    congr 1
    ring
  calc
    ((Containers.candidateFingerprints
        (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)).card : ℝ) ≤
        ((fingerprintLimit m : ℝ) + 1) * ((2 : ℝ) ^ dimension m) ^ fingerprintLimit m := hcountR
    _ ≤ Real.exp (fingerprintLimit m) * ((2 : ℝ) ^ dimension m) ^ fingerprintLimit m :=
      mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = Real.exp ((fingerprintLimit m : ℝ) * (1 + (dimension m : ℝ) * Real.log 2)) := by
      rw [hpower, ← Real.exp_add]
      congr 1
      ring

theorem eventually_fingerprint_small :
    ∀ᶠ m : ℕ in Filter.atTop,
      (fingerprintLimit m : ℝ) ≤ (cliqueSize m : ℝ) / 2 ∧
      ((Containers.candidateFingerprints
        (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)).card : ℝ) ≤
        Real.exp ((cliqueSize m : ℝ) * Real.log 2 / 8) := by
  have hconstant : 0 ≤ 8 * countingConstant / Real.log 2 := by
    have hpositive := countingConstant_pos
    positivity
  have hpoly := eventually_polynomial_le_exp (8 * countingConstant / Real.log 2) hconstant 2
    (2 * Real.log 2) (by positivity)
  filter_upwards [hpoly, eventually_dimension_le_exp, Filter.eventually_gt_atTop 0]
    with m hsmall hdim hm
  have hexp : Real.exp (2 * Real.log 2 * m) = (2 : ℝ) ^ (2 * m) := by
    have hid : 2 * Real.log 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
    rw [hid, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp] at hsmall
  have hscaled : countingConstant * ((m : ℝ) + 1) ^ 2 ≤
      Real.log 2 / 8 * (2 : ℝ) ^ (2 * m) := by
    have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ Real.log 2 / 8 by positivity)
    field_simp [Erdos566.log_two_pos.ne'] at h
    nlinarith
  have hwithPower := mul_le_mul_of_nonneg_right hscaled (show 0 ≤ (2 : ℝ) ^ (568 * m) by positivity)
  have hpowers : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (568 * m) = (cliqueSize m : ℝ) := by
    rw [← pow_add]
    unfold cliqueSize
    push_cast
    congr 1
    omega
  have htotal : countingConstant * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (568 * m) ≤
      (cliqueSize m : ℝ) * Real.log 2 / 8 := by
    rw [mul_assoc (Real.log 2 / 8), hpowers] at hwithPower
    nlinarith
  have hbound := (fingerprint_exponent_upper m hm hdim).trans htotal
  constructor
  · have hfactor : (fingerprintLimit m : ℝ) ≤
        (fingerprintLimit m : ℝ) * (1 + (dimension m : ℝ) * Real.log 2) := by
      nlinarith [mul_nonneg (show 0 ≤ (fingerprintLimit m : ℝ) by positivity)
        (show 0 ≤ (dimension m : ℝ) * Real.log 2 by positivity)]
    have hlogtwo := Erdos566.log_two_bounds.2
    have hb : (0 : ℝ) ≤ cliqueSize m := by positivity
    have htarget : (cliqueSize m : ℝ) * Real.log 2 / 8 ≤ (cliqueSize m : ℝ) / 2 := by
      nlinarith [mul_nonneg hb (show 0 ≤ 4 - Real.log 2 by linarith)]
    exact hfactor.trans (hbound.trans htarget)
  · exact (fingerprint_count_bound m).trans (Real.exp_le_exp.mpr hbound)

theorem sampled_container_mean (m : ℕ) :
    Retuned.hammingRetentionProbability (dimension m) * containerThreshold m =
      (2 : ℝ) ^ (544 * m) := by
  have hpower : (2 : ℝ) ^ (544 * m) =
      Real.exp (((544 * m : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [containerThreshold_as_exp, hpower]
  unfold Retuned.hammingRetentionProbability
  rw [← Real.exp_add]
  congr 1
  norm_num [dimension, Erdos566.beta]
  ring

theorem sampled_container_mean_small (m : ℕ) (hm : 0 < m) :
    Retuned.hammingRetentionProbability (dimension m) * containerThreshold m ≤
      (cliqueSize m : ℝ) * Real.log 2 / 8 := by
  have hpower : (16 : ℝ) ≤ (2 : ℝ) ^ (26 * m) := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) (show 4 ≤ 26 * m by omega)
    norm_num only [Nat.reducePow] at h
    exact_mod_cast h
  have hsplit : (2 : ℝ) ^ (544 * m) * (2 : ℝ) ^ (26 * m) = (cliqueSize m : ℝ) := by
    rw [← pow_add]
    unfold cliqueSize
    push_cast
    congr 1
    omega
  have hraw := mul_le_mul_of_nonneg_left hpower (show 0 ≤ (2 : ℝ) ^ (544 * m) by positivity)
  rw [hsplit] at hraw
  rw [sampled_container_mean]
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Erdos566.log_two_bounds.1]
  have hnonnegative : 0 ≤ (cliqueSize m : ℝ) := by positivity
  nlinarith [mul_nonneg hnonnegative (sub_nonneg.mpr hlog)]

theorem clique_tail_tendsto_zero :
    Filter.Tendsto (fun m : ℕ => Real.exp (-(cliqueSize m : ℝ) * Real.log 2 / 4))
      Filter.atTop (nhds 0) := by
  let ratio := Real.exp (-Real.log 2 / 4)
  have hratio_nonnegative : 0 ≤ ratio := (Real.exp_pos _).le
  have hratio_lt : ratio < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith [Erdos566.log_two_pos]
  have hgeometric := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonnegative hratio_lt
  have hpoint (m : ℕ) : Real.exp (-(cliqueSize m : ℝ) * Real.log 2 / 4) ≤ ratio ^ m := by
    have hm : m ≤ cliqueSize m := by
      exact (Nat.le_of_lt (show m < 2 ^ m from Nat.lt_two_pow_self)).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmR : (m : ℝ) ≤ cliqueSize m := by exact_mod_cast hm
    dsimp [ratio]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hmR Erdos566.log_two_pos.le]
  exact squeeze_zero (fun _ => (Real.exp_pos _).le) hpoint hgeometric

end

end Erdos566.Spectrum

open Finset MeasureTheory

namespace Erdos566.Spectrum

noncomputable section

def blueFailure (m : ℕ) (side : Bool) :
    Set (Set (Bool × CubeFourier.Word (dimension m))) :=
  ⋃ F ∈ Containers.candidateFingerprints (fingerprintLimit m),
    {retained | cliqueSize m - fingerprintLimit m ≤
      (Retuned.retainedWords side (cubeContainer m F) retained).card}

theorem large_independent_mem_blueFailure (m : ℕ) (hm : 1000 ≤ m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (side : Bool) (retained : Set (Bool × CubeFourier.Word (dimension m)))
    (I : Finset (CubeFourier.Word (dimension m)))
    (hI : Containers.Independent (Retuned.ballGraph (dimension m) (radius m)) I)
    (hsize : cliqueSize m ≤ I.card)
    (hretained : ∀ x ∈ I, (side, x) ∈ retained) : retained ∈ blueFailure m side := by
  classical
  obtain ⟨F, hF, hFI, hcover⟩ := independent_container_cover m hm hpoly I hI
  have hlimit : F.card ≤ fingerprintLimit m := (Finset.mem_filter.mp hF).2
  have hsubset : I ⊆ F ∪ Retuned.retainedWords side (cubeContainer m F) retained := by
    intro x hx
    rcases Finset.mem_union.mp (hcover hx) with hxF | hxC
    · exact Finset.mem_union_left _ hxF
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxC, hretained x hx⟩)
  have hcard := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
  apply Set.mem_iUnion.mpr
  refine ⟨F, Set.mem_iUnion.mpr ⟨hF, ?_⟩⟩
  change cliqueSize m - fingerprintLimit m ≤
    (Retuned.retainedWords side (cubeContainer m F) retained).card
  omega

theorem blueFailure_probability_bound (m : ℕ) (side : Bool) :
    (Retuned.hammingRetentionMeasure (dimension m)).real (blueFailure m side) ≤
      ((Containers.candidateFingerprints
        (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)).card : ℝ) *
        Real.exp (Retuned.hammingRetentionProbability (dimension m) * containerThreshold m -
          ((cliqueSize m - fingerprintLimit m : ℕ) : ℝ) * Real.log 2) := by
  classical
  let candidates := Containers.candidateFingerprints
    (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)
  let events := fun F : Finset (CubeFourier.Word (dimension m)) =>
    {retained : Set (Bool × CubeFourier.Word (dimension m)) |
      cliqueSize m - fingerprintLimit m ≤
        (Retuned.retainedWords side (cubeContainer m F) retained).card}
  calc
    (Retuned.hammingRetentionMeasure (dimension m)).real (blueFailure m side) ≤
        ∑ F ∈ candidates, (Retuned.hammingRetentionMeasure (dimension m)).real (events F) :=
      MeasureTheory.measureReal_biUnion_finset_le candidates events
    _ ≤ ∑ _F ∈ candidates,
        Real.exp (Retuned.hammingRetentionProbability (dimension m) * containerThreshold m -
          ((cliqueSize m - fingerprintLimit m : ℕ) : ℝ) * Real.log 2) := by
      apply Finset.sum_le_sum
      intro F hF
      exact Retuned.retainedWords_tail side (cubeContainer m F) (containerThreshold m)
        (cliqueSize m - fingerprintLimit m) (cubeContainer_small m F).le
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; rfl

theorem eventually_blueFailure_small :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ side : Bool,
      (Retuned.hammingRetentionMeasure (dimension m)).real (blueFailure m side) ≤
        Real.exp (-(cliqueSize m : ℝ) * Real.log 2 / 4) := by
  filter_upwards [eventually_fingerprint_small, Filter.eventually_ge_atTop 1000] with m hsmall hm
  intro side
  have hmpos : 0 < m := by omega
  have hlimit : fingerprintLimit m ≤ cliqueSize m := by
    have hnonnegative : (0 : ℝ) ≤ cliqueSize m := by positivity
    exact_mod_cast (show (fingerprintLimit m : ℝ) ≤ cliqueSize m by linarith [hsmall.1])
  have hr : (cliqueSize m : ℝ) / 2 ≤ ((cliqueSize m - fingerprintLimit m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlimit]
    linarith [hsmall.1]
  have hmean := sampled_container_mean_small m hmpos
  calc
    (Retuned.hammingRetentionMeasure (dimension m)).real (blueFailure m side) ≤
        ((Containers.candidateFingerprints
          (V := CubeFourier.Word (dimension m)) (fingerprintLimit m)).card : ℝ) *
          Real.exp (Retuned.hammingRetentionProbability (dimension m) * containerThreshold m -
            ((cliqueSize m - fingerprintLimit m : ℕ) : ℝ) * Real.log 2) :=
      blueFailure_probability_bound m side
    _ ≤ Real.exp ((cliqueSize m : ℝ) * Real.log 2 / 8) *
        Real.exp (Retuned.hammingRetentionProbability (dimension m) * containerThreshold m -
          ((cliqueSize m - fingerprintLimit m : ℕ) : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hsmall.2 (Real.exp_pos _).le
    _ ≤ Real.exp (-(cliqueSize m : ℝ) * Real.log 2 / 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hr Erdos566.log_two_pos.le]

end

end Erdos566.Spectrum

open Finset MeasureTheory

namespace Erdos566.Spectrum

noncomputable section

def sizeFailure (m : ℕ) : Set (Set (Bool × CubeFourier.Word (dimension m))) :=
  {retained | Retuned.hammingRetainedVertexCount (dimension m) retained <
    Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2}

def totalFailure (m : ℕ) : Set (Set (Bool × CubeFourier.Word (dimension m))) :=
  Retuned.redFailure (dimension m) ∪ sizeFailure m ∪ blueFailure m false ∪ blueFailure m true

theorem dimension_tendsto_atTop : Filter.Tendsto dimension Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro bound
  filter_upwards [Filter.eventually_ge_atTop bound] with m hm
  unfold dimension
  omega

theorem sizeFailure_probability_bound (m : ℕ) :
    (Retuned.hammingRetentionMeasure (dimension m)).real (sizeFailure m) ≤
      4 / Retuned.hammingExpectedRetainedVertexCount (dimension m) := by
  letI : IsProbabilityMeasure (Retuned.hammingRetentionMeasure (dimension m)) :=
    Retuned.hammingRetentionMeasure_isProbability (dimension m)
  have hmean := Retuned.hammingExpectedRetainedVertexCount_pos (dimension m)
  have hchebyshev := Retuned.hammingRetainedVertexCount_deviation_probability_le
    (dimension m) (Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2) (by positivity)
  have hsubset : sizeFailure m ⊆
      {retained : Set (Bool × CubeFourier.Word (dimension m)) |
        Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 ≤
          |Retuned.hammingRetainedVertexCount (dimension m) retained -
            Retuned.hammingExpectedRetainedVertexCount (dimension m)|} := by
    intro retained hretained
    have hnegative := neg_le_abs
      (Retuned.hammingRetainedVertexCount (dimension m) retained -
        Retuned.hammingExpectedRetainedVertexCount (dimension m))
    change Retuned.hammingRetainedVertexCount (dimension m) retained <
      Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 at hretained
    change Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 ≤ _
    linarith
  calc
    (Retuned.hammingRetentionMeasure (dimension m)).real (sizeFailure m) ≤
        (Retuned.hammingRetentionMeasure (dimension m)).real
          {retained | Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 ≤
            |Retuned.hammingRetainedVertexCount (dimension m) retained -
              Retuned.hammingExpectedRetainedVertexCount (dimension m)|} :=
      MeasureTheory.measureReal_mono hsubset
    _ ≤ Retuned.hammingExpectedRetainedVertexCount (dimension m) /
        (Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2) ^ 2 := hchebyshev
    _ = 4 / Retuned.hammingExpectedRetainedVertexCount (dimension m) := by
      field_simp
      ring

theorem sizeFailure_bound_tendsto_zero :
    Filter.Tendsto (fun m : ℕ => 4 / Retuned.hammingExpectedRetainedVertexCount (dimension m))
      Filter.atTop (nhds 0) := by
  have h := Retuned.hammingExpectedRetainedVertexCount_inv_tendsto_zero.comp dimension_tendsto_atTop
  have hscaled := h.const_mul 4
  convert hscaled using 1
  · funext m
    simp only [Function.comp_apply]
    ring
  · norm_num

theorem redFailure_bound_tendsto_zero :
    Filter.Tendsto (fun m : ℕ => ((2 * Erdos566.layerDepth : ℕ) : ℝ) *
        Real.exp (-(dimension m : ℝ) * Real.log 2)) Filter.atTop (nhds 0) := by
  exact (Retuned.pairLayerExclusionProbability_tendsto_zero Erdos566.layerDepth).comp
    dimension_tendsto_atTop

theorem eventually_totalFailure_lt_one :
    ∀ᶠ m : ℕ in Filter.atTop,
      (Retuned.hammingRetentionMeasure (dimension m)).real (totalFailure m) < 1 := by
  have hquarter : ∀ᶠ x : ℝ in nhds 0, x < 1 / 4 :=
    eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)
  have hred := redFailure_bound_tendsto_zero.eventually hquarter
  have hsize := sizeFailure_bound_tendsto_zero.eventually hquarter
  have hblue := (clique_tail_tendsto_zero.const_mul 2).eventually (by simpa using hquarter)
  filter_upwards [hred, hsize, hblue, eventually_blueFailure_small,
    Filter.eventually_ge_atTop 1000] with m hr hs hb hblueBound hm
  let μ := Retuned.hammingRetentionMeasure (dimension m)
  letI : IsProbabilityMeasure μ := Retuned.hammingRetentionMeasure_isProbability (dimension m)
  have hmpos : 0 < m := by omega
  have hdimpos : 0 < dimension m := by unfold dimension; omega
  have hredBound := Retuned.redFailure_probability_bound (dimension m) hdimpos
  have hsizeBound := sizeFailure_probability_bound m
  have hzero := hblueBound false
  have hone := hblueBound true
  have hunion : μ.real (totalFailure m) ≤
      μ.real (Retuned.redFailure (dimension m)) + μ.real (sizeFailure m) +
        μ.real (blueFailure m false) + μ.real (blueFailure m true) := by
    unfold totalFailure
    calc
      μ.real (Retuned.redFailure (dimension m) ∪ sizeFailure m ∪
        blueFailure m false ∪ blueFailure m true) ≤
          μ.real (Retuned.redFailure (dimension m) ∪ sizeFailure m ∪ blueFailure m false) +
            μ.real (blueFailure m true) := MeasureTheory.measureReal_union_le _ _
      _ ≤ (μ.real (Retuned.redFailure (dimension m) ∪ sizeFailure m) +
          μ.real (blueFailure m false)) + μ.real (blueFailure m true) := by
        gcongr
        exact MeasureTheory.measureReal_union_le _ _
      _ ≤ _ := by
        gcongr
        exact MeasureTheory.measureReal_union_le _ _
  change (Retuned.hammingRetentionMeasure (dimension m)).real (totalFailure m) < 1
  change (Retuned.hammingRetentionMeasure (dimension m)).real (totalFailure m) ≤ _ at hunion
  dsimp [μ] at hunion
  norm_num only [mul_zero] at hb
  linarith

theorem eventually_exists_good_retention :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ retained : Set (Bool × CubeFourier.Word (dimension m)),
      retained ∉ Retuned.redFailure (dimension m) ∧ retained ∉ sizeFailure m ∧
        retained ∉ blueFailure m false ∧ retained ∉ blueFailure m true := by
  filter_upwards [eventually_totalFailure_lt_one] with m hm
  obtain ⟨retained, hretained⟩ := Retuned.exists_hammingRetention_outside_event
    (dimension m) (totalFailure m) hm
  refine ⟨retained, ?_⟩
  simpa only [totalFailure, Set.mem_union, not_or, and_assoc] using hretained

end

end Erdos566.Spectrum

open Finset

namespace Erdos566.Spectrum

noncomputable section

def sideSet (m : ℕ) (side : Bool)
    (retained : Set (Bool × CubeFourier.Word (dimension m))) :
    Finset (CubeFourier.Word (dimension m)) :=
  Retuned.retainedWords side Finset.univ retained

theorem mem_sideSet (m : ℕ) (side : Bool)
    (retained : Set (Bool × CubeFourier.Word (dimension m)))
    (word : CubeFourier.Word (dimension m)) :
    word ∈ sideSet m side retained ↔ (side, word) ∈ retained := by
  classical
  simp [sideSet, Retuned.retainedWords]

theorem sideSet_coe (m : ℕ) (side : Bool)
    (retained : Set (Bool × CubeFourier.Word (dimension m))) :
    (sideSet m side retained : Set (CubeFourier.Word (dimension m))) =
      {word | (side, word) ∈ retained} := by
  ext word
  exact mem_sideSet m side retained word

theorem retained_count_sides (m : ℕ)
    (retained : Set (Bool × CubeFourier.Word (dimension m))) :
    Retuned.hammingRetainedVertexCount (dimension m) retained =
      (sideSet m false retained).card + ((sideSet m true retained).card : ℝ) := by
  classical
  have hside (side : Bool) :
      (∑ word : CubeFourier.Word (dimension m), if (side, word) ∈ retained then (1 : ℝ) else 0) =
        ((sideSet m side retained).card : ℝ) := by
    unfold sideSet Retuned.retainedWords
    rw [← Finset.sum_filter]
    simp
  calc
    Retuned.hammingRetainedVertexCount (dimension m) retained =
        (∑ word : CubeFourier.Word (dimension m), if (false, word) ∈ retained then (1 : ℝ) else 0) +
        (∑ word : CubeFourier.Word (dimension m),
          if (true, word) ∈ retained then (1 : ℝ) else 0) := by
      unfold Retuned.hammingRetainedVertexCount
      rw [Fintype.sum_prod_type]
      rw [Fintype.univ_bool, Finset.sum_pair (by decide : (true : Bool) ≠ false)]
      ring
    _ = _ := by rw [hside false, hside true]

theorem half_expected_count (m : ℕ) :
    Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 =
      ((2 ^ (1144 * m) : ℕ) : ℝ) := by
  rw [Retuned.hammingExpectedRetainedVertexCount_eq]
  rw [show 2 * Retuned.hammingRetentionProbability (dimension m) *
      ((2 ^ dimension m : ℕ) : ℝ) / 2 =
      Retuned.hammingRetentionProbability (dimension m) * ((2 ^ dimension m : ℕ) : ℝ) by ring,
    Retuned.hammingRetentionProbability_mul_wordCount_eq_exp]
  have hpower := power_two_as_exp (1144 * m)
  rw [hpower]
  congr 1
  norm_num [dimension, Erdos566.beta]
  ring

theorem exists_large_side (m : ℕ)
    (retained : Set (Bool × CubeFourier.Word (dimension m)))
    (hsize : retained ∉ sizeFailure m) :
    ∃ side : Bool, 2 ^ (1144 * m) ≤ 2 * (sideSet m side retained).card := by
  have htotal : ((2 ^ (1144 * m) : ℕ) : ℝ) ≤
      (sideSet m false retained).card + ((sideSet m true retained).card : ℝ) := by
    change ¬ Retuned.hammingRetainedVertexCount (dimension m) retained <
      Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 at hsize
    have h := le_of_not_gt hsize
    change Retuned.hammingExpectedRetainedVertexCount (dimension m) / 2 ≤
      Retuned.hammingRetainedVertexCount (dimension m) retained at h
    rw [half_expected_count, retained_count_sides] at h
    exact h
  by_cases hfalse : 2 ^ (1144 * m) ≤ 2 * (sideSet m false retained).card
  · exact ⟨false, hfalse⟩
  · refine ⟨true, ?_⟩
    have hfalseR : 2 * ((sideSet m false retained).card : ℝ) < ((2 ^ (1144 * m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_not_ge hfalse
    have htrueR : ((2 ^ (1144 * m) : ℕ) : ℝ) ≤ 2 * ((sideSet m true retained).card : ℝ) := by
      linarith
    exact_mod_cast htrueR

theorem radius_eq_cutoff (m : ℕ) : radius m = Erdos566.cubeCutoff (dimension m) := by
  simpa [radius, dimension] using (Erdos566.cubeCutoff_multiple m).symm

theorem ballGraph_eq_cubeGraph (m : ℕ) :
    Retuned.ballGraph (dimension m) (radius m) = Erdos566.cubeGraph (dimension m) := by
  unfold Retuned.ballGraph Erdos566.cubeGraph
  rw [radius_eq_cutoff]

theorem side_red_free (m : ℕ) (hm : 0 < m) (side : Bool)
    (retained : Set (Bool × CubeFourier.Word (dimension m)))
    (hred : retained ∉ Retuned.redFailure (dimension m)) :
    Erdos566.counterexampleGraph.Free
      ((Erdos566.cubeGraph (dimension m)).induce (sideSet m side retained : Set _)) := by
  have hdim : 0 < dimension m := by unfold dimension; omega
  have hfree := Retuned.both_sides_free_outside_redFailure (dimension m) hdim retained hred side
  change Erdos566.counterexampleGraph.Free
    ((Retuned.ballGraph (dimension m) (Erdos566.cubeCutoff (dimension m))).induce
      {word | (side, word) ∈ retained}) at hfree
  rw [← radius_eq_cutoff, ballGraph_eq_cubeGraph, ← sideSet_coe m side retained] at hfree
  exact hfree

theorem side_blue_free (m : ℕ) (hm : 1000 ≤ m)
    (hpoly : (dimension m : ℝ) + 1 ≤ Real.exp ((dimension m : ℝ) * Real.log 2 / 100000))
    (side : Bool) (retained : Set (Bool × CubeFourier.Word (dimension m)))
    (hblue : retained ∉ blueFailure m side) :
    (⊤ : SimpleGraph (Fin (cliqueSize m))).Free
      (((Erdos566.cubeGraph (dimension m)).induce (sideSet m side retained : Set _))ᶜ) := by
  classical
  rw [← ballGraph_eq_cubeGraph]
  intro hcontained
  obtain ⟨copy⟩ := hcontained
  let image : Fin (cliqueSize m) → CubeFourier.Word (dimension m) := fun v => (copy v).val
  let I : Finset (CubeFourier.Word (dimension m)) := Finset.univ.image image
  have hinjective : Function.Injective image := by
    intro v w heq
    exact copy.injective (Subtype.ext heq)
  have hsize : I.card = cliqueSize m := by
    rw [Finset.card_image_of_injective _ hinjective]
    simp
  have hretained : ∀ x ∈ I, (side, x) ∈ retained := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_sideSet m side retained (image v)).mp (copy v).property
  have hindependent : Containers.Independent (Retuned.ballGraph (dimension m) (radius m)) I := by
    intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    by_cases heq : v = w
    · subst w
      simp
    · have hadj : (⊤ : SimpleGraph (Fin (cliqueSize m))).Adj v w := by simpa using heq
      have hcomplement := copy.toHom.map_rel hadj
      exact hcomplement.2
  apply hblue
  exact large_independent_mem_blueFailure m hm hpoly side retained I hindependent hsize.ge hretained

theorem sampled_cube_statement : Erdos566.SampledCubeStatement := by
  have hevent : ∀ᶠ m : ℕ in Filter.atTop,
      ∃ S : Finset (Erdos566.Cube (dimension m)),
        2 ^ (1144 * m) ≤ 2 * S.card ∧
        Erdos566.counterexampleGraph.Free ((Erdos566.cubeGraph (dimension m)).induce (S : Set _)) ∧
        (⊤ : SimpleGraph (Fin (cliqueSize m))).Free
          (((Erdos566.cubeGraph (dimension m)).induce (S : Set _))ᶜ) := by
    filter_upwards [eventually_exists_good_retention, eventually_dimension_le_exp,
      Filter.eventually_ge_atTop 1000] with m hexists hpoly hm
    obtain ⟨retained, hred, hsize, hfalse, htrue⟩ := hexists
    obtain ⟨side, hcard⟩ := exists_large_side m retained hsize
    refine ⟨sideSet m side retained, hcard, side_red_free m (by omega) side retained hred, ?_⟩
    apply side_blue_free m hm hpoly side retained
    cases side
    · exact hfalse
    · exact htrue
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨m₀, ?_⟩
  intro m hm
  obtain ⟨S, hcard, hred, hblue⟩ := hm₀ m hm
  exact ⟨S, hcard, hred, hblue⟩

end

end Erdos566.Spectrum

namespace Erdos566

theorem original_statement_false : ¬OriginalStatement :=
  not_original_of_sampled_cube Spectrum.sampled_cube_statement

end Erdos566
