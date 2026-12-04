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

/-!
# Three-place Subspace Theorem, One-Form Rigidity, and Irrationality for Erdős 1062

This file formalizes Section 7 of Kruer–Kohlmeyer:
- Statement of the three-place rational Subspace Theorem (`ThreePlaceSubspaceHypothesis`,
  Theorem 7.1), together with verified Step (1) (lattice model) and Step (5)
  (product-formula lower bound for nonzero integers).
- Proof of Theorem 7.3 (One-form covering) from `ThreePlaceSubspaceHypothesis`.
- Proof of Proposition 7.4 (Rigidity of small linear forms in `{2, 3}`-units)
  from Theorem 7.3.
- Proof of the closing deduction (Theorem 1.3): Corollary 6.5 + Proposition 7.4
  implies `Irrational c`.
-/


@[expose] public section

namespace Erdos1062

open scoped BigOperators

/-- A positive `{2, 3}`-unit is a rational of the form `2^a * 3^b` with `a, b : ℤ`. -/
def IsTwoThreeUnit (u : ℚ) : Prop :=
  ∃ a b : ℤ, u = (2 : ℚ) ^ a * (3 : ℚ) ^ b

/-- A `{2, 3}`-integer is an element of `ℤ[1/6]`, i.e. `a / (2^b * 3^c)`. -/
def IsTwoThreeInt (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b c : ℕ, x = (a : ℚ) / ((2 : ℚ) ^ b * (3 : ℚ) ^ c)

/-- A vector `x : Fin n → ℤ` is primitive if `gcd_i |x_i| = 1`. -/
def IsPrimitiveIntVec {n : ℕ} (x : Fin n → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (x i).natAbs) = 1

/-- Multiplicative projective height `H(x)` on `ℚ^n`, defined as `(max_i |y_i|) / (gcd_i |y_i|)`
for any nonzero integer scaling `y` of `x` (and `1` when `x = 0`). -/
noncomputable def ratHeight {n : ℕ} (x : Fin n → ℚ) : ℝ :=
  let D : ℕ := ∏ i : Fin n, (x i).den
  let y : Fin n → ℤ := fun i => (x i * D).num
  let g : ℕ := Finset.univ.gcd (fun i => (y i).natAbs)
  if g = 0 then 1 else ((Finset.univ.sup (fun i => (y i).natAbs) : ℕ) : ℝ) / g

/-- Statement of Theorem 7.1 (three-place rational Subspace Theorem for `v ∈ {∞, 2, 3}`):
for `d ≥ 2`, `A ∈ GL_d(ℚ)`, and `c_v,i` with `c_{2,i}, c_{3,i} ≤ 0` and
`∑_{v,i} c_{v,i} < 0`, all integer solutions `x ∈ ℤ^d` to the system `(13)` for any `q ≥ 0`
lie in a finite union of proper `ℚ`-linear subspaces of `ℚ^d`. -/
def ThreePlaceSubspaceHypothesis : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℚ) (_hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (_hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0),
    ∃ S : Finset (Submodule ℚ (Fin d → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → ∀ (x : Fin d → ℤ),
        (∀ i, |(∑ j, (A i j : ℝ) * (x j : ℝ))| ≤ Real.exp (cInf i * q)) →
        (∀ i, (padicNorm 2 (x i) : ℝ) ≤ Real.exp (c2 i * q)) →
        (∀ i, (padicNorm 3 (x i) : ℝ) ≤ Real.exp (c3 i * q)) →
        ∃ W ∈ S, (fun i => (x i : ℚ)) ∈ W

/-- The three-place product `Φ_{ℓ, k}(x)` from Section 7.1. -/
noncomputable def phiForm {n : ℕ} (a : Fin n → ℚ) (k : Fin n) (x : Fin n → ℚ) : ℝ :=
  |(∑ i, (a i : ℝ) * (x i : ℝ))| *
    (∏ i with i ≠ k, |(x i : ℝ)|) *
    (∏ i, (padicNorm 2 (x i) : ℝ)) *
    (∏ i, (padicNorm 3 (x i) : ℝ))

section ElementaryBounds

private lemma padicNorm_zpow_prime (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicNorm p ((p : ℚ) ^ k) = (p : ℚ) ^ (-k) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpk : (p : ℚ) ^ k ≠ 0 := zpow_ne_zero k hp0
  rw [padicNorm.eq_zpow_of_nonzero hpk, padicValRat.zpow (p : ℚ)]
  simp [padicValRat.self (Fact.out : p.Prime).one_lt]

/-- For a nonzero integer `z`, `|z| * |z|_2 * |z|_3 ≥ 1`. (Step 5 elementary inequality.) -/
theorem int_three_place_prod_ge_one (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  set a : ℕ := padicValNat 2 z.natAbs
  set b : ℕ := padicValNat 3 z.natAbs
  have ha : 2 ^ a ∣ z.natAbs := pow_padicValNat_dvd
  have hb : 3 ^ b ∣ z.natAbs := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  have hab : 2 ^ a * 3 ^ b ∣ z.natAbs := hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hle : (2 ^ a * 3 ^ b : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) hab
  have h2 : (padicNorm 2 (z : ℚ) : ℝ) = (2 : ℝ) ^ (-(a : ℤ)) := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int]
    dsimp [a, padicValInt]
    push_cast; rfl
  have h3 : (padicNorm 3 (z : ℚ) : ℝ) = (3 : ℝ) ^ (-(b : ℤ)) := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int]
    dsimp [b, padicValInt]
    push_cast; rfl
  have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2, h3, hz_abs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
  have hzpow2 : (2 : ℝ) ^ (-(a : ℤ)) = ((2 : ℝ) ^ a)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hzpow3 : (3 : ℝ) ^ (-(b : ℤ)) = ((3 : ℝ) ^ b)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow2, hzpow3, mul_assoc, ← mul_inv, ← div_eq_mul_inv, one_le_div (mul_pos h2pos h3pos)]
  exact hle

/-- For a `{2, 3}`-unit `u = 2^a * 3^b`, `|u| * |u|_2 * |u|_3 = 1`. -/
theorem unit_three_place_prod_eq_one {u : ℚ} (hu : IsTwoThreeUnit u) :
    |(u : ℝ)| * (padicNorm 2 u : ℝ) * (padicNorm 3 u : ℝ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases hu with ⟨a, b, rfl⟩
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have hu_eq : (((2 : ℚ) ^ a * (3 : ℚ) ^ b : ℚ) : ℝ) = (2 : ℝ) ^ a * (3 : ℝ) ^ b := by
    push_cast; rfl
  rw [hu_eq, abs_of_pos hu_pos]
  have h2 : (padicNorm 2 ((2 : ℚ) ^ a * (3 : ℚ) ^ b) : ℝ) = (2 : ℝ) ^ (-a) := by
    rw [padicNorm.mul]
    have h22 : padicNorm 2 ((2 : ℚ) ^ a) = (2 : ℚ) ^ (-a) := by
      simpa using padicNorm_zpow_prime 2 a
    have h32 : padicNorm 2 ((3 : ℚ) ^ b) = 1 := by
      have h0 : (3 : ℚ) ≠ 0 := by norm_num
      rw [padicNorm.eq_zpow_of_nonzero (zpow_ne_zero b h0), padicValRat.zpow (3 : ℚ)]
      have hv : padicValRat 2 (3 : ℚ) = 0 := by
        rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
        exact_mod_cast padicValNat_primes (by decide : 2 ≠ 3)
      simp [hv]
    rw [h22, h32, mul_one]
    push_cast; rfl
  have h3 : (padicNorm 3 ((2 : ℚ) ^ a * (3 : ℚ) ^ b) : ℝ) = (3 : ℝ) ^ (-b) := by
    rw [padicNorm.mul]
    have h33 : padicNorm 3 ((3 : ℚ) ^ b) = (3 : ℚ) ^ (-b) := by
      simpa using padicNorm_zpow_prime 3 b
    have h23 : padicNorm 3 ((2 : ℚ) ^ a) = 1 := by
      have h0 : (2 : ℚ) ≠ 0 := by norm_num
      rw [padicNorm.eq_zpow_of_nonzero (zpow_ne_zero a h0), padicValRat.zpow (2 : ℚ)]
      have hv : padicValRat 3 (2 : ℚ) = 0 := by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
        exact_mod_cast padicValNat_primes (by decide : 3 ≠ 2)
      simp [hv]
    rw [h23, h33, one_mul]
    push_cast; rfl
  rw [h2, h3]
  have h20 : (2 : ℝ) ≠ 0 := by norm_num
  have h30 : (3 : ℝ) ≠ 0 := by norm_num
  calc
    (2 : ℝ) ^ a * (3 : ℝ) ^ b * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b)
        = ((2 : ℝ) ^ a * (2 : ℝ) ^ (-a)) * ((3 : ℝ) ^ b * (3 : ℝ) ^ (-b)) := by ring
    _ = 1 * 1 := by rw [← zpow_add₀ h20, ← zpow_add₀ h30]; simp
    _ = 1 := mul_one 1

end ElementaryBounds

section LatticeModel

/-- Step (1) of Theorem 7.1 (Lattice model): for `c2, c3 ≤ 0` and `q ≥ 0`,
`x : ℤ` satisfies `|x|_2 ≤ exp(c2 * q)` and `|x|_3 ≤ exp(c3 * q)` iff
`2^u * 3^v ∣ x` where `u = ⌈-c2 * q / log 2⌉₊` and `v = ⌈-c3 * q / log 3⌉₊`. -/
theorem lattice_model_div_iff (c2 c3 q : ℝ) (_hc2 : c2 ≤ 0) (_hc3 : c3 ≤ 0) (_hq : 0 ≤ q)
    (x : ℤ) :
    ((padicNorm 2 (x : ℚ) : ℝ) ≤ Real.exp (c2 * q) ∧
      (padicNorm 3 (x : ℚ) : ℝ) ≤ Real.exp (c3 * q)) ↔
    ((2 : ℤ) ^ ⌈-c2 * q / Real.log 2⌉₊ *
      (3 : ℤ) ^ ⌈-c3 * q / Real.log 3⌉₊ ∣ x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set u := ⌈-c2 * q / Real.log 2⌉₊
  set v := ⌈-c3 * q / Real.log 3⌉₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2_iff : (padicNorm 2 (x : ℚ) : ℝ) ≤ Real.exp (c2 * q) ↔ (2 : ℤ) ^ u ∣ x := by
    by_cases hx : x = 0
    · simp [hx, (Real.exp_pos _).le]
    · have hx0 : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
      rw [padicNorm.eq_zpow_of_nonzero hx0, padicValRat.of_int]
      rw [Rat.cast_zpow, Rat.cast_natCast, Nat.cast_ofNat, ← Real.rpow_intCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.exp_le_exp, Int.cast_neg, Int.cast_natCast]
      have h1 : Real.log 2 * -(padicValInt 2 x : ℝ) ≤ c2 * q ↔
          -c2 * q / Real.log 2 ≤ (padicValInt 2 x : ℝ) := by
        rw [div_le_iff₀ hlog2]
        constructor <;> intro h <;> linarith
      rw [h1, ← Nat.ceil_le]
      have hp : (2 : ℤ) ^ u ∣ x ↔ x = 0 ∨ u ≤ padicValInt 2 x := by
        simpa using @padicValInt_dvd_iff 2 _ u x
      rw [hp]
      simp only [hx, false_or]
      rfl
  have h3_iff : (padicNorm 3 (x : ℚ) : ℝ) ≤ Real.exp (c3 * q) ↔ (3 : ℤ) ^ v ∣ x := by
    by_cases hx : x = 0
    · simp [hx, (Real.exp_pos _).le]
    · have hx0 : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
      rw [padicNorm.eq_zpow_of_nonzero hx0, padicValRat.of_int]
      rw [Rat.cast_zpow, Rat.cast_natCast, Nat.cast_ofNat, ← Real.rpow_intCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      rw [Real.exp_le_exp, Int.cast_neg, Int.cast_natCast]
      have h1 : Real.log 3 * -(padicValInt 3 x : ℝ) ≤ c3 * q ↔
          -c3 * q / Real.log 3 ≤ (padicValInt 3 x : ℝ) := by
        rw [div_le_iff₀ hlog3]
        constructor <;> intro h <;> linarith
      rw [h1, ← Nat.ceil_le]
      have hp : (3 : ℤ) ^ v ∣ x ↔ x = 0 ∨ v ≤ padicValInt 3 x := by
        simpa using @padicValInt_dvd_iff 3 _ v x
      rw [hp]
      simp only [hx, false_or]
      rfl
  rw [h2_iff, h3_iff]
  constructor
  · rintro ⟨hd2, hd3⟩
    have hcop : Nat.Coprime (2 ^ u) (3 ^ v) :=
      Nat.Coprime.pow u v (by decide : Nat.Coprime 2 3)
    have h2n : 2 ^ u ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd2)
    have h3n : 3 ^ v ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd3)
    exact_mod_cast Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd h2n h3n)
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩

end LatticeModel

section HeightProperties

private lemma nat_sup_mul_left {n : ℕ} (k : ℕ) (f : Fin n → ℕ) :
    (Finset.univ.sup (fun i => k * f i) : ℕ) = k * (Finset.univ.sup f : ℕ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      exact Nat.mul_le_mul_left k (Finset.le_sup (f := f) (Finset.mem_univ i))
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
      rw [hi]
      exact Finset.le_sup (f := fun i => k * f i) (Finset.mem_univ i)

private lemma nat_gcd_mul_left {n : ℕ} (k : ℕ) (f : Fin n → ℕ) :
    Finset.univ.gcd (fun i => k * f i) = k * Finset.univ.gcd f := by
  apply Nat.dvd_antisymm
  · by_cases hk : k = 0
    · subst hk; simp
    · have hkd : k ∣ Finset.univ.gcd (fun i => k * f i) :=
        Finset.dvd_gcd fun i _ => dvd_mul_right k (f i)
      obtain ⟨m, hm⟩ := hkd
      rw [hm]
      apply Nat.mul_dvd_mul_left k
      refine Finset.dvd_gcd fun i _ => ?_
      have h1 : k * m ∣ k * f i := hm ▸ Finset.gcd_dvd (Finset.mem_univ i)
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hk)).mp h1
  · refine Finset.dvd_gcd fun i _ => ?_
    exact Nat.mul_dvd_mul_left k (Finset.gcd_dvd (Finset.mem_univ i))

private lemma rat_mul_prod_den_eq {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    (((x i * (∏ j, (x j).den : ℕ)).num : ℤ) : ℚ) = (∏ j, (x j).den : ℕ) * x i := by
  set D : ℕ := ∏ j : Fin n, (x j).den
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  have hden0 : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_ne_zero
  have hmul : x i * (D : ℚ) = (((x i).num * (k : ℤ) : ℤ) : ℚ) := by
    dsimp only [D]
    conv_lhs => rw [← (x i).num_div_den, hk]
    push_cast
    field_simp [hden0]
  rw [hmul, Rat.num_intCast, ← hmul]
  ring

private lemma ratHeight_zero {n : ℕ} : ratHeight (0 : Fin n → ℚ) = 1 := by
  dsimp only [ratHeight]
  simp [Finset.gcd_eq_zero_iff]

private lemma ratHeight_eq_of_int_mul {n : ℕ} (x : Fin n → ℚ) (y : Fin n → ℤ)
    (hy : y ≠ 0) (c : ℚ) (hc : c ≠ 0) (hxy : ∀ i, (y i : ℚ) = c * x i) :
    ratHeight x =
      ((Finset.univ.sup (fun i => (y i).natAbs) : ℕ) : ℝ) /
        ((Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) : ℝ) := by
  dsimp only [ratHeight]
  set D : ℕ := ∏ i : Fin n, (x i).den
  set y0 : Fin n → ℤ := fun i => (x i * D).num
  set g0 : ℕ := Finset.univ.gcd (fun i => (y0 i).natAbs)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (x i).den_pos
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hy0_eq : ∀ i, (y0 i : ℚ) = (D : ℚ) * x i := fun i => rat_mul_prod_den_eq x i
  have hy_ne0 : ∃ i0, y i0 ≠ 0 := Function.ne_iff.mp hy
  obtain ⟨i0, hi0⟩ := hy_ne0
  have hx_ne0 : x i0 ≠ 0 := by
    intro hx0
    have h1 := hxy i0
    rw [hx0, mul_zero, Int.cast_eq_zero] at h1
    exact hi0 h1
  have hy0_ne0 : y0 i0 ≠ 0 := by
    intro hy00; apply hx_ne0
    have := hy0_eq i0; rw [hy00, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hD0
  have hg0_pos : 0 < g0 := by
    refine Nat.pos_of_ne_zero fun hg0 => ?_
    have hdiv : g0 ∣ (y0 i0).natAbs := Finset.gcd_dvd (Finset.mem_univ i0)
    rw [hg0, zero_dvd_iff] at hdiv
    exact hy0_ne0 (Int.natAbs_eq_zero.mp hdiv)
  have hg_pos : 0 < Finset.univ.gcd (fun i => (y i).natAbs) := by
    refine Nat.pos_of_ne_zero fun hg => ?_
    have hdiv : Finset.univ.gcd (fun i => (y i).natAbs) ∣ (y i0).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ i0)
    rw [hg, zero_dvd_iff] at hdiv
    exact hi0 (Int.natAbs_eq_zero.mp hdiv)
  rw [ite_eq_right hg0_pos.ne']
  set r : ℚ := c / D
  have hr0 : r ≠ 0 := div_ne_zero hc hD0
  have hr_num0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
  have hr_den0 : r.den ≠ 0 := r.den_ne_zero
  have hrel : ∀ i, (r.den : ℤ) * y i = r.num * y0 i := by
    intro i
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hxy i, hy0_eq i]
    have hmul : (r.den : ℚ) * c = (r.num : ℚ) * D := by
      have hrdef : (r.num : ℚ) / r.den = c / D := r.num_div_den
      field_simp [hD0, (Nat.cast_ne_zero.mpr hr_den0)] at hrdef ⊢
      linarith
    calc
      (r.den : ℚ) * (c * x i) = ((r.den : ℚ) * c) * x i := by ring
      _ = ((r.num : ℚ) * D) * x i := by rw [hmul]
      _ = (r.num : ℚ) * ((D : ℚ) * x i) := by ring
  have hrel_abs : ∀ i, r.den * (y i).natAbs = r.num.natAbs * (y0 i).natAbs := by
    intro i
    have h1 := congrArg Int.natAbs (hrel i)
    simpa [Int.natAbs_mul] using h1
  have hsup_eq : r.den * Finset.univ.sup (fun i => (y i).natAbs) =
      r.num.natAbs * Finset.univ.sup (fun i => (y0 i).natAbs) := by
    rw [← nat_sup_mul_left, ← nat_sup_mul_left]
    exact congrArg Finset.univ.sup (funext hrel_abs)
  have hgcd_eq : r.den * Finset.univ.gcd (fun i => (y i).natAbs) = r.num.natAbs * g0 := by
    rw [← nat_gcd_mul_left, ← nat_gcd_mul_left]
    exact congrArg Finset.univ.gcd (funext hrel_abs)
  have hden_r : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_den0
  have hnum_r : (r.num.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr_num0)
  have hg0_r : (g0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_pos.ne'
  have hg_r : ((Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hg_pos.ne'
  have hsup_r : (r.den : ℝ) * (Finset.univ.sup (fun i => (y i).natAbs) : ℕ) =
      (r.num.natAbs : ℝ) * (Finset.univ.sup (fun i => (y0 i).natAbs) : ℕ) := by
    exact_mod_cast hsup_eq
  have hgcd_r : (r.den : ℝ) * (Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) =
      (r.num.natAbs : ℝ) * g0 := by
    exact_mod_cast hgcd_eq
  change ((Finset.univ.sup (fun i => (y0 i).natAbs) : ℕ) : ℝ) / (g0 : ℝ) =
    ((Finset.univ.sup (fun i => (y i).natAbs) : ℕ) : ℝ) /
      ((Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) : ℝ)
  rw [div_eq_div_iff hg0_r hg_r]
  apply mul_left_cancel₀ hden_r
  apply mul_left_cancel₀ hnum_r
  calc
    _ = ((r.num.natAbs : ℝ) * (Finset.univ.sup (fun i => (y0 i).natAbs) : ℕ)) *
          ((r.den : ℝ) * (Finset.univ.gcd (fun i => (y i).natAbs) : ℕ)) := by ring
    _ = ((r.den : ℝ) * (Finset.univ.sup (fun i => (y i).natAbs) : ℕ)) *
          ((r.num.natAbs : ℝ) * g0) := by rw [← hsup_r, hgcd_r]
    _ = _ := by ring

theorem ratHeight_ge_one {n : ℕ} (x : Fin n → ℚ) : 1 ≤ ratHeight x := by
  dsimp only [ratHeight]
  split_ifs with hg
  · exact le_rfl
  · set y : Fin n → ℤ := fun i => (x i * ∏ j, (x j).den).num
    have hg_pos : 0 < Finset.univ.gcd (fun i => (y i).natAbs) := Nat.pos_of_ne_zero hg
    have hmem : ∃ i, (y i).natAbs ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : Finset.univ.gcd (fun i => (y i).natAbs) = 0 :=
        Finset.gcd_eq_zero_iff.mpr fun i _ => hall i
      exact hg h0
    obtain ⟨i0, hi0⟩ := hmem
    have hle : Finset.univ.gcd (fun i => (y i).natAbs) ≤
        Finset.univ.sup (fun i => (y i).natAbs) := by
      calc Finset.univ.gcd (fun i => (y i).natAbs)
          ≤ (y i0).natAbs :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero hi0)
              (Finset.gcd_dvd (f := fun i => (y i).natAbs) (Finset.mem_univ i0))
        _ ≤ Finset.univ.sup (fun i => (y i).natAbs) :=
            Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i0)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hg_pos), one_mul]
    exact_mod_cast hle

theorem ratHeight_smul {n : ℕ} (c : ℚ) (hc : c ≠ 0) (x : Fin n → ℚ) :
    ratHeight (fun i => c * x i) = ratHeight x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i : Fin n => c * (0 : Fin n → ℚ) i) = 0 := by ext i; simp
    rw [h0]
  · set D : ℕ := ∏ i : Fin n, (x i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (x i).den_pos
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    set y : Fin n → ℤ := fun i => (x i * D).num
    have hy_eq : ∀ i, (y i : ℚ) = (D : ℚ) * x i := fun i => rat_mul_prod_den_eq x i
    have hy0 : y ≠ 0 := by
      intro hyz; apply hx; ext i
      have := hy_eq i; rw [hyz, Pi.zero_apply, Int.cast_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hD0
    have h1 := ratHeight_eq_of_int_mul (fun i => c * x i) y hy0 (D / c) (div_ne_zero hD0 hc)
      (fun i => by rw [hy_eq i]; field_simp [hc])
    have h2 := ratHeight_eq_of_int_mul x y hy0 D hD0 hy_eq
    rw [h1, h2]

theorem ratHeight_of_primitive {n : ℕ} (y : Fin n → ℤ) (hy : IsPrimitiveIntVec y) :
    ratHeight (fun i => (y i : ℚ)) = ((Finset.univ.sup (fun i => (y i).natAbs) : ℕ) : ℝ) := by
  have hy0 : y ≠ 0 := by
    intro hz; subst hz
    have h0 : Finset.univ.gcd (fun i : Fin n => ((0 : Fin n → ℤ) i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun _ _ => rfl
    rw [IsPrimitiveIntVec, h0] at hy
    omega
  rw [ratHeight_eq_of_int_mul _ y hy0 1 one_ne_zero (fun i => by simp)]
  have hgcd : ((Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) : ℝ) = 1 := by
    exact_mod_cast hy
  rw [hgcd, div_one]

theorem ratHeight_subvector_le {m : ℕ} (x : Fin (m + 1) → ℚ) (i0 : Fin (m + 1)) :
    ratHeight (fun j : Fin m => x (i0.succAbove j)) ≤ ratHeight x := by
  by_cases hsub : (fun j : Fin m => x (i0.succAbove j)) = 0
  · rw [hsub, ratHeight_zero]
    exact ratHeight_ge_one x
  · set D : ℕ := ∏ i : Fin (m + 1), (x i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (x i).den_pos
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    set y : Fin (m + 1) → ℤ := fun i => (x i * D).num
    have hy_eq : ∀ i, (y i : ℚ) = (D : ℚ) * x i := fun i => rat_mul_prod_den_eq x i
    set y' : Fin m → ℤ := fun j => y (i0.succAbove j)
    have hy'0 : y' ≠ 0 := by
      intro hz; apply hsub; ext j
      have := hy_eq (i0.succAbove j)
      have hzj : y' j = 0 := congrFun hz j
      dsimp only [y'] at hzj
      rw [hzj, Int.cast_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hD0
    have hy0 : y ≠ 0 := by
      intro hz; apply hy'0; ext j; simp [y', hz]
    set g : ℕ := Finset.univ.gcd (fun i => (y i).natAbs)
    have hg_pos : 0 < g := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
      exact Nat.pos_of_ne_zero fun hg0 => by
        have hdiv := Finset.gcd_dvd (f := fun i => (y i).natAbs) (Finset.mem_univ i)
        change g ∣ (y i).natAbs at hdiv
        rw [hg0, zero_dvd_iff] at hdiv
        exact hi (Int.natAbs_eq_zero.mp hdiv)
    set z : Fin (m + 1) → ℤ := fun i => y i / (g : ℤ)
    have hz_eq : ∀ i, (z i : ℚ) = ((D : ℚ) / g) * x i := by
      intro i
      have hdvd : (g : ℤ) ∣ y i :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun i => (y i).natAbs) (Finset.mem_univ i))
      have hzg : (z i : ℚ) * g = y i := by exact_mod_cast Int.ediv_mul_cancel hdvd
      have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      apply mul_right_cancel₀ hg0
      rw [hzg, hy_eq i]
      field_simp [hg0]
    set z' : Fin m → ℤ := fun j => z (i0.succAbove j)
    have hz'0 : z' ≠ 0 := by
      intro hz; apply hsub; ext j
      have := hz_eq (i0.succAbove j)
      have hzj : z' j = 0 := congrFun hz j
      dsimp only [z'] at hzj
      rw [hzj, Int.cast_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left
        (div_ne_zero hD0 (Nat.cast_ne_zero.mpr hg_pos.ne'))
    have hz0 : z ≠ 0 := by
      intro hz; apply hz'0; ext j; simp [z', hz]
    have hgz : Finset.univ.gcd (fun i => (z i).natAbs) = 1 := by
      have hmul_abs : ∀ i, g * (z i).natAbs = (y i).natAbs := by
        intro i
        have hdvd : (g : ℤ) ∣ y i :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun i => (y i).natAbs) (Finset.mem_univ i))
        have h1 : (g : ℤ) * z i = y i := Int.mul_ediv_cancel' hdvd
        simpa [Int.natAbs_mul] using congrArg Int.natAbs h1
      have hgcd_eq : g * Finset.univ.gcd (fun i => (z i).natAbs) = g := by
        rw [← nat_gcd_mul_left]
        exact congrArg Finset.univ.gcd (funext hmul_abs)
      exact (Nat.mul_eq_left hg_pos.ne').mp hgcd_eq
    have hzx := ratHeight_eq_of_int_mul x z hz0 ((D : ℚ) / g)
      (div_ne_zero hD0 (Nat.cast_ne_zero.mpr hg_pos.ne')) hz_eq
    have hzx' := ratHeight_eq_of_int_mul (fun j : Fin m => x (i0.succAbove j)) z' hz'0
      ((D : ℚ) / g) (div_ne_zero hD0 (Nat.cast_ne_zero.mpr hg_pos.ne'))
      (fun j => hz_eq (i0.succAbove j))
    rw [hzx, hzx']
    have hgz_r : ((Finset.univ.gcd (fun i => (z i).natAbs) : ℕ) : ℝ) = 1 := by
      exact_mod_cast hgz
    rw [hgz_r, div_one]
    have hg'_pos : 0 < Finset.univ.gcd (fun j => (z' j).natAbs) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hz'0
      exact Nat.pos_of_ne_zero fun hg0 => by
        have hdiv := Finset.gcd_dvd (f := fun j => (z' j).natAbs) (Finset.mem_univ j)
        rw [hg0, zero_dvd_iff] at hdiv
        exact hj (Int.natAbs_eq_zero.mp hdiv)
    have hdiv_le :
        ((Finset.univ.sup (fun j => (z' j).natAbs) : ℕ) : ℝ) /
          ((Finset.univ.gcd (fun j => (z' j).natAbs) : ℕ) : ℝ) ≤
        ((Finset.univ.sup (fun j => (z' j).natAbs) : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hg'_pos)
    refine le_trans hdiv_le ?_
    exact_mod_cast Finset.sup_le fun j _ =>
      Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ (i0.succAbove j))

end HeightProperties

section OneFormCovering

private lemma isTwoThreeInt_of_isTwoThreeUnit {u : ℚ} (hu : IsTwoThreeUnit u) :
    IsTwoThreeInt u := by
  rcases hu with ⟨a, b, rfl⟩
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · have h2 : (2 : ℚ) ^ a = (2 : ℚ) ^ a.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg ha, zpow_natCast]
    have h3 : (3 : ℚ) ^ b = (3 : ℚ) ^ b.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hb, zpow_natCast]
    refine ⟨(2 : ℤ) ^ a.toNat * (3 : ℤ) ^ b.toNat, 0, 0, ?_⟩
    rw [h2, h3]; push_cast; simp
  · have h2 : (2 : ℚ) ^ a = (2 : ℚ) ^ a.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg ha, zpow_natCast]
    have h3 : (3 : ℚ) ^ b = ((3 : ℚ) ^ (-b).toNat)⁻¹ := by
      have hb' : b = -((-b).toNat : ℤ) := by omega
      conv_lhs => rw [hb', zpow_neg, zpow_natCast]
    refine ⟨(2 : ℤ) ^ a.toNat, 0, (-b).toNat, ?_⟩
    rw [h2, h3, div_eq_mul_inv]; push_cast; simp
  · have h2 : (2 : ℚ) ^ a = ((2 : ℚ) ^ (-a).toNat)⁻¹ := by
      have ha' : a = -((-a).toNat : ℤ) := by omega
      conv_lhs => rw [ha', zpow_neg, zpow_natCast]
    have h3 : (3 : ℚ) ^ b = (3 : ℚ) ^ b.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hb, zpow_natCast]
    refine ⟨(3 : ℤ) ^ b.toNat, (-a).toNat, 0, ?_⟩
    rw [h2, h3, div_eq_mul_inv]; push_cast; ring
  · have h2 : (2 : ℚ) ^ a = ((2 : ℚ) ^ (-a).toNat)⁻¹ := by
      have ha' : a = -((-a).toNat : ℤ) := by omega
      conv_lhs => rw [ha', zpow_neg, zpow_natCast]
    have h3 : (3 : ℚ) ^ b = ((3 : ℚ) ^ (-b).toNat)⁻¹ := by
      have hb' : b = -((-b).toNat : ℤ) := by omega
      conv_lhs => rw [hb', zpow_neg, zpow_natCast]
    refine ⟨1, (-a).toNat, (-b).toNat, ?_⟩
    rw [h2, h3]; push_cast; rw [one_div, mul_inv]

private lemma isTwoThreeUnit_mul_of_isTwoThreeInt {n : ℕ} (x : Fin n → ℚ)
    (h23 : ∀ i, IsTwoThreeInt (x i)) :
    ∃ u : ℚ, IsTwoThreeUnit u ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = u * x i := by
  choose a b c hx using h23
  set B : ℕ := Finset.univ.sup b
  set C : ℕ := Finset.univ.sup c
  refine ⟨(2 : ℚ) ^ (B : ℤ) * (3 : ℚ) ^ (C : ℤ), ⟨B, C, rfl⟩, fun i => ?_⟩
  have hBi : b i ≤ B := Finset.le_sup (f := b) (Finset.mem_univ i)
  have hCi : c i ≤ C := Finset.le_sup (f := c) (Finset.mem_univ i)
  refine ⟨a i * (2 : ℤ) ^ (B - b i) * (3 : ℤ) ^ (C - c i), ?_⟩
  rw [hx i, zpow_natCast, zpow_natCast]
  have h2B : (2 : ℚ) ^ B = (2 : ℚ) ^ (b i) * (2 : ℚ) ^ (B - b i) := by
    rw [← pow_add, Nat.add_sub_of_le hBi]
  have h3C : (3 : ℚ) ^ C = (3 : ℚ) ^ (c i) * (3 : ℚ) ^ (C - c i) := by
    rw [← pow_add, Nat.add_sub_of_le hCi]
  have hden0 : (2 : ℚ) ^ (b i) * (3 : ℚ) ^ (c i) ≠ 0 := by positivity
  rw [h2B, h3C]
  push_cast
  field_simp [hden0]

private lemma phiForm_smul {n : ℕ} (a : Fin n → ℚ) (k : Fin n) (c : ℚ)
    (x : Fin n → ℚ) :
    phiForm a k (fun i => c * x i) =
      (|(c : ℝ)| * (padicNorm 2 c : ℝ) * (padicNorm 3 c : ℝ)) ^ n * phiForm a k x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only [phiForm]
  have hsum : |(∑ i, (a i : ℝ) * ((c * x i : ℚ) : ℝ))| =
      |(c : ℝ)| * |(∑ i, (a i : ℝ) * (x i : ℝ))| := by
    have heq : (∑ i, (a i : ℝ) * ((c * x i : ℚ) : ℝ)) =
        (c : ℝ) * (∑ i, (a i : ℝ) * (x i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [heq, abs_mul]
  have hprod1 : (∏ i with i ≠ k, |((c * x i : ℚ) : ℝ)|) =
      |(c : ℝ)| ^ (n - 1) * (∏ i with i ≠ k, |(x i : ℝ)|) := by
    have heq : (∏ i with i ≠ k, |((c * x i : ℚ) : ℝ)|) =
        ∏ i with i ≠ k, (|(c : ℝ)| * |(x i : ℝ)|) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Rat.cast_mul, abs_mul]
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin n => i ≠ k)).card = n - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    rw [hcard]
  have hprod2 : (∏ i : Fin n, (padicNorm 2 (c * x i) : ℝ)) =
      (padicNorm 2 c : ℝ) ^ n * (∏ i : Fin n, (padicNorm 2 (x i) : ℝ)) := by
    have heq : (∏ i : Fin n, (padicNorm 2 (c * x i) : ℝ)) =
        ∏ i : Fin n, ((padicNorm 2 c : ℝ) * (padicNorm 2 (x i) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [padicNorm.mul, Rat.cast_mul]
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hprod3 : (∏ i : Fin n, (padicNorm 3 (c * x i) : ℝ)) =
      (padicNorm 3 c : ℝ) ^ n * (∏ i : Fin n, (padicNorm 3 (x i) : ℝ)) := by
    have heq : (∏ i : Fin n, (padicNorm 3 (c * x i) : ℝ)) =
        ∏ i : Fin n, ((padicNorm 3 c : ℝ) * (padicNorm 3 (x i) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [padicNorm.mul, Rat.cast_mul]
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hsum, hprod1, hprod2, hprod3]
  have hn : 1 ≤ n := Fin.pos k
  have hpow : |(c : ℝ)| * |(c : ℝ)| ^ (n - 1) = |(c : ℝ)| ^ n := by
    conv_lhs => arg 1; rw [← pow_one |(c : ℝ)|]
    rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [mul_pow, mul_pow]
  calc
    |(c : ℝ)| * |(∑ i, (a i : ℝ) * (x i : ℝ))| *
        (|(c : ℝ)| ^ (n - 1) * ∏ i with i ≠ k, |(x i : ℝ)|) *
        ((padicNorm 2 c : ℝ) ^ n * ∏ i, (padicNorm 2 (x i) : ℝ)) *
        ((padicNorm 3 c : ℝ) ^ n * ∏ i, (padicNorm 3 (x i) : ℝ))
      = (|(c : ℝ)| * |(c : ℝ)| ^ (n - 1)) *
          (padicNorm 2 c : ℝ) ^ n * (padicNorm 3 c : ℝ) ^ n *
          (|(∑ i, (a i : ℝ) * (x i : ℝ))| * (∏ i with i ≠ k, |(x i : ℝ)|) *
            (∏ i, (padicNorm 2 (x i) : ℝ)) * (∏ i, (padicNorm 3 (x i) : ℝ))) := by ring
    _ = |(c : ℝ)| ^ n * (padicNorm 2 c : ℝ) ^ n *
          (padicNorm 3 c : ℝ) ^ n * phiForm a k x := by
        rw [hpow]; rfl

private lemma exists_primitive_of_isTwoThreeInt {n : ℕ} (a : Fin n → ℚ) (k : Fin n)
    (x : Fin n → ℚ) (hx : x ≠ 0) (h23 : ∀ i, IsTwoThreeInt (x i)) :
    ∃ (y : Fin n → ℤ) (c : ℚ), c ≠ 0 ∧ IsPrimitiveIntVec y ∧
      (∀ i, (y i : ℚ) = c * x i) ∧
      ratHeight (fun i => (y i : ℚ)) = ratHeight x ∧
      phiForm a k (fun i => (y i : ℚ)) ≤ phiForm a k x := by
  obtain ⟨u, hu, hz⟩ := isTwoThreeUnit_mul_of_isTwoThreeInt x h23
  choose y0 hy0 using hz
  have hu0 : u ≠ 0 := by
    rcases hu with ⟨a0, b0, rfl⟩
    positivity
  have hy0_ne : y0 ≠ 0 := by
    intro h0; apply hx; ext i
    have := hy0 i; rw [h0, Pi.zero_apply, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hu0
  set g : ℕ := Finset.univ.gcd (fun i => (y0 i).natAbs)
  have hg_pos : 0 < g := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy0_ne
    exact Nat.pos_of_ne_zero fun hg0 => by
      have hdiv := Finset.gcd_dvd (f := fun i => (y0 i).natAbs) (Finset.mem_univ i0)
      change g ∣ (y0 i0).natAbs at hdiv
      rw [hg0, zero_dvd_iff] at hdiv
      exact hi0 (Int.natAbs_eq_zero.mp hdiv)
  set y : Fin n → ℤ := fun i => y0 i / (g : ℤ)
  have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hy_eq : ∀ i, (y i : ℚ) = (u / g) * x i := by
    intro i
    have hdvd : (g : ℤ) ∣ y0 i :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (y0 j).natAbs) (Finset.mem_univ i))
    have hzg : (y i : ℚ) * g = y0 i := by exact_mod_cast Int.ediv_mul_cancel hdvd
    apply mul_right_cancel₀ hg0
    rw [hzg, hy0 i]; field_simp [hg0]
  have hy_prim : IsPrimitiveIntVec y := by
    have hmul_abs : ∀ i, g * (y i).natAbs = (y0 i).natAbs := by
      intro i
      have hdvd : (g : ℤ) ∣ y0 i :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (y0 j).natAbs) (Finset.mem_univ i))
      have h1 : (g : ℤ) * y i = y0 i := Int.mul_ediv_cancel' hdvd
      simpa [Int.natAbs_mul] using congrArg Int.natAbs h1
    have hgcd_eq : g * Finset.univ.gcd (fun i => (y i).natAbs) = g := by
      rw [← nat_gcd_mul_left]
      exact congrArg Finset.univ.gcd (funext hmul_abs)
    exact (Nat.mul_eq_left hg_pos.ne').mp hgcd_eq
  refine ⟨y, u / g, div_ne_zero hu0 hg0, hy_prim, hy_eq, ?_, ?_⟩
  · have heq : (fun i => (y i : ℚ)) = (fun i => (u / g) * x i) := funext hy_eq
    rw [heq, ratHeight_smul _ (div_ne_zero hu0 hg0)]
  · have hy0_eq : (fun i => (y0 i : ℚ)) = (fun i => u * x i) := funext hy0
    have hphi_y0 : phiForm a k (fun i => (y0 i : ℚ)) = phiForm a k x := by
      rw [hy0_eq, phiForm_smul, unit_three_place_prod_eq_one hu, one_pow, one_mul]
    have hy_y0 : (fun i => (y i : ℚ)) = (fun i => ((g : ℚ)⁻¹) * (y0 i : ℚ)) := by
      ext i; rw [hy_eq i, hy0 i]; ring
    rw [hy_y0, phiForm_smul, ← hphi_y0]
    have hg_prod : 1 ≤ |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) *
        (padicNorm 3 (g : ℚ) : ℝ) := by
      simpa using int_three_place_prod_ge_one (g : ℤ) (Int.natCast_ne_zero.mpr hg_pos.ne')
    have hinv : |(g : ℝ)⁻¹| * (padicNorm 2 ((g : ℚ)⁻¹) : ℝ) *
        (padicNorm 3 ((g : ℚ)⁻¹) : ℝ) ≤ 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have h2 : (padicNorm 2 ((g : ℚ)⁻¹) : ℝ) = (padicNorm 2 (g : ℚ) : ℝ)⁻¹ := by
        rw [inv_eq_one_div, padicNorm.div, padicNorm.one, Rat.cast_div, Rat.cast_one, one_div]
      have h3 : (padicNorm 3 ((g : ℚ)⁻¹) : ℝ) = (padicNorm 3 (g : ℚ) : ℝ)⁻¹ := by
        rw [inv_eq_one_div, padicNorm.div, padicNorm.one, Rat.cast_div, Rat.cast_one, one_div]
      rw [abs_inv, h2, h3]
      have hpos : 0 < |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) *
          (padicNorm 3 (g : ℚ) : ℝ) := by
        linarith
      calc
        |(g : ℝ)|⁻¹ * (padicNorm 2 (g : ℚ) : ℝ)⁻¹ * (padicNorm 3 (g : ℚ) : ℝ)⁻¹
            = (|(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) *
                (padicNorm 3 (g : ℚ) : ℝ))⁻¹ := by
              ring
        _ ≤ 1 := inv_le_one_of_one_le₀ hg_prod
    have h2nn : 0 ≤ (padicNorm 2 ((g : ℚ)⁻¹) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have h3nn : 0 ≤ (padicNorm 3 ((g : ℚ)⁻¹) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have hnonneg : 0 ≤ |(g : ℝ)⁻¹| * (padicNorm 2 ((g : ℚ)⁻¹) : ℝ) *
        (padicNorm 3 ((g : ℚ)⁻¹) : ℝ) := by positivity
    have hpow_le : (|(g : ℝ)⁻¹| * (padicNorm 2 ((g : ℚ)⁻¹) : ℝ) *
        (padicNorm 3 ((g : ℚ)⁻¹) : ℝ)) ^ n ≤ 1 := pow_le_one₀ hnonneg hinv
    have hphi_nn : 0 ≤ phiForm a k (fun i => (y0 i : ℚ)) := by
      dsimp only [phiForm]
      have ha_nn : (0 : ℝ) ≤ |∑ j, (a j : ℝ) * (y0 j : ℝ)| := abs_nonneg _
      have hy_nn : ∀ i, (0 : ℝ) ≤ |(y0 i : ℝ)| := fun i => abs_nonneg _
      have h2_nn : ∀ i, (0 : ℝ) ≤ (padicNorm 2 (y0 i : ℚ) : ℝ) :=
        fun i => by exact_mod_cast padicNorm.nonneg _
      have h3_nn : ∀ i, (0 : ℝ) ≤ (padicNorm 3 (y0 i : ℚ) : ℝ) :=
        fun i => by exact_mod_cast padicNorm.nonneg _
      refine mul_nonneg (mul_nonneg (mul_nonneg ha_nn ?_) ?_) ?_
      · exact Finset.prod_nonneg fun i _ => hy_nn i
      · exact Finset.prod_nonneg fun i _ => h2_nn i
      · exact Finset.prod_nonneg fun i _ => h3_nn i
    refine mul_le_of_le_one_left hphi_nn ?_
    simpa [Rat.cast_inv, Rat.cast_natCast] using hpow_le

private def normalOfNonzeroVec {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℤ) : Fin n → ℚ :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  if y i0 = 0 then Pi.single i0 1
  else fun i => if i = i0 then (y i1 : ℚ) else if i = i1 then -(y i0 : ℚ) else 0

private lemma normalOfNonzeroVec_ne_zero {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℤ) :
    normalOfNonzeroVec hn y ≠ 0 := by
  dsimp only [normalOfNonzeroVec]
  split_ifs with h0
  · intro h
    have h1 := congrFun h ⟨0, by omega⟩
    simp at h1
  · intro h
    have h1 := congrFun h ⟨1, by omega⟩
    have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp [h01] at h1
    exact h0 h1

private lemma normalOfNonzeroVec_dot {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℤ) :
    ∑ i, normalOfNonzeroVec hn y i * (y i : ℚ) = 0 := by
  dsimp only [normalOfNonzeroVec]
  split_ifs with h0
  · simp [Pi.single_apply, h0]
  · set i0 : Fin n := ⟨0, by omega⟩
    set i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsum : ∀ i : Fin n,
        (if i = i0 then (y i1 : ℚ) else if i = i1 then -(y i0 : ℚ) else 0) * (y i : ℚ) =
        (if i = i0 then (y i1 : ℚ) * (y i0 : ℚ) else 0) +
        (if i = i1 then -(y i0 : ℚ) * (y i1 : ℚ) else 0) := by
      intro i
      by_cases hi0 : i = i0
      · subst hi0; simp [h01]
      · by_cases hi1 : i = i1
        · subst hi1; simp [hi0]
        · simp [hi0, hi1]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [Finset.mem_univ]
    ring

private lemma normal_of_proper_submodule {n : ℕ} (W : Submodule ℚ (Fin n → ℚ))
    (hW : W ≠ ⊤) :
    ∃ b : Fin n → ℚ, b ≠ 0 ∧ ∀ x ∈ W, ∑ i, b i * x i = 0 := by
  obtain ⟨φ, hφ0, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  refine ⟨fun i => φ (Pi.single i 1), ?_, fun x hx => ?_⟩
  · intro hb; apply hφ0
    refine LinearMap.ext fun v => ?_
    have hv_eq : v = ∑ i, v i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq, map_sum]
    simp [congrFun hb]
  · have hx_eq : x = ∑ i, x i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hker : φ x = 0 := hle hx
    conv_lhs at hker => rw [hx_eq, map_sum]
    simpa [smul_eq_mul, mul_comm] using hker

/-- Theorem 7.3 (One-form covering): for `n ≥ 2`, a rational linear form `ℓ(x) = ∑ a_i x_i`
with `a_k ≠ 0`, and `ε > 0`, all nonzero `{2, 3}`-integer vectors `x` with
`Φ_{ℓ, k}(x) < H(x)^{-ε}` lie in a finite union of rational hyperplanes `b · x = 0`. -/
theorem one_form_cover_of_three_place (hSub : ThreePlaceSubspaceHypothesis)
    (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℚ) (k : Fin n) (hak : a k ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (Fin n → ℚ), (∀ b ∈ S, b ≠ 0) ∧
      ∀ x : Fin n → ℚ, x ≠ 0 → (∀ i, IsTwoThreeInt (x i)) →
        phiForm a k x < (ratHeight x) ^ (-ε) →
        ∃ b ∈ S, ∑ i, b i * x i = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set Da : ℕ := ∏ i : Fin n, (a i).den
  have hDa_pos : 0 < Da := Finset.prod_pos fun i _ => (a i).den_pos
  set Ca : ℝ := max 1 (∑ i : Fin n, |(a i : ℝ)|)
  have hCa_ge : 1 ≤ Ca := le_max_left _ _
  set q0 : ℝ := max 1 (max (Real.log (Da : ℝ)) (Real.log Ca))
  have hq0_ge1 : 1 ≤ q0 := le_max_left _ _
  set M : ℕ := Nat.floor (Real.exp q0)
  set lowVecs : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) (M : ℤ)
  set S_low : Finset (Fin n → ℚ) := lowVecs.image (normalOfNonzeroVec hn)
  set S_coord : Finset (Fin n → ℚ) := Finset.univ.image fun i : Fin n => Pi.single i (1 : ℚ)
  set δ : ℝ := ε / (6 * n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hδ_pos : 0 < δ := by positivity
  set B_lo : ℤ := -(⌈(1 : ℝ) / δ⌉ + 1)
  set B_hi : ℤ := ⌈(2 : ℝ) / δ⌉ + 1
  set profiles : Finset ((Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ)) :=
    ((Fintype.piFinset fun _ : Fin n => Finset.Icc B_lo B_hi) ×ˢ
     (Fintype.piFinset fun _ : Fin n => Finset.Icc B_lo 0) ×ˢ
     (Fintype.piFinset fun _ : Fin n => Finset.Icc B_lo 0)).filter
      (fun p =>
        (∑ i, (p.1 i : ℝ) * δ) + (∑ i, (p.2.1 i : ℝ) * δ) +
          (∑ i, (p.2.2 i : ℝ) * δ) < 0)
  set A : Matrix (Fin n) (Fin n) ℚ := Matrix.updateRow (1 : Matrix (Fin n) (Fin n) ℚ) k a
  have hA_det : A.det = a k := by
    have hsum : (∑ i : Fin n, a i • (1 : Matrix (Fin n) (Fin n) ℚ) i) = a := by
      ext j
      simp [Matrix.one_apply]
    have h1 := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℚ) k a
    rw [hsum, Matrix.det_one, smul_eq_mul, mul_one] at h1
    exact h1
  have hA_unit : IsUnit A.det := hA_det ▸ hak.isUnit
  have hprof : ∀ p ∈ profiles,
      ∃ S_p : Finset (Fin n → ℚ), (∀ b ∈ S_p, b ≠ 0) ∧
        ∀ (q : ℝ), 0 ≤ q → ∀ (y : Fin n → ℤ),
          (∀ i, |(∑ j, (A i j : ℝ) * (y j : ℝ))| ≤ Real.exp ((p.1 i : ℝ) * δ * q)) →
          (∀ i, (padicNorm 2 (y i) : ℝ) ≤ Real.exp ((p.2.1 i : ℝ) * δ * q)) →
          (∀ i, (padicNorm 3 (y i) : ℝ) ≤ Real.exp ((p.2.2 i : ℝ) * δ * q)) →
          ∃ b ∈ S_p, ∑ i, b i * (y i : ℚ) = 0 := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_sum := (Finset.mem_filter.mp hp).2
    have hp2 := (Finset.mem_product.mp (Finset.mem_product.mp hp_mem).2).1
    have hp3 := (Finset.mem_product.mp (Finset.mem_product.mp hp_mem).2).2
    have hc2 : ∀ i, (p.2.1 i : ℝ) * δ ≤ 0 := by
      intro i
      have hi := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp2 i)).2
      exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hi) hδ_pos.le
    have hc3 : ∀ i, (p.2.2 i : ℝ) * δ ≤ 0 := by
      intro i
      have hi := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp3 i)).2
      exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hi) hδ_pos.le
    obtain ⟨Wset, hW_ne, hW_cov⟩ := hSub n hn A hA_unit
      (fun i => (p.1 i : ℝ) * δ) (fun i => (p.2.1 i : ℝ) * δ) (fun i => (p.2.2 i : ℝ) * δ)
      hc2 hc3 hp_sum
    choose bOf hb_ne hb_eq using fun (W : {W : Submodule ℚ (Fin n → ℚ) // W ∈ Wset}) =>
      normal_of_proper_submodule W.1 (hW_ne W.1 W.2)
    refine ⟨Wset.attach.image bOf, ?_, fun q hq y h1 h2 h3 => ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨W, _, rfl⟩
      exact hb_ne W
    · obtain ⟨W, hWmem, hyW⟩ := hW_cov q hq y h1 h2 h3
      refine ⟨bOf ⟨W, hWmem⟩, ?_, hb_eq ⟨W, hWmem⟩ _ hyW⟩
      exact Finset.mem_image_of_mem bOf (Finset.mem_attach Wset ⟨W, hWmem⟩)
  choose S_p hS_p_ne hS_p_cov using hprof
  set S_high : Finset (Fin n → ℚ) := profiles.attach.biUnion fun p => S_p p.1 p.2
  refine ⟨insert a (S_coord ∪ S_low ∪ S_high), ?_, fun x hx h23 hphi => ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact fun h0 => hak (congrFun h0 k)
    · rcases Finset.mem_union.mp hb with hb | hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
          intro h0; exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrFun h0 i)
        · rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
          exact normalOfNonzeroVec_ne_zero hn y
      · rcases Finset.mem_biUnion.mp hb with ⟨p, _, hbp⟩
        exact hS_p_ne p.1 p.2 b hbp
  · obtain ⟨y, c, hc0, hy_prim, hy_eq, hH_eq, hphi_le⟩ :=
      exists_primitive_of_isTwoThreeInt a k x hx h23
    have hy_dot : ∀ b : Fin n → ℚ, ∑ i, b i * (y i : ℚ) = 0 → ∑ i, b i * x i = 0 := by
      intro b hb
      have heq : ∑ i, b i * (y i : ℚ) = c * ∑ i, b i * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy_eq i]; ring
      rw [heq] at hb
      exact (mul_eq_zero.mp hb).resolve_left hc0
    have hphi_y : phiForm a k (fun i => (y i : ℚ)) <
        (ratHeight (fun i => (y i : ℚ))) ^ (-ε) := by
      rw [hH_eq]; exact lt_of_le_of_lt hphi_le hphi
    by_cases hzero : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hzero
      refine ⟨Pi.single i 1, Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), ?_⟩
      apply hy_dot
      simp [Pi.single_apply, hi]
    · push Not at hzero
      by_cases hell : ∑ i, a i * (y i : ℚ) = 0
      · exact ⟨a, Finset.mem_insert_self a _, hy_dot a hell⟩
      · by_cases hlow : ratHeight (fun i => (y i : ℚ)) ≤ Real.exp q0
        · have hy_low : y ∈ lowVecs := by
            rw [Fintype.mem_piFinset]
            intro i
            rw [Finset.mem_Icc]
            have hle_sup : ((y i).natAbs : ℝ) ≤ ratHeight (fun j => (y j : ℚ)) := by
              rw [ratHeight_of_primitive y hy_prim]
              exact_mod_cast Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i)
            have hnat : (y i).natAbs ≤ M :=
              Nat.le_floor (le_trans hle_sup hlow)
            omega
          refine ⟨normalOfNonzeroVec hn y, Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy_low))), ?_⟩
          exact hy_dot _ (normalOfNonzeroVec_dot hn y)
        · push Not at hlow
          set H : ℝ := ratHeight (fun i => (y i : ℚ))
          set q : ℝ := Real.log H
          have hH_gt : Real.exp q0 < H := hlow
          have hH_pos : 0 < H := lt_trans (Real.exp_pos q0) hH_gt
          have hq_gt : q0 < q := by
            rw [← Real.exp_lt_exp, Real.exp_log hH_pos]
            exact hH_gt
          have hq_pos : 0 < q := lt_trans (by linarith) hq_gt
          have hHy : ∀ i, 1 ≤ |(y i : ℝ)| ∧ |(y i : ℝ)| ≤ H := by
            intro i
            have hi0 : y i ≠ 0 := hzero i
            have hi_nat : 1 ≤ (y i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi0)
            have habs : |(y i : ℝ)| = ((y i).natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            constructor
            · rw [habs]; exact_mod_cast hi_nat
            · rw [habs]
              dsimp only [H]
              rw [ratHeight_of_primitive y hy_prim]
              exact_mod_cast Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i)
          have hAy_eq : ∀ i, (∑ j, (A i j : ℝ) * (y j : ℝ)) =
              if i = k then (∑ j, (a j : ℝ) * (y j : ℝ)) else (y i : ℝ) := by
            intro i
            by_cases hik : i = k
            · subst hik
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [A, Matrix.updateRow_apply]
            · simp only [hik, ↓reduceIte]
              have h1 : ∀ j, (A i j : ℝ) * (y j : ℝ) = if j = i then (y i : ℝ) else 0 := by
                intro j
                by_cases hji : j = i
                · subst hji; simp [A, Matrix.updateRow_apply, hik]
                · simp [A, Matrix.updateRow_apply, hik, hji, Ne.symm hji]
              simp [h1]
          have hAy_k_lo : Real.exp (-q) ≤ |∑ j, (a j : ℝ) * (y j : ℝ)| := by
            have hDa0 : (Da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDa_pos.ne'
            set Z_q : ℚ := (Da : ℚ) * ∑ j, a j * (y j : ℚ)
            have hZq_ne : Z_q ≠ 0 := mul_ne_zero hDa0 hell
            have hZ_int : ∃ Z : ℤ, (Z : ℚ) = Z_q := by
              have hsum_int : ∀ j, ∃ z : ℤ, (z : ℚ) = (Da : ℚ) * (a j * (y j : ℚ)) := by
                intro j
                obtain ⟨m, hm⟩ :=
                  Finset.dvd_prod_of_mem (fun t => (a t).den) (Finset.mem_univ j)
                refine ⟨(a j).num * (m : ℤ) * y j, ?_⟩
                have hden0 : ((a j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a j).den_ne_zero
                calc
                  (((a j).num * (m : ℤ) * y j : ℤ) : ℚ)
                      = (a j).num * (m : ℚ) * (y j : ℚ) := by push_cast; ring
                  _ = (Da : ℚ) * (((a j).num : ℚ) / (a j).den * (y j : ℚ)) := by
                      dsimp only [Da]; rw [hm]; push_cast; field_simp [hden0]
                  _ = (Da : ℚ) * (a j * (y j : ℚ)) := by rw [(a j).num_div_den]
              choose z hz using hsum_int
              refine ⟨∑ j, z j, ?_⟩
              dsimp only [Z_q]
              simp_rw [Int.cast_sum, hz, ← Finset.mul_sum]
            obtain ⟨Z, hZ⟩ := hZ_int
            have hZ0 : Z ≠ 0 := fun h0 => hZq_ne (by rw [← hZ, h0, Int.cast_zero])
            have hZ1 : (1 : ℝ) ≤ |(Z : ℝ)| := by
              have : 1 ≤ Z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hZ0)
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact_mod_cast this
            have hZ_eq : (Z : ℝ) = (Da : ℝ) * ∑ j, (a j : ℝ) * (y j : ℝ) := by
              have h1 := congrArg (Rat.cast : ℚ → ℝ) hZ
              simpa [Z_q] using h1
            rw [hZ_eq, abs_mul, abs_of_pos (Nat.cast_pos.mpr hDa_pos)] at hZ1
            have hlogDa : Real.log (Da : ℝ) ≤ q :=
              le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_gt.le
            have hDa_le : (Da : ℝ) ≤ Real.exp q := by
              rw [← Real.exp_log (Nat.cast_pos.mpr hDa_pos)]
              exact Real.exp_le_exp.mpr hlogDa
            calc
              Real.exp (-q) = (Real.exp q)⁻¹ := Real.exp_neg q
              _ ≤ (Da : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hDa_pos) hDa_le
              _ ≤ |∑ j, (a j : ℝ) * (y j : ℝ)| := by
                  rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hDa_pos)]
                  linarith
          have hAy_k_hi : |∑ j, (a j : ℝ) * (y j : ℝ)| ≤ Real.exp (2 * q) := by
            have h1 : |∑ j, (a j : ℝ) * (y j : ℝ)| ≤ Ca * H := by
              calc
                |∑ j, (a j : ℝ) * (y j : ℝ)|
                    ≤ ∑ j, |(a j : ℝ) * (y j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, |(a j : ℝ)| * |(y j : ℝ)| := by
                    refine Finset.sum_congr rfl fun j _ => abs_mul _ _
                _ ≤ ∑ j, |(a j : ℝ)| * H := by
                    refine Finset.sum_le_sum fun j _ =>
                      mul_le_mul_of_nonneg_left (hHy j).2 (abs_nonneg _)
                _ = (∑ j, |(a j : ℝ)|) * H := (Finset.sum_mul _ _ _).symm
                _ ≤ Ca * H := mul_le_mul_of_nonneg_right (le_max_right _ _) hH_pos.le
            have hlogCa : Real.log Ca ≤ q :=
              le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_gt.le
            have hCa_le : Ca ≤ Real.exp q := by
              rw [← Real.exp_log (by positivity : 0 < Ca)]
              exact Real.exp_le_exp.mpr hlogCa
            have hH_eq_exp : H = Real.exp q := (Real.exp_log hH_pos).symm
            calc
              |∑ j, (a j : ℝ) * (y j : ℝ)| ≤ Ca * H := h1
              _ ≤ Real.exp q * Real.exp q :=
                  mul_le_mul hCa_le hH_eq_exp.le hH_pos.le (Real.exp_pos q).le
              _ = Real.exp (2 * q) := by rw [← Real.exp_add]; ring_nf
          have hAy_pos : ∀ i, 0 < |∑ j, (A i j : ℝ) * (y j : ℝ)| := by
            intro i
            rw [hAy_eq i]
            split_ifs
            · exact lt_of_lt_of_le (Real.exp_pos _) hAy_k_lo
            · linarith [(hHy i).1]
          have hy2_bounds : ∀ i, Real.exp (-q) ≤ (padicNorm 2 (y i) : ℝ) ∧
              (padicNorm 2 (y i) : ℝ) ≤ 1 := by
            intro i
            constructor
            · have hprod := int_three_place_prod_ge_one (y i) (hzero i)
              have h3le : (padicNorm 3 (y i) : ℝ) ≤ 1 := by
                exact_mod_cast padicNorm.of_int (y i)
              have h2nn : 0 ≤ (padicNorm 2 (y i) : ℝ) := by
                exact_mod_cast padicNorm.nonneg (y i)
              have h1 : 1 ≤ |(y i : ℝ)| * (padicNorm 2 (y i) : ℝ) := by
                calc
                  1 ≤ |(y i : ℝ)| * (padicNorm 2 (y i) : ℝ) *
                      (padicNorm 3 (y i) : ℝ) := hprod
                  _ ≤ |(y i : ℝ)| * (padicNorm 2 (y i) : ℝ) * 1 :=
                      mul_le_mul_of_nonneg_left h3le (mul_nonneg (abs_nonneg _) h2nn)
                  _ = |(y i : ℝ)| * (padicNorm 2 (y i) : ℝ) := mul_one _
              have hH_eq_exp : H = Real.exp q := (Real.exp_log hH_pos).symm
              calc
                Real.exp (-q) = H⁻¹ := by rw [Real.exp_neg, hH_eq_exp]
                _ ≤ |(y i : ℝ)|⁻¹ := inv_anti₀ (by linarith [(hHy i).1]) (hHy i).2
                _ ≤ (padicNorm 2 (y i) : ℝ) := by
                    rw [inv_le_iff_one_le_mul₀ (by linarith [(hHy i).1])]
                    linarith
            · exact_mod_cast padicNorm.of_int (y i)
          have hy3_bounds : ∀ i, Real.exp (-q) ≤ (padicNorm 3 (y i) : ℝ) ∧
              (padicNorm 3 (y i) : ℝ) ≤ 1 := by
            intro i
            constructor
            · have hprod := int_three_place_prod_ge_one (y i) (hzero i)
              have h2le : (padicNorm 2 (y i) : ℝ) ≤ 1 := by
                exact_mod_cast padicNorm.of_int (y i)
              have h3nn : 0 ≤ (padicNorm 3 (y i) : ℝ) := by
                exact_mod_cast padicNorm.nonneg (y i)
              have h1 : 1 ≤ |(y i : ℝ)| * (padicNorm 3 (y i) : ℝ) := by
                calc
                  1 ≤ |(y i : ℝ)| * (padicNorm 2 (y i) : ℝ) *
                      (padicNorm 3 (y i) : ℝ) := hprod
                  _ = |(y i : ℝ)| * (padicNorm 3 (y i) : ℝ) *
                      (padicNorm 2 (y i) : ℝ) := by ring
                  _ ≤ |(y i : ℝ)| * (padicNorm 3 (y i) : ℝ) * 1 :=
                      mul_le_mul_of_nonneg_left h2le (mul_nonneg (abs_nonneg _) h3nn)
                  _ = |(y i : ℝ)| * (padicNorm 3 (y i) : ℝ) := mul_one _
              have hH_eq_exp : H = Real.exp q := (Real.exp_log hH_pos).symm
              calc
                Real.exp (-q) = H⁻¹ := by rw [Real.exp_neg, hH_eq_exp]
                _ ≤ |(y i : ℝ)|⁻¹ := inv_anti₀ (by linarith [(hHy i).1]) (hHy i).2
                _ ≤ (padicNorm 3 (y i) : ℝ) := by
                    rw [inv_le_iff_one_le_mul₀ (by linarith [(hHy i).1])]
                    linarith
            · exact_mod_cast padicNorm.of_int (y i)
          set mInf : Fin n → ℤ := fun i =>
            ⌈Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ⌉
          set m2 : Fin n → ℤ := fun i =>
            ⌈Real.log (padicNorm 2 (y i) : ℝ) / q / δ⌉
          set m3 : Fin n → ℤ := fun i =>
            ⌈Real.log (padicNorm 3 (y i) : ℝ) / q / δ⌉
          have hmInf_bounds : ∀ i, B_lo ≤ mInf i ∧ mInf i ≤ B_hi := by
            intro i
            have hlo : -q ≤ Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| := by
              rw [← Real.exp_le_exp, Real.exp_log (hAy_pos i)]
              rw [hAy_eq i]
              split_ifs
              · exact hAy_k_lo
              · exact le_trans (Real.exp_le_one_iff.mpr (by linarith)) (hHy i).1
            have hhi : Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| ≤ 2 * q := by
              rw [← Real.exp_le_exp, Real.exp_log (hAy_pos i)]
              rw [hAy_eq i]
              split_ifs
              · exact hAy_k_hi
              · have hH_eq_exp : H = Real.exp q := (Real.exp_log hH_pos).symm
                refine le_trans (hHy i).2 ?_
                rw [hH_eq_exp]
                exact Real.exp_le_exp.mpr (by linarith)
            have hdiv_lo : -1 ≤ Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q := by
              rw [le_div_iff₀ hq_pos]; linarith
            have hdiv_hi : Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q ≤ 2 := by
              rw [div_le_iff₀ hq_pos]; linarith
            constructor
            · have h1 : (B_lo : ℝ) ≤
                  Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ := by
                have hce : (1 : ℝ) / δ ≤ (⌈(1 : ℝ) / δ⌉ : ℝ) := Int.le_ceil _
                have hB : (B_lo : ℝ) ≤ -((1 : ℝ) / δ) := by
                  dsimp only [B_lo]; push_cast; linarith
                refine le_trans hB ?_
                rw [le_div_iff₀ hδ_pos]
                calc
                  -(1 / δ) * δ = -1 := by field_simp [hδ_pos.ne']
                  _ ≤ Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q := hdiv_lo
              dsimp only [mInf]
              exact_mod_cast le_trans h1 (Int.le_ceil _)
            · have h1 : Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ ≤
                  (2 : ℝ) / δ := by
                exact div_le_div_of_nonneg_right hdiv_hi hδ_pos.le
              have hce : Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ < (B_hi : ℝ) := by
                dsimp only [B_hi]; push_cast
                linarith [Int.le_ceil ((2 : ℝ) / δ)]
              exact Int.le_of_lt_add_one (by
                have hlt :=
                  Int.ceil_lt_add_one (Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ)
                have h2 : (mInf i : ℝ) < (B_hi : ℝ) + 1 := lt_trans hlt (by linarith)
                exact_mod_cast h2)
          have hm2_bounds : ∀ i, B_lo ≤ m2 i ∧ m2 i ≤ 0 := by
            intro i
            have h2pos : 0 < (padicNorm 2 (y i) : ℝ) :=
              lt_of_lt_of_le (Real.exp_pos _) (hy2_bounds i).1
            have hlo : -1 ≤ Real.log (padicNorm 2 (y i) : ℝ) / q := by
              rw [le_div_iff₀ hq_pos]
              have := (hy2_bounds i).1
              rw [← Real.exp_log h2pos, Real.exp_le_exp] at this
              linarith
            have hhi : Real.log (padicNorm 2 (y i) : ℝ) / q ≤ 0 := by
              rw [div_nonpos_iff]
              right
              exact ⟨Real.log_nonpos h2pos.le (hy2_bounds i).2, hq_pos.le⟩
            constructor
            · have h1 : (B_lo : ℝ) ≤ Real.log (padicNorm 2 (y i) : ℝ) / q / δ := by
                have hB : (B_lo : ℝ) ≤ -((1 : ℝ) / δ) := by
                  dsimp only [B_lo]; push_cast; linarith [Int.le_ceil ((1 : ℝ) / δ)]
                refine le_trans hB ?_
                rw [le_div_iff₀ hδ_pos]
                calc
                  -(1 / δ) * δ = -1 := by field_simp [hδ_pos.ne']
                  _ ≤ Real.log (padicNorm 2 (y i) : ℝ) / q := hlo
              dsimp only [m2]
              exact_mod_cast le_trans h1 (Int.le_ceil _)
            · exact Int.ceil_le.mpr (by simpa using div_nonpos_of_nonpos_of_nonneg hhi hδ_pos.le)
          have hm3_bounds : ∀ i, B_lo ≤ m3 i ∧ m3 i ≤ 0 := by
            intro i
            have h3pos : 0 < (padicNorm 3 (y i) : ℝ) :=
              lt_of_lt_of_le (Real.exp_pos _) (hy3_bounds i).1
            have hlo : -1 ≤ Real.log (padicNorm 3 (y i) : ℝ) / q := by
              rw [le_div_iff₀ hq_pos]
              have := (hy3_bounds i).1
              rw [← Real.exp_log h3pos, Real.exp_le_exp] at this
              linarith
            have hhi : Real.log (padicNorm 3 (y i) : ℝ) / q ≤ 0 := by
              rw [div_nonpos_iff]
              right
              exact ⟨Real.log_nonpos h3pos.le (hy3_bounds i).2, hq_pos.le⟩
            constructor
            · have h1 : (B_lo : ℝ) ≤ Real.log (padicNorm 3 (y i) : ℝ) / q / δ := by
                have hB : (B_lo : ℝ) ≤ -((1 : ℝ) / δ) := by
                  dsimp only [B_lo]; push_cast; linarith [Int.le_ceil ((1 : ℝ) / δ)]
                refine le_trans hB ?_
                rw [le_div_iff₀ hδ_pos]
                calc
                  -(1 / δ) * δ = -1 := by field_simp [hδ_pos.ne']
                  _ ≤ Real.log (padicNorm 3 (y i) : ℝ) / q := hlo
              dsimp only [m3]
              exact_mod_cast le_trans h1 (Int.le_ceil _)
            · exact Int.ceil_le.mpr (by simpa using div_nonpos_of_nonpos_of_nonneg hhi hδ_pos.le)
          have hsum_neg : (∑ i, (mInf i : ℝ) * δ) + (∑ i, (m2 i : ℝ) * δ) +
              (∑ i, (m3 i : ℝ) * δ) < 0 := by
            have hInf_lt : ∀ i, (mInf i : ℝ) * δ <
                Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q + δ := by
              intro i
              have hlt :=
                Int.ceil_lt_add_one (Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ)
              have hmul := mul_lt_mul_of_pos_right hlt hδ_pos
              rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne'] at hmul
              exact hmul
            have h2_lt : ∀ i, (m2 i : ℝ) * δ <
                Real.log (padicNorm 2 (y i) : ℝ) / q + δ := by
              intro i
              have hlt := Int.ceil_lt_add_one (Real.log (padicNorm 2 (y i) : ℝ) / q / δ)
              have hmul := mul_lt_mul_of_pos_right hlt hδ_pos
              rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne'] at hmul
              exact hmul
            have h3_lt : ∀ i, (m3 i : ℝ) * δ <
                Real.log (padicNorm 3 (y i) : ℝ) / q + δ := by
              intro i
              have hlt := Int.ceil_lt_add_one (Real.log (padicNorm 3 (y i) : ℝ) / q / δ)
              have hmul := mul_lt_mul_of_pos_right hlt hδ_pos
              rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne'] at hmul
              exact hmul
            have hsum_unrounded :
                (∑ i, Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q) +
                (∑ i, Real.log (padicNorm 2 (y i) : ℝ) / q) +
                (∑ i, Real.log (padicNorm 3 (y i) : ℝ) / q) < -ε := by
              have hprod_pos : 0 < phiForm a k (fun i => (y i : ℚ)) := by
                dsimp only [phiForm]
                refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
                · simpa [hAy_eq k] using hAy_pos k
                · exact Finset.prod_pos fun i _ => by
                    rw [Rat.cast_intCast]; linarith [(hHy i).1]
                · exact Finset.prod_pos fun i _ => lt_of_lt_of_le (Real.exp_pos _) (hy2_bounds i).1
                · exact Finset.prod_pos fun i _ => lt_of_lt_of_le (Real.exp_pos _) (hy3_bounds i).1
              have hlog_phi : Real.log (phiForm a k (fun i => (y i : ℚ))) < -ε * q := by
                have hrhs : H ^ (-ε) = Real.exp (-ε * q) := by
                  rw [Real.rpow_def_of_pos hH_pos, mul_comm]
                rw [hrhs] at hphi_y
                rw [← Real.exp_lt_exp, Real.exp_log hprod_pos]
                exact hphi_y
              have hlog_eq : Real.log (phiForm a k (fun i => (y i : ℚ))) =
                  (∑ i, Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)|) +
                  (∑ i, Real.log (padicNorm 2 (y i) : ℝ)) +
                  (∑ i, Real.log (padicNorm 3 (y i) : ℝ)) := by
                have hprod_Ay : (∏ i : Fin n, |∑ j, (A i j : ℝ) * (y j : ℝ)|) =
                    |∑ j, (a j : ℝ) * (y j : ℝ)| * (∏ i with i ≠ k, |(y i : ℝ)|) := by
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
                  congr 1
                  · simp [hAy_eq k]
                  · refine Finset.prod_congr (by ext i; simp [Finset.mem_erase, ne_comm])
                        fun i hi => ?_
                    have hik : i ≠ k := (Finset.mem_filter.mp hi).2
                    simp [hAy_eq i, hik]
                have hphi_eq : phiForm a k (fun i => (y i : ℚ)) =
                    (∏ i : Fin n, |∑ j, (A i j : ℝ) * (y j : ℝ)|) *
                    (∏ i : Fin n, (padicNorm 2 (y i) : ℝ)) *
                    (∏ i : Fin n, (padicNorm 3 (y i) : ℝ)) := by
                  simp only [phiForm, Rat.cast_intCast]; rw [hprod_Ay]
                rw [hphi_eq, Real.log_mul, Real.log_mul, Real.log_prod, Real.log_prod,
                  Real.log_prod]
                · intro i _; exact (lt_of_lt_of_le (Real.exp_pos _) (hy3_bounds i).1).ne'
                · intro i _; exact (lt_of_lt_of_le (Real.exp_pos _) (hy2_bounds i).1).ne'
                · intro i _; exact (hAy_pos i).ne'
                · exact (Finset.prod_pos fun i _ => hAy_pos i).ne'
                · exact (Finset.prod_pos fun i _ =>
                    lt_of_lt_of_le (Real.exp_pos _) (hy2_bounds i).1).ne'
                · exact mul_ne_zero (Finset.prod_pos fun i _ => hAy_pos i).ne'
                    (Finset.prod_pos fun i _ =>
                      lt_of_lt_of_le (Real.exp_pos _) (hy2_bounds i).1).ne'
                · exact (Finset.prod_pos fun i _ =>
                    lt_of_lt_of_le (Real.exp_pos _) (hy3_bounds i).1).ne'
              have hdiv_lt : Real.log (phiForm a k (fun i => (y i : ℚ))) / q < -ε := by
                rw [div_lt_iff₀ hq_pos]; exact hlog_phi
              rw [hlog_eq] at hdiv_lt
              simp_rw [add_div, Finset.sum_div] at hdiv_lt
              exact hdiv_lt
            have hs1 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨k⟩)
              (fun i _ => hInf_lt i)
            have hs2 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨k⟩)
              (fun i _ => h2_lt i)
            have hs3 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨k⟩)
              (fun i _ => h3_lt i)
            have h3nδ : 3 * (n : ℝ) * δ = ε / 2 := by
              dsimp only [δ]; field_simp [hn_pos.ne']; ring
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              at hs1 hs2 hs3
            linarith
          have hp_mem : (mInf, m2, m3) ∈ profiles := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
              Finset.mem_Icc.mpr (hmInf_bounds i),
              Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
                Finset.mem_Icc.mpr (hm2_bounds i),
                Fintype.mem_piFinset.mpr fun i =>
                  Finset.mem_Icc.mpr (hm3_bounds i)⟩⟩, hsum_neg⟩
          have h1 : ∀ i, |(∑ j, (A i j : ℝ) * (y j : ℝ))| ≤
              Real.exp ((mInf i : ℝ) * δ * q) := by
            intro i
            rw [← Real.exp_log (hAy_pos i), Real.exp_le_exp]
            have hle := Int.le_ceil (Real.log |∑ j, (A i j : ℝ) * (y j : ℝ)| / q / δ)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ_pos.le)
              hq_pos.le
            rw [div_mul_cancel₀ _ hδ_pos.ne', div_mul_cancel₀ _ hq_pos.ne'] at hmul
            exact hmul
          have h2 : ∀ i, (padicNorm 2 (y i) : ℝ) ≤ Real.exp ((m2 i : ℝ) * δ * q) := by
            intro i
            have h2pos : 0 < (padicNorm 2 (y i) : ℝ) :=
              lt_of_lt_of_le (Real.exp_pos _) (hy2_bounds i).1
            rw [← Real.exp_log h2pos, Real.exp_le_exp]
            have hle := Int.le_ceil (Real.log (padicNorm 2 (y i) : ℝ) / q / δ)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ_pos.le)
              hq_pos.le
            rw [div_mul_cancel₀ _ hδ_pos.ne', div_mul_cancel₀ _ hq_pos.ne'] at hmul
            exact hmul
          have h3 : ∀ i, (padicNorm 3 (y i) : ℝ) ≤ Real.exp ((m3 i : ℝ) * δ * q) := by
            intro i
            have h3pos : 0 < (padicNorm 3 (y i) : ℝ) :=
              lt_of_lt_of_le (Real.exp_pos _) (hy3_bounds i).1
            rw [← Real.exp_log h3pos, Real.exp_le_exp]
            have hle := Int.le_ceil (Real.log (padicNorm 3 (y i) : ℝ) / q / δ)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ_pos.le)
              hq_pos.le
            rw [div_mul_cancel₀ _ hδ_pos.ne', div_mul_cancel₀ _ hq_pos.ne'] at hmul
            exact hmul
          obtain ⟨b, hbS, hby⟩ := hS_p_cov (mInf, m2, m3) hp_mem q hq_pos.le y h1 h2 h3
          refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_), hy_dot b hby⟩
          exact Finset.mem_biUnion.mpr
            ⟨⟨(mInf, m2, m3), hp_mem⟩, Finset.mem_attach _ _, hbS⟩

end OneFormCovering

section LinearFormRigidity

private lemma rpow_neg_antitone {x y ε : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hε : 0 < ε) :
    y ^ (-ε) ≤ x ^ (-ε) := by
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
  exact Real.rpow_le_rpow_of_nonpos hx_pos hxy (by linarith)

private lemma rpow_neg_le_one {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    x ^ (-ε) ≤ 1 := by
  simpa using rpow_neg_antitone (le_rfl : (1 : ℝ) ≤ 1) hx hε

private lemma phiForm_of_units {n : ℕ} (a : Fin n → ℚ) (k : Fin n) (u : Fin n → ℚ)
    (hu_pos : ∀ i, 0 < u i) (hu_unit : ∀ i, IsTwoThreeUnit (u i)) :
    phiForm a k u = |∑ i, (a i : ℝ) * (u i : ℝ)| / (u k : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu_prod : ∀ i, |(u i : ℝ)| * (padicNorm 2 (u i) : ℝ) * (padicNorm 3 (u i) : ℝ) = 1 :=
    fun i => unit_three_place_prod_eq_one (hu_unit i)
  have huk_pos : (0 : ℝ) < (u k : ℝ) := Rat.cast_pos.mpr (hu_pos k)
  have huk_abs : |(u k : ℝ)| = (u k : ℝ) := abs_of_pos huk_pos
  have hk23 : (padicNorm 2 (u k) : ℝ) * (padicNorm 3 (u k) : ℝ) = (u k : ℝ)⁻¹ := by
    have hk := hu_prod k
    rw [huk_abs, mul_assoc] at hk
    exact eq_inv_of_mul_eq_one_right hk
  have hprod_rest :
      (∏ i with i ≠ k, |(u i : ℝ)|) *
      (∏ i : Fin n, (padicNorm 2 (u i) : ℝ)) *
      (∏ i : Fin n, (padicNorm 3 (u i) : ℝ)) = (u k : ℝ)⁻¹ := by
    have h2split : (∏ i : Fin n, (padicNorm 2 (u i) : ℝ)) =
        (padicNorm 2 (u k) : ℝ) * ∏ i with i ≠ k, (padicNorm 2 (u i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      refine Finset.prod_congr (by ext i; simp [Finset.mem_erase, ne_comm]) fun _ _ => rfl
    have h3split : (∏ i : Fin n, (padicNorm 3 (u i) : ℝ)) =
        (padicNorm 3 (u k) : ℝ) * ∏ i with i ≠ k, (padicNorm 3 (u i) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      refine Finset.prod_congr (by ext i; simp [Finset.mem_erase, ne_comm]) fun _ _ => rfl
    have hrest : (∏ i with i ≠ k, |(u i : ℝ)|) *
        (∏ i with i ≠ k, (padicNorm 2 (u i) : ℝ)) *
        (∏ i with i ≠ k, (padicNorm 3 (u i) : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => hu_prod i
    calc
      (∏ i with i ≠ k, |(u i : ℝ)|) *
          (∏ i : Fin n, (padicNorm 2 (u i) : ℝ)) *
          (∏ i : Fin n, (padicNorm 3 (u i) : ℝ))
          = ((padicNorm 2 (u k) : ℝ) * (padicNorm 3 (u k) : ℝ)) *
            ((∏ i with i ≠ k, |(u i : ℝ)|) *
              (∏ i with i ≠ k, (padicNorm 2 (u i) : ℝ)) *
              (∏ i with i ≠ k, (padicNorm 3 (u i) : ℝ))) := by
            rw [h2split, h3split]; ring
      _ = (u k : ℝ)⁻¹ * 1 := by rw [hk23, hrest]
      _ = (u k : ℝ)⁻¹ := mul_one _
  dsimp only [phiForm]
  calc
    |∑ i, (a i : ℝ) * (u i : ℝ)| *
        (∏ i with i ≠ k, |(u i : ℝ)|) *
        (∏ i : Fin n, (padicNorm 2 (u i) : ℝ)) *
        (∏ i : Fin n, (padicNorm 3 (u i) : ℝ))
        = |∑ i, (a i : ℝ) * (u i : ℝ)| *
          ((∏ i with i ≠ k, |(u i : ℝ)|) *
            (∏ i : Fin n, (padicNorm 2 (u i) : ℝ)) *
            (∏ i : Fin n, (padicNorm 3 (u i) : ℝ))) := by ring
    _ = |∑ i, (a i : ℝ) * (u i : ℝ)| * (u k : ℝ)⁻¹ := by rw [hprod_rest]
    _ = |∑ i, (a i : ℝ) * (u i : ℝ)| / (u k : ℝ) := (div_eq_mul_inv _ _).symm

/-- Proposition 7.4 (Pure linear form rigidity): for `d ∈ ℚ^m` and `ε > 0`, there is `C > 0`
such that for all positive `{2, 3}`-units `u_1, ..., u_m ≥ t > 0`,
`∑ d_i u_i ≠ 0 → |∑ d_i u_i| ≥ C * t * H(u)^{-ε}`. -/
theorem linear_form_rigidity_pure (hSub : ThreePlaceSubspaceHypothesis) :
    ∀ (m : ℕ) (d : Fin m → ℚ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : Fin m → ℚ), (∀ i, 0 < u i) → (∀ i, IsTwoThreeUnit (u i)) →
          ∀ (t : ℝ), 0 < t → (∀ i, t ≤ (u i : ℝ)) →
            (∑ i, d i * u i) ≠ 0 →
            C * t * (ratHeight u) ^ (-ε) ≤ |∑ i, (d i : ℝ) * (u i : ℝ)| := by
  intro m
  induction m with
  | zero =>
    intro d ε _
    refine ⟨1, one_pos, fun u _ _ t _ _ hne => absurd (Fin.sum_univ_zero _) hne⟩
  | succ m ih =>
    intro d ε hε
    by_cases hm : m = 0
    · subst hm
      by_cases hd0 : d 0 = 0
      · refine ⟨1, one_pos, fun u _ _ t _ _ hne => ?_⟩
        exfalso; apply hne
        simp [hd0]
      · refine ⟨|(d 0 : ℝ)|, abs_pos.mpr (Rat.cast_ne_zero.mpr hd0),
            fun u _ _ t ht htu _ => ?_⟩
        have hH : (ratHeight u) ^ (-ε) ≤ 1 := rpow_neg_le_one (ratHeight_ge_one u) hε
        have hle : t * (ratHeight u) ^ (-ε) ≤ (u 0 : ℝ) := by
          calc
            t * (ratHeight u) ^ (-ε) ≤ t * 1 := mul_le_mul_of_nonneg_left hH ht.le
            _ = t := mul_one t
            _ ≤ (u 0 : ℝ) := htu 0
        calc
          |(d 0 : ℝ)| * t * (ratHeight u) ^ (-ε)
              = |(d 0 : ℝ)| * (t * (ratHeight u) ^ (-ε)) := by ring
          _ ≤ |(d 0 : ℝ)| * (u 0 : ℝ) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = |(d 0 : ℝ) * (u 0 : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (le_trans ht.le (htu 0))]
          _ = |∑ i : Fin 1, (d i : ℝ) * (u i : ℝ)| := by simp
    · by_cases hd : d = 0
      · refine ⟨1, one_pos, fun u _ _ t _ _ hne => ?_⟩
        exfalso; apply hne
        simp [hd]
      · have hdk : ∃ k : Fin (m + 1), d k ≠ 0 := by
          by_contra h
          push Not at h
          exact hd (funext h)
        obtain ⟨k, hdk⟩ := hdk
        obtain ⟨S, hS_ne, hS_cov⟩ :=
          one_form_cover_of_three_place hSub (m + 1) (by omega) d k hdk ε hε
        have hi0_ex : ∀ b : {b : Fin (m + 1) → ℚ // b ∈ S}, ∃ i0, b.1 i0 ≠ 0 := by
          intro b
          by_contra h
          push Not at h
          exact hS_ne b.1 b.2 (funext h)
        choose i0_of hi0_ne using hi0_ex
        let d_of : {b : Fin (m + 1) → ℚ // b ∈ S} → Fin m → ℚ := fun b j =>
          d (Fin.succAbove (i0_of b) j) -
            d (i0_of b) * b.1 (Fin.succAbove (i0_of b) j) / b.1 (i0_of b)
        have hih_b : ∀ b : {b : Fin (m + 1) → ℚ // b ∈ S},
            ∃ C_b : ℝ, 0 < C_b ∧
              ∀ (v : Fin m → ℚ), (∀ j, 0 < v j) → (∀ j, IsTwoThreeUnit (v j)) →
                ∀ (t : ℝ), 0 < t → (∀ j, t ≤ (v j : ℝ)) →
                  (∑ j, d_of b j * v j) ≠ 0 →
                  C_b * t * (ratHeight v) ^ (-ε) ≤ |∑ j, (d_of b j : ℝ) * (v j : ℝ)| :=
          fun b => ih (d_of b) ε hε
        choose C_of hC_pos hC_bound using hih_b
        let C : ℝ := if hS : S.Nonempty then
          min 1 (S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) C_of) else 1
        have hC_pos' : 0 < C := by
          dsimp only [C]
          split_ifs with hS
          · exact lt_min one_pos
              ((Finset.lt_inf'_iff (Finset.attach_nonempty_iff.mpr hS)).mpr fun b _ => hC_pos b)
          · exact one_pos
        have hC_le_one : C ≤ 1 := by
          dsimp only [C]
          split_ifs with hS
          · exact min_le_left _ _
          · exact le_rfl
        refine ⟨C, hC_pos', fun u hu_pos hu_unit t ht_pos htu hne => ?_⟩
        by_cases hphi : phiForm d k u < (ratHeight u) ^ (-ε)
        · have hu_ne : u ≠ 0 := fun h0 => by
            have := hu_pos k; rw [h0] at this; exact lt_irrefl 0 this
          obtain ⟨b, hbS, hbu⟩ := hS_cov u hu_ne
            (fun i => isTwoThreeInt_of_isTwoThreeUnit (hu_unit i)) hphi
          let bb : {b : Fin (m + 1) → ℚ // b ∈ S} := ⟨b, hbS⟩
          let i0 : Fin (m + 1) := i0_of bb
          let f : Fin m → Fin (m + 1) := Fin.succAbove i0
          have hbi0 : b i0 ≠ 0 := hi0_ne bb
          have hbu' : b i0 * u i0 + ∑ j : Fin m, b (f j) * u (f j) = 0 := by
            rwa [← Fin.sum_univ_succAbove (fun i => b i * u i) i0]
          have hu_i0 : u i0 = - ∑ j : Fin m, (b (f j) / b i0) * u (f j) := by
            have h1 : b i0 * u i0 = - ∑ j : Fin m, b (f j) * u (f j) :=
              eq_neg_of_add_eq_zero_left hbu'
            have h2 := congrArg (fun z => z / b i0) h1
            simp only [mul_div_cancel_left₀ _ hbi0, neg_div] at h2
            rw [h2, Finset.sum_div]
            calc
              -(∑ j : Fin m, b (f j) * u (f j) / b i0)
                  = ∑ j : Fin m, -(b (f j) * u (f j) / b i0) :=
                    (Finset.sum_neg_distrib (f := fun j : Fin m => b (f j) * u (f j) / b i0)).symm
              _ = -∑ j : Fin m, b (f j) / b i0 * u (f j) := by
                  rw [Finset.sum_neg_distrib]
                  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by ring)
          have hsum_eq : ∑ i : Fin (m + 1), d i * u i = ∑ j : Fin m, d_of bb j * u (f j) := by
            calc
              ∑ i : Fin (m + 1), d i * u i
                  = d i0 * u i0 + ∑ j : Fin m, d (f j) * u (f j) :=
                    Fin.sum_univ_succAbove (fun i => d i * u i) i0
              _ = (∑ j : Fin m, -(d i0 * (b (f j) / b i0) * u (f j))) +
                    ∑ j : Fin m, d (f j) * u (f j) := by
                  rw [hu_i0, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j : Fin m, d_of bb j * u (f j) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [d_of]; ring
          have hsum_ne' : ∑ j : Fin m, d_of bb j * u (f j) ≠ 0 := by
            rw [← hsum_eq]; exact hne
          have hbound_b := hC_bound bb (u ∘ f) (fun j => hu_pos (f j))
            (fun j => hu_unit (f j)) t ht_pos (fun j => htu (f j)) hsum_ne'
          have hH_le : ratHeight (u ∘ f) ≤ ratHeight u :=
            ratHeight_subvector_le u i0
          have hrpow : (ratHeight u) ^ (-ε) ≤ (ratHeight (u ∘ f)) ^ (-ε) :=
            rpow_neg_antitone (ratHeight_ge_one (u ∘ f)) hH_le hε
          have hC_le_Cb : C ≤ C_of bb := by
            dsimp only [C]
            have hS : S.Nonempty := ⟨b, hbS⟩
            rw [dite_eq_left hS]
            exact le_trans (min_le_right _ _) (Finset.inf'_le C_of (Finset.mem_attach S bb))
          have hsum_eq_R : |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ)| =
              |∑ j : Fin m, (d_of bb j : ℝ) * (u (f j) : ℝ)| := by
            have h := congrArg (Rat.cast : ℚ → ℝ) hsum_eq
            push_cast at h
            rw [h]
          rw [hsum_eq_R]
          calc
            C * t * (ratHeight u) ^ (-ε)
                ≤ C_of bb * t * (ratHeight u) ^ (-ε) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hC_le_Cb ht_pos.le) ?_
                  exact Real.rpow_nonneg (le_trans zero_le_one (ratHeight_ge_one u)) _
            _ ≤ C_of bb * t * (ratHeight (u ∘ f)) ^ (-ε) := by
                  refine mul_le_mul_of_nonneg_left hrpow ?_
                  exact mul_nonneg (hC_pos bb).le ht_pos.le
            _ ≤ |∑ j : Fin m, (d_of bb j : ℝ) * (u (f j) : ℝ)| := hbound_b
        · push Not at hphi
          rw [phiForm_of_units d k u hu_pos hu_unit] at hphi
          have huk_pos : (0 : ℝ) < (u k : ℝ) := Rat.cast_pos.mpr (hu_pos k)
          have hdiv : (u k : ℝ) * (ratHeight u) ^ (-ε) ≤
              |∑ i, (d i : ℝ) * (u i : ℝ)| := by
            rwa [le_div_iff₀ huk_pos, mul_comm] at hphi
          have hHrpow_nn : 0 ≤ (ratHeight u) ^ (-ε) :=
            Real.rpow_nonneg (le_trans zero_le_one (ratHeight_ge_one u)) _
          calc
            C * t * (ratHeight u) ^ (-ε)
                ≤ 1 * t * (ratHeight u) ^ (-ε) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le_one ht_pos.le)
                    hHrpow_nn
            _ = t * (ratHeight u) ^ (-ε) := by rw [one_mul]
            _ ≤ (u k : ℝ) * (ratHeight u) ^ (-ε) :=
                  mul_le_mul_of_nonneg_right (htu k) hHrpow_nn
            _ ≤ |∑ i, (d i : ℝ) * (u i : ℝ)| := hdiv

/-- Proposition 7.4 (Rigidity of small linear forms in `{2, 3}`-units): for `d ∈ ℚ^m` and
`ε > 0`, there is `C > 0` such that for all `N ∈ ℤ`, positive `{2, 3}`-units
`u_1, ..., u_m ≥ t` with `0 < t ≤ 1`,
`∑ d_i u_i - N ≠ 0 → |∑ d_i u_i - N| ≥ C * t * H(N : u_1 : ... : u_m)^{-ε}`. -/
theorem linear_form_rigidity (hSub : ThreePlaceSubspaceHypothesis) :
    ∀ (m : ℕ) (d : Fin m → ℚ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : Fin m → ℚ), (∀ i, 0 < u i) → (∀ i, IsTwoThreeUnit (u i)) →
          ∀ (N : ℤ) (t : ℝ), 0 < t → t ≤ 1 → (∀ i, t ≤ (u i : ℝ)) →
            (∑ i, d i * u i - (N : ℚ)) ≠ 0 →
            C * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) ≤
              |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := by
  intro m
  induction m with
  | zero =>
    intro d ε hε
    refine ⟨1, one_pos, fun u _ _ N t ht ht1 _ hne => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, neg_ne_zero] at hne
    have hN0 : N ≠ 0 := Int.cast_ne_zero.mp hne
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      have : 1 ≤ N.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN0)
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast this
    have hH : (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) ≤ 1 :=
      rpow_neg_le_one (ratHeight_ge_one _) hε
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, abs_neg]
    calc
      1 * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε)
          = t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) := by rw [one_mul]
      _ ≤ 1 * 1 := mul_le_mul ht1 hH
          (Real.rpow_nonneg (le_trans zero_le_one (ratHeight_ge_one _)) _) zero_le_one
      _ = 1 := mul_one 1
      _ ≤ |(N : ℝ)| := hN1
  | succ m ih =>
    intro d ε hε
    obtain ⟨C_pure, hC_pure_pos, hC_pure_bound⟩ :=
      linear_form_rigidity_pure hSub (m + 1) d ε hε
    let a : Fin (m + 2) → ℚ := Fin.cons (-1) d
    have ha0 : a 0 ≠ 0 := by simp [a]
    obtain ⟨S, hS_ne, hS_cov⟩ :=
      one_form_cover_of_three_place hSub (m + 2) (by omega) a 0 ha0 ε hε
    have hC_b_ex : ∀ b : {b : Fin (m + 2) → ℚ // b ∈ S},
        ∃ C_b : ℝ, 0 < C_b ∧
          ∀ (u : Fin (m + 1) → ℚ), (∀ i, 0 < u i) → (∀ i, IsTwoThreeUnit (u i)) →
            ∀ (N : ℤ) (t : ℝ), 0 < t → t ≤ 1 → (∀ i, t ≤ (u i : ℝ)) →
              (∑ j : Fin (m + 2), b.1 j * (Fin.cons (N : ℚ) u : Fin (m + 2) → ℚ) j = 0) →
              (∑ i, d i * u i - (N : ℚ)) ≠ 0 →
              C_b * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) ≤
                |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := by
      intro b
      by_cases hb0 : b.1 0 = 0
      · have hi0_ex : ∃ i0 : Fin (m + 1), b.1 i0.succ ≠ 0 := by
          by_contra h
          push Not at h
          apply hS_ne b.1 b.2
          exact funext (Fin.cases (motive := fun j => b.1 j = 0) hb0 h)
        obtain ⟨i0, hi0⟩ := hi0_ex
        let f : Fin m → Fin (m + 1) := Fin.succAbove i0
        let d_b : Fin m → ℚ := fun j =>
          d (f j) - d i0 * b.1 (f j).succ / b.1 i0.succ
        obtain ⟨C_b, hCb_pos, hCb_bound⟩ := ih d_b ε hε
        refine ⟨C_b, hCb_pos, fun u hu_pos hu_unit N t ht ht1 htu hbu hne => ?_⟩
        have hbu' : b.1 0 * (N : ℚ) + ∑ i : Fin (m + 1), b.1 i.succ * u i = 0 := by
          simpa [Fin.sum_univ_succ] using hbu
        rw [hb0, zero_mul, zero_add] at hbu'
        have hbu'' : b.1 i0.succ * u i0 + ∑ j : Fin m, b.1 (f j).succ * u (f j) = 0 := by
          rwa [← Fin.sum_univ_succAbove (fun i => b.1 i.succ * u i) i0]
        have hu_i0 : u i0 = - ∑ j : Fin m, (b.1 (f j).succ / b.1 i0.succ) * u (f j) := by
          have h1 : b.1 i0.succ * u i0 = - ∑ j : Fin m, b.1 (f j).succ * u (f j) :=
            eq_neg_of_add_eq_zero_left hbu''
          have h2 := congrArg (fun z => z / b.1 i0.succ) h1
          simp only [mul_div_cancel_left₀ _ hi0, neg_div] at h2
          rw [h2, Finset.sum_div]
          calc
            -(∑ j : Fin m, b.1 (f j).succ * u (f j) / b.1 i0.succ)
                = ∑ j : Fin m, -(b.1 (f j).succ * u (f j) / b.1 i0.succ) :=
                  (Finset.sum_neg_distrib
                    (f := fun j : Fin m => b.1 (f j).succ * u (f j) / b.1 i0.succ)).symm
            _ = -∑ j : Fin m, b.1 (f j).succ / b.1 i0.succ * u (f j) := by
                rw [Finset.sum_neg_distrib]
                refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by ring)
        have hsum_eq : ∑ i : Fin (m + 1), d i * u i - (N : ℚ) =
            ∑ j : Fin m, d_b j * u (f j) - (N : ℚ) := by
          congr 1
          calc
            ∑ i : Fin (m + 1), d i * u i
                = d i0 * u i0 + ∑ j : Fin m, d (f j) * u (f j) :=
                  Fin.sum_univ_succAbove (fun i => d i * u i) i0
            _ = (∑ j : Fin m, -(d i0 * (b.1 (f j).succ / b.1 i0.succ) * u (f j))) +
                  ∑ j : Fin m, d (f j) * u (f j) := by
                rw [hu_i0, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                congr 1
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin m, d_b j * u (f j) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [d_b]; ring
        have hne' : ∑ j : Fin m, d_b j * u (f j) - (N : ℚ) ≠ 0 := by
          rw [← hsum_eq]; exact hne
        have hbound := hCb_bound (u ∘ f) (fun j => hu_pos (f j)) (fun j => hu_unit (f j))
          N t ht ht1 (fun j => htu (f j)) hne'
        have hcons_eq : Fin.cons (N : ℚ) (u ∘ f) =
            fun j => (Fin.cons (N : ℚ) u : Fin (m + 2) → ℚ) (i0.succ.succAbove j) := by
          ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i0)]
          · simp [f, Fin.succ_succAbove_succ]
        have hH_le : ratHeight (Fin.cons (N : ℚ) (u ∘ f)) ≤
            ratHeight (Fin.cons (N : ℚ) u) := by
          rw [hcons_eq]
          exact ratHeight_subvector_le (Fin.cons (N : ℚ) u) i0.succ
        have hrpow : (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) ≤
            (ratHeight (Fin.cons (N : ℚ) (u ∘ f))) ^ (-ε) :=
          rpow_neg_antitone (ratHeight_ge_one _) hH_le hε
        have hsum_eq_R : |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ) - (N : ℝ)| =
            |∑ j : Fin m, (d_b j : ℝ) * (u (f j) : ℝ) - (N : ℝ)| := by
          have h := congrArg (Rat.cast : ℚ → ℝ) hsum_eq
          push_cast at h
          rw [h]
        rw [hsum_eq_R]
        calc
          C_b * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε)
              ≤ C_b * t * (ratHeight (Fin.cons (N : ℚ) (u ∘ f))) ^ (-ε) :=
                mul_le_mul_of_nonneg_left hrpow (mul_nonneg hCb_pos.le ht.le)
          _ ≤ |∑ j : Fin m, (d_b j : ℝ) * (u (f j) : ℝ) - (N : ℝ)| := hbound
      · let d_b : Fin (m + 1) → ℚ := fun i => d i + b.1 i.succ / b.1 0
        obtain ⟨C_b, hCb_pos, hCb_bound⟩ := linear_form_rigidity_pure hSub (m + 1) d_b ε hε
        refine ⟨C_b, hCb_pos, fun u hu_pos hu_unit N t ht ht1 htu hbu hne => ?_⟩
        have hbu' : b.1 0 * (N : ℚ) + ∑ i : Fin (m + 1), b.1 i.succ * u i = 0 := by
          simpa [Fin.sum_univ_succ] using hbu
        have hN_eq : (N : ℚ) = - ∑ i : Fin (m + 1), (b.1 i.succ / b.1 0) * u i := by
          have h1 : b.1 0 * (N : ℚ) = - ∑ i : Fin (m + 1), b.1 i.succ * u i :=
            eq_neg_of_add_eq_zero_left hbu'
          have h2 := congrArg (fun z => z / b.1 0) h1
          simp only [mul_div_cancel_left₀ _ hb0, neg_div] at h2
          rw [h2, Finset.sum_div]
          calc
            -(∑ i : Fin (m + 1), b.1 i.succ * u i / b.1 0)
                = ∑ i : Fin (m + 1), -(b.1 i.succ * u i / b.1 0) :=
                  (Finset.sum_neg_distrib
                    (f := fun i : Fin (m + 1) => b.1 i.succ * u i / b.1 0)).symm
            _ = -∑ i : Fin (m + 1), b.1 i.succ / b.1 0 * u i := by
                rw [Finset.sum_neg_distrib]
                refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
        have hsum_eq : ∑ i : Fin (m + 1), d i * u i - (N : ℚ) =
            ∑ i : Fin (m + 1), d_b i * u i := by
          rw [hN_eq, sub_neg_eq_add]
          simp only [d_b, add_mul, Finset.sum_add_distrib]
        have hne' : ∑ i : Fin (m + 1), d_b i * u i ≠ 0 := by
          rw [← hsum_eq]; exact hne
        have hbound := hCb_bound u hu_pos hu_unit t ht htu hne'
        have hH_le : ratHeight u ≤ ratHeight (Fin.cons (N : ℚ) u) := by
          have hu_eq : u = fun i =>
              (Fin.cons (N : ℚ) u : Fin (m + 2) → ℚ) ((0 : Fin (m + 2)).succAbove i) := by
            ext i; simp
          conv_lhs => rw [hu_eq]
          exact ratHeight_subvector_le (Fin.cons (N : ℚ) u) 0
        have hrpow : (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) ≤ (ratHeight u) ^ (-ε) :=
          rpow_neg_antitone (ratHeight_ge_one _) hH_le hε
        have hsum_eq_R : |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ) - (N : ℝ)| =
            |∑ i : Fin (m + 1), (d_b i : ℝ) * (u i : ℝ)| := by
          have h := congrArg (Rat.cast : ℚ → ℝ) hsum_eq
          push_cast at h
          rw [h]
        rw [hsum_eq_R]
        calc
          C_b * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε)
              ≤ C_b * t * (ratHeight u) ^ (-ε) :=
                mul_le_mul_of_nonneg_left hrpow (mul_nonneg hCb_pos.le ht.le)
          _ ≤ |∑ i : Fin (m + 1), (d_b i : ℝ) * (u i : ℝ)| := hbound
    choose C_of hC_pos hC_bound using hC_b_ex
    let C : ℝ := if hS : S.Nonempty then
      min 1 (min C_pure (S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) C_of)) else
      min 1 C_pure
    have hC_pos' : 0 < C := by
      dsimp only [C]
      split_ifs with hS
      · exact lt_min one_pos (lt_min hC_pure_pos
          ((Finset.lt_inf'_iff (Finset.attach_nonempty_iff.mpr hS)).mpr fun b _ => hC_pos b))
      · exact lt_min one_pos hC_pure_pos
    have hC_le_one : C ≤ 1 := by
      dsimp only [C]; split_ifs <;> exact min_le_left _ _
    have hC_le_pure : C ≤ C_pure := by
      dsimp only [C]; split_ifs
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact min_le_right _ _
    refine ⟨C, hC_pos', fun u hu_pos hu_unit N t ht ht1 htu hne => ?_⟩
    by_cases hN0 : N = 0
    · subst hN0
      have hne' : ∑ i : Fin (m + 1), d i * u i ≠ 0 := by simpa using hne
      have hbound := hC_pure_bound u hu_pos hu_unit t ht htu hne'
      have hH_le : ratHeight u ≤ ratHeight (Fin.cons (0 : ℚ) u) := by
        have hu_eq : u = fun i =>
          (Fin.cons (0 : ℚ) u : Fin (m + 2) → ℚ) ((0 : Fin (m + 2)).succAbove i) := by
          ext i; simp
        conv_lhs => rw [hu_eq]
        exact ratHeight_subvector_le (Fin.cons (0 : ℚ) u) 0
      have hrpow : (ratHeight (Fin.cons ((0 : ℤ) : ℚ) u)) ^ (-ε) ≤
          (ratHeight u) ^ (-ε) := by
        simpa using rpow_neg_antitone (ratHeight_ge_one _) hH_le hε
      simp only [Int.cast_zero, sub_zero]
      calc
        C * t * (ratHeight (Fin.cons ((0 : ℤ) : ℚ) u)) ^ (-ε)
            ≤ C_pure * t * (ratHeight (Fin.cons ((0 : ℤ) : ℚ) u)) ^ (-ε) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le_pure ht.le) ?_
              exact Real.rpow_nonneg (le_trans zero_le_one (ratHeight_ge_one _)) _
        _ ≤ C_pure * t * (ratHeight u) ^ (-ε) :=
              mul_le_mul_of_nonneg_left hrpow (mul_nonneg hC_pure_pos.le ht.le)
        _ ≤ |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ)| := hbound
    · by_cases hphi : phiForm a 0 (Fin.cons (N : ℚ) u) <
          (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε)
      · have hx_ne : (Fin.cons (N : ℚ) u : Fin (m + 2) → ℚ) ≠ 0 := fun h0 => by
          have := congrFun h0 0
          simp [hN0] at this
        have hx_23 : ∀ j : Fin (m + 2),
            IsTwoThreeInt ((Fin.cons (N : ℚ) u : Fin (m + 2) → ℚ) j) := by
          intro j
          refine Fin.cases (motive := fun j =>
              IsTwoThreeInt ((Fin.cons (N : ℚ) u : Fin (m + 2) → ℚ) j))
            ⟨N, 0, 0, by simp⟩ (fun i => isTwoThreeInt_of_isTwoThreeUnit (hu_unit i)) j
        obtain ⟨b, hbS, hbu⟩ := hS_cov (Fin.cons (N : ℚ) u) hx_ne hx_23 hphi
        have hC_le_b : C ≤ C_of ⟨b, hbS⟩ := by
          dsimp only [C]
          have hS : S.Nonempty := ⟨b, hbS⟩
          rw [dite_eq_left hS]
          exact le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (Finset.inf'_le C_of (Finset.mem_attach S ⟨b, hbS⟩)))
        have hbound := hC_bound ⟨b, hbS⟩ u hu_pos hu_unit N t ht ht1 htu hbu hne
        have hHrpow_nn : 0 ≤ (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) :=
          Real.rpow_nonneg (le_trans zero_le_one (ratHeight_ge_one _)) _
        calc
          C * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε)
              ≤ C_of ⟨b, hbS⟩ * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le_b ht.le) hHrpow_nn
          _ ≤ |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := hbound
      · push Not at hphi
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        let v : Fin (m + 2) → ℚ := Fin.cons (N : ℚ) u
        have hphi_le : phiForm a 0 v ≤
            |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := by
          have hu_prod : ∀ i, |(u i : ℝ)| * (padicNorm 2 (u i) : ℝ) *
              (padicNorm 3 (u i) : ℝ) = 1 :=
            fun i => unit_three_place_prod_eq_one (hu_unit i)
          have hsum_E : |∑ j : Fin (m + 2), (a j : ℝ) * (v j : ℝ)| =
              |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := by
            rw [Fin.sum_univ_succ]
            simp only [a, v, Fin.cons_zero, Fin.cons_succ, Rat.cast_neg, Rat.cast_one,
              Rat.cast_intCast]
            congr 1; ring
          have h2_0 : (padicNorm 2 (v 0) : ℝ) ≤ 1 := by
            simp only [v, Fin.cons_zero]
            exact_mod_cast padicNorm.of_int N
          have h3_0 : (padicNorm 3 (v 0) : ℝ) ≤ 1 := by
            simp only [v, Fin.cons_zero]
            exact_mod_cast padicNorm.of_int N
          have hprod_rest :
              (∏ j with j ≠ 0, |(v j : ℝ)|) *
              (∏ j : Fin (m + 2), (padicNorm 2 (v j) : ℝ)) *
              (∏ j : Fin (m + 2), (padicNorm 3 (v j) : ℝ)) ≤ 1 := by
            have h0_eq : (∏ j with j ≠ (0 : Fin (m + 2)), |(v j : ℝ)|) =
                ∏ i : Fin (m + 1), |(u i : ℝ)| := by
              refine (Finset.prod_bij (fun i _ => i.succ)
                (fun i _ => by simp)
                (fun _ _ _ _ h => Fin.succ_injective _ h)
                (fun j hj => by
                  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hj).2
                  exact ⟨i, Finset.mem_univ i, rfl⟩)
                (fun i _ => by simp [v])).symm
            have h2split : (∏ j : Fin (m + 2), (padicNorm 2 (v j) : ℝ)) =
                (padicNorm 2 (v 0) : ℝ) *
                  ∏ i : Fin (m + 1), (padicNorm 2 (u i) : ℝ) := by
              rw [Fin.prod_univ_succ]; simp [v]
            have h3split : (∏ j : Fin (m + 2), (padicNorm 3 (v j) : ℝ)) =
                (padicNorm 3 (v 0) : ℝ) *
                  ∏ i : Fin (m + 1), (padicNorm 3 (u i) : ℝ) := by
              rw [Fin.prod_univ_succ]; simp [v]
            have hrest : (∏ i : Fin (m + 1), |(u i : ℝ)|) *
                (∏ i : Fin (m + 1), (padicNorm 2 (u i) : ℝ)) *
                (∏ i : Fin (m + 1), (padicNorm 3 (u i) : ℝ)) = 1 := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              exact Finset.prod_eq_one fun i _ => hu_prod i
            have h20_nn : 0 ≤ (padicNorm 2 (v 0) : ℝ) := by
              exact_mod_cast padicNorm.nonneg _
            have h30_nn : 0 ≤ (padicNorm 3 (v 0) : ℝ) := by
              exact_mod_cast padicNorm.nonneg _
            calc
              (∏ j with j ≠ 0, |(v j : ℝ)|) *
                  (∏ j : Fin (m + 2), (padicNorm 2 (v j) : ℝ)) *
                  (∏ j : Fin (m + 2), (padicNorm 3 (v j) : ℝ))
                  = ((padicNorm 2 (v 0) : ℝ) * (padicNorm 3 (v 0) : ℝ)) *
                    ((∏ i : Fin (m + 1), |(u i : ℝ)|) *
                      (∏ i : Fin (m + 1), (padicNorm 2 (u i) : ℝ)) *
                      (∏ i : Fin (m + 1), (padicNorm 3 (u i) : ℝ))) := by
                    rw [h0_eq, h2split, h3split]; ring
              _ = (padicNorm 2 (v 0) : ℝ) * (padicNorm 3 (v 0) : ℝ) := by rw [hrest, mul_one]
              _ ≤ 1 * 1 := mul_le_mul h2_0 h3_0 h30_nn zero_le_one
              _ = 1 := mul_one 1
          dsimp only [phiForm]
          calc
            |∑ j : Fin (m + 2), (a j : ℝ) * (v j : ℝ)| *
                (∏ j with j ≠ 0, |(v j : ℝ)|) *
                (∏ j : Fin (m + 2), (padicNorm 2 (v j) : ℝ)) *
                (∏ j : Fin (m + 2), (padicNorm 3 (v j) : ℝ))
                = |∑ j : Fin (m + 2), (a j : ℝ) * (v j : ℝ)| *
                  ((∏ j with j ≠ 0, |(v j : ℝ)|) *
                    (∏ j : Fin (m + 2), (padicNorm 2 (v j) : ℝ)) *
                    (∏ j : Fin (m + 2), (padicNorm 3 (v j) : ℝ))) := by ring
            _ ≤ |∑ j : Fin (m + 2), (a j : ℝ) * (v j : ℝ)| * 1 :=
                  mul_le_mul_of_nonneg_left hprod_rest (abs_nonneg _)
            _ = |∑ i : Fin (m + 1), (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := by
                  rw [mul_one, hsum_E]
        have hHrpow_nn : 0 ≤ (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) :=
          Real.rpow_nonneg (le_trans zero_le_one (ratHeight_ge_one _)) _
        calc
          C * t * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε)
              ≤ 1 * 1 * (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hC_le_one ht1 ht.le zero_le_one)
                  hHrpow_nn
          _ = (ratHeight (Fin.cons (N : ℚ) u)) ^ (-ε) := by rw [one_mul, one_mul]
          _ ≤ phiForm a 0 (Fin.cons (N : ℚ) u) := hphi
          _ ≤ |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| := hphi_le

end LinearFormRigidity

section Irrationality

/-- Conclusion of Corollary 6.5 (Kruer–Kohlmeyer): if `c ∈ ℚ`, then for every sufficiently
late bracket parameter `L₀`, there exist `L ≥ L₀`, `T ≥ 0`, `m ≤ 404`, positive
`{2, 3}`-units `u_1, ..., u_m ≥ e^{-T}`, coefficients `d_i` from the 16-element set
`{±(180c - 32), ±3, ±6, ±15, ±60, ±84, ±105, ±168}`, and `N ∈ ℤ` such that
`0 < |∑ d_i u_i - N| ≤ e^{-T - L/200}` and `H(N : u_1 : ... : u_m) ≤ e^{27L}`. -/
def Corollary65Conclusion (c : ℝ) : Prop :=
  ∀ c_q : ℚ, (c_q : ℝ) = c →
    ∀ L0 : ℝ, ∃ (L T : ℝ) (m : ℕ) (u : Fin m → ℚ) (d : Fin m → ℚ) (N : ℤ),
      L0 ≤ L ∧ 0 ≤ T ∧ m ≤ 404 ∧
      (∀ i, 0 < u i) ∧ (∀ i, IsTwoThreeUnit (u i)) ∧
      (∀ i, Real.exp (-T) ≤ (u i : ℝ)) ∧
      (∀ i, d i ∈ ({180 * c_q - 32, -(180 * c_q - 32), 3, -3, 6, -6, 15, -15,
        60, -60, 84, -84, 105, -105, 168, -168} : Finset ℚ)) ∧
      0 < |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| ∧
      |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| ≤ Real.exp (-T - L / 200) ∧
      ratHeight (Fin.cons (N : ℚ) u) ≤ Real.exp (27 * L)

/-- Theorem 1.3 closing deduction: the three-place Subspace Theorem (via Proposition 7.4)
together with Corollary 6.5 implies `Irrational c`. -/
theorem irrational_of_corollary_6_5_and_rigidity (hSub : ThreePlaceSubspaceHypothesis)
    (c : ℝ) (h65 : Corollary65Conclusion c) : Irrational c := by
  classical
  rintro ⟨c_q, hc⟩
  let coeffSet : Finset ℚ := {180 * c_q - 32, -(180 * c_q - 32), 3, -3, 6, -6, 15, -15,
    60, -60, 84, -84, 105, -105, 168, -168}
  have hseq : ∀ n : ℕ, ∃ (L T : ℝ) (m : ℕ) (u : Fin m → ℚ) (d : Fin m → ℚ)
      (N : ℤ),
      (n : ℝ) ≤ L ∧ 0 ≤ T ∧ m ≤ 404 ∧
      (∀ i, 0 < u i) ∧ (∀ i, IsTwoThreeUnit (u i)) ∧
      (∀ i, Real.exp (-T) ≤ (u i : ℝ)) ∧
      (∀ i, d i ∈ coeffSet) ∧
      0 < |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| ∧
      |∑ i, (d i : ℝ) * (u i : ℝ) - (N : ℝ)| ≤ Real.exp (-T - L / 200) ∧
      ratHeight (Fin.cons (N : ℚ) u) ≤ Real.exp (27 * L) :=
    fun n => h65 c_q hc (n : ℝ)
  choose L T m u d N hL hT hm hu_pos hu_unit hu_lo hd_mem hE_pos hE_ub hH_ub using hseq
  let mFin : ℕ → Fin 405 := fun n => ⟨m n, Nat.lt_succ_of_le (hm n)⟩
  obtain ⟨m0, hm0_inf⟩ := Finite.exists_infinite_fiber mFin
  let I1 : Set ℕ := {n : ℕ | mFin n = m0}
  have hI1_inf : I1.Infinite := Set.infinite_coe_iff.mp hm0_inf
  have : Infinite I1 := hm0_inf
  let dSub : I1 → (Fin m0.val → {q : ℚ // q ∈ coeffSet}) := fun n i =>
    have hmn : m0.val = m n.1 := congrArg Fin.val n.2.symm
    ⟨d n.1 (Fin.cast hmn i), hd_mem n.1 (Fin.cast hmn i)⟩
  obtain ⟨d0, hd0_inf⟩ := Finite.exists_infinite_fiber dSub
  let dVec : Fin m0.val → ℚ := fun i => (d0 i).1
  have hε0 : (0 : ℝ) < 1 / 10800 := by norm_num
  obtain ⟨C, hC_pos, hC_bound⟩ := linear_form_rigidity hSub m0.val dVec (1 / 10800) hε0
  let N0 : ℕ := Nat.ceil (400 * Real.log (1 / C)) + 1
  have hI2_inf : ({n : I1 | dSub n = d0}).Infinite := Set.infinite_coe_iff.mp hd0_inf
  have hI2_nat_inf : (Subtype.val '' {n : I1 | dSub n = d0}).Infinite :=
    hI2_inf.image Subtype.val_injective.injOn
  obtain ⟨nVal, ⟨nSub, hnSub_eq, rfl⟩, hn_gt⟩ := hI2_nat_inf.exists_gt N0
  have hmn : m0.val = m nSub.1 := congrArg Fin.val nSub.2.symm
  let uVec : Fin m0.val → ℚ := fun i => u nSub.1 (Fin.cast hmn i)
  have hd_eq : ∀ i, dVec i = d nSub.1 (Fin.cast hmn i) := by
    intro i
    have hi := congrFun hnSub_eq i
    exact (congrArg Subtype.val hi).symm
  have hL_large : 400 * Real.log (1 / C) < L nSub.1 := by
    have h1 : 400 * Real.log (1 / C) < (N0 : ℝ) := by
      have hce : 400 * Real.log (1 / C) ≤ (Nat.ceil (400 * Real.log (1 / C)) : ℝ) :=
        Nat.le_ceil (400 * Real.log (1 / C))
      dsimp only [N0]; push_cast; linarith
    have h2 : (N0 : ℝ) < (nSub.1 : ℝ) := by exact_mod_cast hn_gt
    linarith [hL nSub.1]
  have hE_sum_eq : ∑ i : Fin m0.val, (dVec i : ℝ) * (uVec i : ℝ) - (N nSub.1 : ℝ) =
      ∑ i : Fin (m nSub.1), (d nSub.1 i : ℝ) * (u nSub.1 i : ℝ) - (N nSub.1 : ℝ) := by
    congr 1
    refine Finset.sum_equiv (Fin.castOrderIso hmn).toEquiv (fun _ => by simp) fun i _ => ?_
    simp [uVec, hd_eq i]
  have hE_q_ne : ∑ i : Fin m0.val, dVec i * uVec i - (N nSub.1 : ℚ) ≠ 0 := by
    intro h0
    have h0' := congrArg (Rat.cast : ℚ → ℝ) h0
    push_cast at h0'
    rw [hE_sum_eq] at h0'
    have := hE_pos nSub.1
    rw [h0', abs_zero] at this
    exact lt_irrefl 0 this
  have hcons_H : ratHeight (Fin.cons (N nSub.1 : ℚ) uVec) =
      ratHeight (Fin.cons (N nSub.1 : ℚ) (u nSub.1)) := by
    have hcast : ∀ (k1 k2 : ℕ) (hk : k1 = k2) (v : Fin k2 → ℚ),
        ratHeight (Fin.cons (N nSub.1 : ℚ) (fun i => v (Fin.cast hk i))) =
          ratHeight (Fin.cons (N nSub.1 : ℚ) v) := by
      intro k1 k2 hk v
      subst hk
      rfl
    exact hcast m0.val (m nSub.1) hmn (u nSub.1)
  have ht_pos : 0 < Real.exp (-T nSub.1) := Real.exp_pos _
  have ht_le1 : Real.exp (-T nSub.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hT nSub.1])
  have hrig := hC_bound uVec (fun i => hu_pos nSub.1 _) (fun i => hu_unit nSub.1 _)
    (N nSub.1) (Real.exp (-T nSub.1)) ht_pos ht_le1 (fun i => hu_lo nSub.1 _) hE_q_ne
  rw [hE_sum_eq, hcons_H] at hrig
  have hrpow_lb : Real.exp (-L nSub.1 / 400) ≤
      (ratHeight (Fin.cons (N nSub.1 : ℚ) (u nSub.1))) ^ (-(1 / 10800 : ℝ)) := by
    have h1 := rpow_neg_antitone (ratHeight_ge_one _) (hH_ub nSub.1) hε0
    have h2 : (Real.exp (27 * L nSub.1)) ^ (-(1 / 10800 : ℝ)) = Real.exp (-L nSub.1 / 400) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rwa [h2] at h1
  have hchain : C * Real.exp (-T nSub.1) * Real.exp (-L nSub.1 / 400) ≤
      Real.exp (-T nSub.1 - L nSub.1 / 200) := by
    calc
      C * Real.exp (-T nSub.1) * Real.exp (-L nSub.1 / 400)
          ≤ C * Real.exp (-T nSub.1) *
            (ratHeight (Fin.cons (N nSub.1 : ℚ) (u nSub.1))) ^ (-(1 / 10800 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow_lb (mul_nonneg hC_pos.le ht_pos.le)
      _ ≤ |∑ i, (d nSub.1 i : ℝ) * (u nSub.1 i : ℝ) - (N nSub.1 : ℝ)| := hrig
      _ ≤ Real.exp (-T nSub.1 - L nSub.1 / 200) := hE_ub nSub.1
  have hsplit : Real.exp (-T nSub.1 - L nSub.1 / 200) =
      Real.exp (-T nSub.1) * Real.exp (-L nSub.1 / 400) * Real.exp (-L nSub.1 / 400) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit] at hchain
  have hpos_fac : 0 < Real.exp (-T nSub.1) * Real.exp (-L nSub.1 / 400) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hC_le : C ≤ Real.exp (-L nSub.1 / 400) := by
    have h1 : C * (Real.exp (-T nSub.1) * Real.exp (-L nSub.1 / 400)) ≤
        Real.exp (-L nSub.1 / 400) * (Real.exp (-T nSub.1) * Real.exp (-L nSub.1 / 400)) := by
      linarith
    exact le_of_mul_le_mul_right h1 hpos_fac
  have hinv_C : Real.exp (L nSub.1 / 400) ≤ 1 / C := by
    rw [one_div]
    have hneg : Real.exp (L nSub.1 / 400) = (Real.exp (-L nSub.1 / 400))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hneg]
    exact inv_anti₀ hC_pos hC_le
  have hlog : L nSub.1 / 400 ≤ Real.log (1 / C) := by
    rw [← Real.exp_le_exp, Real.exp_log (one_div_pos.mpr hC_pos)]
    exact hinv_C
  linarith

end Irrationality

end Erdos1062
