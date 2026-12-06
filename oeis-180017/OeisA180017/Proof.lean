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
# Elementary proof of OEIS A180017 conjecture

We prove that for every integer `z`, there are infinitely many natural numbers `n` such that
`(Nat.digits 3 n).sum - (Nat.digits 2 n).sum = z`.

The proof is completely elementary (pure `ℕ` and `ℤ` arithmetic):
1. Carry-free additivity: if `2 ^ p ∣ M`, `3 ^ q ∣ M`, and `t < min (2 ^ p) (3 ^ q)`, then
   `diffSum (M + t) = diffSum M + diffSum t`.
2. Direct second-moment concentration of `diffSum (2 ^ p * 3 ^ q * c)` over `c < 3 ^ (12 * p)`
   via a three-case off-diagonal digit correlation bound (`O(p)` variance).
3. Window-filling induction propagating full coverage of `[-S, S]` by numbers `< min (2^p) (3^q)`
   from `(p, S)` to `(30 * p, ⌊1.35 * p⌋)` indefinitely, seeded by an explicit 4-stage bootstrap
   up to `(p = 10000, S = 2597)`.
-/

@[expose] public section

namespace OeisA180017Proof

/-- Sum of base-`b` digits of `n`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Difference between ternary and binary digit sums of `n`. -/
def diffSum (n : ℕ) : ℤ := (digitSum 3 n : ℤ) - (digitSum 2 n : ℤ)

/-! ### Section 1: Carry-free digit-sum additivity and fast divide-and-conquer evaluator -/

private lemma digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  simp [digitSum]

private lemma digitSum_eq_mod_add_div {b : ℕ} (hb : 1 < b) (n : ℕ) :
    digitSum b n = n % b + digitSum b (n / b) := by
  by_cases hn : n = 0
  · simp [hn, digitSum]
  · simp [digitSum, Nat.digits_eq_cons_digits_div hb hn]

private lemma digitSum_div_pow_add_mod_pow {b : ℕ} (hb : 1 < b) :
    ∀ k n : ℕ, digitSum b n = digitSum b (n % b ^ k) + digitSum b (n / b ^ k)
  | 0, n => by simp [Nat.mod_one, digitSum_zero]
  | k + 1, n => by
    have hb0 : 0 < b := by omega
    have hpow : b ^ (k + 1) = b * b ^ k := by ring
    have hmod_mod : n % b ^ (k + 1) % b = n % b := by
      rw [hpow]
      exact Nat.mod_mul_right_mod n b (b ^ k)
    have hmod_div : n % b ^ (k + 1) / b = (n / b) % b ^ k := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have hdiv_div : n / b ^ (k + 1) = (n / b) / b ^ k := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [digitSum_eq_mod_add_div hb n,
        digitSum_eq_mod_add_div hb (n % b ^ (k + 1)),
        hmod_mod, hmod_div, hdiv_div,
        digitSum_div_pow_add_mod_pow hb k (n / b)]
    omega

private lemma digitSum_mul_pow_add {b : ℕ} (hb : 1 < b) (k u t : ℕ) (ht : t < b ^ k) :
    digitSum b (b ^ k * u + t) = digitSum b u + digitSum b t := by
  have hpos : 0 < b ^ k := pow_pos (by omega) k
  rw [digitSum_div_pow_add_mod_pow hb k (b ^ k * u + t)]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, add_zero]
  omega

private lemma digitSum_mul_pow {b : ℕ} (hb : 1 < b) (k u : ℕ) :
    digitSum b (b ^ k * u) = digitSum b u := by
  have h := digitSum_mul_pow_add hb k u 0 (pow_pos (by omega) k)
  simpa [digitSum_zero] using h

private lemma diffSum_mul_pow_add {p q M t : ℕ} (hp : 2 ^ p ∣ M) (hq : 3 ^ q ∣ M)
    (ht2 : t < 2 ^ p) (ht3 : t < 3 ^ q) :
    diffSum (M + t) = diffSum M + diffSum t := by
  rcases hp with ⟨u, rfl⟩
  rcases hq with ⟨v, hv⟩
  unfold diffSum
  have h2 : digitSum 2 (2 ^ p * u + t) = digitSum 2 (2 ^ p * u) + digitSum 2 t := by
    rw [digitSum_mul_pow_add (by omega) p u t ht2, digitSum_mul_pow (by omega) p u]
  have h3 : digitSum 3 (2 ^ p * u + t) = digitSum 3 (2 ^ p * u) + digitSum 3 t := by
    rw [hv, digitSum_mul_pow_add (by omega) q v t ht3, digitSum_mul_pow (by omega) q v]
  omega

private lemma diffSum_two_pow_mul_three_pow (p q c : ℕ) :
    diffSum (2 ^ p * 3 ^ q * c) = (digitSum 3 (2 ^ p * c) : ℤ) - (digitSum 2 (3 ^ q * c) : ℤ) := by
  unfold diffSum
  have h2 : digitSum 2 (2 ^ p * 3 ^ q * c) = digitSum 2 (3 ^ q * c) := by
    rw [mul_assoc]
    exact digitSum_mul_pow (by omega) p (3 ^ q * c)
  have h3 : digitSum 3 (2 ^ p * 3 ^ q * c) = digitSum 3 (2 ^ p * c) := by
    have heq : 2 ^ p * 3 ^ q * c = 3 ^ q * (2 ^ p * c) := by ring
    rw [heq]
    exact digitSum_mul_pow (by omega) q (2 ^ p * c)
  rw [h2, h3]

private lemma digitSum_eq_sum_range {b : ℕ} (hb : 1 < b) :
    ∀ D n : ℕ, n < b ^ D → digitSum b n = ∑ j ∈ Finset.range D, (n / b ^ j) % b
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, digitSum_zero]
  | D + 1, n, hn => by
    have hb0 : 0 < b := by omega
    have hdiv : n / b < b ^ D := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      simpa [pow_succ] using hn
    rw [digitSum_eq_mod_add_div hb n, digitSum_eq_sum_range hb D (n / b) hdiv,
        Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, add_comm (n % b)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', Nat.div_div_eq_div_mul]

/-- Repeated squaring `sqPow b k = b ^ (2 ^ k)` without high-exponent `Nat.pow` reduction. -/
private def sqPow (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 =>
    let x := sqPow b k
    x * x

private lemma sqPow_eq (b : ℕ) : ∀ k, sqPow b k = b ^ (2 ^ k)
  | 0 => by simp [sqPow]
  | k + 1 => by
    simp only [sqPow, sqPow_eq b k, ← pow_add, pow_succ]
    congr 1
    ring

/-- Binary exponentiation `powBin b k e = b ^ e` for `e < 2 ^ k` (avoids `^` threshold). -/
private def powBin (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let half := powBin b k (e / 2)
    let sq := half * half
    if e % 2 = 0 then sq else b * sq

private lemma powBin_eq (b : ℕ) : ∀ k e, e < 2 ^ k → powBin b k e = b ^ e
  | 0, e, he => by
    have he0 : e = 0 := by simpa using he
    simp [he0, powBin]
  | k + 1, e, he => by
    have hhalf : e / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using he
    simp only [powBin, powBin_eq b k (e / 2) hhalf]
    have hdm := Nat.div_add_mod e 2
    split_ifs with hmod
    · rw [← pow_add]
      congr 1
      omega
    · rw [← pow_add, ← pow_succ']
      congr 1
      omega

/-- Fuel-based digit-sum evaluator (pure structural recursion for fast kernel reduction). -/
private def digitSumSmall (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % b + digitSumSmall b k (n / b)

private lemma digitSumSmall_eq {b : ℕ} (hb : 1 < b) :
    ∀ k n : ℕ, n < b ^ k → digitSumSmall b k n = digitSum b n
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, digitSumSmall, digitSum_zero]
  | k + 1, n, hn => by
    have hb0 : 0 < b := by omega
    have hdiv : n / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      simpa [pow_succ] using hn
    rw [digitSumSmall, digitSumSmall_eq hb k (n / b) hdiv, digitSum_eq_mod_add_div hb n]

/-- Fast divide-and-conquer digit sum evaluator for kernel verification of large powers. -/
private def digitSumSplit (b : ℕ) : ℕ → ℕ → ℕ
  | 0, n => digitSumSmall b 32 n
  | d + 1, n =>
    let B := sqPow (b ^ 32) d
    if n < B then digitSumSplit b d n
    else digitSumSplit b d (n / B) + digitSumSplit b d (n % B)

private lemma digitSumSplit_eq {b : ℕ} (hb : 1 < b) :
    ∀ d n : ℕ, n < b ^ (32 * 2 ^ d) → digitSumSplit b d n = digitSum b n
  | 0, n, hn => by
    simpa [digitSumSplit] using digitSumSmall_eq hb 32 n hn
  | d + 1, n, hn => by
    have hBeq : sqPow (b ^ 32) d = b ^ (32 * 2 ^ d) := by
      rw [sqPow_eq, ← pow_mul]
    have hBpos : 0 < b ^ (32 * 2 ^ d) := pow_pos (by omega) _
    have hBsq : b ^ (32 * 2 ^ (d + 1)) = b ^ (32 * 2 ^ d) * b ^ (32 * 2 ^ d) := by
      rw [← pow_add]
      congr 1
      ring
    simp only [digitSumSplit, hBeq]
    split_ifs with hlt
    · exact digitSumSplit_eq hb d n hlt
    · have hdiv : n / b ^ (32 * 2 ^ d) < b ^ (32 * 2 ^ d) := by
        rw [Nat.div_lt_iff_lt_mul hBpos, ← hBsq]
        exact hn
      have hmod : n % b ^ (32 * 2 ^ d) < b ^ (32 * 2 ^ d) := Nat.mod_lt n hBpos
      rw [digitSumSplit_eq hb d _ hdiv, digitSumSplit_eq hb d _ hmod, add_comm]
      exact (digitSum_div_pow_add_mod_pow hb (32 * 2 ^ d) n).symm

/-! ### Section 2: Elementary 3-case second-moment bounds -/

/-- Centered digit value: `2*d - 1 ∈ {-1, 1}` for `b = 2`, `d - 1 ∈ {-1, 0, 1}` for `b = 3`. -/
private def cdigit (b d : ℕ) : ℤ :=
  if b = 2 then 2 * (d : ℤ) - 1 else (d : ℤ) - 1

/-- Centered `j`-th base-`b` digit of `y`. -/
private def gdigit (b j y : ℕ) : ℤ := cdigit b ((y / b ^ j) % b)

private lemma cdigit_abs_le_one {b d : ℕ} (hb : b = 2 ∨ b = 3) (hd : d < b) :
    |cdigit b d| ≤ 1 := by
  rcases hb with rfl | rfl
  · simp only [cdigit, ↓reduceIte, abs_le]
    omega
  · simp only [cdigit, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, abs_le]
    omega

private lemma gdigit_abs_le_one {b : ℕ} (hb : b = 2 ∨ b = 3) (j y : ℕ) :
    |gdigit b j y| ≤ 1 := by
  apply cdigit_abs_le_one hb
  exact Nat.mod_lt _ (by omega)

private lemma gdigit_sq_le_one {b : ℕ} (hb : b = 2 ∨ b = 3) (j y : ℕ) :
    (gdigit b j y) ^ 2 ≤ 1 := by
  have h := gdigit_abs_le_one hb j y
  have h' : -(1 : ℤ) ≤ gdigit b j y ∧ gdigit b j y ≤ 1 := abs_le.mp h
  nlinarith

private lemma sum_cdigit {b : ℕ} (hb : b = 2 ∨ b = 3) :
    ∑ d ∈ Finset.range b, cdigit b d = 0 := by
  rcases hb with rfl | rfl <;> decide

private lemma gdigit_mod_pow {b : ℕ} (_hb : 1 < b) (j k y : ℕ) (hjk : j < k) :
    gdigit b j (y % b ^ k) = gdigit b j y := by
  unfold gdigit
  congr 1
  have hpow : b ^ k = b ^ j * (b * b ^ (k - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private lemma gdigit_periodic {b : ℕ} (hb : 1 < b) (j k y t : ℕ) (hjk : j < k) :
    gdigit b j (y + b ^ k * t) = gdigit b j y := by
  rw [← gdigit_mod_pow hb j k (y + b ^ k * t) hjk, Nat.add_mul_mod_self_left,
      gdigit_mod_pow hb j k y hjk]

private lemma gdigit_div_const {b : ℕ} (hb : 1 < b) {i j y : ℕ} (hij : i < j) :
    gdigit b j y = gdigit b j ((y / b ^ (i + 1)) * b ^ (i + 1)) := by
  unfold gdigit
  congr 2
  have hpow : b ^ j = b ^ (i + 1) * b ^ (j - (i + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (pow_pos (by omega) _)]

private lemma sum_range_mul_eq (a b : ℕ) (f : ℕ → ℤ) :
    ∑ y ∈ Finset.range (a * b), f y =
      ∑ q ∈ Finset.range a, ∑ r ∈ Finset.range b, f (b * q + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    ring

private lemma sum_gdigit_range_pow {b : ℕ} (hb : b = 2 ∨ b = 3) (i : ℕ) :
    ∑ y ∈ Finset.range (b ^ (i + 1)), gdigit b i y = 0 := by
  have hb0 : 0 < b := by omega
  have hpow : b ^ (i + 1) = b * b ^ i := by ring
  have hpos : 0 < b ^ i := pow_pos hb0 i
  rw [hpow, sum_range_mul_eq]
  calc
    ∑ d ∈ Finset.range b, ∑ r ∈ Finset.range (b ^ i), gdigit b i (b ^ i * d + r)
      = ∑ d ∈ Finset.range b, ∑ _r ∈ Finset.range (b ^ i), cdigit b d := by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hd hr
        unfold gdigit
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, add_zero, Nat.mod_eq_of_lt hd]
    _ = (b ^ i : ℤ) * ∑ d ∈ Finset.range b, cdigit b d := by
        simp [Finset.mul_sum]
    _ = 0 := by rw [sum_cdigit hb, mul_zero]

private lemma sum_gdigit_mul_range_pow {b : ℕ} (hb : b = 2 ∨ b = 3) {i j : ℕ} (hij : i < j) :
    ∑ y ∈ Finset.range (b ^ (j + 1)), gdigit b i y * gdigit b j y = 0 := by
  have hb1 : 1 < b := by omega
  have hpow : b ^ (j + 1) = b ^ (j - i) * b ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, sum_range_mul_eq]
  apply Finset.sum_eq_zero
  intro q _
  have hconst : ∀ r ∈ Finset.range (b ^ (i + 1)),
      gdigit b j (b ^ (i + 1) * q + r) = gdigit b j (q * b ^ (i + 1)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [gdigit_div_const hb1 hij (y := b ^ (i + 1) * q + r),
        Nat.mul_add_div (pow_pos (by omega) _), Nat.div_eq_of_lt hr, add_zero]
  have hmod : ∀ r ∈ Finset.range (b ^ (i + 1)),
      gdigit b i (b ^ (i + 1) * q + r) = gdigit b i r := by
    intro r _
    rw [add_comm]
    exact gdigit_periodic hb1 i (i + 1) r q (Nat.lt_succ_self i)
  calc
    ∑ r ∈ Finset.range (b ^ (i + 1)),
        gdigit b i (b ^ (i + 1) * q + r) * gdigit b j (b ^ (i + 1) * q + r)
      = ∑ r ∈ Finset.range (b ^ (i + 1)),
          gdigit b i r * gdigit b j (q * b ^ (i + 1)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hmod r hr, hconst r hr]
    _ = (∑ r ∈ Finset.range (b ^ (i + 1)), gdigit b i r) * gdigit b j (q * b ^ (i + 1)) := by
        rw [Finset.sum_mul]
    _ = 0 := by rw [sum_gdigit_range_pow hb i, zero_mul]

/-- Bijection `c ↦ (M * c) % m` on any contiguous interval of length `m` when `Nat.Coprime M m`. -/
private lemma sum_Ico_mul_mod {M m a : ℕ} (hm : 0 < m) (hcop : Nat.Coprime M m) (f : ℕ → ℤ) :
    ∑ c ∈ Finset.Ico a (a + m), f ((M * c) % m) = ∑ y ∈ Finset.range m, f y := by
  have hinj : Set.InjOn (fun c => (M * c) % m) (Finset.Ico a (a + m) : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hc₁ hc₂
    have hmodeq : M * c₁ ≡ M * c₂ [MOD m] := heq
    have hcmod : c₁ ≡ c₂ [MOD m] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmodeq
    have hlt1 : c₁ - a < m := by omega
    have hlt2 : c₂ - a < m := by omega
    have hsub : c₁ - a ≡ c₂ - a [MOD m] := by
      have h1 : a + (c₁ - a) = c₁ := by omega
      have h2 : a + (c₂ - a) = c₂ := by omega
      rw [← h1, ← h2] at hcmod
      exact Nat.ModEq.add_left_cancel' a hcmod
    change (c₁ - a) % m = (c₂ - a) % m at hsub
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hsub
    omega
  have himg : (Finset.Ico a (a + m)).image (fun c => (M * c) % m) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
    · rw [Finset.card_image_of_injOn hinj]
      simp
  rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]

private lemma sum_Ico_gdigit_full_period {b M i a : ℕ} (hb : b = 2 ∨ b = 3)
    (hcop : Nat.Coprime M b) :
    ∑ c ∈ Finset.Ico a (a + b ^ (i + 1)), gdigit b i (M * c) = 0 := by
  have hb1 : 1 < b := by omega
  have hm : 0 < b ^ (i + 1) := pow_pos (by omega) _
  have hcop' : Nat.Coprime M (b ^ (i + 1)) := hcop.pow_right _
  calc
    ∑ c ∈ Finset.Ico a (a + b ^ (i + 1)), gdigit b i (M * c)
      = ∑ c ∈ Finset.Ico a (a + b ^ (i + 1)), gdigit b i ((M * c) % b ^ (i + 1)) := by
        apply Finset.sum_congr rfl
        intro c _
        exact (gdigit_mod_pow hb1 i (i + 1) (M * c) (Nat.lt_succ_self i)).symm
    _ = ∑ y ∈ Finset.range (b ^ (i + 1)), gdigit b i y :=
        sum_Ico_mul_mod hm hcop' (gdigit b i)
    _ = 0 := sum_gdigit_range_pow hb i

private lemma sum_Ico_gdigit_mul_full_period {b M i j a : ℕ} (hb : b = 2 ∨ b = 3)
    (hcop : Nat.Coprime M b) (hij : i < j) :
    ∑ c ∈ Finset.Ico a (a + b ^ (j + 1)), gdigit b i (M * c) * gdigit b j (M * c) = 0 := by
  have hb1 : 1 < b := by omega
  have hm : 0 < b ^ (j + 1) := pow_pos (by omega) _
  have hcop' : Nat.Coprime M (b ^ (j + 1)) := hcop.pow_right _
  calc
    ∑ c ∈ Finset.Ico a (a + b ^ (j + 1)), gdigit b i (M * c) * gdigit b j (M * c)
      = ∑ c ∈ Finset.Ico a (a + b ^ (j + 1)),
          gdigit b i ((M * c) % b ^ (j + 1)) * gdigit b j ((M * c) % b ^ (j + 1)) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [gdigit_mod_pow hb1 i (j + 1) (M * c) (by omega),
            gdigit_mod_pow hb1 j (j + 1) (M * c) (Nat.lt_succ_self j)]
    _ = ∑ y ∈ Finset.range (b ^ (j + 1)), gdigit b i y * gdigit b j y :=
        sum_Ico_mul_mod hm hcop' (fun y => gdigit b i y * gdigit b j y)
    _ = 0 := sum_gdigit_mul_range_pow hb hij

/-- Splitting an interval `[a, a + L)` into `q` full blocks of size `m` plus a remainder `r < m`. -/
private lemma sum_Ico_zero_blocks {m : ℕ} (hm : 0 < m) (f : ℕ → ℤ)
    (hblock : ∀ s : ℕ, ∑ c ∈ Finset.Ico s (s + m), f c = 0) :
    ∀ a L : ℕ, ∑ c ∈ Finset.Ico a (a + L), f c =
      ∑ c ∈ Finset.Ico (a + m * (L / m)) (a + m * (L / m) + L % m), f c := by
  intro a L
  have hdiv : L = m * (L / m) + L % m := (Nat.div_add_mod L m).symm
  have hzero : ∀ q : ℕ, ∑ c ∈ Finset.Ico a (a + m * q), f c = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hle : a ≤ a + m * q := by omega
      have hle2 : a + m * q ≤ a + m * (q + 1) := by
        have : m * (q + 1) = m * q + m := by ring
        omega
      rw [← Finset.sum_Ico_consecutive f hle hle2, ih, zero_add]
      have heq : a + m * (q + 1) = (a + m * q) + m := by ring
      rw [heq, hblock]
  have hle1 : a ≤ a + m * (L / m) := by omega
  have hle2 : a + m * (L / m) ≤ a + L := by omega
  rw [← Finset.sum_Ico_consecutive f hle1 hle2, hzero (L / m), zero_add]
  congr 1
  rw [add_assoc, ← hdiv]

private lemma abs_sum_Ico_gdigit_le {b M i a L : ℕ} (hb : b = 2 ∨ b = 3)
    (hcop : Nat.Coprime M b) :
    |∑ c ∈ Finset.Ico a (a + L), gdigit b i (M * c)| ≤ (b ^ (i + 1) : ℤ) := by
  have hm : 0 < b ^ (i + 1) := pow_pos (by omega) _
  rw [sum_Ico_zero_blocks hm (fun c => gdigit b i (M * c))
      (fun s => sum_Ico_gdigit_full_period hb hcop)]
  calc
    |∑ c ∈ Finset.Ico (a + b ^ (i + 1) * (L / b ^ (i + 1)))
        (a + b ^ (i + 1) * (L / b ^ (i + 1)) + L % b ^ (i + 1)), gdigit b i (M * c)|
      ≤ ∑ c ∈ Finset.Ico (a + b ^ (i + 1) * (L / b ^ (i + 1)))
          (a + b ^ (i + 1) * (L / b ^ (i + 1)) + L % b ^ (i + 1)), |gdigit b i (M * c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Finset.Ico (a + b ^ (i + 1) * (L / b ^ (i + 1)))
          (a + b ^ (i + 1) * (L / b ^ (i + 1)) + L % b ^ (i + 1)), (1 : ℤ) :=
        Finset.sum_le_sum (fun c _ => gdigit_abs_le_one hb i (M * c))
    _ = (L % b ^ (i + 1) : ℤ) := by simp
    _ ≤ (b ^ (i + 1) : ℤ) := by exact_mod_cast le_of_lt (Nat.mod_lt L hm)

/-- Case 1 (exact divisibility): when `b ^ (j + 1) ∣ N`, the off-diagonal sum vanishes. -/
private lemma sum_range_gdigit_mul_eq_zero_of_dvd {b M N i j : ℕ} (hb : b = 2 ∨ b = 3)
    (hcop : Nat.Coprime M b) (hij : i < j) (hdvd : b ^ (j + 1) ∣ N) :
    ∑ c ∈ Finset.range N, gdigit b i (M * c) * gdigit b j (M * c) = 0 := by
  have hm : 0 < b ^ (j + 1) := pow_pos (by omega) _
  rw [← Nat.Ico_zero_eq_range]
  have h := sum_Ico_zero_blocks hm (fun c => gdigit b i (M * c) * gdigit b j (M * c))
    (fun s => sum_Ico_gdigit_mul_full_period hb hcop hij) 0 N
  have hmod : N % b ^ (j + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simpa [hmod] using h

/-- Case 1 (base 2 general `N`): remainder block bound `≤ 2 ^ j` via `min r (2^(j+1) - r)`. -/
private lemma abs_sum_range_gdigit_mul_two_le {M N i j : ℕ} (hcop : Nat.Coprime M 2)
    (hij : i < j) :
    |∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c)| ≤ (2 ^ j : ℤ) := by
  let m := 2 ^ (j + 1)
  have hm : 0 < m := pow_pos (by omega) _
  let f : ℕ → ℤ := fun c => gdigit 2 i (M * c) * gdigit 2 j (M * c)
  have hfull : ∀ s : ℕ, ∑ c ∈ Finset.Ico s (s + m), f c = 0 :=
    fun s => sum_Ico_gdigit_mul_full_period (Or.inl rfl) hcop hij
  have hf1 : ∀ c, |f c| ≤ 1 := by
    intro c
    simp only [f, abs_mul]
    have h1 := gdigit_abs_le_one (Or.inl rfl) i (M * c)
    have h2 := gdigit_abs_le_one (Or.inl rfl) j (M * c)
    have h1' : 0 ≤ |gdigit 2 i (M * c)| := abs_nonneg _
    have h2' : 0 ≤ |gdigit 2 j (M * c)| := abs_nonneg _
    nlinarith
  rw [← Nat.Ico_zero_eq_range]
  have hred := sum_Ico_zero_blocks hm f hfull 0 N
  simp only [zero_add] at hred
  change |∑ c ∈ Finset.Ico 0 N, f c| ≤ (2 ^ j : ℤ)
  rw [hred]
  set s := m * (N / m)
  set r := N % m
  have hr : r < m := Nat.mod_lt N hm
  have hm2 : m = 2 ^ j + 2 ^ j := by simp [m, pow_succ]; ring
  by_cases hle : r ≤ 2 ^ j
  · calc
      |∑ c ∈ Finset.Ico s (s + r), f c|
        ≤ ∑ c ∈ Finset.Ico s (s + r), |f c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.Ico s (s + r), (1 : ℤ) := Finset.sum_le_sum (fun c _ => hf1 c)
      _ = (r : ℤ) := by simp
      _ ≤ (2 ^ j : ℤ) := by exact_mod_cast hle
  · have hsplit := Finset.sum_Ico_consecutive f (m := s) (n := s + r) (k := s + m)
      (by omega) (by omega)
    rw [hfull s] at hsplit
    have hneg : ∑ c ∈ Finset.Ico s (s + r), f c = -(∑ c ∈ Finset.Ico (s + r) (s + m), f c) := by
      omega
    rw [hneg, abs_neg]
    calc
      |∑ c ∈ Finset.Ico (s + r) (s + m), f c|
        ≤ ∑ c ∈ Finset.Ico (s + r) (s + m), |f c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.Ico (s + r) (s + m), (1 : ℤ) := Finset.sum_le_sum (fun c _ => hf1 c)
      _ = ((s + m) - (s + r) : ℕ) := by simp
      _ ≤ (2 ^ j : ℤ) := by exact_mod_cast (by omega : (s + m) - (s + r) ≤ 2 ^ j)

/-- Elementary count of multiples of `M` in `[A, A + L)` lies in `[L / M, L / M + 1]`. -/
private lemma mul_interval_count_bounds {M : ℕ} (hM : 0 < M) (A L : ℕ) :
    L / M ≤ (A + L + M - 1) / M - (A + M - 1) / M ∧
    (A + L + M - 1) / M - (A + M - 1) / M ≤ L / M + 1 := by
  have h1 : A + L + M - 1 = (A + M - 1 + L % M) + (L / M) * M := by
    have hdm := Nat.div_add_mod L M
    have hmul : (L / M) * M = M * (L / M) := mul_comm _ _
    omega
  rw [h1, Nat.add_mul_div_right _ _ hM]
  have hlt : L % M < M := Nat.mod_lt L hM
  have hlo : (A + M - 1) / M ≤ (A + M - 1 + L % M) / M :=
    Nat.div_le_div_right (by omega)
  have hhi : (A + M - 1 + L % M) / M ≤ (A + M - 1) / M + 1 := by
    have hle : A + M - 1 + L % M ≤ (A + M - 1) + 1 * M := by omega
    calc
      (A + M - 1 + L % M) / M ≤ ((A + M - 1) + 1 * M) / M := Nat.div_le_div_right hle
      _ = (A + M - 1) / M + 1 := Nat.add_mul_div_right _ _ hM
  exact ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le_iff_le_add.mpr (by linarith)⟩

/-- The fiber `{c < N | (M * c) / B = k}` equals a contiguous `Finset.Ico`. -/
private lemma filter_mul_div_eq_Ico {M N B : ℕ} (hM : 0 < M) (hB : 0 < B) (k : ℕ) :
    (Finset.range N).filter (fun c => (M * c) / B = k) =
      Finset.Ico (min N ((k * B + M - 1) / M)) (min N (((k + 1) * B + M - 1) / M)) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨hcN, hdiv⟩
    have hlo : k * B ≤ M * c := by
      have := Nat.div_mul_le_self (M * c) B
      rw [hdiv] at this
      exact this
    have hhi : M * c < (k + 1) * B := by
      have := Nat.lt_div_mul_add (a := M * c) hB
      rw [hdiv] at this
      linarith
    have h1 : (k * B + M - 1) / M ≤ c := by
      rw [Nat.div_le_iff_le_mul_add_pred hM]
      have : M * c = c * M := mul_comm M c
      omega
    have h2 : c < ((k + 1) * B + M - 1) / M := by
      have hle : c + 1 ≤ ((k + 1) * B + M - 1) / M := by
        rw [Nat.le_div_iff_mul_le hM]
        have : (c + 1) * M = M * c + M := by ring
        omega
      omega
    exact ⟨min_le_of_right_le h1, ⟨hcN, h2⟩⟩
  · rintro ⟨hmin, hcN, h2⟩
    have h1 : (k * B + M - 1) / M ≤ c :=
      (min_le_iff.mp hmin).resolve_left (by omega)
    have hlo : k * B ≤ M * c := by
      rw [Nat.div_le_iff_le_mul_add_pred hM] at h1
      have : M * c = c * M := mul_comm M c
      omega
    have hhi : M * c < (k + 1) * B := by
      have hle : c + 1 ≤ ((k + 1) * B + M - 1) / M := by omega
      rw [Nat.le_div_iff_mul_le hM] at hle
      have : (c + 1) * M = M * c + M := by ring
      omega
    refine ⟨hcN, ?_⟩
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
    · exact (Nat.le_div_iff_mul_le hB).mpr hlo

/-- Exact fiber `{c | (M * c) / B = k}` when `(k + 1) * B ≤ M * N`. -/
private lemma filter_mul_div_eq_Ico_complete {M N B : ℕ} (hM : 0 < M) (hB : 0 < B) {k : ℕ}
    (hk : (k + 1) * B ≤ M * N) :
    (Finset.range N).filter (fun c => (M * c) / B = k) =
      Finset.Ico ((k * B + M - 1) / M) (((k + 1) * B + M - 1) / M) := by
  rw [filter_mul_div_eq_Ico hM hB k]
  have hhi : ((k + 1) * B + M - 1) / M ≤ N := by
    rw [Nat.div_le_iff_le_mul_add_pred hM]
    have : M * N = N * M := mul_comm M N
    omega
  have hlo : (k * B + M - 1) / M ≤ N := by
    refine le_trans (Nat.div_le_div_right ?_) hhi
    have : k * B ≤ (k + 1) * B := by nlinarith
    omega
  rw [min_eq_right hlo, min_eq_right hhi]

/-- Case 2 bound: partition `[0, M * N)` into `b ^ j`-blocks where `gdigit b j` is constant. -/
private lemma abs_sum_range_gdigit_mul_case2 {b M N i j : ℕ} (hb : b = 2 ∨ b = 3)
    (hM : 0 < M) (hcop : Nat.Coprime M b) :
    |∑ c ∈ Finset.range N, gdigit b i (M * c) * gdigit b j (M * c)| ≤
      ((M * N / b ^ j + 1 : ℕ) : ℤ) * (b ^ (i + 1) : ℤ) := by
  have hb0 : 0 < b := by omega
  have hB : 0 < b ^ j := pow_pos hb0 j
  have hmaps : ∀ c ∈ Finset.range N, (M * c) / b ^ j ∈ Finset.range (M * N / b ^ j + 1) := by
    intro c hc
    rw [Finset.mem_range] at hc ⊢
    have : M * c ≤ M * N := Nat.mul_le_mul_left M (le_of_lt hc)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    |∑ k ∈ Finset.range (M * N / b ^ j + 1),
        ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ j = k),
          gdigit b i (M * c) * gdigit b j (M * c)|
      ≤ ∑ k ∈ Finset.range (M * N / b ^ j + 1),
          |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ j = k),
            gdigit b i (M * c) * gdigit b j (M * c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (M * N / b ^ j + 1), (b ^ (i + 1) : ℤ) := by
        apply Finset.sum_le_sum
        intro k _
        have hconst : ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ j = k),
            gdigit b i (M * c) * gdigit b j (M * c) =
            (∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ j = k),
              gdigit b i (M * c)) * cdigit b (k % b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.mem_filter] at hc
          simp [gdigit, hc.2]
        rw [hconst, abs_mul, filter_mul_div_eq_Ico hM hB k]
        set lo := min N ((k * b ^ j + M - 1) / M)
        set hi := min N (((k + 1) * b ^ j + M - 1) / M)
        have hle : lo ≤ hi := by
          apply min_le_min_left
          apply Nat.div_le_div_right
          have : k * b ^ j ≤ (k + 1) * b ^ j := by nlinarith
          omega
        have hIco : Finset.Ico lo hi = Finset.Ico lo (lo + (hi - lo)) := by
          congr 1; omega
        rw [hIco]
        have h1 := abs_sum_Ico_gdigit_le (i := i) (a := lo) (L := hi - lo) hb hcop
        have h2 := cdigit_abs_le_one hb (Nat.mod_lt k hb0)
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) h2) (by exact_mod_cast h1)
    _ = ((M * N / b ^ j + 1 : ℕ) : ℤ) * (b ^ (i + 1) : ℤ) := by simp

/-- Case 3 bound: partition `[0, M * N)` into `b ^ (i + 1)`-blocks where `gdigit b j` is const. -/
private lemma abs_sum_range_gdigit_mul_case3 {b M N i j : ℕ} (hb : b = 2 ∨ b = 3)
    (hM : 0 < M) (hij : i < j) :
    |∑ c ∈ Finset.range N, gdigit b i (M * c) * gdigit b j (M * c)| ≤
      (M * N / b ^ (i + 1) : ℤ) + (b ^ (i + 1) / M : ℤ) + 1 := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hBi : 0 < b ^ i := pow_pos hb0 i
  have hB : 0 < b ^ (i + 1) := pow_pos hb0 (i + 1)
  set Q := M * N / b ^ (i + 1)
  have hmaps : ∀ c ∈ Finset.range N, (M * c) / b ^ (i + 1) ∈ Finset.range (Q + 1) := by
    intro c hc
    rw [Finset.mem_range] at hc ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left M (le_of_lt hc)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ]
  -- Bound the Q complete blocks (each ≤ 1) and the single remainder block m = Q (≤ b^(i+1)/M + 1)
  have hrem : |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q),
      gdigit b i (M * c) * gdigit b j (M * c)| ≤ (b ^ (i + 1) / M : ℤ) + 1 := by
    calc
      |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q),
          gdigit b i (M * c) * gdigit b j (M * c)|
        ≤ ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q),
            |gdigit b i (M * c) * gdigit b j (M * c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q), (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro c _
          rw [abs_mul]
          have h1 := gdigit_abs_le_one hb i (M * c)
          have h2 := gdigit_abs_le_one hb j (M * c)
          have h1' : 0 ≤ |gdigit b i (M * c)| := abs_nonneg _
          have h2' : 0 ≤ |gdigit b j (M * c)| := abs_nonneg _
          nlinarith
      _ = (((Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q)).card : ℤ) := by simp
      _ ≤ (b ^ (i + 1) / M : ℤ) + 1 := by
          rw [filter_mul_div_eq_Ico hM hB Q, Nat.card_Ico]
          have hcard_le : min N (((Q + 1) * b ^ (i + 1) + M - 1) / M) -
              min N ((Q * b ^ (i + 1) + M - 1) / M) ≤
              ((Q + 1) * b ^ (i + 1) + M - 1) / M - (Q * b ^ (i + 1) + M - 1) / M := by
            omega
          have hcnt := (mul_interval_count_bounds hM (Q * b ^ (i + 1)) (b ^ (i + 1))).2
          have heq : Q * b ^ (i + 1) + b ^ (i + 1) = (Q + 1) * b ^ (i + 1) := by ring
          rw [heq] at hcnt
          exact_mod_cast le_trans hcard_le hcnt
  have hcomplete : ∀ m ∈ Finset.range Q,
      |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
        gdigit b i (M * c) * gdigit b j (M * c)| ≤ 1 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm_le : (m + 1) * b ^ (i + 1) ≤ M * N := by
      have hQ : Q * b ^ (i + 1) ≤ M * N := Nat.div_mul_le_self _ _
      exact le_trans (Nat.mul_le_mul_right _ hm) hQ
    -- Pull out constant gdigit b j (m * b ^ (i + 1))
    have hpull : ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
        gdigit b i (M * c) * gdigit b j (M * c) =
        (∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
          gdigit b i (M * c)) * gdigit b j (m * b ^ (i + 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [gdigit_div_const hb1 hij (y := M * c), hc.2]
    rw [hpull, abs_mul]
    -- Split the fiber into b subintervals of length b ^ i
    have hmaps_d : ∀ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
        ((M * c) / b ^ i) % b ∈ Finset.range b :=
      fun c _ => Finset.mem_range.mpr (Nat.mod_lt _ hb0)
    have hsplit : ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
        gdigit b i (M * c) =
        ∑ d ∈ Finset.range b,
          ((((m * b + d + 1) * b ^ i + M - 1) / M - ((m * b + d) * b ^ i + M - 1) / M : ℕ) : ℤ) *
            cdigit b d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_d]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_range] at hd
      have hfilt : ((Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m)).filter
          (fun c => ((M * c) / b ^ i) % b = d) =
          (Finset.range N).filter (fun c => (M * c) / b ^ i = m * b + d) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hcN, h1⟩, h2⟩
          refine ⟨hcN, ?_⟩
          have hpow : b ^ (i + 1) = b ^ i * b := by ring
          rw [hpow, ← Nat.div_div_eq_div_mul] at h1
          have hdm := Nat.div_add_mod ((M * c) / b ^ i) b
          rw [h1, h2, mul_comm b m] at hdm
          omega
        · rintro ⟨hcN, h⟩
          refine ⟨⟨hcN, ?_⟩, ?_⟩
          · have hpow : b ^ (i + 1) = b ^ i * b := by ring
            rw [hpow, ← Nat.div_div_eq_div_mul, h, mul_comm m b,
                Nat.mul_add_div hb0, Nat.div_eq_of_lt hd, add_zero]
          · rw [h, mul_comm m b, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      have hconst_d : ∀ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ i = m * b + d),
          gdigit b i (M * c) = cdigit b d := by
        intro c hc
        rw [Finset.mem_filter] at hc
        simp [gdigit, hc.2, mul_comm m b, Nat.mod_eq_of_lt hd]
      rw [hfilt, Finset.sum_congr rfl hconst_d, Finset.sum_const, nsmul_eq_mul]
      have hsub_le : (m * b + d + 1) * b ^ i ≤ M * N := by
        have h1 : m * b + d + 1 ≤ (m + 1) * b := by nlinarith
        calc
          (m * b + d + 1) * b ^ i ≤ ((m + 1) * b) * b ^ i := Nat.mul_le_mul_right _ h1
          _ = (m + 1) * b ^ (i + 1) := by ring
          _ ≤ M * N := hm_le
      rw [filter_mul_div_eq_Ico_complete hM hBi hsub_le, Nat.card_Ico]
    have hinner : |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
        gdigit b i (M * c)| ≤ 1 := by
      rw [hsplit]
      set q0 := b ^ i / M
      have hcnt : ∀ d < b,
          q0 ≤ ((m * b + d + 1) * b ^ i + M - 1) / M - ((m * b + d) * b ^ i + M - 1) / M ∧
          ((m * b + d + 1) * b ^ i + M - 1) / M - ((m * b + d) * b ^ i + M - 1) / M ≤ q0 + 1 := by
        intro d _
        have h := mul_interval_count_bounds hM ((m * b + d) * b ^ i) (b ^ i)
        have heq : (m * b + d) * b ^ i + b ^ i = (m * b + d + 1) * b ^ i := by ring
        rw [heq] at h
        exact h
      rcases hb with rfl | rfl
      · have h0 := hcnt 0 (by omega)
        have h1 := hcnt 1 (by omega)
        simp only [add_zero] at h0
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, cdigit]
        norm_num
        rw [abs_le]
        omega
      · have h0 := hcnt 0 (by omega)
        have h1 := hcnt 1 (by omega)
        have h2 := hcnt 2 (by omega)
        simp only [add_zero] at h0
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, cdigit]
        norm_num
        rw [abs_le]
        omega
    have hgj := gdigit_abs_le_one hb j (m * b ^ (i + 1))
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hgj) hinner
  have hqsum : |∑ m ∈ Finset.range Q,
      ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
        gdigit b i (M * c) * gdigit b j (M * c)| ≤ (Q : ℤ) := by
    calc
      |∑ m ∈ Finset.range Q,
          ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
            gdigit b i (M * c) * gdigit b j (M * c)|
        ≤ ∑ m ∈ Finset.range Q,
            |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
              gdigit b i (M * c) * gdigit b j (M * c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range Q, (1 : ℤ) := Finset.sum_le_sum hcomplete
      _ = (Q : ℤ) := by simp
  calc
    |∑ m ∈ Finset.range Q,
        ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
          gdigit b i (M * c) * gdigit b j (M * c) +
      ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q),
        gdigit b i (M * c) * gdigit b j (M * c)|
      ≤ |∑ m ∈ Finset.range Q,
          ∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = m),
            gdigit b i (M * c) * gdigit b j (M * c)| +
        |∑ c ∈ (Finset.range N).filter (fun c => (M * c) / b ^ (i + 1) = Q),
          gdigit b i (M * c) * gdigit b j (M * c)| := abs_add_le _ _
    _ ≤ (Q : ℤ) + ((b ^ (i + 1) / M : ℤ) + 1) := add_le_add hqsum hrem
    _ = (M * N / b ^ (i + 1) : ℤ) + (b ^ (i + 1) / M : ℤ) + 1 := by simp [Q, add_assoc]

/-! ### Section 2b: Elementary geometric series helpers in `ℕ` and full second-moment bounds -/

private lemma sum_pow_two_le (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma two_mul_sum_pow_three_le (k : ℕ) : 2 * ∑ i ∈ Finset.range k, 3 ^ i ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, pow_succ]; omega

private lemma sum_weighted_pow_two_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (J - i) * 2 ^ (i + 1) ≤ 4 * 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : ∑ i ∈ Finset.range (J + 1), (J + 1 - i) * 2 ^ (i + 1) =
        ∑ i ∈ Finset.range J, (J - i) * 2 ^ (i + 1) + ∑ i ∈ Finset.range (J + 1), 2 ^ (i + 1) := by
      rw [Finset.sum_range_succ (fun i => (J + 1 - i) * 2 ^ (i + 1)),
          Finset.sum_range_succ (fun i => 2 ^ (i + 1))]
      have hsub : ∑ i ∈ Finset.range J, (J + 1 - i) * 2 ^ (i + 1) =
          ∑ i ∈ Finset.range J, (J - i) * 2 ^ (i + 1) + ∑ i ∈ Finset.range J, 2 ^ (i + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : J + 1 - i = (J - i) + 1 := by omega
        rw [h1, add_mul, one_mul]
      simp only [Nat.add_sub_cancel_left, one_mul]
      omega
    have hgeom : ∑ i ∈ Finset.range (J + 1), 2 ^ (i + 1) ≤ 4 * 2 ^ J := by
      have h2 : ∑ i ∈ Finset.range (J + 1), 2 ^ (i + 1) =
          2 * ∑ i ∈ Finset.range (J + 1), 2 ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [h2]
      have := sum_pow_two_le (J + 1)
      rw [pow_succ] at this
      omega
    rw [hsplit, pow_succ]
    omega

private lemma four_mul_sum_weighted_pow_three_le (K : ℕ) :
    4 * ∑ i ∈ Finset.range K, (K - i) * 3 ^ (i + 1) ≤ 9 * 3 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : ∑ i ∈ Finset.range (K + 1), (K + 1 - i) * 3 ^ (i + 1) =
        ∑ i ∈ Finset.range K, (K - i) * 3 ^ (i + 1) + ∑ i ∈ Finset.range (K + 1), 3 ^ (i + 1) := by
      rw [Finset.sum_range_succ (fun i => (K + 1 - i) * 3 ^ (i + 1)),
          Finset.sum_range_succ (fun i => 3 ^ (i + 1))]
      have hsub : ∑ i ∈ Finset.range K, (K + 1 - i) * 3 ^ (i + 1) =
          ∑ i ∈ Finset.range K, (K - i) * 3 ^ (i + 1) + ∑ i ∈ Finset.range K, 3 ^ (i + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : K + 1 - i = (K - i) + 1 := by omega
        rw [h1, add_mul, one_mul]
      simp only [Nat.add_sub_cancel_left, one_mul]
      omega
    have hgeom : 2 * ∑ i ∈ Finset.range (K + 1), 3 ^ (i + 1) ≤ 9 * 3 ^ K := by
      have h3 : ∑ i ∈ Finset.range (K + 1), 3 ^ (i + 1) =
          3 * ∑ i ∈ Finset.range (K + 1), 3 ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [h3]
      have := two_mul_sum_pow_three_le (K + 1)
      rw [pow_succ] at this
      omega
    rw [hsplit, mul_add, pow_succ]
    omega

private lemma sum_div_pow_two_le (A m : ℕ) : ∑ k ∈ Finset.range m, A / 2 ^ k ≤ 2 * A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hstep : ∑ k ∈ Finset.range m, A / 2 ^ (k + 1) = ∑ k ∈ Finset.range m, (A / 2) / 2 ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hstep, pow_zero, Nat.div_one]
    have := ih (A / 2)
    omega

private lemma two_mul_sum_div_pow_three_le (A m : ℕ) :
    2 * ∑ k ∈ Finset.range m, A / 3 ^ k ≤ 3 * A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hstep : ∑ k ∈ Finset.range m, A / 3 ^ (k + 1) = ∑ k ∈ Finset.range m, (A / 3) / 3 ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hstep, pow_zero, Nat.div_one]
    have := ih (A / 3)
    omega

/-- Expansion `(∑_{j < n} x j)^2 = ∑_{j < n} (x j)^2 + 2 * ∑_{j < n} ∑_{i < j} x i * x j`. -/
private lemma sq_sum_range (n : ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ Finset.range n, x j) ^ 2 =
      ∑ j ∈ Finset.range n, (x j) ^ 2 +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, x i * x j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ (fun j => (x j) ^ 2),
        Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range j, x i * x j),
        mul_assoc (2 : ℤ), Finset.sum_mul]
    ring

private lemma sum_range_triangle_swap (K : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range j, f i =
      ∑ i ∈ Finset.range K, (K - i) * f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range j, f i), ih,
        Finset.sum_range_succ (fun i => (K + 1 - i) * f i),
        Finset.sum_range_succ (fun i => f i)]
    simp only [Nat.add_sub_cancel_left, one_mul]
    have hsub : ∑ i ∈ Finset.range K, (K + 1 - i) * f i =
        ∑ i ∈ Finset.range K, (K - i) * f i + ∑ i ∈ Finset.range K, f i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : K + 1 - i = (K - i) + 1 := by omega
      rw [h1, add_mul, one_mul]
    omega

private lemma succ_le_two_pow {p : ℕ} (hp : 1 ≤ p) : p + 1 ≤ 2 ^ p := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have := ih (by omega)
      rw [pow_succ]
      omega

private lemma three_mul_add_two_le_three_pow {L : ℕ} (hL : 5 ≤ L) : 3 * (L + 2) ≤ 3 ^ L := by
  induction L with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ≤ 4
    · have : n = 4 := by omega
      subst this
      norm_num
    · have := ih (by omega)
      rw [pow_succ]
      omega

private lemma sq_le_three_pow {L : ℕ} (hL : 5 ≤ L) : L * L ≤ 3 ^ L := by
  induction L with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ≤ 4
    · have : n = 4 := by omega
      subst this
      norm_num
    · have := ih (by omega)
      rw [pow_succ]
      nlinarith

private lemma two_mul_succ_le_two_pow {p : ℕ} (hp : 3 ≤ p) : 2 * (p + 1) ≤ 2 ^ p := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ≤ 2
    · have : n = 2 := by omega
      subst this
      norm_num
    · have := ih (by omega)
      rw [pow_succ]
      omega

private lemma lt_two_pow_pred {M : ℕ} (hM : 3 ≤ M) : M < 2 ^ (M - 1) := by
  induction M with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ≤ 2
    · have : n = 2 := by omega
      subst this
      norm_num
    · have := ih (by omega)
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      omega

private lemma poly_le_two_pow_base2 {L : ℕ} (hL : 9 ≤ L) : (L + 4) * (L + 1) ≤ 2 * 2 ^ L := by
  induction L with
  | zero => omega
  | succ n ih =>
    by_cases hn : n ≤ 8
    · have : n = 8 := by omega
      subst this
      norm_num
    · have := ih (by omega)
      rw [pow_succ]
      nlinarith

private lemma mul_add_le_three_pow {p L : ℕ} (hp : 1 ≤ p) (hM2 : (2 ^ p) ^ 2 ≤ 3 ^ L) :
    (p + 1) * (L + p) ≤ 3 ^ L := by
  by_cases hL3 : L ≤ 4
  · have h3L : 3 ^ L ≤ 81 := by interval_cases L <;> norm_num
    have hM9 : 2 ^ p ≤ 9 := by
      have : (2 ^ p) ^ 2 ≤ 81 := le_trans hM2 h3L
      nlinarith
    have hp3 : p ≤ 3 := by
      by_contra hgt
      have : 2 ^ 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases L <;> interval_cases p <;> (norm_num at hM2; try norm_num)
  · have h3L_big : 3 * (L + 2) ≤ 3 ^ L := three_mul_add_two_le_three_pow (by omega)
    have hLsq : L * L ≤ 3 ^ L := sq_le_three_pow (by omega)
    by_cases hp3 : p ≤ 2
    · interval_cases p <;> omega
    · have h2p : 2 * (p + 1) ≤ 2 ^ p := two_mul_succ_le_two_pow (by omega)
      have h1'' : (2 * ((p + 1) * L)) ^ 2 ≤ (3 ^ L) ^ 2 := by
        have hML : (2 * (p + 1)) ^ 2 * L ^ 2 ≤ (2 ^ p) ^ 2 * 3 ^ L :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2p 2) (by simpa [sq] using hLsq)
        have hNN : (2 ^ p) ^ 2 * 3 ^ L ≤ 3 ^ L * 3 ^ L := Nat.mul_le_mul_right (3 ^ L) hM2
        calc
          (2 * ((p + 1) * L)) ^ 2 = (2 * (p + 1)) ^ 2 * L ^ 2 := by ring
          _ ≤ 3 ^ L * 3 ^ L := le_trans hML hNN
          _ = (3 ^ L) ^ 2 := by ring
      have h2'' : 2 * ((p + 1) * L) ≤ 3 ^ L := by nlinarith
      have h3'' : 2 * ((p + 1) * p) ≤ 3 ^ L := by
        have : 2 * ((p + 1) * p) ≤ (2 * (p + 1)) * (2 * (p + 1)) := by nlinarith
        have : (2 * (p + 1)) ^ 2 ≤ (2 ^ p) ^ 2 := Nat.pow_le_pow_left h2p 2
        nlinarith
      nlinarith

/-- Base-3 second-moment bound: `∑_{c < 3^L} (s₃(2^p * c) - (K + 1))^2 ≤ (2*K - L + 39) * 3^L`. -/
private lemma second_moment_base3 {p L : ℕ} (hp : 1 ≤ p) (hM2 : (2 ^ p) ^ 2 ≤ 3 ^ L) :
    let N := 3 ^ L
    let M := 2 ^ p
    let K := Nat.log 3 (M * N)
    ∑ c ∈ Finset.range N, ((digitSum 3 (M * c) : ℤ) - (K + 1 : ℤ)) ^ 2 ≤
      ((2 * K - L + 39 : ℕ) : ℤ) * (N : ℤ) := by
  intro N M K
  have hMpos : 0 < M := pow_pos (by omega) p
  have hNpos : 0 < N := pow_pos (by omega) L
  have hMNpos : 0 < M * N := Nat.mul_pos hMpos hNpos
  have hcop : Nat.Coprime M 3 := Nat.Coprime.pow_left p (by decide)
  have hKL : L ≤ K := by
    apply Nat.le_log_of_pow_le (by omega)
    exact Nat.le_mul_of_pos_left N hMpos
  have hKp : K - L ≤ p := by
    have hlt : M * N < 3 ^ (L + p + 1) := by
      have h23 : 2 ^ p < 3 ^ (p + 1) := by
        calc
          2 ^ p < 3 ^ p := Nat.pow_lt_pow_left (by omega) (by omega)
          _ < 3 ^ (p + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self p)
      calc
        M * N = 2 ^ p * 3 ^ L := rfl
        _ < 3 ^ (p + 1) * 3 ^ L := Nat.mul_lt_mul_of_pos_right h23 hNpos
        _ = 3 ^ (L + p + 1) := by rw [← pow_add]; congr 1; omega
    have := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hMNpos) hlt
    omega
  have hKlt : ∀ c ∈ Finset.range N, M * c < 3 ^ (K + 1) := by
    intro c hc
    rw [Finset.mem_range] at hc
    exact lt_trans (Nat.mul_lt_mul_of_pos_left hc hMpos)
      (Nat.lt_pow_succ_log_self (by omega) (M * N))
  have hrewrite : ∀ c ∈ Finset.range N,
      (digitSum 3 (M * c) : ℤ) - (K + 1 : ℤ) =
        ∑ j ∈ Finset.range (K + 1), gdigit 3 j (M * c) := by
    intro c hc
    rw [digitSum_eq_sum_range (by omega) (K + 1) (M * c) (hKlt c hc), Nat.cast_sum]
    simp only [gdigit, cdigit, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl (fun c hc => by rw [hrewrite c hc])]
  simp_rw [sq_sum_range (K + 1)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Diagonal bound: ≤ (K + 1) * N
  have hdiag : ∑ c ∈ Finset.range N, ∑ j ∈ Finset.range (K + 1), (gdigit 3 j (M * c)) ^ 2 ≤
      ((K + 1 : ℕ) : ℤ) * (N : ℤ) := by
    calc
      ∑ c ∈ Finset.range N, ∑ j ∈ Finset.range (K + 1), (gdigit 3 j (M * c)) ^ 2
        ≤ ∑ _c ∈ Finset.range N, ∑ _j ∈ Finset.range (K + 1), (1 : ℤ) :=
          Finset.sum_le_sum fun c _ =>
            Finset.sum_le_sum fun j _ => gdigit_sq_le_one (Or.inr rfl) j (M * c)
      _ = ((K + 1 : ℕ) : ℤ) * (N : ℤ) := by simp [mul_comm]
  -- Swap sums in off-diagonal term
  have hswap : ∑ c ∈ Finset.range N, ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range j,
      gdigit 3 i (M * c) * gdigit 3 j (M * c) =
      ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  rw [hswap]
  -- Split j into j < L (zero!) and L ≤ j ≤ K
  have hsplit_j : ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) =
      ∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) := by
    rw [← Nat.Ico_zero_eq_range (K + 1),
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le L) (by omega : L ≤ K + 1)]
    have hzero : ∑ j ∈ Finset.Ico 0 L, ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      exact sum_range_gdigit_mul_eq_zero_of_dvd (Or.inr rfl) hcop hi
        (Nat.pow_dvd_pow 3 (by omega))
    rw [hzero, zero_add]
  rw [hsplit_j]
  -- Split i into i ≤ i0 (Case 2) and i0 < i (Case 3), where i0 = Nat.log 3 M
  set i0 := Nat.log 3 M
  have hi0_le : 3 ^ i0 ≤ M := Nat.pow_log_le_self 3 (by omega)
  have hi0_lt : M < 3 ^ (i0 + 1) := Nat.lt_pow_succ_log_self (by omega) M
  have hinner_bound : ∀ j ∈ Finset.Ico L (K + 1),
      ∑ i ∈ Finset.range j, ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) ≤
        ((M * N / 3 ^ j + 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1) : ℕ) : ℤ) +
        (∑ i ∈ Finset.Ico (i0 + 1) j,
          ((M * N / 3 ^ (i + 1) : ℤ) + (3 ^ (i + 1) / M : ℤ) + 1)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hsplit_i : ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) =
        ∑ i ∈ Finset.range (min j (i0 + 1)),
          ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) +
        ∑ i ∈ Finset.Ico (i0 + 1) j,
          ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c) := by
      by_cases hle : i0 + 1 ≤ j
      · rw [min_eq_right hle, ← Nat.Ico_zero_eq_range j, ← Nat.Ico_zero_eq_range (i0 + 1),
            Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle]
      · have hge : j ≤ i0 + 1 := by omega
        rw [min_eq_left hge, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    rw [hsplit_i]
    apply add_le_add
    · calc
        ∑ i ∈ Finset.range (min j (i0 + 1)),
            ∑ c ∈ Finset.range N, gdigit 3 i (M * c) * gdigit 3 j (M * c)
          ≤ ∑ i ∈ Finset.range (min j (i0 + 1)),
              ((M * N / 3 ^ j + 1 : ℕ) : ℤ) * (3 ^ (i + 1) : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            exact le_trans (le_abs_self _) (abs_sum_range_gdigit_mul_case2 (Or.inr rfl) hMpos hcop)
        _ ≤ ∑ i ∈ Finset.range (i0 + 1),
              ((M * N / 3 ^ j + 1 : ℕ) : ℤ) * (3 ^ (i + 1) : ℤ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (min_le_right _ _)
            · intro i _ _; positivity
        _ = ((M * N / 3 ^ j + 1 : ℕ) : ℤ) *
              ((∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1) : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
    · apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact le_trans (le_abs_self _) (abs_sum_range_gdigit_mul_case3 (Or.inr rfl) hMpos hi.2)
  have hoff_le := Finset.sum_le_sum hinner_bound
  rw [Finset.sum_add_distrib] at hoff_le
  -- Bound Case 2 sum over j ∈ [L, K]
  have hS_i0 : ∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1) ≤ 5 * M := by
    have h1 : ∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1) =
        3 * ∑ i ∈ Finset.range (i0 + 1), 3 ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have h2 := two_mul_sum_pow_three_le (i0 + 1)
    rw [pow_succ] at h2
    omega
  have hS_j2 : ∑ j ∈ Finset.Ico L (K + 1), (M * N / 3 ^ j + 1) ≤ 2 * M + (K - L + 1) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.Ico L (K + 1), M * N / 3 ^ j ≤ 2 * M := by
      have hshift : ∑ j ∈ Finset.Ico L (K + 1), M * N / 3 ^ j =
          ∑ u ∈ Finset.range (K - L + 1), M / 3 ^ u := by
        rw [Finset.sum_Ico_eq_sum_range]
        have heq : K + 1 - L = K - L + 1 := by omega
        rw [heq]
        apply Finset.sum_congr rfl
        intro u _
        have hpow : 3 ^ (L + u) = 3 ^ L * 3 ^ u := pow_add 3 L u
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hNpos]
      rw [hshift]
      have := two_mul_sum_div_pow_three_le M (K - L + 1)
      omega
    have h2 : ∑ _j ∈ Finset.Ico L (K + 1), 1 = K - L + 1 := by simp; omega
    omega
  have hcase2 : 2 * ∑ j ∈ Finset.Ico L (K + 1),
      ((M * N / 3 ^ j + 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1) : ℕ) : ℤ) ≤
      30 * (N : ℤ) := by
    rw [← Finset.sum_mul]
    have hKLM : K - L + 1 ≤ M := by
      have hp2 := succ_le_two_pow hp
      omega
    have hnat : 2 * ((∑ j ∈ Finset.Ico L (K + 1), (M * N / 3 ^ j + 1)) *
        ∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1)) ≤ 30 * N := by
      calc
        2 * ((∑ j ∈ Finset.Ico L (K + 1), (M * N / 3 ^ j + 1)) *
            ∑ i ∈ Finset.range (i0 + 1), 3 ^ (i + 1))
          ≤ 2 * ((2 * M + (K - L + 1)) * (5 * M)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hS_j2 hS_i0)
        _ ≤ 2 * ((2 * M + M) * (5 * M)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_right _ (by omega)
        _ = 30 * M ^ 2 := by ring
        _ ≤ 30 * N := Nat.mul_le_mul_left 30 hM2
    exact_mod_cast hnat
  -- Bound Case 3 sum: split the 3 terms
  have hcase3_split : ∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.Ico (i0 + 1) j,
        ((M * N / 3 ^ (i + 1) : ℤ) + (3 ^ (i + 1) / M : ℤ) + 1) =
      (∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (M * N / 3 ^ (i + 1) : ℤ)) +
      (∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (3 ^ (i + 1) / M : ℤ)) +
      (∑ j ∈ Finset.Ico L (K + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, (1 : ℤ)) := by
    simp only [Finset.sum_add_distrib]
  -- Case 3 term 1: 2 * sum ≤ (K - L + 1) * N
  have hcase3_t1 : 2 * ∑ j ∈ Finset.Ico L (K + 1),
      ∑ i ∈ Finset.Ico (i0 + 1) j, (M * N / 3 ^ (i + 1) : ℤ) ≤
      ((K - L + 1 : ℕ) : ℤ) * (N : ℤ) := by
    have hinner1 : ∀ j ∈ Finset.Ico L (K + 1),
        2 * ∑ i ∈ Finset.Ico (i0 + 1) j, (M * N / 3 ^ (i + 1) : ℕ) ≤ N := by
      intro j _
      rw [Finset.sum_Ico_eq_sum_range]
      have hterm : ∀ u ∈ Finset.range (j - (i0 + 1)),
          M * N / 3 ^ (i0 + 1 + u + 1) ≤ (N / 3) / 3 ^ u := by
        intro u _
        have hpow : 3 ^ (i0 + 1 + u + 1) = 3 ^ (i0 + 1) * (3 * 3 ^ u) := by
          rw [← pow_succ', ← pow_add, add_assoc]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        apply Nat.div_le_div_right
        rw [Nat.div_le_iff_le_mul_add_pred (pow_pos (by omega) _)]
        have hle : M * N ≤ 3 ^ (i0 + 1) * N := Nat.mul_le_mul_right N (le_of_lt hi0_lt)
        omega
      calc
        2 * ∑ u ∈ Finset.range (j - (i0 + 1)), M * N / 3 ^ (i0 + 1 + u + 1)
          ≤ 2 * ∑ u ∈ Finset.range (j - (i0 + 1)), (N / 3) / 3 ^ u :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum hterm)
        _ ≤ 3 * (N / 3) := two_mul_sum_div_pow_three_le (N / 3) _
        _ ≤ N := Nat.mul_div_le N 3
    have hnat : 2 * ∑ j ∈ Finset.Ico L (K + 1),
        ∑ i ∈ Finset.Ico (i0 + 1) j, M * N / 3 ^ (i + 1) ≤ (K - L + 1) * N := by
      rw [Finset.mul_sum]
      calc
        ∑ j ∈ Finset.Ico L (K + 1), 2 * ∑ i ∈ Finset.Ico (i0 + 1) j, M * N / 3 ^ (i + 1)
          ≤ ∑ _j ∈ Finset.Ico L (K + 1), N := Finset.sum_le_sum hinner1
        _ = (K - L + 1) * N := by simp; omega
    exact_mod_cast hnat
  -- Case 3 term 2: 2 * sum ≤ 5 * N
  have hcase3_t2 : 2 * ∑ j ∈ Finset.Ico L (K + 1),
      ∑ i ∈ Finset.Ico (i0 + 1) j, (3 ^ (i + 1) / M : ℤ) ≤ 5 * (N : ℤ) := by
    have hnat : 2 * ∑ j ∈ Finset.Ico L (K + 1),
        ∑ i ∈ Finset.Ico (i0 + 1) j, (3 ^ (i + 1) / M) ≤ 5 * N := by
      have hle1 : ∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (3 ^ (i + 1) / M) ≤
          ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range j, (3 ^ (i + 1) / M) := by
        calc
          ∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (3 ^ (i + 1) / M)
            ≤ ∑ j ∈ Finset.Ico L (K + 1), ∑ i ∈ Finset.range j, (3 ^ (i + 1) / M) := by
              apply Finset.sum_le_sum
              intro j _
              exact Finset.sum_le_sum_of_subset (fun i hi => by
                rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr hi.2)
          _ ≤ ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range j, (3 ^ (i + 1) / M) := by
              exact Finset.sum_le_sum_of_subset (fun j hj => by
                rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2)
      have hswap_nat := sum_range_triangle_swap K (fun i => 3 ^ (i + 1) / M)
      have hmul_div : M * ∑ i ∈ Finset.range K, (K - i) * (3 ^ (i + 1) / M) ≤
          ∑ i ∈ Finset.range K, (K - i) * 3 ^ (i + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        calc
          M * ((K - i) * (3 ^ (i + 1) / M)) = (K - i) * (M * (3 ^ (i + 1) / M)) := by ring
          _ ≤ (K - i) * 3 ^ (i + 1) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      have h3K : 3 ^ K ≤ M * N := Nat.pow_log_le_self 3 (by omega)
      have h4 := four_mul_sum_weighted_pow_three_le K
      have hfinal : 4 * M * (∑ i ∈ Finset.range K, (K - i) * (3 ^ (i + 1) / M)) ≤ 9 * (M * N) := by
        calc
          4 * M * (∑ i ∈ Finset.range K, (K - i) * (3 ^ (i + 1) / M))
            = 4 * (M * ∑ i ∈ Finset.range K, (K - i) * (3 ^ (i + 1) / M)) := by ring
          _ ≤ 4 * ∑ i ∈ Finset.range K, (K - i) * 3 ^ (i + 1) := Nat.mul_le_mul_left 4 hmul_div
          _ ≤ 9 * 3 ^ K := h4
          _ ≤ 9 * (M * N) := Nat.mul_le_mul_left 9 h3K
      have hdiv4 : 4 * (∑ i ∈ Finset.range K, (K - i) * (3 ^ (i + 1) / M)) ≤ 9 * N := by
        exact Nat.le_of_mul_le_mul_left (by nlinarith) hMpos
      omega
    exact_mod_cast hnat
  -- Case 3 term 3: 2 * sum ≤ 2 * N
  have hcase3_t3 : 2 * ∑ j ∈ Finset.Ico L (K + 1),
      ∑ _i ∈ Finset.Ico (i0 + 1) j, (1 : ℤ) ≤ 2 * (N : ℤ) := by
    have hnat : 2 * ∑ j ∈ Finset.Ico L (K + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1 ≤ 2 * N := by
      have h1 : ∑ j ∈ Finset.Ico L (K + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1 ≤ (K - L + 1) * K := by
        calc
          ∑ j ∈ Finset.Ico L (K + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1
            ≤ ∑ _j ∈ Finset.Ico L (K + 1), K := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_Ico] at hj
              simp
              omega
          _ = (K - L + 1) * K := by simp; omega
      have hKL2 : (K - L + 1) * K ≤ N := by
        have hK_le : K ≤ L + p := by omega
        exact le_trans (Nat.mul_le_mul (by omega) hK_le) (mul_add_le_three_pow hp hM2)
      omega
    exact_mod_cast hnat
  rw [hcase3_split] at hoff_le
  have hcast : ((2 * K - L + 39 : ℕ) : ℤ) =
      ((K + 1 : ℕ) : ℤ) + 30 + ((K - L + 1 : ℕ) : ℤ) + 5 + 2 := by omega
  rw [hcast]
  linarith

/-- Base-2 second-moment bound:
    `∑_{c < N} (2 * s₂(3^q * c) - (J + 1))^2 ≤ (3 * J + 53) * N` for `512 ≤ N`, `(3^q)^2 ≤ N`. -/
private lemma second_moment_base2 {q N : ℕ} (hq : 1 ≤ q) (hN : 512 ≤ N) (hM2 : (3 ^ q) ^ 2 ≤ N) :
    let M := 3 ^ q
    let J := Nat.log 2 (M * N)
    ∑ c ∈ Finset.range N, (2 * (digitSum 2 (M * c) : ℤ) - (J + 1 : ℤ)) ^ 2 ≤
      ((3 * J + 53 : ℕ) : ℤ) * (N : ℤ) := by
  intro M J
  have hMpos : 0 < M := pow_pos (by omega) q
  have hNpos : 0 < N := by omega
  have hcop : Nat.Coprime M 2 := Nat.Coprime.pow_left q (by decide)
  have hJlt : ∀ c ∈ Finset.range N, M * c < 2 ^ (J + 1) := by
    intro c hc
    rw [Finset.mem_range] at hc
    exact lt_trans (Nat.mul_lt_mul_of_pos_left hc hMpos)
      (Nat.lt_pow_succ_log_self (by omega) (M * N))
  have hrewrite : ∀ c ∈ Finset.range N,
      2 * (digitSum 2 (M * c) : ℤ) - (J + 1 : ℤ) =
        ∑ j ∈ Finset.range (J + 1), gdigit 2 j (M * c) := by
    intro c hc
    rw [digitSum_eq_sum_range (by omega) (J + 1) (M * c) (hJlt c hc), Nat.cast_sum]
    simp only [gdigit, cdigit, ↓reduceIte, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl (fun c hc => by rw [hrewrite c hc])]
  simp_rw [sq_sum_range (J + 1)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Diagonal bound: ≤ (J + 1) * N
  have hdiag : ∑ c ∈ Finset.range N, ∑ j ∈ Finset.range (J + 1), (gdigit 2 j (M * c)) ^ 2 ≤
      ((J + 1 : ℕ) : ℤ) * (N : ℤ) := by
    calc
      ∑ c ∈ Finset.range N, ∑ j ∈ Finset.range (J + 1), (gdigit 2 j (M * c)) ^ 2
        ≤ ∑ _c ∈ Finset.range N, ∑ _j ∈ Finset.range (J + 1), (1 : ℤ) :=
          Finset.sum_le_sum fun c _ =>
            Finset.sum_le_sum fun j _ => gdigit_sq_le_one (Or.inl rfl) j (M * c)
      _ = ((J + 1 : ℕ) : ℤ) * (N : ℤ) := by simp [mul_comm]
  have hswap : ∑ c ∈ Finset.range N, ∑ j ∈ Finset.range (J + 1), ∑ i ∈ Finset.range j,
      gdigit 2 i (M * c) * gdigit 2 j (M * c) =
      ∑ j ∈ Finset.range (J + 1), ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  rw [hswap]
  set L2 := Nat.log 2 N
  have hL2_pos : 2 ≤ L2 := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hL2_le : L2 ≤ J := Nat.log_mono_right (Nat.le_mul_of_pos_left N hMpos)
  have h2L2_le : 2 ^ L2 ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) N
  -- Split j into j < L2 (Case 1) and L2 ≤ j ≤ J (Case 2 + Case 3)
  have hsplit_j : ∑ j ∈ Finset.range (J + 1), ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) =
      ∑ j ∈ Finset.Ico 0 L2, ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) +
      ∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) := by
    rw [← Nat.Ico_zero_eq_range (J + 1),
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le L2) (by omega : L2 ≤ J + 1)]
  rw [hsplit_j]
  -- Case 1: 2 * ∑_{j < L2} ∑_{i < j} ≤ 2 * L2 * N
  have hcase1 : 2 * ∑ j ∈ Finset.Ico 0 L2, ∑ i ∈ Finset.range j,
      ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) ≤
      2 * (L2 : ℤ) * (N : ℤ) := by
    have h1 : ∑ j ∈ Finset.Ico 0 L2, ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) ≤
        ((∑ j ∈ Finset.range L2, j * 2 ^ j : ℕ) : ℤ) := by
      rw [Nat.Ico_zero_eq_range]
      push_cast
      apply Finset.sum_le_sum
      intro j _
      calc
        ∑ i ∈ Finset.range j, ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c)
          ≤ ∑ _i ∈ Finset.range j, (2 ^ j : ℤ) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_range] at hi
            exact le_trans (le_abs_self _) (abs_sum_range_gdigit_mul_two_le hcop hi)
        _ = (j : ℤ) * (2 ^ j : ℤ) := by simp
    have hnat : ∑ j ∈ Finset.range L2, j * 2 ^ j ≤ L2 * N := by
      calc
        ∑ j ∈ Finset.range L2, j * 2 ^ j ≤ ∑ j ∈ Finset.range L2, L2 * 2 ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          exact Nat.mul_le_mul_right _ (le_of_lt hj)
        _ = L2 * ∑ j ∈ Finset.range L2, 2 ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ L2 * 2 ^ L2 := Nat.mul_le_mul_left L2 (sum_pow_two_le L2)
        _ ≤ L2 * N := Nat.mul_le_mul_left L2 h2L2_le
    have hnat' : ((∑ j ∈ Finset.range L2, j * 2 ^ j : ℕ) : ℤ) ≤ (L2 : ℤ) * (N : ℤ) := by
      exact_mod_cast hnat
    linarith
  -- Split i into i ≤ i0 (Case 2) and i0 < i (Case 3) for L2 ≤ j ≤ J
  set i0 := Nat.log 2 M
  have hi0_le : 2 ^ i0 ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hi0_lt : M < 2 ^ (i0 + 1) := Nat.lt_pow_succ_log_self (by omega) M
  have hinner_bound : ∀ j ∈ Finset.Ico L2 (J + 1),
      ∑ i ∈ Finset.range j, ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) ≤
        ((M * N / 2 ^ j + 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1) : ℕ) : ℤ) +
        (∑ i ∈ Finset.Ico (i0 + 1) j,
          ((M * N / 2 ^ (i + 1) : ℤ) + (2 ^ (i + 1) / M : ℤ) + 1)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hsplit_i : ∑ i ∈ Finset.range j,
        ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) =
        ∑ i ∈ Finset.range (min j (i0 + 1)),
          ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) +
        ∑ i ∈ Finset.Ico (i0 + 1) j,
          ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c) := by
      by_cases hle : i0 + 1 ≤ j
      · rw [min_eq_right hle, ← Nat.Ico_zero_eq_range j, ← Nat.Ico_zero_eq_range (i0 + 1),
            Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle]
      · have hge : j ≤ i0 + 1 := by omega
        rw [min_eq_left hge, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    rw [hsplit_i]
    apply add_le_add
    · calc
        ∑ i ∈ Finset.range (min j (i0 + 1)),
            ∑ c ∈ Finset.range N, gdigit 2 i (M * c) * gdigit 2 j (M * c)
          ≤ ∑ i ∈ Finset.range (min j (i0 + 1)),
              ((M * N / 2 ^ j + 1 : ℕ) : ℤ) * (2 ^ (i + 1) : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            exact le_trans (le_abs_self _) (abs_sum_range_gdigit_mul_case2 (Or.inl rfl) hMpos hcop)
        _ ≤ ∑ i ∈ Finset.range (i0 + 1),
              ((M * N / 2 ^ j + 1 : ℕ) : ℤ) * (2 ^ (i + 1) : ℤ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (min_le_right _ _)
            · intro i _ _; positivity
        _ = ((M * N / 2 ^ j + 1 : ℕ) : ℤ) *
              ((∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1) : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
    · apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact le_trans (le_abs_self _) (abs_sum_range_gdigit_mul_case3 (Or.inl rfl) hMpos hi.2)
  have hoff_le := Finset.sum_le_sum hinner_bound
  rw [Finset.sum_add_distrib] at hoff_le
  -- Bound Case 2 sum: ≤ 40 * N
  have hS_i0 : ∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1) ≤ 4 * M := by
    have h1 : ∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1) =
        2 * ∑ i ∈ Finset.range (i0 + 1), 2 ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have h2 := sum_pow_two_le (i0 + 1)
    rw [pow_succ] at h2
    omega
  have hJL2_le : J - L2 + 1 ≤ M := by
    have hM3 : 3 ≤ M := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by omega) hq)
    have hlt : M * N < 2 ^ (L2 + M) := by
      have hM_pow : M < 2 ^ (M - 1) := lt_two_pow_pred hM3
      calc
        M * N < 2 ^ (M - 1) * 2 ^ (L2 + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt hM_pow hN_lt
        _ = 2 ^ (L2 + M) := by
          rw [← pow_add]; congr 1
          omega
    have := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (Nat.mul_pos hMpos hNpos)) hlt
    omega
  have hS_j2 : ∑ j ∈ Finset.Ico L2 (J + 1), (M * N / 2 ^ j + 1) ≤ 4 * M + (J - L2 + 1) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.Ico L2 (J + 1), M * N / 2 ^ j ≤ 4 * M := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hterm : ∀ u ∈ Finset.range (J + 1 - L2), M * N / 2 ^ (L2 + u) ≤ (2 * M) / 2 ^ u := by
        intro u _
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        have hle : M * N < (2 * M) * 2 ^ L2 := by
          have h2 : 2 ^ (L2 + 1) = 2 * 2 ^ L2 := by ring
          nlinarith
        exact le_of_lt (Nat.div_lt_of_lt_mul (by linarith))
      calc
        ∑ u ∈ Finset.range (J + 1 - L2), M * N / 2 ^ (L2 + u)
          ≤ ∑ u ∈ Finset.range (J + 1 - L2), (2 * M) / 2 ^ u := Finset.sum_le_sum hterm
        _ ≤ 2 * (2 * M) := sum_div_pow_two_le (2 * M) _
        _ = 4 * M := by ring
    have h2 : ∑ _j ∈ Finset.Ico L2 (J + 1), 1 = J - L2 + 1 := by simp; omega
    omega
  have hcase2 : 2 * ∑ j ∈ Finset.Ico L2 (J + 1),
      ((M * N / 2 ^ j + 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1) : ℕ) : ℤ) ≤
      40 * (N : ℤ) := by
    rw [← Finset.sum_mul]
    have hnat : 2 * ((∑ j ∈ Finset.Ico L2 (J + 1), (M * N / 2 ^ j + 1)) *
        ∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1)) ≤ 40 * N := by
      calc
        2 * ((∑ j ∈ Finset.Ico L2 (J + 1), (M * N / 2 ^ j + 1)) *
            ∑ i ∈ Finset.range (i0 + 1), 2 ^ (i + 1))
          ≤ 2 * ((4 * M + (J - L2 + 1)) * (4 * M)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hS_j2 hS_i0)
        _ ≤ 2 * ((4 * M + M) * (4 * M)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_right _ (by omega)
        _ = 40 * M ^ 2 := by ring
        _ ≤ 40 * N := Nat.mul_le_mul_left 40 hM2
    exact_mod_cast hnat
  -- Bound Case 3 sum
  have hcase3_split : ∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.Ico (i0 + 1) j,
        ((M * N / 2 ^ (i + 1) : ℤ) + (2 ^ (i + 1) / M : ℤ) + 1) =
      (∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (M * N / 2 ^ (i + 1) : ℤ)) +
      (∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (2 ^ (i + 1) / M : ℤ)) +
      (∑ j ∈ Finset.Ico L2 (J + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, (1 : ℤ)) := by
    simp only [Finset.sum_add_distrib]
  -- Case 3 term 1: 2 * sum ≤ 2 * (J - L2 + 1) * N
  have hcase3_t1 : 2 * ∑ j ∈ Finset.Ico L2 (J + 1),
      ∑ i ∈ Finset.Ico (i0 + 1) j, (M * N / 2 ^ (i + 1) : ℤ) ≤
      2 * ((J - L2 + 1 : ℕ) : ℤ) * (N : ℤ) := by
    have hinner1 : ∀ j ∈ Finset.Ico L2 (J + 1),
        ∑ i ∈ Finset.Ico (i0 + 1) j, (M * N / 2 ^ (i + 1) : ℕ) ≤ N := by
      intro j _
      rw [Finset.sum_Ico_eq_sum_range]
      have hterm : ∀ u ∈ Finset.range (j - (i0 + 1)),
          M * N / 2 ^ (i0 + 1 + u + 1) ≤ (N / 2) / 2 ^ u := by
        intro u _
        have hpow : 2 ^ (i0 + 1 + u + 1) = 2 ^ (i0 + 1) * (2 * 2 ^ u) := by
          rw [← pow_succ', ← pow_add, add_assoc]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        apply Nat.div_le_div_right
        rw [Nat.div_le_iff_le_mul_add_pred (pow_pos (by omega) _)]
        have hle : M * N ≤ 2 ^ (i0 + 1) * N := Nat.mul_le_mul_right N (le_of_lt hi0_lt)
        omega
      calc
        ∑ u ∈ Finset.range (j - (i0 + 1)), M * N / 2 ^ (i0 + 1 + u + 1)
          ≤ ∑ u ∈ Finset.range (j - (i0 + 1)), (N / 2) / 2 ^ u := Finset.sum_le_sum hterm
        _ ≤ 2 * (N / 2) := sum_div_pow_two_le (N / 2) _
        _ ≤ N := Nat.mul_div_le N 2
    have hnat : 2 * ∑ j ∈ Finset.Ico L2 (J + 1),
        ∑ i ∈ Finset.Ico (i0 + 1) j, M * N / 2 ^ (i + 1) ≤ 2 * (J - L2 + 1) * N := by
      have : ∑ j ∈ Finset.Ico L2 (J + 1),
          ∑ i ∈ Finset.Ico (i0 + 1) j, M * N / 2 ^ (i + 1) ≤ (J - L2 + 1) * N := by
        calc
          ∑ j ∈ Finset.Ico L2 (J + 1), _ ≤ ∑ _j ∈ Finset.Ico L2 (J + 1), N :=
            Finset.sum_le_sum hinner1
          _ = (J - L2 + 1) * N := by simp; omega
      linarith
    exact_mod_cast hnat
  -- Case 3 term 2: 2 * sum ≤ 8 * N
  have hcase3_t2 : 2 * ∑ j ∈ Finset.Ico L2 (J + 1),
      ∑ i ∈ Finset.Ico (i0 + 1) j, (2 ^ (i + 1) / M : ℤ) ≤ 8 * (N : ℤ) := by
    have hnat : ∑ j ∈ Finset.Ico L2 (J + 1),
        ∑ i ∈ Finset.Ico (i0 + 1) j, (2 ^ (i + 1) / M) ≤ 4 * N := by
      have hle1 : ∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (2 ^ (i + 1) / M) ≤
          ∑ j ∈ Finset.range (J + 1), ∑ i ∈ Finset.range j, (2 ^ (i + 1) / M) := by
        calc
          ∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.Ico (i0 + 1) j, (2 ^ (i + 1) / M)
            ≤ ∑ j ∈ Finset.Ico L2 (J + 1), ∑ i ∈ Finset.range j, (2 ^ (i + 1) / M) := by
              apply Finset.sum_le_sum
              intro j _
              exact Finset.sum_le_sum_of_subset (fun i hi => by
                rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr hi.2)
          _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ i ∈ Finset.range j, (2 ^ (i + 1) / M) := by
              exact Finset.sum_le_sum_of_subset (fun j hj => by
                rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2)
      have hswap_nat := sum_range_triangle_swap J (fun i => 2 ^ (i + 1) / M)
      have hmul_div : M * ∑ i ∈ Finset.range J, (J - i) * (2 ^ (i + 1) / M) ≤
          ∑ i ∈ Finset.range J, (J - i) * 2 ^ (i + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        calc
          M * ((J - i) * (2 ^ (i + 1) / M)) = (J - i) * (M * (2 ^ (i + 1) / M)) := by ring
          _ ≤ (J - i) * 2 ^ (i + 1) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      have h2J : 2 ^ J ≤ M * N := Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.mul_pos hMpos hNpos))
      have h4 := sum_weighted_pow_two_le J
      have hfinal : M * ∑ i ∈ Finset.range J, (J - i) * (2 ^ (i + 1) / M) ≤ M * (4 * N) := by
        calc
          M * ∑ i ∈ Finset.range J, (J - i) * (2 ^ (i + 1) / M)
            ≤ ∑ i ∈ Finset.range J, (J - i) * 2 ^ (i + 1) := hmul_div
          _ ≤ 4 * 2 ^ J := h4
          _ ≤ 4 * (M * N) := Nat.mul_le_mul_left 4 h2J
          _ = M * (4 * N) := by ring
      exact le_trans hle1 (by rw [hswap_nat]; exact Nat.le_of_mul_le_mul_left hfinal hMpos)
    have hnat' : 2 * ∑ j ∈ Finset.Ico L2 (J + 1),
        ∑ i ∈ Finset.Ico (i0 + 1) j, (2 ^ (i + 1) / M) ≤ 8 * N := by omega
    exact_mod_cast hnat'
  -- Case 3 term 3: 2 * sum ≤ 2 * N
  have hcase3_t3 : 2 * ∑ j ∈ Finset.Ico L2 (J + 1),
      ∑ _i ∈ Finset.Ico (i0 + 1) j, (1 : ℤ) ≤ 2 * (N : ℤ) := by
    have hnat : ∑ j ∈ Finset.Ico L2 (J + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1 ≤ N := by
      have h1 : ∑ j ∈ Finset.Ico L2 (J + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1 ≤
          (J - L2 + 1) * (J - i0) := by
        calc
          ∑ j ∈ Finset.Ico L2 (J + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1
            ≤ ∑ _j ∈ Finset.Ico L2 (J + 1), (J - i0) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_Ico] at hj
              simp
              omega
          _ = (J - L2 + 1) * (J - i0) := by simp; omega
      have hL2_9 : 9 ≤ L2 := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
      have hJi0 : J ≤ i0 + L2 + 1 := by
        have hlt : M * N < 2 ^ (i0 + L2 + 2) := by
          calc
            M * N < 2 ^ (i0 + 1) * 2 ^ (L2 + 1) := Nat.mul_lt_mul_of_lt_of_lt hi0_lt hN_lt
            _ = 2 ^ (i0 + L2 + 2) := by rw [← pow_add]; congr 1; omega
        have := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (Nat.mul_pos hMpos hNpos)) hlt
        omega
      have hi0_L2 : 2 * i0 ≤ L2 := by
        apply Nat.le_log_of_pow_le (by omega)
        calc
          2 ^ (2 * i0) = (2 ^ i0) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ M ^ 2 := Nat.pow_le_pow_left hi0_le 2
          _ ≤ N := hM2
      have hL_pow : (L2 + 4) * (L2 + 1) ≤ 2 * 2 ^ L2 := poly_le_two_pow_base2 hL2_9
      have hbound : (i0 + 2) * (L2 + 1) ≤ N := by
        have : 2 * ((i0 + 2) * (L2 + 1)) ≤ (L2 + 4) * (L2 + 1) := by nlinarith
        have : (i0 + 2) * (L2 + 1) ≤ 2 ^ L2 := by omega
        exact le_trans this h2L2_le
      exact le_trans h1 (le_trans (Nat.mul_le_mul (by omega) (by omega)) hbound)
    have hnat' : 2 * ∑ j ∈ Finset.Ico L2 (J + 1), ∑ _i ∈ Finset.Ico (i0 + 1) j, 1 ≤ 2 * N := by
      omega
    exact_mod_cast hnat'
  rw [hcase3_split] at hoff_le
  have hcast : ((3 * J + 53 : ℕ) : ℤ) =
      ((J + 1 : ℕ) : ℤ) + 2 * (L2 : ℤ) + 40 + 2 * ((J - L2 + 1 : ℕ) : ℤ) + 8 + 2 := by
    omega
  rw [hcast]
  linarith

/-! ### Section 3: Combined concentration, discrete IVT sweep, and window-filling induction -/

/-- Upper ternary exponent `qOf p` guaranteeing `2 ^ p ≤ 3 ^ qOf p` via `2 ^ 19 < 3 ^ 12`. -/
private def qOf (p : ℕ) : ℕ := 12 * (p / 19 + 1)

private lemma two_pow_le_three_pow_qOf (p : ℕ) : 2 ^ p ≤ 3 ^ qOf p := by
  have h19 : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
  have hlt : p ≤ 19 * (p / 19 + 1) := by omega
  calc
    2 ^ p ≤ 2 ^ (19 * (p / 19 + 1)) := Nat.pow_le_pow_right (by omega) hlt
    _ = (2 ^ 19) ^ (p / 19 + 1) := by rw [pow_mul]
    _ ≤ (3 ^ 12) ^ (p / 19 + 1) := Nat.pow_le_pow_left h19 _
    _ = 3 ^ qOf p := by rw [← pow_mul]; rfl

private lemma three_pow_lt_two_pow_of_div5 (m : ℕ) : 3 ^ m < 2 ^ (8 * (m / 5 + 1)) := by
  have h5 : 3 ^ 5 ≤ 2 ^ 8 := by norm_num
  have hlt : m < 5 * (m / 5 + 1) := by omega
  calc
    3 ^ m < 3 ^ (5 * (m / 5 + 1)) := Nat.pow_lt_pow_right (by omega) hlt
    _ = (3 ^ 5) ^ (m / 5 + 1) := by rw [pow_mul]
    _ ≤ (2 ^ 8) ^ (m / 5 + 1) := Nat.pow_le_pow_left h5 _
    _ = 2 ^ (8 * (m / 5 + 1)) := by rw [← pow_mul]

/-- Target doubled expectation `μ₂(p, q) = 2 * (K + 1) - (J + 1)` over `c < 3 ^ (12 * p)`. -/
private def mu2 (p q : ℕ) : ℤ :=
  2 * ((Nat.log 3 (2 ^ p * 3 ^ (12 * p)) + 1 : ℕ) : ℤ) -
    ((Nat.log 2 (3 ^ q * 3 ^ (12 * p)) + 1 : ℕ) : ℤ)

/-- Combined second-moment bound for `diffSum (2^p * 3^q * c)` over `c < 3 ^ (12 * p)`. -/
private lemma second_moment_diffSum {p q : ℕ} (hp : 1 ≤ p) (hq1 : 1 ≤ q) (hq6 : q ≤ 6 * p) :
    let N := 3 ^ (12 * p)
    ∑ c ∈ Finset.range N, (2 * diffSum (2 ^ p * 3 ^ q * c) - mu2 p q) ^ 2 ≤
      ((280 * p + 652 : ℕ) : ℤ) * (N : ℤ) := by
  intro N
  set L := 12 * p
  set K := Nat.log 3 (2 ^ p * N)
  set J := Nat.log 2 (3 ^ q * N)
  have hNpos : 0 < N := pow_pos (by omega) L
  have hM2_3 : (2 ^ p) ^ 2 ≤ 3 ^ L := by
    calc
      (2 ^ p) ^ 2 = (2 ^ 2) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (3 ^ 12) ^ p := Nat.pow_le_pow_left (by norm_num) p
      _ = 3 ^ L := by rw [← pow_mul]
  have hN512 : 512 ≤ N := by
    calc
      512 ≤ 3 ^ 12 := by norm_num
      _ ≤ 3 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
  have hM2_2 : (3 ^ q) ^ 2 ≤ N := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hb3 := second_moment_base3 hp hM2_3
  have hb2 := second_moment_base2 hq1 hN512 hM2_2
  dsimp only at hb3 hb2
  have hpt : ∀ c ∈ Finset.range N,
      (2 * diffSum (2 ^ p * 3 ^ q * c) - mu2 p q) ^ 2 ≤
        8 * ((digitSum 3 (2 ^ p * c) : ℤ) - (K + 1 : ℤ)) ^ 2 +
        2 * (2 * (digitSum 2 (3 ^ q * c) : ℤ) - (J + 1 : ℤ)) ^ 2 := by
    intro c _
    rw [diffSum_two_pow_mul_three_pow, mu2]
    have halg : ∀ x y : ℤ, (2 * x - y) ^ 2 ≤ 8 * x ^ 2 + 2 * y ^ 2 := by
      intro x y
      nlinarith [sq_nonneg (2 * x + y)]
    have hsplit : 2 * ((digitSum 3 (2 ^ p * c) : ℤ) - (digitSum 2 (3 ^ q * c) : ℤ)) -
        (2 * ((K + 1 : ℕ) : ℤ) - ((J + 1 : ℕ) : ℤ)) =
        2 * ((digitSum 3 (2 ^ p * c) : ℤ) - (K + 1 : ℤ)) -
        (2 * (digitSum 2 (3 ^ q * c) : ℤ) - (J + 1 : ℤ)) := by
      push_cast
      ring
    rw [hsplit]
    exact halg _ _
  have hsum : ∑ c ∈ Finset.range N, (2 * diffSum (2 ^ p * 3 ^ q * c) - mu2 p q) ^ 2 ≤
      8 * (((2 * K - L + 39 : ℕ) : ℤ) * (N : ℤ)) +
      2 * (((3 * J + 53 : ℕ) : ℤ) * (N : ℤ)) := by
    calc
      ∑ c ∈ Finset.range N, (2 * diffSum (2 ^ p * 3 ^ q * c) - mu2 p q) ^ 2
        ≤ ∑ c ∈ Finset.range N,
            (8 * ((digitSum 3 (2 ^ p * c) : ℤ) - (K + 1 : ℤ)) ^ 2 +
             2 * (2 * (digitSum 2 (3 ^ q * c) : ℤ) - (J + 1 : ℤ)) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 8 * (∑ c ∈ Finset.range N, ((digitSum 3 (2 ^ p * c) : ℤ) - (K + 1 : ℤ)) ^ 2) +
          2 * (∑ c ∈ Finset.range N, (2 * (digitSum 2 (3 ^ q * c) : ℤ) - (J + 1 : ℤ)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * (((2 * K - L + 39 : ℕ) : ℤ) * (N : ℤ)) +
          2 * (((3 * J + 53 : ℕ) : ℤ) * (N : ℤ)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hb3 (by norm_num : (0 : ℤ) ≤ 8))
            (mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℤ) ≤ 2))
  have hKL : L ≤ K := by
    apply Nat.le_log_of_pow_le (by omega)
    exact Nat.le_mul_of_pos_left N (pow_pos (by omega) p)
  have hK_ub : K ≤ L + qOf p := by
    have hlt : 2 ^ p * N < 3 ^ (L + qOf p + 1) := by
      calc
        2 ^ p * N ≤ 3 ^ qOf p * 3 ^ L := Nat.mul_le_mul_right N (two_pow_le_three_pow_qOf p)
        _ = 3 ^ (L + qOf p) := by rw [← pow_add, add_comm]
        _ < 3 ^ (L + qOf p + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    have := Nat.log_lt_of_lt_pow (by positivity) hlt
    omega
  have hJ_ub : J < 8 * (18 * p / 5 + 1) := by
    have hlt : 3 ^ q * N < 2 ^ (8 * (18 * p / 5 + 1)) := by
      calc
        3 ^ q * N = 3 ^ (q + L) := by rw [← pow_add]
        _ ≤ 3 ^ (18 * p) := Nat.pow_le_pow_right (by omega) (by omega)
        _ < 2 ^ (8 * (18 * p / 5 + 1)) := three_pow_lt_two_pow_of_div5 (18 * p)
    exact Nat.log_lt_of_lt_pow (by positivity) hlt
  have hcoef : 8 * (2 * K - L + 39) + 2 * (3 * J + 53) ≤ 280 * p + 652 := by
    have hq_def : qOf p = 12 * (p / 19 + 1) := rfl
    omega
  have hcoef' : 8 * ((2 * K - L + 39 : ℕ) : ℤ) + 2 * ((3 * J + 53 : ℕ) : ℤ) ≤
      ((280 * p + 652 : ℕ) : ℤ) := by
    exact_mod_cast hcoef
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
  nlinarith

/-- Markov / Chebyshev extraction of a positive index `1 ≤ c < N` with `|E c| < S`. -/
private lemma markov_exists_pos {E : ℕ → ℤ} {N B S : ℕ} (hN : 2 ≤ N) (hBS : 2 * B < S ^ 2)
    (hsum : ∑ c ∈ Finset.range N, (E c) ^ 2 ≤ (B : ℤ) * (N : ℤ)) :
    ∃ c, 1 ≤ c ∧ c < N ∧ |E c| < (S : ℤ) := by
  by_contra hnone
  push Not at hnone
  have hge : ∀ c ∈ Finset.Ico 1 N, (S : ℤ) ^ 2 ≤ (E c) ^ 2 := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    have h1 : (S : ℤ) ≤ |E c| := hnone c hc.1 hc.2
    have h2 : |(S : ℤ)| ≤ |E c| := by rwa [abs_of_nonneg (Nat.cast_nonneg S)]
    exact sq_le_sq.mpr h2
  have hsub : ∑ c ∈ Finset.Ico 1 N, (E c) ^ 2 ≤ ∑ c ∈ Finset.range N, (E c) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro c hc
      rw [Finset.mem_Ico] at hc
      exact Finset.mem_range.mpr hc.2
    · intro c _ _; exact sq_nonneg (E c)
  have hlow : ((N - 1 : ℕ) : ℤ) * (S : ℤ) ^ 2 ≤ ∑ c ∈ Finset.Ico 1 N, (E c) ^ 2 := by
    calc
      ((N - 1 : ℕ) : ℤ) * (S : ℤ) ^ 2
        = ∑ _c ∈ Finset.Ico 1 N, (S : ℤ) ^ 2 := by simp
      _ ≤ ∑ c ∈ Finset.Ico 1 N, (E c) ^ 2 := Finset.sum_le_sum hge
  have hbound : ((N - 1 : ℕ) : ℤ) * (S : ℤ) ^ 2 ≤ (B : ℤ) * (N : ℤ) :=
    le_trans hlow (le_trans hsub hsum)
  have hN2 : (N : ℤ) ≤ 2 * ((N - 1 : ℕ) : ℤ) := by omega
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
  have hBN : (B : ℤ) * (N : ℤ) ≤ (2 * (B : ℤ)) * ((N - 1 : ℕ) : ℤ) := by nlinarith
  have hN1pos : (0 : ℤ) < ((N - 1 : ℕ) : ℤ) := by omega
  have hBS' : 2 * (B : ℤ) < (S : ℤ) ^ 2 := by exact_mod_cast hBS
  nlinarith

/-- Discrete IVT for sequences decreasing by `1` or `2` per step. -/
private lemma discrete_ivt_step2 {f : ℕ → ℤ} {a b : ℕ} {target : ℤ} (hab : a ≤ b)
    (hstep : ∀ q, a ≤ q → q < b → f q - 2 ≤ f (q + 1) ∧ f (q + 1) ≤ f q)
    (hlo : f b ≤ target) (hhi : target ≤ f a) :
    ∃ q, a ≤ q ∧ q ≤ b ∧ |f q - target| ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero =>
    refine ⟨a, le_rfl, le_rfl, ?_⟩
    simp only [add_zero] at hlo
    rw [show f a - target = 0 by omega]
    norm_num
  | succ n ih =>
    by_cases hmid : f (a + n) ≤ target
    · obtain ⟨q, hqa, hqn, hq⟩ := ih (Nat.le_add_right a n)
        (fun q h1 h2 => hstep q h1 (by omega)) hmid
      exact ⟨q, hqa, by omega, hq⟩
    · have hs := hstep (a + n) (Nat.le_add_right a n) (by omega)
      refine ⟨a + (n + 1), Nat.le_add_right a (n + 1), le_rfl, ?_⟩
      rw [show a + (n + 1) = a + n + 1 by omega] at hlo ⊢
      rw [abs_le]
      omega

/-- As `q` steps from `qOf p` to `6 * p`, `mu2 p q` hits within `1` of `2 * u`
    for every `|u| ≤ (135 * p) / 100`. -/
private lemma exists_q_sweep {p : ℕ} (hp : 10000 ≤ p) {u : ℤ}
    (hu : |u| ≤ ((135 * p / 100 : ℕ) : ℤ)) :
    ∃ q, qOf p ≤ q ∧ q ≤ 6 * p ∧ |mu2 p q - 2 * u| ≤ 1 := by
  have hab : qOf p ≤ 6 * p := by unfold qOf; omega
  have hstep : ∀ q, qOf p ≤ q → q < 6 * p →
      mu2 p q - 2 ≤ mu2 p (q + 1) ∧ mu2 p (q + 1) ≤ mu2 p q := by
    intro q _ _
    unfold mu2
    set X := 3 ^ q * 3 ^ (12 * p)
    have hXpos : 0 < X := Nat.mul_pos (pow_pos (by omega) q) (pow_pos (by omega) (12 * p))
    have hnext : 3 ^ (q + 1) * 3 ^ (12 * p) = 3 * X := by
      simp only [X, pow_succ]
      ring
    rw [hnext]
    have hlo : Nat.log 2 X + 1 ≤ Nat.log 2 (3 * X) := by
      apply Nat.le_log_of_pow_le (by omega)
      calc
        2 ^ (Nat.log 2 X + 1) = 2 * 2 ^ Nat.log 2 X := by rw [pow_succ, mul_comm]
        _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
        _ ≤ 3 * X := by omega
    have hhi : Nat.log 2 (3 * X) ≤ Nat.log 2 X + 2 := by
      have hlt : 3 * X < 2 ^ (Nat.log 2 X + 3) := by
        calc
          3 * X < 4 * 2 ^ (Nat.log 2 X + 1) := by
            have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) X
            omega
          _ = 2 ^ (Nat.log 2 X + 3) := by rw [pow_add]; ring
      have := Nat.log_lt_of_lt_pow (by omega : 3 * X ≠ 0) hlt
      omega
    omega
  have hhi_end : 2 * u ≤ mu2 p (qOf p) := by
    unfold mu2
    have hK_lb : 12 * p ≤ Nat.log 3 (2 ^ p * 3 ^ (12 * p)) := by
      apply Nat.le_log_of_pow_le (by omega)
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) p)
    have hJ_ub : Nat.log 2 (3 ^ qOf p * 3 ^ (12 * p)) < 8 * (13 * p / 5 + 1) := by
      have hq_le : qOf p + 12 * p ≤ 13 * p := by unfold qOf; omega
      have hlt : 3 ^ qOf p * 3 ^ (12 * p) < 2 ^ (8 * (13 * p / 5 + 1)) := by
        calc
          3 ^ qOf p * 3 ^ (12 * p) = 3 ^ (qOf p + 12 * p) := by rw [← pow_add]
          _ ≤ 3 ^ (13 * p) := Nat.pow_le_pow_right (by omega) hq_le
          _ < 2 ^ (8 * (13 * p / 5 + 1)) := three_pow_lt_two_pow_of_div5 (13 * p)
      exact Nat.log_lt_of_lt_pow (by positivity) hlt
    have hu' := abs_le.mp hu
    omega
  have hlo_end : mu2 p (6 * p) ≤ 2 * u := by
    unfold mu2
    have hK_ub : Nat.log 3 (2 ^ p * 3 ^ (12 * p)) ≤ 12 * p + qOf p := by
      have hlt : 2 ^ p * 3 ^ (12 * p) < 3 ^ (12 * p + qOf p + 1) := by
        calc
          2 ^ p * 3 ^ (12 * p) ≤ 3 ^ qOf p * 3 ^ (12 * p) :=
            Nat.mul_le_mul_right _ (two_pow_le_three_pow_qOf p)
          _ = 3 ^ (12 * p + qOf p) := by rw [← pow_add, add_comm]
          _ < 3 ^ (12 * p + qOf p + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      have := Nat.log_lt_of_lt_pow (by positivity) hlt
      omega
    have hJ_lb : 19 * (3 * p / 2) ≤ Nat.log 2 (3 ^ (6 * p) * 3 ^ (12 * p)) := by
      apply Nat.le_log_of_pow_le (by omega)
      have h19 : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
      have hle : 12 * (3 * p / 2) ≤ 6 * p + 12 * p := by omega
      calc
        2 ^ (19 * (3 * p / 2)) = (2 ^ 19) ^ (3 * p / 2) := by rw [pow_mul]
        _ ≤ (3 ^ 12) ^ (3 * p / 2) := Nat.pow_le_pow_left h19 _
        _ = 3 ^ (12 * (3 * p / 2)) := by rw [← pow_mul]
        _ ≤ 3 ^ (6 * p + 12 * p) := Nat.pow_le_pow_right (by omega) hle
        _ = 3 ^ (6 * p) * 3 ^ (12 * p) := by rw [pow_add]
    have hq_def : qOf p = 12 * (p / 19 + 1) := rfl
    have hu' := abs_le.mp hu
    omega
  exact discrete_ivt_step2 hab hstep hlo_end hhi_end

/-- Window coverage: every `w` with `|w| ≤ S` is achieved by some `t < min (2^p) (3^q)`. -/
private def Covers (p q S : ℕ) : Prop :=
  ∀ w : ℤ, |w| ≤ (S : ℤ) → ∃ t, t < 2 ^ p ∧ t < 3 ^ q ∧ diffSum t = w

/-- Window-filling step producing a large (`≥ 2 ^ p`) representative inside `2 ^ (30 * p)`. -/
private lemma exists_large_of_covers {p S : ℕ} (hp : 10000 ≤ p) (hS : 560 * p + 1304 < S ^ 2)
    (hcov : Covers p (qOf p) S) {u : ℤ} (hu : |u| ≤ ((135 * p / 100 : ℕ) : ℤ)) :
    ∃ n, 2 ^ p ≤ n ∧ n < 2 ^ (30 * p) ∧ n < 3 ^ qOf (30 * p) ∧ diffSum n = u := by
  obtain ⟨q, hqlo, hqhi, hmu⟩ := exists_q_sweep hp hu
  have hq1 : 1 ≤ q := by unfold qOf at hqlo; omega
  have hmom := second_moment_diffSum (p := p) (q := q) (by omega) hq1 hqhi
  dsimp only at hmom
  set N := 3 ^ (12 * p)
  have hN2 : 2 ≤ N := by
    calc
      2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (12 * p) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨c, hc1, hcN, hEc⟩ := markov_exists_pos
    (E := fun c => 2 * diffSum (2 ^ p * 3 ^ q * c) - mu2 p q)
    hN2 (by linarith [hS] : 2 * (280 * p + 652) < S ^ 2) hmom
  set M := 2 ^ p * 3 ^ q * c
  have hw_bound : |u - diffSum M| ≤ (S : ℤ) := by
    have h1 : |2 * (diffSum M - u)| ≤ (S : ℤ) := by
      have hrewrite : 2 * (diffSum M - u) = (2 * diffSum M - mu2 p q) + (mu2 p q - 2 * u) := by
        ring
      rw [hrewrite]
      have htri := abs_add_le (2 * diffSum M - mu2 p q) (mu2 p q - 2 * u)
      omega
    have h2 : |2 * (diffSum M - u)| = 2 * |diffSum M - u| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    rw [abs_sub_comm]
    omega
  obtain ⟨t, ht2, ht3, htdiff⟩ := hcov (u - diffSum M) hw_bound
  have ht3q : t < 3 ^ q := lt_of_lt_of_le ht3 (Nat.pow_le_pow_right (by omega) hqlo)
  refine ⟨M + t, ?_, ?_, ?_, ?_⟩
  · have h3q1 : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by omega)
    have : 2 ^ p * 1 * 1 ≤ 2 ^ p * 3 ^ q * c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ p) h3q1) hc1
    omega
  · have htM : t < 2 ^ p * 3 ^ q :=
      lt_of_lt_of_le ht2 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) q))
    have h318 : 3 ^ 18 ≤ 2 ^ 29 := by norm_num
    calc
      M + t < 2 ^ p * 3 ^ q * c + 2 ^ p * 3 ^ q := Nat.add_lt_add_left htM M
      _ = 2 ^ p * 3 ^ q * (c + 1) := by ring
      _ ≤ 2 ^ p * 3 ^ (6 * p) * 3 ^ (12 * p) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ p) (Nat.pow_le_pow_right (by omega) hqhi)) hcN
      _ = 2 ^ p * (3 ^ 18) ^ p := by
        rw [mul_assoc, ← pow_add, ← pow_mul]
        congr 2
        omega
      _ ≤ 2 ^ p * (2 ^ 29) ^ p := Nat.mul_le_mul_left (2 ^ p) (Nat.pow_le_pow_left h318 p)
      _ = 2 ^ (30 * p) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  · have hlt2 : M + t < 2 ^ (30 * p) := by
      have htM : t < 2 ^ p * 3 ^ q :=
        lt_of_lt_of_le ht2 (Nat.le_mul_of_pos_right _ (pow_pos (by omega) q))
      have h318 : 3 ^ 18 ≤ 2 ^ 29 := by norm_num
      calc
        M + t < 2 ^ p * 3 ^ q * c + 2 ^ p * 3 ^ q := Nat.add_lt_add_left htM M
        _ = 2 ^ p * 3 ^ q * (c + 1) := by ring
        _ ≤ 2 ^ p * 3 ^ (6 * p) * 3 ^ (12 * p) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ p) (Nat.pow_le_pow_right (by omega) hqhi)) hcN
        _ = 2 ^ p * (3 ^ 18) ^ p := by
          rw [mul_assoc, ← pow_add, ← pow_mul]; congr 2; omega
        _ ≤ 2 ^ p * (2 ^ 29) ^ p := Nat.mul_le_mul_left (2 ^ p) (Nat.pow_le_pow_left h318 p)
        _ = 2 ^ (30 * p) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    exact lt_of_lt_of_le hlt2 (two_pow_le_three_pow_qOf (30 * p))
  · have hpM : 2 ^ p ∣ M := ⟨3 ^ q * c, by ring⟩
    have hqM : 3 ^ q ∣ M := ⟨2 ^ p * c, by ring⟩
    rw [diffSum_mul_pow_add hpM hqM ht2 ht3q, htdiff]
    ring

private lemma covers_step {p S : ℕ} (hp : 10000 ≤ p) (hS : 560 * p + 1304 < S ^ 2)
    (hcov : Covers p (qOf p) S) :
    Covers (30 * p) (qOf (30 * p)) (135 * p / 100) := by
  intro u hu
  obtain ⟨n, _, hn2, hn3, hdiff⟩ := exists_large_of_covers hp hS hcov hu
  exact ⟨n, hn2, hn3, hdiff⟩

/-! ### Section 4: Four-stage explicit bootstrap to `(p = 10000, q = 6324, S = 2597)` -/

private lemma covers_mono {p0 q0 S0 p1 q1 : ℕ} (hcov : Covers p0 q0 S0)
    (hp : p0 ≤ p1) (hq : q0 ≤ q1) {w : ℤ} (hw : |w| ≤ (S0 : ℤ)) :
    ∃ n, n < 2 ^ p1 ∧ n < 3 ^ q1 ∧ diffSum n = w := by
  obtain ⟨t, ht2, ht3, hdiff⟩ := hcov w hw
  exact ⟨t, lt_of_lt_of_le ht2 (Nat.pow_le_pow_right (by omega) hp),
    lt_of_lt_of_le ht3 (Nat.pow_le_pow_right (by omega) hq), hdiff⟩

private lemma covers_shift {p0 q0 S0 p1 q1 pi qi : ℕ} {v : ℤ}
    (hcov : Covers p0 q0 S0) (hp0 : p0 ≤ pi) (hq0 : q0 ≤ qi)
    (hp1 : pi + 8 * (qi / 5 + 1) < p1) (hq1 : 12 * (pi / 19 + 1) + qi < q1)
    (hp01 : p0 < p1) (hq01 : q0 < q1)
    (hv : diffSum (2 ^ pi * 3 ^ qi) = v)
    {w : ℤ} (hw : |w - v| ≤ (S0 : ℤ)) :
    ∃ n, n < 2 ^ p1 ∧ n < 3 ^ q1 ∧ diffSum n = w := by
  obtain ⟨t, ht2, ht3, htdiff⟩ := hcov (w - v) hw
  have ht2i : t < 2 ^ pi := lt_of_lt_of_le ht2 (Nat.pow_le_pow_right (by omega) hp0)
  have ht3i : t < 3 ^ qi := lt_of_lt_of_le ht3 (Nat.pow_le_pow_right (by omega) hq0)
  refine ⟨2 ^ pi * 3 ^ qi + t, ?_, ?_, ?_⟩
  · have hM2 : 2 ^ pi * 3 ^ qi < 2 ^ (p1 - 1) := by
      calc
        2 ^ pi * 3 ^ qi < 2 ^ pi * 2 ^ (8 * (qi / 5 + 1)) :=
          Nat.mul_lt_mul_of_pos_left (three_pow_lt_two_pow_of_div5 qi) (pow_pos (by omega) pi)
        _ = 2 ^ (pi + 8 * (qi / 5 + 1)) := by rw [← pow_add]
        _ ≤ 2 ^ (p1 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have ht2' : t < 2 ^ (p1 - 1) :=
      lt_of_lt_of_le ht2 (Nat.pow_le_pow_right (by omega) (by omega))
    have h2p : 2 ^ (p1 - 1) + 2 ^ (p1 - 1) = 2 ^ p1 := by
      have : 2 ^ p1 = 2 ^ (p1 - 1) * 2 := by
        cases p1 with
        | zero => omega
        | succ m => simp [pow_succ]
      omega
    omega
  · have hM3 : 2 ^ pi * 3 ^ qi < 3 ^ (q1 - 1) := by
      have hlt : 2 ^ pi < 3 ^ qOf pi := by
        have hle := two_pow_le_three_pow_qOf pi
        have hne : 2 ^ pi ≠ 3 ^ qOf pi := by
          intro heq
          have h3 : 3 ∣ 2 ^ pi := by
            rw [heq]
            exact dvd_pow_self 3 (by unfold qOf; omega)
          have hcop : Nat.Coprime (2 ^ pi) 3 := Nat.Coprime.pow_left pi (by decide)
          have := Nat.Coprime.eq_one_of_dvd hcop.symm h3
          omega
        omega
      calc
        2 ^ pi * 3 ^ qi < 3 ^ qOf pi * 3 ^ qi :=
          Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by omega) qi)
        _ = 3 ^ (qOf pi + qi) := by rw [← pow_add]
        _ ≤ 3 ^ (q1 - 1) := Nat.pow_le_pow_right (by omega) (by unfold qOf; omega)
    have ht3' : t < 3 ^ (q1 - 1) :=
      lt_of_lt_of_le ht3 (Nat.pow_le_pow_right (by omega) (by omega))
    have h3q : 3 ^ (q1 - 1) + 3 ^ (q1 - 1) ≤ 3 ^ q1 := by
      have : 3 ^ q1 = 3 ^ (q1 - 1) * 3 := by
        cases q1 with
        | zero => omega
        | succ m => simp [pow_succ]
      omega
    omega
  · have hpM : 2 ^ pi ∣ 2 ^ pi * 3 ^ qi := ⟨3 ^ qi, rfl⟩
    have hqM : 3 ^ qi ∣ 2 ^ pi * 3 ^ qi := ⟨2 ^ pi, by ring⟩
    rw [diffSum_mul_pow_add hpM hqM ht2i ht3i, hv, htdiff]
    ring

/-- Helper converting kernel `digitSumSplit` evaluations into `diffSum (2^p * 3^q)`. -/
private lemma diffSum_pow_of_split {p q s3 s2 : ℕ}
    (hp : p < 8192) (hq : q < 5120)
    (h3 : digitSumSplit 3 8 (powBin 2 13 p) = s3)
    (h2 : digitSumSplit 2 8 (powBin 3 13 q) = s2) :
    diffSum (2 ^ p * 3 ^ q) = (s3 : ℤ) - (s2 : ℤ) := by
  have h1 := diffSum_two_pow_mul_three_pow p q 1
  simp only [mul_one] at h1
  rw [h1]
  rw [powBin_eq 2 13 p (by omega)] at h3
  rw [powBin_eq 3 13 q (by omega)] at h2
  have hlt3 : 2 ^ p < 3 ^ (32 * 2 ^ 8) := by
    calc
      2 ^ p ≤ 3 ^ p := Nat.pow_le_pow_left (by omega) p
      _ < 3 ^ (32 * 2 ^ 8) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt2 : 3 ^ q < 2 ^ (32 * 2 ^ 8) :=
    lt_of_lt_of_le (three_pow_lt_two_pow_of_div5 q) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← digitSumSplit_eq (by omega) 8 (2 ^ p) hlt3, h3,
      ← digitSumSplit_eq (by omega) 8 (3 ^ q) hlt2, h2]

-- Kernel-verified digit sums of the 13 binary powers in base 3 and 13 ternary powers in base 2
private lemma ds3_14 : digitSumSplit 3 8 (powBin 2 13 14) = 10 := rfl
private lemma ds3_27 : digitSumSplit 3 8 (powBin 2 13 27) = 20 := rfl
private lemma ds3_55 : digitSumSplit 3 8 (powBin 2 13 55) = 34 := rfl
private lemma ds3_60 : digitSumSplit 3 8 (powBin 2 13 60) = 46 := rfl
private lemma ds3_130 : digitSumSplit 3 8 (powBin 2 13 130) = 80 := rfl
private lemma ds3_224 : digitSumSplit 3 8 (powBin 2 13 224) = 156 := rfl
private lemma ds3_365 : digitSumSplit 3 8 (powBin 2 13 365) = 244 := rfl
private lemma ds3_475 : digitSumSplit 3 8 (powBin 2 13 475) = 328 := rfl
private lemma ds3_1000 : digitSumSplit 3 8 (powBin 2 13 1000) = 642 := rfl
private lemma ds3_1646 : digitSumSplit 3 8 (powBin 2 13 1646) = 1060 := rfl
private lemma ds3_2572 : digitSumSplit 3 8 (powBin 2 13 2572) = 1636 := rfl
private lemma ds3_3540 : digitSumSplit 3 8 (powBin 2 13 3540) = 2208 := rfl
private lemma ds3_4382 : digitSumSplit 3 8 (powBin 2 13 4382) = 2782 := rfl

private lemma ds2_9 : digitSumSplit 2 8 (powBin 3 13 9) = 8 := rfl
private lemma ds2_23 : digitSumSplit 2 8 (powBin 3 13 23) = 22 := rfl
private lemma ds2_38 : digitSumSplit 2 8 (powBin 3 13 38) = 36 := rfl
private lemma ds2_62 : digitSumSplit 2 8 (powBin 3 13 62) = 49 := rfl
private lemma ds2_83 : digitSumSplit 2 8 (powBin 3 13 83) = 71 := rfl
private lemma ds2_214 : digitSumSplit 2 8 (powBin 3 13 214) = 166 := rfl
private lemma ds2_295 : digitSumSplit 2 8 (powBin 3 13 295) = 252 := rfl
private lemma ds2_412 : digitSumSplit 2 8 (powBin 3 13 412) = 337 := rfl
private lemma ds2_631 : digitSumSplit 2 8 (powBin 3 13 631) = 486 := rfl
private lemma ds2_1504 : digitSumSplit 2 8 (powBin 3 13 1504) = 1216 := rfl
private lemma ds2_2232 : digitSumSplit 2 8 (powBin 3 13 2232) = 1790 := rfl
private lemma ds2_2912 : digitSumSplit 2 8 (powBin 3 13 2912) = 2363 := rfl
private lemma ds2_3686 : digitSumSplit 2 8 (powBin 3 13 3686) = 2937 := rfl

/-- Stage 0: `Covers 14 9 7` via 15 explicit witnesses `< 2 ^ 14 < 3 ^ 9`. -/
private lemma covers_stage0 : Covers 14 9 7 := by
  intro w hw
  obtain ⟨hlo, hhi⟩ := abs_le.mp hw
  interval_cases w
  · exact ⟨2943, by norm_num, by norm_num, by decide⟩
  · exact ⟨2430, by norm_num, by norm_num, by decide⟩
  · exact ⟨243, by norm_num, by norm_num, by decide⟩
  · exact ⟨246, by norm_num, by norm_num, by decide⟩
  · exact ⟨27, by norm_num, by norm_num, by decide⟩
  · exact ⟨30, by norm_num, by norm_num, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, by decide⟩
  · exact ⟨0, by norm_num, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by norm_num, by decide⟩
  · exact ⟨20, by norm_num, by norm_num, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, by decide⟩
  · exact ⟨68, by norm_num, by norm_num, by decide⟩
  · exact ⟨128, by norm_num, by norm_num, by decide⟩
  · exact ⟨80, by norm_num, by norm_num, by decide⟩
  · exact ⟨512, by norm_num, by norm_num, by decide⟩

/-- Stage 1: `(14, 9, 7) → (130, 83, 45)`. -/
private lemma covers_stage1 : Covers 130 83 45 := by
  intro w hw
  have h1 := diffSum_pow_of_split (by omega) (by omega) ds3_14 ds2_62
  have h2 := diffSum_pow_of_split (by omega) (by omega) ds3_14 ds2_38
  have h3 := diffSum_pow_of_split (by omega) (by omega) ds3_14 ds2_23
  have h4 := diffSum_pow_of_split (by omega) (by omega) ds3_27 ds2_9
  have h5 := diffSum_pow_of_split (by omega) (by omega) ds3_55 ds2_9
  have h6 := diffSum_pow_of_split (by omega) (by omega) ds3_60 ds2_9
  have hbounds := abs_le.mp hw
  by_cases c1 : w ≤ -32
  · exact covers_shift covers_stage0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) h1 (by rw [abs_le]; omega)
  · by_cases c2 : w ≤ -19
    · exact covers_shift covers_stage0 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) h2 (by rw [abs_le]; omega)
    · by_cases c3 : w ≤ -7
      · exact covers_shift covers_stage0 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) h3 (by rw [abs_le]; omega)
      · by_cases c4 : w ≤ 7
        · exact covers_mono covers_stage0 (by omega) (by omega) (by rw [abs_le]; omega)
        · by_cases c5 : w ≤ 19
          · exact covers_shift covers_stage0 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) h4 (by rw [abs_le]; omega)
          · by_cases c6 : w ≤ 32
            · exact covers_shift covers_stage0 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) h5 (by rw [abs_le]; omega)
            · exact covers_shift covers_stage0 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) h6 (by rw [abs_le]; omega)

/-- Stage 2: `(130, 83, 45) → (1000, 631, 302)`. -/
private lemma covers_stage2 : Covers 1000 631 302 := by
  intro w hw
  have h1 := diffSum_pow_of_split (by omega) (by omega) ds3_130 ds2_412
  have h2 := diffSum_pow_of_split (by omega) (by omega) ds3_130 ds2_295
  have h3 := diffSum_pow_of_split (by omega) (by omega) ds3_130 ds2_214
  have h4 := diffSum_pow_of_split (by omega) (by omega) ds3_224 ds2_83
  have h5 := diffSum_pow_of_split (by omega) (by omega) ds3_365 ds2_83
  have h6 := diffSum_pow_of_split (by omega) (by omega) ds3_475 ds2_83
  have hbounds := abs_le.mp hw
  by_cases c1 : w ≤ -212
  · exact covers_shift covers_stage1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) h1 (by rw [abs_le]; omega)
  · by_cases c2 : w ≤ -127
    · exact covers_shift covers_stage1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) h2 (by rw [abs_le]; omega)
    · by_cases c3 : w ≤ -45
      · exact covers_shift covers_stage1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) h3 (by rw [abs_le]; omega)
      · by_cases c4 : w ≤ 45
        · exact covers_mono covers_stage1 (by omega) (by omega) (by rw [abs_le]; omega)
        · by_cases c5 : w ≤ 130
          · exact covers_shift covers_stage1 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) h4 (by rw [abs_le]; omega)
          · by_cases c6 : w ≤ 215
            · exact covers_shift covers_stage1 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) h5 (by rw [abs_le]; omega)
            · exact covers_shift covers_stage1 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) h6 (by rw [abs_le]; omega)

/-- Stage 3: `(1000, 631, 302) → (10000, qOf 10000, 2597)`. -/
private lemma covers_base : Covers 10000 (qOf 10000) 2597 := by
  intro w hw
  have hq : qOf 10000 = 6324 := by decide
  rw [hq]
  have h1 := diffSum_pow_of_split (by omega) (by omega) ds3_1000 ds2_3686
  have h2 := diffSum_pow_of_split (by omega) (by omega) ds3_1000 ds2_2912
  have h3 := diffSum_pow_of_split (by omega) (by omega) ds3_1000 ds2_2232
  have h4 := diffSum_pow_of_split (by omega) (by omega) ds3_1000 ds2_1504
  have h5 := diffSum_pow_of_split (by omega) (by omega) ds3_1646 ds2_631
  have h6 := diffSum_pow_of_split (by omega) (by omega) ds3_2572 ds2_631
  have h7 := diffSum_pow_of_split (by omega) (by omega) ds3_3540 ds2_631
  have h8 := diffSum_pow_of_split (by omega) (by omega) ds3_4382 ds2_631
  have hbounds := abs_le.mp hw
  by_cases c1 : w ≤ -1993
  · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) h1 (by rw [abs_le]; omega)
  · by_cases c2 : w ≤ -1419
    · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) h2 (by rw [abs_le]; omega)
    · by_cases c3 : w ≤ -846
      · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) h3 (by rw [abs_le]; omega)
      · by_cases c4 : w ≤ -302
        · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) h4 (by rw [abs_le]; omega)
        · by_cases c5 : w ≤ 302
          · exact covers_mono covers_stage2 (by omega) (by omega) (by rw [abs_le]; omega)
          · by_cases c6 : w ≤ 876
            · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) h5 (by rw [abs_le]; omega)
            · by_cases c7 : w ≤ 1450
              · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) h6 (by rw [abs_le]; omega)
              · by_cases c8 : w ≤ 2024
                · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h7 (by rw [abs_le]; omega)
                · exact covers_shift covers_stage2 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h8 (by rw [abs_le]; omega)

/-! ### Section 5: Iterated induction and main infinitude theorem -/

private def pSeq (k : ℕ) : ℕ := 10000 * 30 ^ k

private def sSeq (k : ℕ) : ℕ := if k = 0 then 2597 else 13500 * 30 ^ (k - 1)

private lemma pSeq_ge (k : ℕ) : 10000 ≤ pSeq k := by
  unfold pSeq
  have h1 : 1 ≤ 30 ^ k := Nat.one_le_pow k 30 (by omega)
  omega

private lemma sSeq_thresh (k : ℕ) : 560 * pSeq k + 1304 < (sSeq k) ^ 2 := by
  cases k with
  | zero => norm_num [pSeq, sSeq]
  | succ m =>
    simp only [pSeq, sSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : 1 ≤ 30 ^ m := Nat.one_le_pow m 30 (by omega)
    have hpow2 : 30 ^ m ≤ (30 ^ m) ^ 2 := by nlinarith
    rw [pow_succ]
    nlinarith

private lemma covers_iter : ∀ k, Covers (pSeq k) (qOf (pSeq k)) (sSeq k)
  | 0 => by simpa [pSeq, sSeq] using covers_base
  | k + 1 => by
    have hstep := covers_step (pSeq_ge k) (sSeq_thresh k) (covers_iter k)
    have hp_eq : 30 * pSeq k = pSeq (k + 1) := by
      simp only [pSeq, pow_succ]
      ring
    have hs_eq : 135 * pSeq k / 100 = sSeq (k + 1) := by
      simp only [pSeq, sSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have : 135 * (10000 * 30 ^ k) = 100 * (13500 * 30 ^ k) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    rwa [hp_eq, hs_eq] at hstep

private lemma le_thirty_pow (k : ℕ) : k ≤ 30 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have h1 : 1 ≤ 30 ^ m := Nat.one_le_pow m 30 (by omega)
    rw [pow_succ]
    omega

/-- Main theorem: every integer `z` occurs infinitely often as `diffSum n`. -/
public theorem infinite_diff_eq (z : ℤ) : Set.Infinite {n : ℕ | diffSum n = z} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  set k := B + z.natAbs + 1
  have hp_ge : 10000 ≤ pSeq k := pSeq_ge k
  have hpow_ge : k ≤ 30 ^ k := le_thirty_pow k
  have hp_big : B < 2 ^ pSeq k := by
    have h1 : B < pSeq k := by
      unfold pSeq
      omega
    exact lt_of_lt_of_le h1 (le_of_lt (Nat.lt_two_pow_self))
  have hz_le : |z| ≤ ((135 * pSeq k / 100 : ℕ) : ℤ) := by
    have h1 : z.natAbs ≤ 135 * pSeq k / 100 := by
      unfold pSeq
      omega
    have h2 : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
    rw [h2]
    exact_mod_cast h1
  obtain ⟨n, hn_ge, _, _, hdiff⟩ :=
    exists_large_of_covers hp_ge (sSeq_thresh k) (covers_iter k) hz_le
  exact ⟨n, hdiff, lt_of_lt_of_le hp_big hn_ge⟩

end OeisA180017Proof
