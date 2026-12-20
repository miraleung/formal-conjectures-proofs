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
# Mientka–Weitzenkamp Bound for Erdős Problem 1142

Clean-room Lean 4 proof that the only integers $n \le 2^{44}$ with $n > 2$ such that
$n - 2^k$ is prime for all $k \ge 1$ with $2^k < n$ are $4, 7, 15, 21, 45, 75, 105$.
-/

@[expose] public section

open Nat Set

namespace Erdos1142Internal

/--
The property that $n > 2$ and $n - 2^k$ is prime for all $k \geq 1$ with $2^k < n$.
-/
def Erdos1142Prop (n : ℕ) : Prop :=
  2 < n ∧ ∀ k, 0 < k → 2 ^ k < n → (n - 2 ^ k).Prime

/-
## General Composite-Difference Elimination and Pure-Kernel Modular Sieve
-/

/-- If $1 < d$, $k \ge 1$, $2^k + d < n$, and $n \equiv 2^k \pmod d$, then $n - 2^k$ is a proper
multiple of $d$ and hence composite, so `Erdos1142Prop n` fails. -/
theorem not_erdos1142Prop_of_mod_eq_pow {n d k : ℕ} (hd : 1 < d) (hk : 0 < k)
    (hlt : 2 ^ k + d < n) (hmod : n % d = 2 ^ k % d) : ¬ Erdos1142Prop n := by
  intro ⟨_, h⟩
  have hlt2 : 2 ^ k < n := by omega
  have hp : (n - 2 ^ k).Prime := h k hk hlt2
  have hdvd : d ∣ n - 2 ^ k := (Nat.modEq_iff_dvd' (Nat.le_of_lt hlt2)).mp hmod.symm
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

/-- Every $n > 4$ satisfying `Erdos1142Prop n` is odd. -/
theorem odd_of_erdos1142Prop_of_four_lt {n : ℕ} (hn : 4 < n) (h : Erdos1142Prop n) :
    Odd n := by
  rcases Nat.even_or_odd n with hev | hodd
  · exfalso
    have hmod : n % 2 = 2 ^ 1 % 2 := by
      rcases hev with ⟨m, rfl⟩
      omega
    exact not_erdos1142Prop_of_mod_eq_pow (d := 2) (k := 1) (by omega) (by omega)
      (by omega) hmod h
  · exact hodd

/-- Bit lookup in a natural-number bitmask using only GMP kernel primitives. -/
private def inMask (mask r : ℕ) : Bool :=
  Nat.beq ((mask / 2 ^ r) % 2) 1

private lemma inMask_eq_true_iff (mask r : ℕ) :
    inMask mask r = true ↔ (mask / 2 ^ r) % 2 = 1 := by
  simp [inMask]

private lemma nat_blt_eq_false_of_le {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr (fun h1 => by have := Nat.blt_eq.mp h1; omega)

private lemma nat_ble_eq_false_of_lt {a b : ℕ} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (fun h1 => by have := Nat.ble_eq.mp h1; omega)

private lemma lt_of_nat_ble_eq_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have h1 : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
  rw [h1] at h
  exact Bool.noConfusion h

private lemma inMask_eq_testBit (mask r : ℕ) : inMask mask r = mask.testBit r := by
  rw [inMask, Nat.testBit_eq_decide_div_mod_eq]
  cases h : Nat.beq ((mask / 2 ^ r) % 2) 1
  · have hne : (mask / 2 ^ r) % 2 ≠ 1 :=
      fun heq => by rw [heq] at h; exact Bool.noConfusion h
    exact (decide_eq_false hne).symm
  · exact (decide_eq_true (Nat.beq_eq.mp h)).symm

/-- Binary-tree bitmask builder for $\{2^k \bmod p : 1 \le k \le \text{maxK}\}$ using
GMP-primitive `Nat.lor` (strict binary thunk depth $\le 7$, supporting $\text{maxK} \le 128$
without increasing `maxRecDepth`). -/
private def pow2MaskTree (p maxK : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if Nat.blt maxK k then 0 else 2 ^ ((2 ^ k) % p)
  | d + 1, k =>
      if Nat.blt maxK k then 0
      else Nat.lor (pow2MaskTree p maxK d k) (pow2MaskTree p maxK d (k + 2 ^ d))

private def pow2Mask (p maxK : ℕ) : ℕ :=
  pow2MaskTree p maxK 7 1

private lemma pow2MaskTree_sound (p maxK : ℕ) :
    ∀ (d base r : ℕ), 0 < base →
      (pow2MaskTree p maxK d base).testBit r = true →
      ∃ k, 0 < k ∧ k ≤ maxK ∧ 2 ^ k % p = r
  | 0, base, r, hbase, hr => by
      dsimp only [pow2MaskTree] at hr
      cases hblt : Nat.blt maxK base
      · rw [hblt] at hr
        simp only [Bool.false_eq_true, ite_false, Nat.testBit_two_pow, decide_eq_true_eq] at hr
        have hle : base ≤ maxK := by
          by_contra hgt
          have h1 : Nat.blt maxK base = true := Nat.blt_eq.mpr (by omega)
          rw [h1] at hblt
          exact Bool.noConfusion hblt
        exact ⟨base, hbase, hle, hr⟩
      · rw [hblt] at hr
        simp at hr
  | d + 1, base, r, hbase, hr => by
      dsimp only [pow2MaskTree] at hr
      cases hblt : Nat.blt maxK base
      · rw [hblt] at hr
        simp only [Bool.false_eq_true, ite_false] at hr
        change (pow2MaskTree p maxK d base ||| pow2MaskTree p maxK d (base + 2 ^ d)).testBit r =
          true at hr
        rw [Nat.testBit_or, Bool.or_eq_true] at hr
        rcases hr with hl | hrr
        · exact pow2MaskTree_sound p maxK d base r hbase hl
        · exact pow2MaskTree_sound p maxK d (base + 2 ^ d) r (Nat.add_pos_left hbase _) hrr
      · rw [hblt] at hr
        simp at hr

private lemma pow2Mask_sound {p maxK r : ℕ} (hr : inMask (pow2Mask p maxK) r = true) :
    ∃ k, 0 < k ∧ k ≤ maxK ∧ 2 ^ k % p = r := by
  rw [inMask_eq_testBit] at hr
  exact pow2MaskTree_sound p maxK 7 1 r (by omega) hr

/-- Binary-tree range checker for bitmask coverage (logarithmic recursion depth). -/
private def checkAllRange (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, r => if Nat.ble hi r then true else f r
  | d + 1, r =>
      if Nat.ble hi r then true
      else if checkAllRange f hi d r then checkAllRange f hi d (r + 2 ^ d)
      else false

private lemma checkAllRange_sound {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d base : ℕ), checkAllRange f hi d base = true →
      ∀ j < 2 ^ d, base + j < hi → f (base + j) = true
  | 0, base, hc, j, hj, hlt => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [add_zero] at hlt ⊢
      dsimp only [checkAllRange] at hc
      rw [nat_ble_eq_false_of_lt hlt] at hc
      exact hc
  | d + 1, base, hc, j, hj, hlt => by
      dsimp only [checkAllRange] at hc
      rw [nat_ble_eq_false_of_lt (by omega : base < hi)] at hc
      cases hleft : checkAllRange f hi d base
      · rw [hleft] at hc; simp at hc
      · rw [hleft] at hc
        simp only [Bool.false_eq_true, ite_false, ite_true] at hc
        by_cases hjlt : j < 2 ^ d
        · exact checkAllRange_sound d base hleft j hjlt hlt
        · have hj' : j - 2 ^ d < 2 ^ d := by
            have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
            omega
          have heq : base + j = base + 2 ^ d + (j - 2 ^ d) := by omega
          rw [heq] at hlt ⊢
          exact checkAllRange_sound d (base + 2 ^ d) hc (j - 2 ^ d) hj' hlt

/-- Checks that every nonzero residue $r \in \{1, \dots, p - 1\}$ lies in `pow2Mask p (p - 1)`. -/
private def allNonzeroPow2 (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.ble p 128 && checkAllRange (inMask (pow2Mask p (p - 1))) p 7 1

/-- Any modulus $p > 1$ whose powers of $2$ cover all nonzero residues divides every
$n > 2^{p - 1} + p$ satisfying `Erdos1142Prop n`. -/
private lemma dvd_of_allNonzeroPow2 {p n : ℕ} (hp : allNonzeroPow2 p = true)
    (hn : 2 ^ (p - 1) + p < n) (h : Erdos1142Prop n) : p ∣ n := by
  simp only [allNonzeroPow2, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hp
  rcases hp with ⟨⟨hp1, hp128⟩, hcov⟩
  by_contra hndvd
  have hpos : 0 < n % p := Nat.pos_of_ne_zero (fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz))
  have hlt : n % p < p := Nat.mod_lt n (by omega)
  have hbit : inMask (pow2Mask p (p - 1)) (n % p) = true := by
    have h1 := checkAllRange_sound 7 1 hcov (n % p - 1) (by omega) (by omega)
    rwa [show 1 + (n % p - 1) = n % p by omega] at h1
  rcases pow2Mask_sound hbit with ⟨k, hk0, hkle, hkm⟩
  have hpow_le : 2 ^ k ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hkle
  exact not_erdos1142Prop_of_mod_eq_pow hp1 hk0 (by omega) hkm.symm h

/-- Primitive-root-2 divisibility ladder up to $p = 37$. -/
theorem dvd_3_of_erdos1142Prop {n : ℕ} (hn : 7 < n) (h : Erdos1142Prop n) : 3 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 3) rfl (by omega) h

theorem dvd_5_of_erdos1142Prop {n : ℕ} (hn : 21 < n) (h : Erdos1142Prop n) : 5 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 5) rfl (by omega) h

theorem dvd_11_of_erdos1142Prop {n : ℕ} (hn : 1035 < n) (h : Erdos1142Prop n) : 11 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 11) rfl (by omega) h

theorem dvd_13_of_erdos1142Prop {n : ℕ} (hn : 4109 < n) (h : Erdos1142Prop n) : 13 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 13) rfl (by omega) h

theorem dvd_19_of_erdos1142Prop {n : ℕ} (hn : 262163 < n) (h : Erdos1142Prop n) : 19 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 19) rfl (by omega) h

theorem dvd_29_of_erdos1142Prop {n : ℕ} (hn : 268435485 < n) (h : Erdos1142Prop n) : 29 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 29) rfl (by omega) h

theorem dvd_37_of_erdos1142Prop {n : ℕ} (hn : 68719476773 < n) (h : Erdos1142Prop n) : 37 ∣ n :=
  dvd_of_allNonzeroPow2 (p := 37) rfl (by omega) h

private lemma mod_two_mul_of_odd_of_dvd {M n : ℕ} (hModd : M % 2 = 1)
    (hn : Odd n) (hdvd : M ∣ n) : n % (2 * M) = M := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : q % 2 = 1 := by
    rcases hn with ⟨t, ht⟩
    have hmq : (M * q) % 2 = 1 := by omega
    rw [Nat.mul_mod, hModd] at hmq
    omega
  have hq' : q = 2 * (q / 2) + 1 := by omega
  calc
    (M * q) % (2 * M) = (2 * M * (q / 2) + M) % (2 * M) := by
        congr 1; nlinarith
    _ = M % (2 * M) := Nat.mul_add_mod _ _ _
    _ = M := Nat.mod_eq_of_lt (by omega)

private lemma coprime_of_prime_not_dvd {a p : ℕ} (hp : p.Prime) (hnd : a % p ≠ 0) :
    Nat.Coprime a p :=
  (hp.coprime_iff_not_dvd.mpr (fun h => hnd (Nat.mod_eq_zero_of_dvd h))).symm

private lemma mod_30_of_erdos1142Prop {n : ℕ} (hn : 21 < n) (h : Erdos1142Prop n) :
    n % 30 = 15 := by
  have h3 := dvd_3_of_erdos1142Prop (by omega) h
  have h5 := dvd_5_of_erdos1142Prop hn h
  have h15 : 15 ∣ n :=
    (coprime_of_prime_not_dvd (by decide) (by omega)).mul_dvd_of_dvd_of_dvd h3 h5
  exact mod_two_mul_of_odd_of_dvd rfl (odd_of_erdos1142Prop_of_four_lt (by omega) h) h15

private lemma mod_330_of_erdos1142Prop {n : ℕ} (hn : 1035 < n) (h : Erdos1142Prop n) :
    n % 330 = 165 := by
  have h15 : 15 ∣ n := by
    have := mod_30_of_erdos1142Prop (by omega) h
    omega
  have h11 := dvd_11_of_erdos1142Prop hn h
  have h165 : 165 ∣ n :=
    (coprime_of_prime_not_dvd (by decide) (by omega)).mul_dvd_of_dvd_of_dvd h15 h11
  exact mod_two_mul_of_odd_of_dvd rfl (odd_of_erdos1142Prop_of_four_lt (by omega) h) h165

private lemma mod_4290_of_erdos1142Prop {n : ℕ} (hn : 4109 < n) (h : Erdos1142Prop n) :
    n % 4290 = 2145 := by
  have h165 : 165 ∣ n := by
    have := mod_330_of_erdos1142Prop (by omega) h
    omega
  have h13 := dvd_13_of_erdos1142Prop hn h
  have h2145 : 2145 ∣ n :=
    (coprime_of_prime_not_dvd (by decide) (by omega)).mul_dvd_of_dvd_of_dvd h165 h13
  exact mod_two_mul_of_odd_of_dvd rfl (odd_of_erdos1142Prop_of_four_lt (by omega) h) h2145

private lemma mod_81510_of_erdos1142Prop {n : ℕ} (hn : 262163 < n) (h : Erdos1142Prop n) :
    n % 81510 = 40755 := by
  have h2145 : 2145 ∣ n := by
    have := mod_4290_of_erdos1142Prop (by omega) h
    omega
  have h19 := dvd_19_of_erdos1142Prop hn h
  have h40755 : 40755 ∣ n :=
    (coprime_of_prime_not_dvd (by decide) (by omega)).mul_dvd_of_dvd_of_dvd h2145 h19
  exact mod_two_mul_of_odd_of_dvd rfl (odd_of_erdos1142Prop_of_four_lt (by omega) h) h40755

private lemma mod_2363790_of_erdos1142Prop {n : ℕ} (hn : 268435485 < n) (h : Erdos1142Prop n) :
    n % 2363790 = 1181895 := by
  have h40755 : 40755 ∣ n := by
    have := mod_81510_of_erdos1142Prop (by omega) h
    omega
  have h29 := dvd_29_of_erdos1142Prop hn h
  have hM : 1181895 ∣ n :=
    (coprime_of_prime_not_dvd (by decide) (by omega)).mul_dvd_of_dvd_of_dvd h40755 h29
  exact mod_two_mul_of_odd_of_dvd rfl (odd_of_erdos1142Prop_of_four_lt (by omega) h) hM

private lemma mod_87460230_of_erdos1142Prop {n : ℕ} (hn : 68719476773 < n) (h : Erdos1142Prop n) :
    n % 87460230 = 43730115 := by
  have h1181895 : 1181895 ∣ n := by
    have := mod_2363790_of_erdos1142Prop (by omega) h
    omega
  have h37 := dvd_37_of_erdos1142Prop hn h
  have hM : 43730115 ∣ n :=
    (coprime_of_prime_not_dvd (by decide) (by omega)).mul_dvd_of_dvd_of_dvd h1181895 h37
  exact mod_two_mul_of_odd_of_dvd rfl (odd_of_erdos1142Prop_of_four_lt (by omega) h) hM

/- ### Verified CRT-Pruned Binary Sieve Engine -/

private def killersValid (L : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (d, maxK, mask) :: rest =>
      if Nat.blt 1 d && Nat.ble (2 ^ maxK + d) L && Nat.beq (pow2Mask d maxK) mask then
        killersValid L rest
      else false

private def anyMaskHit (killers : List (ℕ × ℕ × ℕ)) (n : ℕ) : Bool :=
  match killers with
  | [] => false
  | (d, _, mask) :: rest =>
      if inMask mask (n % d) then true else anyMaskHit rest n

private lemma anyMaskHit_sound {L n : ℕ} {killers : List (ℕ × ℕ × ℕ)}
    (hval : killersValid L killers = true) (hL : L < n)
    (hhit : anyMaskHit killers n = true) : ¬ Erdos1142Prop n := by
  induction killers with
  | nil => simp [anyMaskHit] at hhit
  | cons hd rest ih =>
      rcases hd with ⟨d, maxK, mask⟩
      dsimp only [killersValid] at hval
      split at hval
      · rename_i hcond
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
        rcases hcond with ⟨⟨hd1, hpowL⟩, hmask⟩
        dsimp only [anyMaskHit] at hhit
        cases hbm : inMask mask (n % d)
        · rw [hbm] at hhit
          exact ih hval hhit
        · rw [← hmask] at hbm
          rcases pow2Mask_sound hbm with ⟨k, hk0, hkle, hkm⟩
          have hpow_le : 2 ^ k ≤ 2 ^ maxK := Nat.pow_le_pow_right (by omega) hkle
          exact not_erdos1142Prop_of_mod_eq_pow hd1 hk0 (by omega) hkm.symm
      · simp at hval

private def checkAPBin (killers : List (ℕ × ℕ × ℕ)) (L U M : ℕ) : ℕ → ℕ → Bool
  | 0, n =>
      if Nat.blt U n then true
      else if Nat.ble n L then true
      else anyMaskHit killers n
  | d + 1, n =>
      if Nat.blt U n then true
      else if checkAPBin killers L U M d n then
        checkAPBin killers L U M d (n + 2 ^ d * M)
      else false

private lemma checkAPBin_sound {killers : List (ℕ × ℕ × ℕ)} {L U M : ℕ}
    (hval : killersValid L killers = true) :
    ∀ (d base : ℕ), checkAPBin killers L U M d base = true →
      ∀ j < 2 ^ d, L < base + j * M → base + j * M ≤ U → ¬ Erdos1142Prop (base + j * M)
  | 0, base, hc, j, hj, hL, hU => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [zero_mul, add_zero] at hL hU ⊢
      dsimp only [checkAPBin] at hc
      rw [nat_blt_eq_false_of_le hU, nat_ble_eq_false_of_lt hL] at hc
      exact anyMaskHit_sound hval hL hc
  | d + 1, base, hc, j, hj, hL, hU => by
      dsimp only [checkAPBin] at hc
      rw [nat_blt_eq_false_of_le (by omega : base ≤ U)] at hc
      cases hleft : checkAPBin killers L U M d base
      · rw [hleft] at hc; simp at hc
      · rw [hleft] at hc
        simp only [Bool.false_eq_true, ite_false, ite_true] at hc
        by_cases hjlt : j < 2 ^ d
        · exact checkAPBin_sound hval d base hleft j hjlt hL hU
        · have hj' : j - 2 ^ d < 2 ^ d := by
            have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
            omega
          have heq : base + j * M = base + 2 ^ d * M + (j - 2 ^ d) * M := by
            have : j = 2 ^ d + (j - 2 ^ d) := by omega
            calc
              base + j * M = base + (2 ^ d + (j - 2 ^ d)) * M := by rw [← this]
              _ = base + 2 ^ d * M + (j - 2 ^ d) * M := by ring
          rw [heq] at hL hU ⊢
          exact checkAPBin_sound hval d (base + 2 ^ d * M) hc (j - 2 ^ d) hj' hL hU

private def inList (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if Nat.beq a x then true else inList a xs

private lemma inList_eq_true_iff {a : ℕ} {xs : List ℕ} : inList a xs = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [inList]
  | cons x xs ih =>
      dsimp only [inList]
      cases h : Nat.beq a x
      · have hne : a ≠ x := by
          intro heq; subst heq; simp at h
        simpa [hne] using ih
      · have heq : a = x := Nat.beq_eq.mp h
        simp [heq]

private def checkCovered (mask : ℕ) (allowed : List ℕ) (p : ℕ) : Bool :=
  Nat.ble p 128 && checkAllRange (fun r => inMask mask r || inList r allowed) p 7 0

private lemma checkCovered_sound {mask : ℕ} {allowed : List ℕ} {p r : ℕ}
    (hc : checkCovered mask allowed p = true) (hr : r < p) :
    inMask mask r = true ∨ r ∈ allowed := by
  simp only [checkCovered, Bool.and_eq_true, Nat.ble_eq] at hc
  rcases hc with ⟨hp128, hall⟩
  have h1 := checkAllRange_sound 7 0 hall r (by omega) (by omega)
  simp only [zero_add, Bool.or_eq_true, inList_eq_true_iff] at h1
  exact h1

private def sieveValid (L : ℕ) : ℕ → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | M, (p, maxK, invM, allowed) :: rest =>
      if Nat.blt 1 p && Nat.ble (2 ^ maxK + p) L && Nat.beq ((M * invM) % p) 1 &&
          checkCovered (pow2Mask p maxK) allowed p then
        sieveValid L (M * p) rest
      else false

private def sieveFinalM : ℕ → List (ℕ × ℕ × ℕ × List ℕ) → ℕ
  | M, [] => M
  | M, (p, _, _, _) :: rest => sieveFinalM (M * p) rest

private def checkSieveList (f : ℕ → Bool) (U M r p invM : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as =>
      let t := ((a + p - r % p) * invM) % p
      let r' := r + t * M
      if Nat.blt U r' then checkSieveList f U M r p invM as
      else if f r' then checkSieveList f U M r p invM as
      else false

private lemma checkSieveList_sound {f : ℕ → Bool} {U M r p invM a : ℕ} {as : List ℕ}
    (hc : checkSieveList f U M r p invM as = true) (ha : a ∈ as)
    (hle : r + (((a + p - r % p) * invM) % p) * M ≤ U) :
    f (r + (((a + p - r % p) * invM) % p) * M) = true := by
  induction as with
  | nil => simp at ha
  | cons x xs ih =>
      dsimp only [checkSieveList] at hc
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [nat_blt_eq_false_of_le hle] at hc
        cases hf : f (r + (((a + p - r % p) * invM) % p) * M)
        · rw [hf] at hc; simp at hc
        · rfl
      · split at hc
        · exact ih hc hmem
        · split at hc
          · exact ih hc hmem
          · simp at hc

private def checkSieve (killers : List (ℕ × ℕ × ℕ)) (L U depth : ℕ) :
    List (ℕ × ℕ × ℕ × List ℕ) → ℕ → ℕ → Bool
  | [], M, r =>
      let start := if Nat.ble r L then r + ((L - r) / M + 1) * M else r
      if Nat.blt U start then true
      else checkAPBin killers L U M depth start
  | (p, _, invM, allowed) :: rest, M, r =>
      if Nat.blt U r then true
      else checkSieveList (checkSieve killers L U depth rest (M * p)) U M r p invM allowed

private lemma crt_lift_mod {M r p invM n : ℕ} (hp : 1 < p) (hinv : (M * invM) % p = 1)
    (hrM : r < M) (hmodM : n % M = r) :
    let t := ((n % p + p - r % p) * invM) % p
    n % (M * p) = r + t * M ∧ r + t * M < M * p := by
  intro t
  have hMpos : 0 < M := by omega
  set q := n / M
  have hn_eq : n = M * q + r := by
    simpa [q, hmodM] using (Nat.div_add_mod n M).symm
  have ht_lt : t < p := Nat.mod_lt _ (by omega)
  have hrt_lt : r + t * M < M * p := by
    have : t + 1 ≤ p := ht_lt
    nlinarith
  have hqt : q % p = t := by
    have hmod_step : (M * (q % p) + r % p) % p = n % p := by
      calc
        (M * (q % p) + r % p) % p
            = ((M * (q % p)) % p + r % p) % p := by rw [Nat.mod_add_mod]
        _ = ((M * q) % p + r % p) % p := by rw [Nat.mul_mod_mod]
        _ = (M * q + r) % p := (Nat.add_mod (M * q) r p).symm
        _ = n % p := by rw [hn_eq]
    have h1 : (M * (q % p)) % p = (n % p + p - r % p) % p := by
      have hrm : r % p < p := Nat.mod_lt r (by omega)
      have hnm : n % p < p := Nat.mod_lt n (by omega)
      have hmq : (M * (q % p)) % p < p := Nat.mod_lt _ (by omega)
      have hadd : ((M * (q % p)) % p + r % p) % p = n % p := by
        rw [Nat.mod_add_mod]
        exact hmod_step
      by_cases hsum : (M * (q % p)) % p + r % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hadd
        have heq : n % p + p - r % p = (M * (q % p)) % p + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hmq]
      · have hlt2 : (M * (q % p)) % p + r % p - p < p := by omega
        have hmod2 : ((M * (q % p)) % p + r % p) % p = (M * (q % p)) % p + r % p - p := by
          have : (M * (q % p)) % p + r % p = ((M * (q % p)) % p + r % p - p) + p := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod2] at hadd
        have heq : n % p + p - r % p = (M * (q % p)) % p := by omega
        rw [heq, Nat.mod_eq_of_lt hmq]
    calc
      q % p = (1 * (q % p)) % p := by rw [one_mul, Nat.mod_mod]
      _ = (((M * invM) % p) * (q % p)) % p := by rw [hinv]
      _ = ((M * invM) * (q % p)) % p := Nat.mod_mul_mod _ _ _
      _ = ((M * (q % p)) * invM) % p := by ring_nf
      _ = (((M * (q % p)) % p) * invM) % p := (Nat.mod_mul_mod _ _ _).symm
      _ = (((n % p + p - r % p) % p) * invM) % p := by rw [h1]
      _ = ((n % p + p - r % p) * invM) % p := Nat.mod_mul_mod _ _ _
      _ = t := rfl
  have hq_decomp : q = p * (q / p) + t := by
    have := Nat.div_add_mod q p
    omega
  have hn_final : n = (M * p) * (q / p) + (r + t * M) := by
    calc
      n = M * (p * (q / p) + t) + r := by rw [hn_eq, ← hq_decomp]
      _ = (M * p) * (q / p) + (r + t * M) := by ring
  refine ⟨?_, hrt_lt⟩
  rw [hn_final, Nat.mul_add_mod, Nat.mod_eq_of_lt hrt_lt]

private lemma checkSieve_sound {killers : List (ℕ × ℕ × ℕ)} {L U depth : ℕ}
    (hkval : killersValid L killers = true) :
    ∀ (levels : List (ℕ × ℕ × ℕ × List ℕ)) (M r : ℕ),
      sieveValid L M levels = true →
      0 < M → r < M → U - L ≤ sieveFinalM M levels * 2 ^ depth →
      checkSieve killers L U depth levels M r = true →
      ∀ n, L < n → n ≤ U → n % M = r → ¬ Erdos1142Prop n
  | [], M, r, _, hMpos, hrM, hcov, hc, n, hL, hU, hmod => by
      dsimp only [sieveFinalM] at hcov
      dsimp only [checkSieve] at hc
      set start := if Nat.ble r L then r + ((L - r) / M + 1) * M else r with hstart_def
      have hstart_gt : L < start := by
        rw [hstart_def]
        cases hble : Nat.ble r L
        · simp only [Bool.false_eq_true, ite_false]
          exact lt_of_nat_ble_eq_false hble
        · simp only [ite_true]
          have hle : r ≤ L := Nat.ble_eq.mp hble
          have hdiv : L - r < ((L - r) / M + 1) * M := by
            have := Nat.div_add_mod (L - r) M
            have := Nat.mod_lt (L - r) hMpos
            nlinarith
          omega
      have hstart_mod : start % M = r := by
        rw [hstart_def]
        cases Nat.ble r L
        · exact Nat.mod_eq_of_lt hrM
        · simp only [ite_true]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrM]
      have hstart_le_n : start ≤ n := by
        rw [hstart_def]
        cases hble : Nat.ble r L
        · simp only [Bool.false_eq_true, ite_false]
          have := Nat.div_add_mod n M
          omega
        · simp only [ite_true]
          have hle : r ≤ L := Nat.ble_eq.mp hble
          have hn_eq : n = M * (n / M) + r := by
            have := Nat.div_add_mod n M
            omega
          have hq_gt : (L - r) / M < n / M := by
            have hLr : L - r + r = L := Nat.sub_add_cancel hle
            have hmul : M * ((L - r) / M) ≤ L - r := by
              rw [mul_comm]
              exact Nat.div_mul_le_self (L - r) M
            nlinarith
          nlinarith
      rw [nat_blt_eq_false_of_le (by omega : start ≤ U)] at hc
      simp only [Bool.false_eq_true, ite_false] at hc
      have hdvd : M ∣ n - start := by
        refine (Nat.modEq_iff_dvd' hstart_le_n).mp ?_
        change start % M = n % M
        rw [hmod, hstart_mod]
      rcases hdvd with ⟨j, hj_eq⟩
      have hn_eq : n = start + j * M := by
        rw [mul_comm] at hj_eq
        omega
      have hj_lt : j < 2 ^ depth := by
        have hjm : j * M < M * 2 ^ depth := by
          have : j * M = n - start := by omega
          omega
        exact (Nat.mul_lt_mul_right hMpos).mp (by simpa [mul_comm] using hjm)
      rw [hn_eq] at hL hU ⊢
      exact checkAPBin_sound hkval depth start hc j hj_lt hL hU
  | (p, maxK, invM, allowed) :: rest, M, r, hsval, hMpos, hrM, hcov, hc, n, hL, hU, hmod => by
      dsimp only [sieveValid] at hsval
      split at hsval
      · rename_i hcond
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
        rcases hcond with ⟨⟨⟨hp1, hpowL⟩, hinv⟩, hcovered⟩
        dsimp only [sieveFinalM] at hcov
        dsimp only [checkSieve] at hc
        have hr_le_U : r ≤ U := by
          have := Nat.div_add_mod n M
          omega
        rw [nat_blt_eq_false_of_le hr_le_U] at hc
        simp only [Bool.false_eq_true, ite_false] at hc
        intro hprop
        have hmodp_lt : n % p < p := Nat.mod_lt n (by omega)
        have hmem_al : n % p ∈ allowed := by
          rcases checkCovered_sound hcovered hmodp_lt with hbit | hal
          · exfalso
            rcases pow2Mask_sound hbit with ⟨k, hk0, hkle, hkm⟩
            have hpow_le : 2 ^ k ≤ 2 ^ maxK := Nat.pow_le_pow_right (by omega) hkle
            exact not_erdos1142Prop_of_mod_eq_pow hp1 hk0 (by omega) hkm.symm hprop
          · exact hal
        rcases crt_lift_mod hp1 hinv hrM hmod with ⟨hmod_next, hr_next_lt⟩
        set r' := r + (((n % p + p - r % p) * invM) % p) * M
        have hr'_le_U : r' ≤ U := by
          have := Nat.div_add_mod n (M * p)
          omega
        have hc_next : checkSieve killers L U depth rest (M * p) r' = true :=
          checkSieveList_sound hc hmem_al hr'_le_U
        exact checkSieve_sound hkval rest (M * p) r' hsval (Nat.mul_pos hMpos (by omega))
          hr_next_lt hcov hc_next n hL hU hmod_next hprop
      · simp at hsval

/-- Direct witness list checker for small concrete ranges. -/
private def checkSmallWits (wits : List (ℕ × ℕ × ℕ)) (n : ℕ) : Bool :=
  match wits with
  | [] => false
  | (m, d, k) :: rest =>
      if Nat.beq n m then
        Nat.blt 1 d && Nat.blt 0 k && Nat.blt (2 ^ k + d) n && Nat.beq (n % d) (2 ^ k % d)
      else checkSmallWits rest n

private lemma checkSmallWits_sound {wits : List (ℕ × ℕ × ℕ)} {n : ℕ}
    (hc : checkSmallWits wits n = true) : ¬ Erdos1142Prop n := by
  induction wits with
  | nil => simp [checkSmallWits] at hc
  | cons hd rest ih =>
      rcases hd with ⟨m, d, k⟩
      dsimp only [checkSmallWits] at hc
      cases heq : Nat.beq n m
      · rw [heq] at hc
        simp only [Bool.false_eq_true, ite_false] at hc
        exact ih hc
      · rw [heq] at hc
        simp only [ite_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
        rcases hc with ⟨⟨⟨hd1, hk0⟩, hlt⟩, hmod⟩
        exact not_erdos1142Prop_of_mod_eq_pow hd1 hk0 hlt hmod

private def checkSmallAP (wits : List (ℕ × ℕ × ℕ)) (M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, n => if checkSmallWits wits n then checkSmallAP wits M count (n + M) else false

private lemma checkSmallAP_sound {wits : List (ℕ × ℕ × ℕ)} {M : ℕ} :
    ∀ (count base : ℕ), checkSmallAP wits M count base = true →
      ∀ j < count, ¬ Erdos1142Prop (base + j * M)
  | 0, _, _, j, hj => by omega
  | count + 1, base, hc, j, hj => by
      dsimp only [checkSmallAP] at hc
      cases hw : checkSmallWits wits base
      · rw [hw] at hc; simp at hc
      · rw [hw] at hc
        simp only [ite_true] at hc
        cases j with
        | zero =>
            simp only [zero_mul, add_zero]
            exact checkSmallWits_sound hw
        | succ j' =>
            have heq : base + (j' + 1) * M = (base + M) + j' * M := by ring
            rw [heq]
            exact checkSmallAP_sound count (base + M) hc j' (by omega)

private def smallWits105 : List (ℕ × ℕ × ℕ) :=
  [
    (135, 7, 1),
    (165, 7, 2),
    (195, 11, 3),
    (225, 13, 2),
    (255, 11, 1),
    (285, 11, 5),
    (315, 13, 4),
    (345, 7, 1),
    (375, 7, 2),
    (405, 13, 1),
    (435, 7, 3),
    (465, 11, 8),
    (495, 17, 1),
    (525, 11, 3),
    (555, 7, 1),
    (585, 11, 1),
    (615, 13, 2),
    (645, 7, 3),
    (675, 11, 2),
    (705, 19, 1),
    (735, 17, 2),
    (765, 7, 1),
    (795, 13, 1),
    (825, 19, 3),
    (855, 23, 2),
    (885, 11, 4),
    (915, 11, 1),
    (945, 23, 1),
    (975, 7, 1),
    (1005, 17, 1),
    (1035, 13, 3)
  ]

private lemma no_erdos1142_106_to_1035 {n : ℕ} (h1 : 105 < n) (h2 : n ≤ 1035) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 30 = 15 := mod_30_of_erdos1142Prop (by omega) h
  have hdiv : n = 135 + ((n - 135) / 30) * 30 := by omega
  have hj : (n - 135) / 30 < 31 := by omega
  rw [hdiv] at h
  exact checkSmallAP_sound (wits := smallWits105) 31 135 rfl ((n - 135) / 30) hj h

private lemma erdos1142_le_105_mem {n : ℕ} (hn : n ≤ 105) (h : Erdos1142Prop n) :
    n ∈ ({4, 7, 15, 21, 45, 75, 105} : Set ℕ) := by
  by_cases h21 : n ≤ 21
  · have h2 : 2 < n := h.1
    by_cases h4 : n ≤ 4
    · have : n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl
      · exfalso
        have hp : (3 - 2 ^ 1).Prime := h.2 1 (by omega) (by omega)
        exact absurd hp (by decide)
      · simp
    · have hodd : Odd n := odd_of_erdos1142Prop_of_four_lt (by omega) h
      by_cases h7 : n ≤ 7
      · have : n = 5 ∨ n = 7 := by rcases hodd with ⟨k, rfl⟩; omega
        rcases this with rfl | rfl
        · exfalso
          have hp : (5 - 2 ^ 2).Prime := h.2 2 (by omega) (by omega)
          exact absurd hp (by decide)
        · simp
      · have h3 : 3 ∣ n := dvd_3_of_erdos1142Prop (by omega) h
        have h6 : n % 6 = 3 := mod_two_mul_of_odd_of_dvd rfl hodd h3
        have : n = 9 ∨ n = 15 ∨ n = 21 := by omega
        rcases this with rfl | rfl | rfl
        · exfalso
          have hp : (9 - 2 ^ 3).Prime := h.2 3 (by omega) (by omega)
          exact absurd hp (by decide)
        · simp
        · simp
  · have h30 : n % 30 = 15 := mod_30_of_erdos1142Prop (by omega) h
    have : n = 45 ∨ n = 75 ∨ n = 105 := by omega
    rcases this with rfl | rfl | rfl <;> simp

private def killers_s2 : List (ℕ × ℕ × ℕ) :=
  [
    (13, 9, 7036),
    (47, 9, 4419523641620),
    (23, 9, 336732)
  ]

private def sieve_s2 : List (ℕ × ℕ × ℕ × List ℕ) :=
  []

private lemma no_erdos1142_s2 {n : ℕ} (hL : 1035 < n) (hU : n ≤ 4109) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 330 = 165 := mod_330_of_erdos1142Prop (by omega) h
  exact checkSieve_sound (killers := killers_s2) (L := 1035) (U := 4109)
    (depth := 4) rfl sieve_s2 330 165 rfl (by omega) (by omega)
    (by decide) rfl n hL hU hmod h

private def killers_s3 : List (ℕ × ℕ × ℕ) :=
  [
    (19, 11, 517012),
    (7, 3, 22),
    (17, 8, 107286),
    (23, 11, 340830),
    (139, 11, 340448525530628060135986353975706321172)
  ]

private def sieve_s3 : List (ℕ × ℕ × ℕ × List ℕ) :=
  []

private lemma no_erdos1142_s3 {n : ℕ} (hL : 4109 < n) (hU : n ≤ 262163) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 4290 = 2145 := mod_4290_of_erdos1142Prop (by omega) h
  exact checkSieve_sound (killers := killers_s3) (L := 4109) (U := 262163)
    (depth := 6) rfl sieve_s3 4290 2145 rfl (by omega) (by omega)
    (by decide) rfl n hL hU hmod h

private def killers_i1 : List (ℕ × ℕ × ℕ) :=
  [
    (23, 11, 340830),
    (17, 8, 107286),
    (7, 3, 22),
    (41, 17, 1868354094900),
    (47, 17, 4626085004180),
    (53, 17, 17649367239068),
    (59, 17, 1203978162472244),
    (43, 14, 7185620863254),
    (157, 17, 22118359042791688795930463929287324025236),
    (67, 17, 20788625023929485108),
    (89, 11, 302397475636059102576918),
    (31, 5, 65814)
  ]

private def sieve_i1 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [
    (29, 17, 16,
      [0, 1, 5, 10, 11, 13, 15, 17, 20, 22, 23, 26]),
    (37, 17, 14,
      [0, 1, 3, 5, 6, 7, 10, 11, 12, 14, 19, 20, 21, 22, 24, 28, 29, 33, 35, 36])
  ]

private lemma no_erdos1142_i1 {n : ℕ} (hL : 262163 < n) (hU : n ≤ 268435485) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 81510 = 40755 := mod_81510_of_erdos1142Prop (by omega) h
  exact checkSieve_sound (killers := killers_i1) (L := 262163) (U := 268435485)
    (depth := 2) rfl sieve_i1 81510 40755 rfl (by omega) (by omega)
    (by decide) rfl n hL hU hmod h

private def killers_i2 : List (ℕ × ℕ × ℕ) :=
  [
    (47, 23, 4626135339998),
    (23, 11, 340830),
    (41, 20, 1870503675702),
    (17, 8, 107286),
    (67, 27, 20865222639253022644),
    (59, 27, 82427135761927604),
    (71, 27, 20052040264763150684),
    (61, 27, 18455693671341948),
    (7, 3, 22),
    (101, 27, 357455375256859274074796412340),
    (107, 27, 22857663385207535797202336196884),
    (113, 27, 8560286097791108868854990271267220),
    (43, 14, 7185620863254)
  ]

private def sieve_i2 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [
    (37, 27, 14,
      [0, 1, 7, 11, 12, 14, 19, 22, 24, 28]),
    (53, 27, 1,
      [0, 1, 5, 9, 10, 18, 19, 20, 21, 23, 25, 27, 29, 31, 36, 37, 38, 39, 40, 41, 42, 45, 46,
       47, 49, 50])
  ]

private lemma no_erdos1142_i2 {n : ℕ} (hL : 268435485 < n) (hU : n ≤ 68719476773) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 2363790 = 1181895 := mod_2363790_of_erdos1142Prop (by omega) h
  exact checkSieve_sound (killers := killers_i2) (L := 268435485) (U := 68719476773)
    (depth := 4) rfl sieve_i2 2363790 1181895 rfl (by omega) (by omega)
    (by decide) rfl n hL hU hmod h

private def killers_i3a : List (ℕ × ℕ × ℕ) :=
  [
    (61, 35, 1900995523894943612),
    (67, 35, 140770255395648006068),
    (23, 11, 340830),
    (41, 20, 1870503675702),
    (71, 35, 20052041432995567486),
    (17, 8, 107286),
    (47, 23, 4626135339998),
    (101, 35, 357456585658994875954334223796),
    (31, 5, 65814),
    (43, 14, 7185620863254)
  ]

private def sieve_i3a : List (ℕ × ℕ × ℕ × List ℕ) :=
  [
    (53, 35, 1,
      [0, 1, 5, 10, 19, 20, 23, 25, 27, 29, 36, 38, 39, 40, 41, 46, 47, 50]),
    (59, 35, 28,
      [0, 1, 3, 6, 9, 12, 13, 15, 17, 18, 19, 24, 26, 30, 31, 34, 36, 37, 38, 39, 45, 48, 49,
       52])
  ]

private lemma no_erdos1142_i3a {n : ℕ} (hL : 68719476773 < n) (hU : n ≤ 1099511627776) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 87460230 = 43730115 := mod_87460230_of_erdos1142Prop (by omega) h
  exact checkSieve_sound (killers := killers_i3a) (L := 68719476773) (U := 1099511627776)
    (depth := 2) rfl sieve_i3a 87460230 43730115 rfl (by omega) (by omega)
    (by decide) rfl n hL hU hmod h

private def killers_i3b : List (ℕ × ℕ × ℕ) :=
  [
    (67, 39, 141348967982124853180),
    (41, 20, 1870503675702),
    (71, 35, 20052041432995567486),
    (83, 39, 1382608761297790433349044),
    (23, 11, 340830),
    (79, 39, 89932533647391829339958),
    (47, 23, 4626135339998),
    (7, 3, 22),
    (17, 8, 107286),
    (139, 39, 24169187849814236506859997137877990441236),
    (103, 39, 1760368345599087639843599926164),
    (31, 5, 65814),
    (73, 9, 18482773012462502166)
  ]

private def sieve_i3b_rest : List (ℕ × ℕ × ℕ × List ℕ) :=
  [
    (59, 39, 28,
      [0, 1, 3, 6, 9, 12, 13, 15, 17, 18, 24, 26, 30, 31, 34, 36, 37, 45, 48, 52]),
    (61, 39, 56,
      [0, 1, 7, 13, 14, 17, 21, 23, 25, 26, 28, 31, 34, 39, 41, 42, 43, 46, 50, 51, 52, 56])
  ]

private def allowed_i3b_top : List ℕ :=
  [0, 1, 5, 10, 20, 25, 27, 29, 39, 40, 41, 46, 47, 50]

private lemma check_i3b_shard_0 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 2317696095 = true := rfl

private lemma check_i3b_shard_1 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 2405156325 = true := rfl

private lemma check_i3b_shard_2 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 2754997245 = true := rfl

private lemma check_i3b_shard_3 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 3192298395 = true := rfl

private lemma check_i3b_shard_4 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 4066900695 = true := rfl

private lemma check_i3b_shard_5 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 4504201845 = true := rfl

private lemma check_i3b_shard_6 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 43730115 = true := rfl

private lemma check_i3b_shard_7 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 218650575 = true := rfl

private lemma check_i3b_shard_8 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 1093252875 = true := rfl

private lemma check_i3b_shard_9 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 1180713105 = true := rfl

private lemma check_i3b_shard_10 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 1268173335 = true := rfl

private lemma check_i3b_shard_11 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 1705474485 = true := rfl

private lemma check_i3b_shard_12 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 1792934715 = true := rfl

private lemma check_i3b_shard_13 :
    checkSieve killers_i3b 1099511627776 17592186044416 0 sieve_i3b_rest
      4635392190 2055315405 = true := rfl

private lemma no_erdos1142_i3b {n : ℕ} (hL : 1099511627776 < n) (hU : n ≤ 17592186044416) :
    ¬ Erdos1142Prop n := by
  intro h
  have hmod : n % 87460230 = 43730115 := mod_87460230_of_erdos1142Prop (by omega) h
  have hcov : checkCovered (pow2Mask 53 39) allowed_i3b_top 53 = true :=
    rfl
  have hmem : n % 53 ∈ allowed_i3b_top := by
    rcases checkCovered_sound hcov (Nat.mod_lt n (by omega)) with hbit | hal
    · exfalso
      rcases pow2Mask_sound hbit with ⟨k, hk0, hkle, hkm⟩
      have hpow_le : 2 ^ k ≤ 2 ^ 39 := Nat.pow_le_pow_right (by omega) hkle
      exact not_erdos1142Prop_of_mod_eq_pow (by omega) hk0 (by omega) hkm.symm h
    · exact hal
  have hlift := crt_lift_mod (M := 87460230) (r := 43730115) (p := 53) (invM := 1)
    (by omega) rfl (by omega) hmod
  rcases hlift with ⟨hmod', hr'⟩
  simp only [allowed_i3b_top, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 2317696095 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_0 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 2405156325 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_1 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 2754997245 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_2 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 3192298395 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_3 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 4066900695 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_4 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 4504201845 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_5 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 43730115 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_6 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 218650575 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_7 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 1093252875 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_8 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 1180713105 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_9 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 1268173335 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_10 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 1705474485 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_11 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 1792934715 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_12 n hL hU hmod' h
  · rw [ha] at hmod' hr'
    exact checkSieve_sound (killers := killers_i3b) (L := 1099511627776) (U := 17592186044416)
      (depth := 0) rfl sieve_i3b_rest 4635392190 2055315405 rfl
      (by omega) (by omega) (by decide) check_i3b_shard_13 n hL hU hmod' h

private lemma erdos1142Prop_of_bound {n B : ℕ} (h2 : 2 < n) (hB : n ≤ 2 ^ (B + 1))
    (hcheck : ∀ k, 0 < k → k ≤ B → (n - 2 ^ k).Prime) : Erdos1142Prop n := by
  refine ⟨h2, fun k hk hlt => hcheck k hk ?_⟩
  by_contra hgt
  have hle : B + 1 ≤ k := by omega
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle
  omega

private lemma erdos1142Prop_mem_seven {n : ℕ}
    (hn : n ∈ ({4, 7, 15, 21, 45, 75, 105} : Set ℕ)) : Erdos1142Prop n := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact erdos1142Prop_of_bound (B := 1) (by omega) (by decide) fun k hk hle => by
      interval_cases k; decide
  · exact erdos1142Prop_of_bound (B := 2) (by omega) (by decide) fun k hk hle => by
      interval_cases k <;> decide
  · exact erdos1142Prop_of_bound (B := 3) (by omega) (by decide) fun k hk hle => by
      interval_cases k <;> decide
  · exact erdos1142Prop_of_bound (B := 4) (by omega) (by decide) fun k hk hle => by
      interval_cases k <;> decide
  · exact erdos1142Prop_of_bound (B := 5) (by omega) (by decide) fun k hk hle => by
      interval_cases k <;> decide
  · exact erdos1142Prop_of_bound (B := 6) (by omega) (by decide) fun k hk hle => by
      interval_cases k <;> decide
  · exact erdos1142Prop_of_bound (B := 6) (by omega) (by decide) fun k hk hle => by
      interval_cases k <;> decide

/--
Mientka and Weitzenkamp [MiWe69] proved that the only $n \leq 2^{44}$ such that $n > 2$ and
$n - 2^k$ is prime for all $k \geq 1$ with $2^k < n$ are $4, 7, 15, 21, 45, 75, 105$.
-/
theorem erdos_1142_mientka_weitzenkamp :
    { n : ℕ | n ≤ 2 ^ 44 ∧ Erdos1142Prop n } = {4, 7, 15, 21, 45, 75, 105} := by
  ext n
  constructor
  · rintro ⟨hle, hprop⟩
    by_cases h105 : n ≤ 105
    · exact erdos1142_le_105_mem h105 hprop
    · exfalso
      by_cases h1035 : n ≤ 1035
      · exact no_erdos1142_106_to_1035 (by omega) h1035 hprop
      · by_cases h4109 : n ≤ 4109
        · exact no_erdos1142_s2 (by omega) h4109 hprop
        · by_cases h262 : n ≤ 262163
          · exact no_erdos1142_s3 (by omega) h262 hprop
          · by_cases h28 : n ≤ 268435485
            · exact no_erdos1142_i1 (by omega) h28 hprop
            · by_cases h36 : n ≤ 68719476773
              · exact no_erdos1142_i2 (by omega) h36 hprop
              · by_cases h40 : n ≤ 1099511627776
                · exact no_erdos1142_i3a (by omega) h40 hprop
                · exact no_erdos1142_i3b (by omega) (by omega) hprop
  · intro hn
    refine ⟨?_, erdos1142Prop_mem_seven hn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Erdos1142Internal
