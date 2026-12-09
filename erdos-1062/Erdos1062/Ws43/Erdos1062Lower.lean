/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1062 — Lower Bound Construction

This file formalizes Section 4 of Kruer–Kohlmeyer:
- Parity-restricted grid sets `W_p(z)` and Lemma 4.1
- The cutoff recursion `(p_ε(u), z_ε(u))` and Lemma 4.2
- Finite verification (Proposition 4.3 and Lemma 4.4)
-/


@[expose] public section

namespace Erdos1062Lower

set_option Elab.async false

/-- A set `A` of positive integers is fork-free if no element divides two distinct
other elements of `A`. -/
def ForkFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ({b | b ∈ A \ {a} ∧ a ∣ b} : Set ℕ).Subsingleton

/-- The extremal function from Erdős problem 1062: the largest size of a fork-free subset of
`{1,...,n}`. -/
noncomputable def f (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest (fun k => ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k) n

/-- A natural number `s` is a `{2, 3}`-smooth positive integer (`s ∈ ⟨2, 3⟩`). -/
def isSmooth23 (s : ℕ) : Bool :=
  s ≠ 0 && s == 2 ^ s.factorization 2 * 3 ^ s.factorization 3

/-- The parity of `s = 2^a 3^b` is `a % 2` (`false` for even, `true` for odd). -/
def smoothParity (s : ℕ) : Bool :=
  (s.factorization 2 % 2 == 1)

/-- The finite set `W_p(z)` of `{2, 3}`-smooth integers in `(z/6, z]` with parity rule `p`. -/
def W_set (p : Bool) (z : ℚ) : Finset ℕ :=
  if z ≤ 0 then ∅
  else
    (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
      isSmooth23 s = true ∧
        ((smoothParity s = p ∧ z / 4 < s) ∨
         (smoothParity s = !p ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2))

/-- `h0 z = ⌊log_4 z⌋ + ⌊log_3 z⌋ + 1` for `z ≥ 1`, and `0` for `z < 1`. -/
def h0 (z : ℚ) : ℕ :=
  if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1

/-- `h1 z = ⌊log_4 (z/2)⌋ + ⌊log_3 (z/2)⌋ + 2` for `z ≥ 2`, and `0` for `z < 2`. -/
def h1 (z : ℚ) : ℕ :=
  if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2

/-- `h_p(z)` dispatching on `p : Bool`. -/
def hp (p : Bool) (z : ℚ) : ℕ :=
  if p then h1 z else h0 z

/-- Predicate for `x ∈ E`. -/
def inE (x : ℚ) : Bool :=
  if x < 1 then false
  else
    let j := Nat.log 4 ⌊x⌋₊
    let b := Nat.log 3 ⌊x⌋₊
    decide (2 * (4 ^ j : ℚ) ≤ x ∧ 2 * (3 ^ b : ℚ) ≤ x)

/-- Predicate for `x ∈ B`. -/
def inB (x : ℚ) : Bool :=
  if x < 10 then false
  else
    let b := Nat.log 3 ⌊x / 10⌋₊
    let j := Nat.log 4 ⌊x⌋₊
    decide (10 * (3 ^ b : ℚ) ≤ x ∧ x < 12 * (3 ^ b : ℚ) ∧
      (4 ^ j : ℚ) ≤ x ∧ x < (5 / 4 : ℚ) * (4 ^ j : ℚ))

/-- Exact two-prime grid bound `R(x)`. -/
def R_val (x : ℚ) : ℕ :=
  if x < 1 then 0
  else 1 + Nat.log 4 ⌊x⌋₊ + Nat.log 3 ⌊x⌋₊ + if inE x then 1 else 0

/-- Exact formula `U(n) = ∑_{1 ≤ m ≤ n, (m, 6) = 1} (R(n/m) - 1_B(n/m))`. -/
def U_val (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
    R_val ((n : ℚ) / m) - if inB ((n : ℚ) / m) then 1 else 0

lemma W_set_subset_Ioc (p : Bool) (z : ℚ) :
    ∀ s ∈ W_set p z, z / 6 < (s : ℚ) ∧ (s : ℚ) ≤ z := by
  intro s hs
  rw [W_set] at hs
  split_ifs at hs with hz
  · simp at hs
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rcases hs with ⟨⟨_, hs_le⟩, _, hcond⟩
    have hz_pos : 0 ≤ z := le_of_not_ge hz
    have hs_z : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos).mp hs_le
    refine ⟨?_, hs_z⟩
    rcases hcond with ⟨_, h4⟩ | ⟨_, h6, _⟩
    · linarith
    · exact h6

lemma isSmooth23_iff (s : ℕ) :
    isSmooth23 s = true ↔ s ≠ 0 ∧ s = 2 ^ s.factorization 2 * 3 ^ s.factorization 3 := by
  simp [isSmooth23]

lemma smoothParity_mul_two {s : ℕ} (hs : s ≠ 0) :
    smoothParity (2 * s) = !smoothParity s := by
  simp only [smoothParity, Nat.factorization_mul (by norm_num : 2 ≠ 0) hs,
    Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  rcases Nat.mod_two_eq_zero_or_one (s.factorization 2) with h | h <;>
    simp [Nat.add_mod, h]

lemma smoothParity_mul_three {s : ℕ} (hs : s ≠ 0) :
    smoothParity (3 * s) = smoothParity s := by
  have h3 : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp only [smoothParity, Nat.factorization_mul (by norm_num : 3 ≠ 0) hs,
    Finsupp.coe_add, Pi.add_apply, h3, zero_add]

lemma smoothParity_mul_four {s : ℕ} (hs : s ≠ 0) :
    smoothParity (4 * s) = smoothParity s := by
  have h4 : (4 : ℕ) = 2 * 2 := rfl
  rw [h4, mul_assoc, smoothParity_mul_two (mul_ne_zero (by norm_num) hs),
    smoothParity_mul_two hs, Bool.not_not]

lemma isSmooth23_not_five_dvd {s : ℕ} (hs : isSmooth23 s = true) : ¬ 5 ∣ s := by
  rw [isSmooth23_iff] at hs
  rcases hs with ⟨_, hfac⟩
  intro hdvd
  rw [hfac] at hdvd
  have h5 : Nat.Prime 5 := by norm_num
  rcases h5.dvd_mul.mp hdvd with h2 | h3
  · exact absurd (h5.dvd_of_dvd_pow h2) (by norm_num)
  · exact absurd (h5.dvd_of_dvd_pow h3) (by norm_num)

lemma W_set_forkFree (p : Bool) (z : ℚ) : ForkFree (W_set p z : Set ℕ) := by
  intro a ha
  rw [Finset.mem_coe] at ha
  have ha_mem := ha
  rw [W_set] at ha_mem
  split_ifs at ha_mem with hz
  · simp at ha_mem
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ha_mem
    rcases ha_mem with ⟨⟨ha_pos, _⟩, _, ha_cond⟩
    have ha_ne : a ≠ 0 := by omega
    have ha_gt6 : z / 6 < (a : ℚ) := (W_set_subset_Ioc p z a ha).1
    rcases ha_cond with ⟨hp_a, ha4⟩ | ⟨hp_a, _, ha2⟩
    · refine Set.subsingleton_of_forall_eq (3 * a) ?_
      rintro b ⟨⟨hb_mem, hb_ne⟩, ⟨k, rfl⟩⟩
      rw [Finset.mem_coe] at hb_mem
      have hb_le : ((a * k : ℕ) : ℚ) ≤ z := (W_set_subset_Ioc p z (a * k) hb_mem).2
      have hk_lt6 : k < 6 := by
        push_cast at hb_le
        have hk_q : (k : ℚ) < 6 := by nlinarith
        exact_mod_cast hk_q
      have hb_sm : isSmooth23 (a * k) = true := by
        rw [W_set, ite_eq_right hz] at hb_mem
        exact (Finset.mem_filter.mp hb_mem).2.1
      have hk_ne5 : k ≠ 5 := by
        rintro rfl
        exact isSmooth23_not_five_dvd hb_sm ⟨a, by ring⟩
      have hk_ge2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · rw [W_set, ite_eq_right hz] at hb_mem
          have := (Finset.mem_filter.mp hb_mem).1; simp at this
        · simp at hb_ne
        · omega
      interval_cases k
      · exfalso
        rw [W_set, ite_eq_right hz] at hb_mem
        have hcond_b := (Finset.mem_filter.mp hb_mem).2.2
        have hpar : smoothParity (a * 2) = !p := by
          rw [mul_comm, smoothParity_mul_two ha_ne, hp_a]
        rcases hcond_b with ⟨hp_b, _⟩ | ⟨_, _, hb2⟩
        · rw [hpar] at hp_b; revert hp_b; cases p <;> decide
        · push_cast at hb2; linarith
      · ring
      · exfalso
        push_cast at hb_le; linarith
      · exact absurd rfl hk_ne5
    · refine Set.subsingleton_of_forall_eq (2 * a) ?_
      rintro b ⟨⟨hb_mem, hb_ne⟩, ⟨k, rfl⟩⟩
      rw [Finset.mem_coe] at hb_mem
      have hb_le : ((a * k : ℕ) : ℚ) ≤ z := (W_set_subset_Ioc p z (a * k) hb_mem).2
      have hk_lt6 : k < 6 := by
        push_cast at hb_le
        have hk_q : (k : ℚ) < 6 := by nlinarith
        exact_mod_cast hk_q
      have hb_sm : isSmooth23 (a * k) = true := by
        rw [W_set, ite_eq_right hz] at hb_mem
        exact (Finset.mem_filter.mp hb_mem).2.1
      have hk_ne5 : k ≠ 5 := by
        rintro rfl
        exact isSmooth23_not_five_dvd hb_sm ⟨a, by ring⟩
      have hk_ge2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · rw [W_set, ite_eq_right hz] at hb_mem
          have := (Finset.mem_filter.mp hb_mem).1; simp at this
        · simp at hb_ne
        · omega
      interval_cases k
      · ring
      · exfalso
        rw [W_set, ite_eq_right hz] at hb_mem
        have hcond_b := (Finset.mem_filter.mp hb_mem).2.2
        have hpar : smoothParity (a * 3) = !p := by
          rw [mul_comm, smoothParity_mul_three ha_ne, hp_a]
        rcases hcond_b with ⟨hp_b, _⟩ | ⟨_, _, hb2⟩
        · rw [hpar] at hp_b; revert hp_b; cases p <;> decide
        · push_cast at hb2; linarith
      · exfalso
        rw [W_set, ite_eq_right hz] at hb_mem
        have hcond_b := (Finset.mem_filter.mp hb_mem).2.2
        have hpar : smoothParity (a * 4) = !p := by
          rw [mul_comm, smoothParity_mul_four ha_ne, hp_a]
        rcases hcond_b with ⟨hp_b, _⟩ | ⟨_, _, hb2⟩
        · rw [hpar] at hp_b; revert hp_b; cases p <;> decide
        · push_cast at hb2; linarith
      · exact absurd rfl hk_ne5

lemma isSmooth23_pow2_pow3 (a b : ℕ) : isSmooth23 (2 ^ a * 3 ^ b) = true := by
  rw [isSmooth23_iff]
  have hne : 2 ^ a * 3 ^ b ≠ 0 := by positivity
  refine ⟨hne, ?_⟩
  have hf2 : (2 ^ a * 3 ^ b).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have hf3 : (2 ^ a * 3 ^ b).factorization 3 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  rw [hf2, hf3]

lemma smoothParity_pow2_pow3 (a b : ℕ) :
    smoothParity (2 ^ a * 3 ^ b) = decide (a % 2 = 1) := by
  have hf2 : (2 ^ a * 3 ^ b).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  rw [smoothParity, hf2]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

lemma four_pow_mul_three_pow_inj {i1 b1 i2 b2 : ℕ}
    (h : 4 ^ i1 * 3 ^ b1 = 4 ^ i2 * 3 ^ b2) : i1 = i2 ∧ b1 = b2 := by
  have h1 : 4 ^ i1 * 3 ^ b1 = 2 ^ (2 * i1) * 3 ^ b1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have h2 : 4 ^ i2 * 3 ^ b2 = 2 ^ (2 * i2) * 3 ^ b2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rw [h1, h2] at h
  have hf2 : (2 ^ (2 * i1) * 3 ^ b1).factorization 2 = (2 ^ (2 * i2) * 3 ^ b2).factorization 2 :=
    congr_arg (fun x => Nat.factorization x 2) h
  have hf3 : (2 ^ (2 * i1) * 3 ^ b1).factorization 3 = (2 ^ (2 * i2) * 3 ^ b2).factorization 3 :=
    congr_arg (fun x => Nat.factorization x 3) h
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Finsupp.coe_add,
    Pi.add_apply, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three] at hf2 hf3
  have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h32 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp [h23, h32, Nat.Prime.factorization_self Nat.prime_two,
    Nat.Prime.factorization_self Nat.prime_three] at hf2 hf3
  omega

lemma W_set_card (p : Bool) (z : ℚ) : (W_set p z).card = hp p z := by
  cases p
  · -- p = false: h0 z
    simp only [hp, Bool.false_eq_true, ↓reduceIte, h0]
    by_cases hz1 : z < 1
    · rw [ite_eq_left hz1]
      rw [W_set]
      split_ifs with hz0
      · simp
      · have hfl : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr hz1
        simp [hfl]
    · rw [ite_eq_right hz1]
      have hz_ge1 : 1 ≤ z := le_of_not_gt hz1
      have hz_pos : 0 < z := by linarith
      have hz_not_le0 : ¬ z ≤ 0 := not_le.mpr hz_pos
      rw [W_set, ite_eq_right hz_not_le0]
      let hi := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = false ∧ z / 4 < s
      let lo := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = true ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2
      have hunion : (Finset.Icc 1 ⌊z⌋₊).filter (fun s =>
          isSmooth23 s = true ∧
            ((smoothParity s = false ∧ z / 4 < s) ∨
             (smoothParity s = !false ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2))) = hi ∪ lo := by
        ext s
        simp only [hi, lo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Bool.not_false]
        tauto
      have hdisj : Disjoint hi lo := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [hi, lo, Finset.mem_filter] at hs1 hs2
        rw [hs1.2.2.1] at hs2
        simp at hs2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hhi_card : hi.card = Nat.log 3 ⌊z⌋₊ + 1 := by
        have hbij : (Finset.Icc 0 (Nat.log 3 ⌊z⌋₊)).card = hi.card :=
          Finset.card_bij (fun b _ => 4 ^ Nat.log 4 ⌊z / (3 ^ b : ℚ)⌋₊ * 3 ^ b)
            (by
              intro b hb
              simp only [Finset.mem_Icc, zero_le, true_and] at hb
              have h3_le : 3 ^ b ≤ ⌊z⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz_ge1).ne').mp hb
              have h3q : (3 ^ b : ℚ) ≤ z := by
                exact_mod_cast (Nat.le_floor_iff hz_pos.le).mp h3_le
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hdiv_ge1 : 1 ≤ z / (3 ^ b : ℚ) := (one_le_div h3_pos).mpr h3q
              have hfl_ne : ⌊z / (3 ^ b : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set i := Nat.log 4 ⌊z / (3 ^ b : ℚ)⌋₊
              have hi_le : 4 ^ i ≤ ⌊z / (3 ^ b : ℚ)⌋₊ := Nat.pow_log_le_self 4 hfl_ne
              have hi_lt : ⌊z / (3 ^ b : ℚ)⌋₊ < 4 ^ (i + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hi_q_le : (4 ^ i : ℚ) ≤ z / (3 ^ b : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hi_le
              have hi_q_lt : z / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hi_lt
              have hs_le : ((4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by
                push_cast; exact (le_div_iff₀ h3_pos).mp hi_q_le
              have hs_gt : z / 4 < ((4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h3_pos).mp hi_q_lt
                have h4p : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              simp only [hi, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.mul_pos (by positivity) (by positivity),
                (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩, ?_, ?_, hs_gt⟩
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
                exact isSmooth23_pow2_pow3 (2 * i) b
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul], smoothParity_pow2_pow3]
                simp)
            (by
              intro b1 _ b2 _ heq
              exact (four_pow_mul_three_pow_inj heq).2)
            (by
              intro s hs
              simp only [hi, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_even : a % 2 = 0 := by
                simp [smoothParity] at hs_par; omega
              obtain ⟨i, hi_eq⟩ := Nat.dvd_of_mod_eq_zero ha_even
              have hs_eq : s = 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_mul, show 2 ^ 2 = 4 by rfl]
              have hs_q_le : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp hs_le
              have h3_le_s : 3 ^ b ≤ s := by
                rw [hs_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
              have hb_mem : b ∈ Finset.Icc 0 (Nat.log 3 ⌊z⌋₊) := by
                simp only [Finset.mem_Icc, zero_le, true_and]
                exact (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz_ge1).ne').mpr
                  (h3_le_s.trans hs_le)
              refine ⟨b, hb_mem, ?_⟩
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hi_le_q : (4 ^ i : ℚ) ≤ z / (3 ^ b : ℚ) := by
                rw [le_div_iff₀ h3_pos]; rw [hs_eq] at hs_q_le
                push_cast at hs_q_le; exact hs_q_le
              have hi_lt_q : z / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                rw [div_lt_iff₀ h3_pos]
                rw [hs_eq] at hs_gt; push_cast at hs_gt
                have : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              have hi_eq_log : i = Nat.log 4 ⌊z / (3 ^ b : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h3_pos).mpr (by
                    rw [hs_eq] at hs_q_le; push_cast at hs_q_le
                    have : (1 : ℚ) ≤ 4 ^ i := by exact_mod_cast Nat.one_le_pow i 4 (by norm_num)
                    nlinarith))).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hi_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hi_lt_q)⟩
              rw [← hi_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      have hlo_card : lo.card = Nat.log 4 ⌊z⌋₊ := by
        have hbij : (Finset.range (Nat.log 4 ⌊z⌋₊)).card = lo.card :=
          Finset.card_bij
            (fun i _ => 2 * 4 ^ i * 3 ^ Nat.log 3 ⌊z / (4 * 4 ^ i : ℚ)⌋₊)
            (by
              intro i hi_mem
              rw [Finset.mem_range] at hi_mem
              have hi1_le : 4 ^ (i + 1) ≤ ⌊z⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz_ge1).ne').mp hi_mem
              have h4_le : ((4 * 4 ^ i : ℕ) : ℚ) ≤ z := by
                rw [← pow_succ']; exact (Nat.le_floor_iff hz_pos.le).mp hi1_le
              have h4_pos : (0 : ℚ) < 4 * 4 ^ i := by positivity
              have hdiv_ge1 : 1 ≤ z / (4 * 4 ^ i : ℚ) :=
                (one_le_div h4_pos).mpr (by push_cast at h4_le ⊢; exact h4_le)
              have hfl_ne : ⌊z / (4 * 4 ^ i : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set b := Nat.log 3 ⌊z / (4 * 4 ^ i : ℚ)⌋₊
              have hb_le : 3 ^ b ≤ ⌊z / (4 * 4 ^ i : ℚ)⌋₊ := Nat.pow_log_le_self 3 hfl_ne
              have hb_lt : ⌊z / (4 * 4 ^ i : ℚ)⌋₊ < 3 ^ (b + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hb_q_le : (3 ^ b : ℚ) ≤ z / (4 * 4 ^ i : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hb_le
              have hb_q_lt : z / (4 * 4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hb_lt
              have hs_le2 : ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z / 2 := by
                push_cast
                have := (le_div_iff₀ h4_pos).mp hb_q_le
                nlinarith
              have hs_le : ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by linarith
              have hs_gt6 : z / 6 < ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h4_pos).mp hb_q_lt
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              simp only [lo, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.succ_le_of_lt (by positivity), (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩,
                ?_, ?_, hs_gt6, hs_le2⟩
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ']]
                exact isSmooth23_pow2_pow3 (2 * i + 1) b
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ'],
                  smoothParity_pow2_pow3]
                simp)
            (by
              intro i1 _ i2 _ heq
              have heq2 : 2 * (4 ^ i1 * 3 ^ Nat.log 3 ⌊z / (4 * 4 ^ i1 : ℚ)⌋₊) =
                  2 * (4 ^ i2 * 3 ^ Nat.log 3 ⌊z / (4 * 4 ^ i2 : ℚ)⌋₊) := by linarith
              exact (four_pow_mul_three_pow_inj (Nat.mul_left_cancel (by norm_num) heq2)).1)
            (by
              intro s hs
              simp only [lo, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt6, hs_le2⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_odd : a % 2 = 1 := by
                simp [smoothParity] at hs_par; exact hs_par
              obtain ⟨i, hi_eq⟩ := Nat.odd_iff.mpr ha_odd
              have hs_eq : s = 2 * 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_succ', pow_mul, show 2 ^ 2 = 4 by rfl]
              have h4i_le : 4 ^ (i + 1) ≤ ⌊z⌋₊ := by
                have h2s : 2 * s ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz_pos.le).mpr (by push_cast; linarith)
                have : 4 ^ (i + 1) ≤ 2 * s := by
                  rw [hs_eq, pow_succ']
                  calc 4 * 4 ^ i ≤ 4 * 4 ^ i * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
                    _ = 2 * (2 * 4 ^ i * 3 ^ b) := by ring
                exact this.trans h2s
              have hi_mem : i ∈ Finset.range (Nat.log 4 ⌊z⌋₊) := by
                rw [Finset.mem_range]
                exact (Nat.le_log_iff_pow_le (by norm_num)
                  (Nat.floor_pos.mpr hz_ge1).ne').mpr h4i_le
              refine ⟨i, hi_mem, ?_⟩
              have h4_pos : (0 : ℚ) < 4 * 4 ^ i := by positivity
              have hb_le_q : (3 ^ b : ℚ) ≤ z / (4 * 4 ^ i : ℚ) := by
                rw [le_div_iff₀ h4_pos]; rw [hs_eq] at hs_le2; push_cast at hs_le2; linarith
              have hb_lt_q : z / (4 * 4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                rw [div_lt_iff₀ h4_pos]; rw [hs_eq] at hs_gt6; push_cast at hs_gt6
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              have hb_eq_log : b = Nat.log 3 ⌊z / (4 * 4 ^ i : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h4_pos).mpr (by
                    rw [hs_eq] at hs_le2; push_cast at hs_le2
                    have : (1 : ℚ) ≤ 3 ^ b := by exact_mod_cast Nat.one_le_pow b 3 (by norm_num)
                    nlinarith))).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hb_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hb_lt_q)⟩
              rw [← hb_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      rw [hhi_card, hlo_card]
      omega
  · -- p = true: h1 z
    simp only [hp, ↓reduceIte, h1]
    by_cases hz2 : z < 2
    · rw [ite_eq_left hz2]
      rw [W_set]
      split_ifs with hz0
      · simp
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hz_pos : 0 ≤ z := le_of_not_ge hz0
        have hs_le : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos).mp hs.2
        rintro ⟨hsm, ⟨hpar, _⟩ | ⟨_, _, hs2⟩⟩
        · have hs_ge2 : 2 ≤ s := by
            by_contra hlt
            have hs1 : s = 1 := by omega
            subst hs1
            simp [smoothParity] at hpar
          have : (2 : ℚ) ≤ s := by exact_mod_cast hs_ge2
          linarith
        · have : (1 : ℚ) ≤ s := by exact_mod_cast hs.1
          linarith
    · rw [ite_eq_right hz2]
      have hz_ge2 : 2 ≤ z := le_of_not_gt hz2
      have hz_pos : 0 < z := by linarith
      have hz_not_le0 : ¬ z ≤ 0 := not_le.mpr hz_pos
      have hz2_ge1 : 1 ≤ z / 2 := by linarith
      have hz2_pos : 0 < z / 2 := by linarith
      rw [W_set, ite_eq_right hz_not_le0]
      let hi := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = true ∧ z / 4 < s
      let lo := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = false ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2
      have hunion : (Finset.Icc 1 ⌊z⌋₊).filter (fun s =>
          isSmooth23 s = true ∧
            ((smoothParity s = true ∧ z / 4 < s) ∨
             (smoothParity s = !true ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2))) = hi ∪ lo := by
        ext s
        simp only [hi, lo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Bool.not_true]
        tauto
      have hdisj : Disjoint hi lo := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [hi, lo, Finset.mem_filter] at hs1 hs2
        rw [hs1.2.2.1] at hs2
        simp at hs2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hhi_card : hi.card = Nat.log 3 ⌊z / 2⌋₊ + 1 := by
        have hbij : (Finset.Icc 0 (Nat.log 3 ⌊z / 2⌋₊)).card = hi.card :=
          Finset.card_bij
            (fun b _ => 2 * 4 ^ Nat.log 4 ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ * 3 ^ b)
            (by
              intro b hb
              simp only [Finset.mem_Icc, zero_le, true_and] at hb
              have h3_le : 3 ^ b ≤ ⌊z / 2⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mp hb
              have h3q : (3 ^ b : ℚ) ≤ z / 2 := by
                exact_mod_cast (Nat.le_floor_iff hz2_pos.le).mp h3_le
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hdiv_ge1 : 1 ≤ (z / 2) / (3 ^ b : ℚ) := (one_le_div h3_pos).mpr h3q
              have hfl_ne : ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set i := Nat.log 4 ⌊(z / 2) / (3 ^ b : ℚ)⌋₊
              have hi_le : 4 ^ i ≤ ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ := Nat.pow_log_le_self 4 hfl_ne
              have hi_lt : ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ < 4 ^ (i + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hi_q_le : (4 ^ i : ℚ) ≤ (z / 2) / (3 ^ b : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hi_le
              have hi_q_lt : (z / 2) / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hi_lt
              have hs_le : ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by
                push_cast
                have := (le_div_iff₀ h3_pos).mp hi_q_le
                nlinarith
              have hs_gt : z / 4 < ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h3_pos).mp hi_q_lt
                have h4s : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              simp only [hi, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.succ_le_of_lt (by positivity), (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩,
                ?_, ?_, hs_gt⟩
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ']]
                exact isSmooth23_pow2_pow3 (2 * i + 1) b
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ'],
                  smoothParity_pow2_pow3]
                simp)
            (by
              intro b1 _ b2 _ heq
              have heq2 : 2 * (4 ^ Nat.log 4 ⌊(z / 2) / (3 ^ b1 : ℚ)⌋₊ * 3 ^ b1) =
                  2 * (4 ^ Nat.log 4 ⌊(z / 2) / (3 ^ b2 : ℚ)⌋₊ * 3 ^ b2) := by linarith
              exact (four_pow_mul_three_pow_inj (Nat.mul_left_cancel (by norm_num) heq2)).2)
            (by
              intro s hs
              simp only [hi, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_odd : a % 2 = 1 := by simp [smoothParity] at hs_par; exact hs_par
              obtain ⟨i, hi_eq⟩ := Nat.odd_iff.mpr ha_odd
              have hs_eq : s = 2 * 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_succ', pow_mul, show 2 ^ 2 = 4 by rfl]
              have hs_q_le : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp hs_le
              have h3_le_q : (3 ^ b : ℚ) ≤ z / 2 := by
                rw [hs_eq] at hs_q_le; push_cast at hs_q_le
                have h4i : (1 : ℚ) ≤ 4 ^ i := by exact_mod_cast Nat.one_le_pow i 4 (by norm_num)
                nlinarith
              have hb_mem : b ∈ Finset.Icc 0 (Nat.log 3 ⌊z / 2⌋₊) := by
                simp only [Finset.mem_Icc, zero_le, true_and]
                exact (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mpr
                  ((Nat.le_floor_iff hz2_pos.le).mpr (by exact_mod_cast h3_le_q))
              refine ⟨b, hb_mem, ?_⟩
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hi_le_q : (4 ^ i : ℚ) ≤ (z / 2) / (3 ^ b : ℚ) := by
                rw [le_div_iff₀ h3_pos]; rw [hs_eq] at hs_q_le; push_cast at hs_q_le; nlinarith
              have hi_lt_q : (z / 2) / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                rw [div_lt_iff₀ h3_pos]; rw [hs_eq] at hs_gt; push_cast at hs_gt
                have : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              have hi_eq_log : i = Nat.log 4 ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h3_pos).mpr h3_le_q)).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hi_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hi_lt_q)⟩
              rw [← hi_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      have hlo_card : lo.card = Nat.log 4 ⌊z / 2⌋₊ + 1 := by
        have hbij : (Finset.Icc 0 (Nat.log 4 ⌊z / 2⌋₊)).card = lo.card :=
          Finset.card_bij
            (fun i _ => 4 ^ i * 3 ^ Nat.log 3 ⌊(z / 2) / (4 ^ i : ℚ)⌋₊)
            (by
              intro i hi_mem
              simp only [Finset.mem_Icc, zero_le, true_and] at hi_mem
              have h4_le : 4 ^ i ≤ ⌊z / 2⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mp hi_mem
              have h4q : (4 ^ i : ℚ) ≤ z / 2 := by
                exact_mod_cast (Nat.le_floor_iff hz2_pos.le).mp h4_le
              have h4_pos : (0 : ℚ) < 4 ^ i := by positivity
              have hdiv_ge1 : 1 ≤ (z / 2) / (4 ^ i : ℚ) := (one_le_div h4_pos).mpr h4q
              have hfl_ne : ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set b := Nat.log 3 ⌊(z / 2) / (4 ^ i : ℚ)⌋₊
              have hb_le : 3 ^ b ≤ ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ := Nat.pow_log_le_self 3 hfl_ne
              have hb_lt : ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ < 3 ^ (b + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hb_q_le : (3 ^ b : ℚ) ≤ (z / 2) / (4 ^ i : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hb_le
              have hb_q_lt : (z / 2) / (4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hb_lt
              have hs_le2 : ((4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z / 2 := by
                push_cast
                have := (le_div_iff₀ h4_pos).mp hb_q_le
                nlinarith
              have hs_le : ((4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by linarith
              have hs_gt6 : z / 6 < ((4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h4_pos).mp hb_q_lt
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              simp only [lo, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.succ_le_of_lt (by positivity), (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩,
                ?_, ?_, hs_gt6, hs_le2⟩
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
                exact isSmooth23_pow2_pow3 (2 * i) b
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul], smoothParity_pow2_pow3]
                simp)
            (by
              intro i1 _ i2 _ heq
              exact (four_pow_mul_three_pow_inj heq).1)
            (by
              intro s hs
              simp only [lo, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt6, hs_le2⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_even : a % 2 = 0 := by simp [smoothParity] at hs_par; omega
              obtain ⟨i, hi_eq⟩ := Nat.dvd_of_mod_eq_zero ha_even
              have hs_eq : s = 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_mul, show 2 ^ 2 = 4 by rfl]
              have h4i_le_q : (4 ^ i : ℚ) ≤ z / 2 := by
                rw [hs_eq] at hs_le2; push_cast at hs_le2
                have h3b : (1 : ℚ) ≤ 3 ^ b := by exact_mod_cast Nat.one_le_pow b 3 (by norm_num)
                nlinarith
              have hi_mem : i ∈ Finset.Icc 0 (Nat.log 4 ⌊z / 2⌋₊) := by
                simp only [Finset.mem_Icc, zero_le, true_and]
                exact (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mpr
                  ((Nat.le_floor_iff hz2_pos.le).mpr (by exact_mod_cast h4i_le_q))
              refine ⟨i, hi_mem, ?_⟩
              have h4_pos : (0 : ℚ) < 4 ^ i := by positivity
              have hb_le_q : (3 ^ b : ℚ) ≤ (z / 2) / (4 ^ i : ℚ) := by
                rw [le_div_iff₀ h4_pos]; rw [hs_eq] at hs_le2; push_cast at hs_le2; nlinarith
              have hb_lt_q : (z / 2) / (4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                rw [div_lt_iff₀ h4_pos]; rw [hs_eq] at hs_gt6; push_cast at hs_gt6
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              have hb_eq_log : b = Nat.log 3 ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h4_pos).mpr h4i_le_q)).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hb_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hb_lt_q)⟩
              rw [← hb_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      rw [hhi_card, hlo_card]
      omega

lemma R_val_eq_max (z : ℚ) : R_val z = max (h0 z) (h1 z) := by
  by_cases hz1 : z < 1
  · have hz2 : z < 2 := by linarith
    simp [R_val, h0, h1, hz1, hz2]
  · have hz_ge1 : 1 ≤ z := le_of_not_gt hz1
    by_cases hz2 : z < 2
    · have hfl : ⌊z⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by linarith)]
        norm_num
        exact ⟨hz_ge1, hz2⟩
      have hinE : inE z = false := by
        rw [inE, ite_eq_right hz1]
        simp [hfl]
        linarith
      simp [R_val, h0, h1, hz1, hz2, hfl, hinE]
    · have hz_ge2 : 2 ≤ z := le_of_not_gt hz2
      have hz_pos : 0 < z := by linarith
      have hz2_ge1 : 1 ≤ z / 2 := by linarith
      have hz2_pos : 0 < z / 2 := by linarith
      set j := Nat.log 4 ⌊z⌋₊
      set b := Nat.log 3 ⌊z⌋₊
      set j' := Nat.log 4 ⌊z / 2⌋₊
      set b' := Nat.log 3 ⌊z / 2⌋₊
      have hj_le : (4 ^ j : ℚ) ≤ z := by
        exact_mod_cast (Nat.le_floor_iff hz_pos.le).mp
          (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hz_ge1).ne')
      have hj_lt : z < (4 ^ (j + 1) : ℚ) := by
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊z⌋₊)
      have hb_le : (3 ^ b : ℚ) ≤ z := by
        exact_mod_cast (Nat.le_floor_iff hz_pos.le).mp
          (Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hz_ge1).ne')
      have hb_lt : z < (3 ^ (b + 1) : ℚ) := by
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊z⌋₊)
      have hj'_eq : j' = if 2 * (4 ^ j : ℚ) ≤ z then j else j - 1 := by
        split_ifs with h4
        · rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (4 ^ j : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          have : (4 ^ (j + 1) : ℚ) = 4 * (4 ^ j : ℚ) := pow_succ' 4 j
          exact_mod_cast (by linarith : z / 2 < (4 ^ (j + 1) : ℚ))
        · have hj_pos : 1 ≤ j := by
            by_contra hj0
            have hjz : j = 0 := by omega
            rw [hjz] at h4; norm_num at h4; linarith
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          have hpow : (4 ^ j : ℚ) = 4 * (4 ^ (j - 1) : ℚ) := by
            rw [← pow_succ', Nat.sub_add_cancel hj_pos]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (4 ^ (j - 1) : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          rw [Nat.sub_add_cancel hj_pos]
          exact_mod_cast (by linarith : z / 2 < (4 ^ j : ℚ))
      have hb'_eq : b' = if 2 * (3 ^ b : ℚ) ≤ z then b else b - 1 := by
        split_ifs with h3
        · rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (3 ^ b : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          have : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
          exact_mod_cast (by linarith : z / 2 < (3 ^ (b + 1) : ℚ))
        · have hb_pos : 1 ≤ b := by
            by_contra hb0
            have hbz : b = 0 := by omega
            rw [hbz] at h3; norm_num at h3; linarith
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          have hpow : (3 ^ b : ℚ) = 3 * (3 ^ (b - 1) : ℚ) := by
            rw [← pow_succ', Nat.sub_add_cancel hb_pos]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (3 ^ (b - 1) : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          rw [Nat.sub_add_cancel hb_pos]
          exact_mod_cast (by linarith : z / 2 < (3 ^ b : ℚ))
      rw [R_val, ite_eq_right hz1, h0, ite_eq_right hz1, h1, ite_eq_right hz2, inE, ite_eq_right hz1]
      dsimp only
      by_cases hE : 2 * (4 ^ j : ℚ) ≤ z ∧ 2 * (3 ^ b : ℚ) ≤ z
      · have hj'_val : j' = j := by rw [hj'_eq, ite_eq_left hE.1]
        have hb'_val : b' = b := by rw [hb'_eq, ite_eq_left hE.2]
        simp only [decide_eq_true_eq]
        rw [ite_eq_left hE]
        change 1 + j + b + 1 = max (j + b + 1) (j' + b' + 2)
        rw [hj'_val, hb'_val]
        omega
      · simp only [decide_eq_true_eq]
        rw [ite_eq_right hE]
        change 1 + j + b + 0 = max (j + b + 1) (j' + b' + 2)
        have hj'_le : j' ≤ j := by
          rw [hj'_eq]; split_ifs <;> omega
        have hb'_le : b' ≤ b := by
          rw [hb'_eq]; split_ifs <;> omega
        have h_one : j' < j ∨ b' < b ∨ (j = 0 ∧ b = 0) := by
          by_cases h4 : 2 * (4 ^ j : ℚ) ≤ z
          · by_cases h3 : 2 * (3 ^ b : ℚ) ≤ z
            · exact absurd ⟨h4, h3⟩ hE
            · rw [hb'_eq, ite_eq_right h3]
              have hb_pos : 1 ≤ b := by
                by_contra hb0
                have hbz : b = 0 := by omega
                rw [hbz] at h3; norm_num at h3; linarith
              right; left; omega
          · rw [hj'_eq, ite_eq_right h4]
            have hj_pos : 1 ≤ j := by
              by_contra hj0
              have hjz : j = 0 := by omega
              rw [hjz] at h4; norm_num at h4; linarith
            left; omega
        rcases h_one with hj_lt' | hb_lt' | ⟨hj0, hb0⟩
        · omega
        · omega
        · exact absurd ⟨by simp [hj0]; linarith, by simp [hb0]; linarith⟩ hE

/-!
## Section 4.2: Cutoff Recursion and Lemma 4.2
-/

/-- Insert `x` into a strictly increasing list, preserving strict order and uniqueness. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Strictly increasing list of `{4^j : j ≤ k} ∪ {3^b : b ≤ 2*k}`. -/
def jumps0 (k : ℕ) : List ℕ :=
  let l4 := (List.range (k + 1)).map (4 ^ ·)
  let l3 := (List.range (2 * k + 1)).map (3 ^ ·)
  (l4 ++ l3).foldl (fun acc x => insertSorted x acc) []

/-- The level-set interval `[lam, mu)` on which `h_p(z) = k`, or `none` if empty. -/
def levelSet : Bool → ℕ → Option (ℚ × ℚ)
  | false, 0 => some (0, 1)
  | false, k + 1 =>
    let js := jumps0 (k + 1)
    match js[k]?, js[k + 1]? with
    | some lam, some mu => some ((lam : ℚ), (mu : ℚ))
    | _, _ => none
  | true, 0 => some (0, 2)
  | true, 1 => none
  | true, k + 2 =>
    match levelSet false (k + 1) with
    | some (lam, mu) => some (2 * lam, 2 * mu)
    | none => none

/-- Preferred parity `a*(u) mod 2` where `a*(u) = ⌊log_2 u⌋`. -/
def aStarParity (u : ℚ) : Bool :=
  if u < 1 then false else (Nat.log 2 ⌊u⌋₊ % 2 == 1)

/-- Target count `k_ε(u) = R(u) - ε · 1_B(5u)`. -/
def kEps (eps : Bool) (u : ℚ) : ℕ :=
  R_val u - if eps && inB (5 * u) then 1 else 0

lemma floor_div_lt_floor {u c : ℚ} (hu : 1 ≤ u) (hc : 2 ≤ c) :
    ⌊u / c⌋₊ < ⌊u⌋₊ := by
  have hu_pos : 0 ≤ u := by linarith
  have hc_pos : 0 < c := by linarith
  have hfl_pos : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr hu
  rw [Nat.floor_lt (div_nonneg hu_pos hc_pos.le)]
  have hlt : u < (⌊u⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one u
  have hdiv : u / c < ((⌊u⌋₊ : ℚ) + 1) / c := div_lt_div_of_pos_right hlt hc_pos
  have hle : ((⌊u⌋₊ : ℚ) + 1) / c ≤ (⌊u⌋₊ : ℚ) := by
    rw [div_le_iff₀ hc_pos]
    have hfl_q : (1 : ℚ) ≤ (⌊u⌋₊ : ℚ) := by exact_mod_cast hfl_pos
    nlinarith
  linarith

def tryParity (eps : Bool) (u : ℚ) (s5 s7 : Bool × ℚ) (q : Bool) : Option (Bool × ℚ) :=
  match levelSet q (kEps eps u) with
  | some (lam, mu) =>
    let g5 : ℚ := if q == s5.1 then 4 else 6
    let g7 : ℚ := if q == s7.1 then 4 else 6
    let zeta := max (3 / 4 * u) (max lam (max (g5 * s5.2) (g7 * s7.2)))
    if zeta ≤ u ∧ zeta < mu then some (q, zeta) else none
  | none => none

/-- The cutoff recursion `(p_ε(u), z_ε(u))`, returning `none` if it fails. -/
def cutoffState (eps : Bool) (u : ℚ) : Option (Bool × ℚ) :=
  if _hu : u < 1 then some (false, 0)
  else
    let r5 := cutoffState true (u / 5)
    let r7 := cutoffState eps (u / 7)
    match r5, r7 with
    | some s5, some s7 =>
      let pref := aStarParity u
      match tryParity eps u s5 s7 pref with
      | some res => some res
      | none => tryParity eps u s5 s7 (!pref)
    | _, _ => none
termination_by ⌊u⌋₊
decreasing_by
  · exact floor_div_lt_floor (not_lt.mp _hu) (by norm_num)
  · exact floor_div_lt_floor (not_lt.mp _hu) (by norm_num)

lemma insertSorted_mem (x y : ℕ) (l : List ℕ) :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · have hzx : x = z := eq_of_beq h2
      subst hzx; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

lemma insertSorted_pairwise (x : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨?_, hl⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact h1
      · exact lt_trans h1 ((List.pairwise_cons.mp hl).1 w hw')
    · exact hl
    · have hzx : z < x := by
        have hne : x ≠ z := fun h => h2 (beq_iff_eq.mpr h)
        omega
      refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hl).2⟩
      intro w hw
      rw [insertSorted_mem] at hw
      rcases hw with rfl | hw'
      · exact hzx
      · exact (List.pairwise_cons.mp hl).1 w hw'

lemma foldl_insertSorted_pairwise (l acc : List ℕ) (hacc : acc.Pairwise (· < ·)) :
    (l.foldl (fun a x => insertSorted x a) acc).Pairwise (· < ·) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih => exact ih _ (insertSorted_pairwise x acc hacc)

lemma foldl_insertSorted_mem (l acc : List ℕ) (y : ℕ) :
    y ∈ l.foldl (fun a x => insertSorted x a) acc ↔ y ∈ l ∨ y ∈ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, insertSorted_mem, List.mem_cons]
    tauto

lemma jumps0_pairwise (k : ℕ) : (jumps0 k).Pairwise (· < ·) :=
  foldl_insertSorted_pairwise _ [] List.Pairwise.nil

lemma jumps0_mem (k x : ℕ) :
    x ∈ jumps0 k ↔ (∃ j ≤ k, x = 4 ^ j) ∨ (∃ b ≤ 2 * k, x = 3 ^ b) := by
  simp only [jumps0, foldl_insertSorted_mem, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
    · left; exact ⟨j, by omega, rfl⟩
    · right; exact ⟨b, by omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
    · left; exact ⟨j, by omega, rfl⟩
    · right; exact ⟨b, by omega, rfl⟩

lemma le_of_pairwise_lt_get {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hp i j hi hj hlt).le

lemma lt_of_pairwise_lt_get {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

lemma filter_le_length_of_pairwise {l : List ℕ} (hp : l.Pairwise (· < ·)) (M k : ℕ) :
    (l.filter (· ≤ M)).length = k ↔
      (k = 0 ∧ ∀ x ∈ l, M < x) ∨
      (∃ a b, l[k - 1]? = some a ∧ l[k]? = some b ∧ a ≤ M ∧ M < b ∧ 1 ≤ k) ∨
      (k = l.length ∧ ∀ x ∈ l, x ≤ M) := by
  induction l generalizing k with
  | nil =>
    simp only [List.filter_nil, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, List.getElem?_nil]
    tauto
  | cons x xs ih =>
    have hxs_p := (List.pairwise_cons.mp hp).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hp).1
    by_cases hx : x ≤ M
    · have hfilt : ((x :: xs).filter (· ≤ M)) = x :: xs.filter (· ≤ M) := by
        simp [hx]
      rw [hfilt, List.length_cons]
      rcases k with _ | k
      · constructor
        · intro h; omega
        · rintro (⟨_, hgt⟩ | ⟨_, _, _, _, _, _, hk⟩ | ⟨hlen, _⟩)
          · exact absurd hx (not_le.mpr (hgt x List.mem_cons_self))
          · omega
          · simp at hlen
      · simp only [Nat.add_right_cancel_iff, ih hxs_p]
        constructor
        · rintro (⟨rfl, hgt⟩ | ⟨a, b, ha, hb, haM, hMb, hk1⟩ | ⟨rfl, hle⟩)
          · rcases xs with _ | ⟨y, ys⟩
            · right; right; simp [hx]
            · right; left
              refine ⟨x, y, rfl, rfl, hx, hgt y List.mem_cons_self, by omega⟩
          · right; left
            have hk_pos : 1 ≤ k := hk1
            have hidx : (k + 1) - 1 = (k - 1) + 1 := by omega
            refine ⟨a, b, ?_, hb, haM, hMb, by omega⟩
            rw [hidx]; exact ha
          · right; right
            refine ⟨rfl, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hx
            · exact hle y hy'
        · rintro (⟨h0, _⟩ | ⟨a, b, ha, hb, haM, hMb, _⟩ | ⟨hlen, hle⟩)
          · omega
          · rcases k with _ | k
            · simp only [Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] at ha
              left
              refine ⟨rfl, fun y hy => ?_⟩
              rcases xs with _ | ⟨z, zs⟩
              · simp at hy
              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hb
                subst hb
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact hMb
                · exact lt_trans hMb ((List.pairwise_cons.mp hxs_p).1 y hy')
            · right; left
              have hidx : (k + 2) - 1 = k + 1 := by omega
              rw [hidx] at ha
              exact ⟨a, b, ha, hb, haM, hMb, by omega⟩
          · right; right
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact ⟨hlen, fun y hy => hle y (List.mem_cons_of_mem _ hy)⟩
    · have hx_gt : M < x := lt_of_not_ge hx
      have hfilt : ((x :: xs).filter (· ≤ M)) = xs.filter (· ≤ M) := by
        simp [hx]
      have h_all : ∀ y ∈ x :: xs, M < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx_gt
        · exact lt_trans hx_gt (hxs_gt y hy')
      have h_zero : (xs.filter (· ≤ M)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_le]
        exact h_all y (List.mem_cons_of_mem _ hy)
      rw [hfilt, h_zero]
      constructor
      · rintro rfl; left; exact ⟨rfl, h_all⟩
      · rintro (⟨rfl, _⟩ | ⟨a, b, ha, _, haM, _, hk⟩ | ⟨hlen, hle⟩)
        · rfl
        · by_cases hk1 : k = 1
          · subst hk1
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha
            subst ha; omega
          · have h1 : 1 ≤ k - 1 := by omega
            have ha_mem : a ∈ xs := by
              have h' : xs[k - 2]? = some a := by
                have hidx : k - 1 = (k - 2) + 1 := by omega
                rw [hidx] at ha; exact ha
              exact List.mem_of_getElem? h'
            have := h_all a (List.mem_cons_of_mem _ ha_mem)
            omega
        · have := hle x List.mem_cons_self
          omega

lemma nodup_length_le_of_subset {l1 l2 : List ℕ} (hn : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  rw [← List.toFinset_card_of_nodup hn]
  exact le_trans (Finset.card_le_card fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))) l2.toFinset_card_le

lemma jumps0_length_ge (k : ℕ) : k + 1 ≤ (jumps0 k).length := by
  have hmem : ∀ x ∈ (List.range (k + 1)).map (4 ^ ·), x ∈ jumps0 k := by
    intro x hx
    rw [jumps0_mem]; left
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨j, by omega, rfl⟩
  have hnodup : ((List.range (k + 1)).map (4 ^ ·)).Nodup := by
    refine List.Nodup.map ?_ List.nodup_range
    intro a b hab
    exact Nat.pow_right_injective (by norm_num : 1 < 4) hab
  have hcard := nodup_length_le_of_subset hnodup hmem
  simpa using hcard

lemma jumps0_get_le_pow4 (k i : ℕ) (hi : i ≤ k) :
    (jumps0 k)[i]'(by have := jumps0_length_ge k; omega) ≤ 4 ^ i := by
  have hlen := jumps0_length_ge k
  have hp := jumps0_pairwise k
  have hsub : ∀ j ≤ i, 4 ^ j ∈ jumps0 k := by
    intro j hj
    rw [jumps0_mem]; left; exact ⟨j, by omega, rfl⟩
  have hcnt : i + 1 ≤ ((jumps0 k).filter (· ≤ 4 ^ i)).length := by
    have hnodup : ((List.range (i + 1)).map (4 ^ ·)).Nodup :=
      List.Nodup.map (fun a b hab => Nat.pow_right_injective (by norm_num : 1 < 4) hab)
        List.nodup_range
    have hmem_f : ∀ x ∈ (List.range (i + 1)).map (4 ^ ·),
        x ∈ (jumps0 k).filter (· ≤ 4 ^ i) := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      rw [List.mem_filter]
      refine ⟨hsub j (by omega), ?_⟩
      simp only [decide_eq_true_eq]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcard := nodup_length_le_of_subset hnodup hmem_f
    simpa using hcard
  set m := ((jumps0 k).filter (· ≤ 4 ^ i)).length
  have h_all := (filter_le_length_of_pairwise hp (4 ^ i) m).mp rfl
  rcases h_all with ⟨hm0, _⟩ | ⟨a, b, ha, _, haM, _, _⟩ | ⟨hm_len, hle⟩
  · omega
  · have hm_ge : i ≤ m - 1 := by omega
    have hidx : m - 1 < (jumps0 k).length := (List.getElem?_eq_some_iff.mp ha).1
    have ha_eq : (jumps0 k)[m - 1]'hidx = a := (List.getElem?_eq_some_iff.mp ha).2
    have hle_get := le_of_pairwise_lt_get hp (by omega) hidx hm_ge
    omega
  · exact hle _ (List.getElem_mem _)

lemma levelSet_false_iff (z : ℚ) (hz0 : 0 ≤ z) (k : ℕ) :
    h0 z = k ↔ ∃ lam mu, levelSet false k = some (lam, mu) ∧ lam ≤ z ∧ z < mu := by
  rcases k with _ | k
  · simp only [levelSet, Option.some.injEq, Prod.mk.injEq]
    rw [h0]
    split_ifs with hz
    · exact ⟨fun _ => ⟨0, 1, ⟨rfl, rfl⟩, hz0, hz⟩, fun _ => rfl⟩
    · simp only [false_iff, not_exists, not_and, not_lt]
      intro lam mu hlm _; rcases hlm with ⟨rfl, rfl⟩; exact le_of_not_gt hz
  · have hlen := jumps0_length_ge (k + 1)
    have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
    have hk_lt : k < (jumps0 (k + 1)).length := by omega
    set js := jumps0 (k + 1)
    have hget_k : (jumps0 (k + 1))[k]? = some js[k] := List.getElem?_eq_getElem hk_lt
    have hget_k1 : (jumps0 (k + 1))[k + 1]? = some js[k + 1] := List.getElem?_eq_getElem hlen_gt
    rw [levelSet, hget_k, hget_k1]
    dsimp only
    have hk_ge1 : (1 : ℚ) ≤ (js[k] : ℚ) := by
      have h0_lt : 0 < js.length := lt_of_lt_of_le (Nat.zero_lt_succ _) hlen
      have hk0 := le_of_pairwise_lt_get (jumps0_pairwise (k + 1)) h0_lt hk_lt (Nat.zero_le k)
      have h1_pos : 1 ≤ js[0]'h0_lt := by
        have hpos : ∀ x ∈ js, 1 ≤ x := by
          intro x hx; rw [jumps0_mem] at hx
          rcases hx with ⟨j, _, rfl⟩ | ⟨b, _, rfl⟩
          · exact Nat.one_le_pow _ _ (by norm_num)
          · exact Nat.one_le_pow _ _ (by norm_num)
        exact hpos _ (List.getElem_mem _)
      exact_mod_cast le_trans h1_pos hk0
    have hmu_le : js[k + 1] ≤ 4 ^ (k + 1) := jumps0_get_le_pow4 (k + 1) (k + 1) le_rfl
    constructor
    · intro hh
      rw [h0] at hh
      by_cases hz : z < 1
      · rw [ite_eq_left hz] at hh; omega
      · rw [ite_eq_right hz] at hh
        have hz_ge1 : 1 ≤ z := le_of_not_gt hz
        have hfl_pos : 0 < ⌊z⌋₊ := Nat.floor_pos.mpr hz_ge1
        set j := Nat.log 4 ⌊z⌋₊
        set b := Nat.log 3 ⌊z⌋₊
        have hj_eq : j + b = k := by
          have hh' : Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1 = k + 1 := hh
          omega
        have hj_le_k : j ≤ k := by omega
        have hb_le_k : b ≤ 2 * (k + 1) := by omega
        have hfilt_len : (js.filter (· ≤ ⌊z⌋₊)).length = k + 1 := by
          have hset : ∀ x, x ∈ js.filter (· ≤ ⌊z⌋₊) ↔
              x ∈ (List.range (j + 1)).map (4 ^ ·) ++
                  ((List.range b).map (fun c => 3 ^ (c + 1))) := by
            intro x
            change x ∈ (jumps0 (k + 1)).filter (· ≤ ⌊z⌋₊) ↔ _
            simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map,
              List.mem_range, jumps0_mem]
            constructor
            · rintro ⟨(⟨i, _, rfl⟩ | ⟨c, _, rfl⟩), hx_le⟩
              · left
                have hi_le : i ≤ j :=
                  (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
                exact ⟨i, by omega, rfl⟩
              · rcases c with _ | c
                · left; exact ⟨0, by omega, by norm_num⟩
                · right
                  have hc_le : c + 1 ≤ b :=
                    (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
                  exact ⟨c, by omega, rfl⟩
            · rintro (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
              · refine ⟨Or.inl ⟨i, by omega, rfl⟩, ?_⟩
                exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
                  (Nat.pow_log_le_self 4 hfl_pos.ne')
              · refine ⟨Or.inr ⟨c + 1, by omega, rfl⟩, ?_⟩
                exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
                  (Nat.pow_log_le_self 3 hfl_pos.ne')
          have hnd1 : (js.filter (· ≤ ⌊z⌋₊)).Nodup :=
            List.Nodup.filter _ (jumps0_pairwise (k + 1)).nodup
          have hnd2 : ((List.range (j + 1)).map (4 ^ ·) ++
              (List.range b).map (fun c => 3 ^ (c + 1))).Nodup := by
            refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · exact List.Nodup.map
                (fun x y h => Nat.pow_right_injective (by norm_num : 1 < 4) h) List.nodup_range
            · exact List.Nodup.map
                (fun x y h => by
                  have := Nat.pow_right_injective (by norm_num : 1 < 3) h; omega)
                List.nodup_range
            · intro x hx1 y hy2 hxy
              subst hxy
              rw [List.mem_map] at hx1 hy2
              rcases hx1 with ⟨i, hi, rfl⟩
              rcases hy2 with ⟨c, hc, hpow⟩
              rcases i with _ | i
              · have : (3 : ℕ) ^ (c + 1) ≥ 3 := Nat.le_self_pow (by omega) 3
                omega
              · have h2 : 2 ∣ 4 ^ (i + 1) := ⟨2 * 4 ^ i, by ring⟩
                rw [← hpow] at h2
                have h23 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
                norm_num at h23
          have hperm := List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2
            (Finset.ext fun x => by simpa only [List.mem_toFinset] using hset x)
          rw [hperm.length_eq, List.length_append, List.length_map, List.length_map,
            List.length_range, List.length_range]
          omega
        rcases (filter_le_length_of_pairwise (jumps0_pairwise (k + 1)) ⌊z⌋₊ (k + 1)).mp
            hfilt_len with ⟨h0', _⟩ | ⟨a, b', ha, hb', haM, hMb, _⟩ | ⟨hlen', _⟩
        · omega
        · simp only [Nat.add_sub_cancel] at ha
          rw [hget_k, Option.some.injEq] at ha
          rw [hget_k1, Option.some.injEq] at hb'
          subst ha; subst hb'
          exact ⟨(js[k] : ℚ), (js[k + 1] : ℚ), rfl,
            (Nat.le_floor_iff (by linarith)).mp haM, (Nat.floor_lt (by linarith)).mp hMb⟩
        · have hne_len : (jumps0 (k + 1)).length ≥ k + 2 := jumps0_length_ge (k + 1)
          omega
    · rintro ⟨lam, mu, hlm, hlam, hmu⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hlm
      rcases hlm with ⟨rfl, rfl⟩
      have hz_ge1 : 1 ≤ z := le_trans hk_ge1 hlam
      have hfl_pos : 0 < ⌊z⌋₊ := Nat.floor_pos.mpr hz_ge1
      have hfl_lt_mu : ⌊z⌋₊ < js[k + 1] := (Nat.floor_lt (by linarith)).mpr hmu
      have hfl_lt_pow4 : ⌊z⌋₊ < 4 ^ (k + 1) := lt_of_lt_of_le hfl_lt_mu hmu_le
      have hk_le_fl : js[k] ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hlam
      have hfilt_len : (js.filter (· ≤ ⌊z⌋₊)).length = k + 1 := by
        rw [filter_le_length_of_pairwise (jumps0_pairwise (k + 1)) ⌊z⌋₊]
        right; left
        exact ⟨js[k], js[k + 1], hget_k, hget_k1, hk_le_fl, hfl_lt_mu, by omega⟩
      set j := Nat.log 4 ⌊z⌋₊
      set b := Nat.log 3 ⌊z⌋₊
      have hj_le : j ≤ k := by
        have := Nat.log_lt_of_lt_pow hfl_pos.ne' hfl_lt_pow4
        omega
      have hb_le : b ≤ 2 * (k + 1) := by
        have hlt_pow3 : ⌊z⌋₊ < 3 ^ (2 * (k + 1) + 1) := by
          have h4_le_9 : 4 ^ (k + 1) ≤ 9 ^ (k + 1) := Nat.pow_le_pow_left (by norm_num) _
          have h9 : (9 : ℕ) ^ (k + 1) = 3 ^ (2 * (k + 1)) := by
            rw [show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_mul]
          have h3 : 3 ^ (2 * (k + 1)) ≤ 3 ^ (2 * (k + 1) + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have := Nat.log_lt_of_lt_pow hfl_pos.ne' hlt_pow3
        omega
      have hset : ∀ x, x ∈ js.filter (· ≤ ⌊z⌋₊) ↔
          x ∈ (List.range (j + 1)).map (4 ^ ·) ++
              ((List.range b).map (fun c => 3 ^ (c + 1))) := by
        intro x
        change x ∈ (jumps0 (k + 1)).filter (· ≤ ⌊z⌋₊) ↔ _
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map,
          List.mem_range, jumps0_mem]
        constructor
        · rintro ⟨(⟨i, _, rfl⟩ | ⟨c, _, rfl⟩), hx_le⟩
          · left
            have hi_le : i ≤ j := (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
            exact ⟨i, by omega, rfl⟩
          · rcases c with _ | c
            · left; exact ⟨0, by omega, by norm_num⟩
            · right
              have hc_le : c + 1 ≤ b :=
                (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
              exact ⟨c, by omega, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
          · refine ⟨Or.inl ⟨i, by omega, rfl⟩, ?_⟩
            exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_log_le_self 4 hfl_pos.ne')
          · refine ⟨Or.inr ⟨c + 1, by omega, rfl⟩, ?_⟩
            exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_log_le_self 3 hfl_pos.ne')
      have hnd1 : (js.filter (· ≤ ⌊z⌋₊)).Nodup :=
        List.Nodup.filter _ (jumps0_pairwise (k + 1)).nodup
      have hnd2 : ((List.range (j + 1)).map (4 ^ ·) ++
          (List.range b).map (fun c => 3 ^ (c + 1))).Nodup := by
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact List.Nodup.map
            (fun x y h => Nat.pow_right_injective (by norm_num : 1 < 4) h) List.nodup_range
        · exact List.Nodup.map
            (fun x y h => by
              have := Nat.pow_right_injective (by norm_num : 1 < 3) h; omega)
            List.nodup_range
        · intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1 hy2
          rcases hx1 with ⟨i, hi, rfl⟩
          rcases hy2 with ⟨c, hc, hpow⟩
          rcases i with _ | i
          · have : (3 : ℕ) ^ (c + 1) ≥ 3 := Nat.le_self_pow (by omega) 3
            omega
          · have h2 : 2 ∣ 4 ^ (i + 1) := ⟨2 * 4 ^ i, by ring⟩
            rw [← hpow] at h2
            have h23 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
            norm_num at h23
      have hperm := List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2
        (Finset.ext fun x => by simpa only [List.mem_toFinset] using hset x)
      rw [hperm.length_eq, List.length_append, List.length_map, List.length_map,
        List.length_range, List.length_range] at hfilt_len
      rw [h0, ite_eq_right (not_lt.mpr hz_ge1)]
      omega

lemma h1_eq_h0_div2 (z : ℚ) :
    h1 z = if z < 2 then 0 else h0 (z / 2) + 1 := by
  rw [h1]
  split_ifs with hz
  · rfl
  · have hz2 : ¬ z / 2 < 1 := by linarith
    rw [h0, ite_eq_right hz2]

lemma levelSet_true_iff (z : ℚ) (hz0 : 0 ≤ z) (k : ℕ) :
    h1 z = k ↔ ∃ lam mu, levelSet true k = some (lam, mu) ∧ lam ≤ z ∧ z < mu := by
  rcases k with _ | _ | k
  · simp only [levelSet, Option.some.injEq, Prod.mk.injEq]
    rw [h1_eq_h0_div2]
    split_ifs with hz
    · exact ⟨fun _ => ⟨0, 2, ⟨rfl, rfl⟩, hz0, hz⟩, fun _ => rfl⟩
    · simp only [false_iff, not_exists, not_and, not_lt]
      intro lam mu hlm _; rcases hlm with ⟨rfl, rfl⟩; exact le_of_not_gt hz
  · simp only [levelSet, reduceCtorEq, false_and, exists_false, iff_false]
    rw [h1_eq_h0_div2]
    by_cases hz : z < 2
    · rw [ite_eq_left hz]; omega
    · rw [ite_eq_right hz]
      have hz2 : ¬ z / 2 < 1 := by linarith
      intro h_eq
      rw [h0, ite_eq_right hz2] at h_eq
      omega
  · rw [h1_eq_h0_div2]
    split_ifs with hz
    · simp only [false_iff, not_exists, not_and, not_lt]
      intro lam mu hls hlam
      rw [levelSet] at hls
      cases h0ls : levelSet false (k + 1) with
      | none => rw [h0ls] at hls; simp at hls
      | some p =>
        rw [h0ls] at hls
        simp only [Option.some.injEq, Prod.mk.injEq] at hls
        rcases hls with ⟨rfl, rfl⟩
        have hlam0 : 1 ≤ p.1 := by
          have hlen := jumps0_length_ge (k + 1)
          have hk_lt : k < (jumps0 (k + 1)).length := by omega
          have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
          rw [levelSet] at h0ls
          simp only [List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hlen_gt,
            Option.some.injEq] at h0ls
          subst h0ls
          have hmem : (jumps0 (k + 1))[k] ∈ jumps0 (k + 1) := List.getElem_mem _
          rw [jumps0_mem] at hmem
          have h1 : 1 ≤ (jumps0 (k + 1))[k] := by
            rcases hmem with ⟨j, _, hj⟩ | ⟨b, _, hb⟩
            · rw [hj]; exact Nat.one_le_pow _ _ (by norm_num)
            · rw [hb]; exact Nat.one_le_pow _ _ (by norm_num)
          change (1 : ℚ) ≤ ((jumps0 (k + 1))[k] : ℚ)
          exact_mod_cast h1
        linarith
    · simp only [Nat.add_right_cancel_iff]
      rw [levelSet_false_iff (z / 2) (by linarith) (k + 1)]
      constructor
      · rintro ⟨lam, mu, hls, hlam, hmu⟩
        refine ⟨2 * lam, 2 * mu, ?_, by linarith, by linarith⟩
        rw [levelSet, hls]
      · rintro ⟨lam, mu, hls, hlam, hmu⟩
        rw [levelSet] at hls
        cases h0ls : levelSet false (k + 1) with
        | none => rw [h0ls] at hls; simp at hls
        | some p =>
          rw [h0ls] at hls
          simp only [Option.some.injEq, Prod.mk.injEq] at hls
          rcases hls with ⟨rfl, rfl⟩
          rcases p with ⟨p1, p2⟩
          exact ⟨p1, p2, rfl, by linarith, by linarith⟩

lemma levelSet_iff (p : Bool) (z : ℚ) (hz0 : 0 ≤ z) (k : ℕ) :
    hp p z = k ↔ ∃ lam mu, levelSet p k = some (lam, mu) ∧ lam ≤ z ∧ z < mu := by
  cases p
  · exact levelSet_false_iff z hz0 k
  · exact levelSet_true_iff z hz0 k

lemma levelSet_nonneg (p : Bool) (k : ℕ) (lam mu : ℚ) (h : levelSet p k = some (lam, mu)) :
    0 ≤ lam := by
  cases p
  · rcases k with _ | k
    · simp only [levelSet, Option.some.injEq, Prod.mk.injEq] at h; linarith [h.1]
    · have hlen := jumps0_length_ge (k + 1)
      have hk_lt : k < (jumps0 (k + 1)).length := by omega
      have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
      rw [levelSet, List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hlen_gt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact Nat.cast_nonneg _
  · rcases k with _ | _ | k
    · simp only [levelSet, Option.some.injEq, Prod.mk.injEq] at h; linarith [h.1]
    · simp [levelSet] at h
    · rw [levelSet] at h
      cases h0ls : levelSet false (k + 1) with
      | none => rw [h0ls] at h; simp at h
      | some p0 =>
        rw [h0ls] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have hlen := jumps0_length_ge (k + 1)
        have hk_lt : k < (jumps0 (k + 1)).length := by omega
        have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
        rw [levelSet, List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hlen_gt] at h0ls
        simp only [Option.some.injEq] at h0ls
        subst h0ls; rw [← h.1]; positivity

lemma tryParity_spec {eps : Bool} {u : ℚ} {s5 s7 : Bool × ℚ} {q p : Bool} {z : ℚ}
    (h : tryParity eps u s5 s7 q = some (p, z)) :
    p = q ∧ (3 / 4 * u ≤ z ∧ z ≤ u) ∧ hp p z = kEps eps u ∧
      (if p == s5.1 then (4 : ℚ) else 6) * s5.2 ≤ z ∧
      (if p == s7.1 then (4 : ℚ) else 6) * s7.2 ≤ z := by
  rw [tryParity] at h
  cases hls : levelSet q (kEps eps u) with
  | none => rw [hls] at h; simp at h
  | some lm =>
    rw [hls] at h
    dsimp only at h
    set zeta := max (3 / 4 * u) (max lm.1 (max
        ((if q == s5.1 then (4 : ℚ) else 6) * s5.2)
        ((if q == s7.1 then (4 : ℚ) else 6) * s7.2)))
    by_cases hcond : zeta ≤ u ∧ zeta < lm.2
    · rw [ite_eq_left hcond] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlam_le : lm.1 ≤ zeta := le_trans (le_max_left _ _) (le_max_right _ _)
      have hz0 : 0 ≤ zeta := by
        have hlm0 : 0 ≤ lm.1 := levelSet_nonneg q (kEps eps u) lm.1 lm.2 hls
        linarith
      refine ⟨rfl, ⟨le_max_left _ _, hcond.1⟩, ?_, ?_, ?_⟩
      · exact (levelSet_iff q _ hz0 (kEps eps u)).mpr ⟨lm.1, lm.2, hls, hlam_le, hcond.2⟩
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [ite_eq_right hcond] at h
      simp at h

lemma cutoffState_spec {eps : Bool} {u : ℚ} (hu : 1 ≤ u) {p : Bool} {z : ℚ}
    (h : cutoffState eps u = some (p, z)) :
    (3 / 4 * u ≤ z ∧ z ≤ u) ∧ hp p z = kEps eps u ∧
      (∀ p5 z5, cutoffState true (u / 5) = some (p5, z5) →
        (if p == p5 then (4 : ℚ) else 6) * z5 ≤ z) ∧
      (∀ p7 z7, cutoffState eps (u / 7) = some (p7, z7) →
        (if p == p7 then (4 : ℚ) else 6) * z7 ≤ z) := by
  rw [cutoffState] at h
  rw [dite_eq_right (not_lt.mpr hu)] at h
  dsimp only at h
  cases h5 : cutoffState true (u / 5) with
  | none => rw [h5] at h; simp at h
  | some s5 =>
    cases h7 : cutoffState eps (u / 7) with
    | none => rw [h5, h7] at h; simp at h
    | some s7 =>
      rw [h5, h7] at h
      dsimp only at h
      have hspec : ∃ q, tryParity eps u s5 s7 q = some (p, z) := by
        cases hp1 : tryParity eps u s5 s7 (aStarParity u) with
        | some res =>
          rw [hp1] at h
          exact ⟨aStarParity u, by rw [← Option.some.inj h, hp1]⟩
        | none =>
          rw [hp1] at h
          exact ⟨!aStarParity u, h⟩
      rcases hspec with ⟨q, htry⟩
      rcases tryParity_spec htry with ⟨_, hz_u, hk, hz5, hz7⟩
      refine ⟨hz_u, hk, ?_, ?_⟩
      · intro p5 z5 hs5
        have hs5_eq : s5 = (p5, z5) := Option.some.inj hs5
        rw [hs5_eq] at hz5; exact hz5
      · intro p7 z7 hs7
        have hs7_eq : s7 = (p7, z7) := Option.some.inj hs7
        rw [hs7_eq] at hz7; exact hz7

lemma coprime_smooth23 {m s : ℕ} (hm : Nat.Coprime m 6) (hs : isSmooth23 s = true) :
    Nat.Coprime m s := by
  rw [isSmooth23_iff] at hs
  rcases hs with ⟨_, hfac⟩
  rw [hfac]
  have hm2 : Nat.Coprime m 2 := hm.coprime_dvd_right (by norm_num)
  have hm3 : Nat.Coprime m 3 := hm.coprime_dvd_right (by norm_num)
  exact (hm2.pow_right _).mul_right (hm3.pow_right _)

lemma smooth23_mul {a b : ℕ} (ha : isSmooth23 a = true) (hb : isSmooth23 b = true) :
    isSmooth23 (a * b) = true := by
  rw [isSmooth23_iff] at ha hb ⊢
  rcases ha with ⟨ha0, hfa⟩
  rcases hb with ⟨hb0, hfb⟩
  refine ⟨mul_ne_zero ha0 hb0, ?_⟩
  simp only [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, pow_add]
  conv_lhs => rw [hfa, hfb]
  ring

lemma smooth23_2 : isSmooth23 2 = true := by simpa using isSmooth23_pow2_pow3 1 0
lemma smooth23_3 : isSmooth23 3 = true := by simpa using isSmooth23_pow2_pow3 0 1
lemma smooth23_4 : isSmooth23 4 = true := by simpa using isSmooth23_pow2_pow3 2 0
lemma smooth23_6 : isSmooth23 6 = true := by simpa using isSmooth23_pow2_pow3 1 1

lemma factor_coprime6_eq {m1 m2 s1 s2 : ℕ}
    (hm1 : Nat.Coprime m1 6) (hm2 : Nat.Coprime m2 6)
    (hs1 : isSmooth23 s1 = true) (hs2 : isSmooth23 s2 = true)
    (heq : m1 * s1 = m2 * s2) : m1 = m2 ∧ s1 = s2 := by
  have hc12 : Nat.Coprime m1 s2 := coprime_smooth23 hm1 hs2
  have hc21 : Nat.Coprime m2 s1 := coprime_smooth23 hm2 hs1
  have hd1 : m1 ∣ m2 := hc12.dvd_of_dvd_mul_right ⟨s1, heq.symm⟩
  have hd2 : m2 ∣ m1 := hc21.dvd_of_dvd_mul_right ⟨s2, heq⟩
  have hm : m1 = m2 := Nat.dvd_antisymm hd1 hd2
  refine ⟨hm, ?_⟩
  subst hm
  have hm1_pos : 0 < m1 := by
    by_contra h0
    have hz : m1 = 0 := by omega
    rw [hz] at hm1; simp at hm1
  exact Nat.eq_of_mul_eq_mul_left hm1_pos heq

lemma W_set_step_contradiction {p1 p2 : Bool} {z1 z2 : ℚ} {s : ℕ}
    (hs1 : s ∈ W_set p1 z1) (hs2 : s ∈ W_set p2 z2)
    (hz : (if p1 == p2 then (4 : ℚ) else 6) * z2 ≤ z1) : False := by
  have hs1_gt6 : z1 / 6 < (s : ℚ) := (W_set_subset_Ioc p1 z1 s hs1).1
  have hs2_le : (s : ℚ) ≤ z2 := (W_set_subset_Ioc p2 z2 s hs2).2
  by_cases hp : p1 = p2
  · subst hp
    simp only [beq_self_eq_true, ↓reduceIte] at hz
    rw [W_set] at hs1 hs2
    split_ifs at hs1 with hz1
    · simp at hs1
    · split_ifs at hs2 with hz2
      · simp at hs2
      · have h1 := (Finset.mem_filter.mp hs1).2.2
        have h2 := (Finset.mem_filter.mp hs2).2.2
        rcases h1 with ⟨hp1, hs1_4⟩ | ⟨hp1, _, _⟩
        · linarith
        · rcases h2 with ⟨hp2, _⟩ | ⟨_, _, hs2_2⟩
          · rw [hp1] at hp2; revert hp2; cases p1 <;> decide
          · linarith
  · have hbeq : (p1 == p2) = false := beq_false_of_ne hp
    rw [hbeq] at hz
    change 6 * z2 ≤ z1 at hz
    linarith

/-- **Lemma 4.2**: If the cutoff recursion succeeds at every rational `u ≥ 1` for `ε ∈ {0, 1}`,
then `U(n) ≤ f(n)` for all `n ≥ 1`. -/
theorem lemma_4_2
    (h_succ : ∀ (eps : Bool) (u : ℚ), 1 ≤ u → (cutoffState eps u).isSome) :
    ∀ n ≥ 1, U_val n ≤ f n := by
  intro n hn
  let M : Finset ℕ := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
  let epsOf (m : ℕ) : Bool := decide (0 < m.factorization 5)
  have h_u_ge1 : ∀ m ∈ M, (1 : ℚ) ≤ (n : ℚ) / m := by
    intro m hm
    have hm_icc := (Finset.mem_filter.mp hm).1
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmn⟩
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]
    exact_mod_cast (by omega : 1 * m ≤ n)
  let stateOf (m : ℕ) (hm : m ∈ M) : Bool × ℚ :=
    (cutoffState (epsOf m) ((n : ℚ) / m)).get (h_succ _ _ (h_u_ge1 m hm))
  let A : Finset ℕ := M.attach.biUnion fun ⟨m, hm⟩ =>
    (W_set (stateOf m hm).1 (stateOf m hm).2).image (fun s => m * s)
  have hA_sub : (A : Set ℕ) ⊆ Set.Icc 1 n := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨m, hm⟩, _, hx_img⟩
    rw [Finset.mem_image] at hx_img
    rcases hx_img with ⟨s, hs, rfl⟩
    have hm_icc := (Finset.mem_filter.mp hm).1
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, _⟩
    have hs_pos : 1 ≤ s := by
      rw [W_set] at hs
      split_ifs at hs
      · simp at hs
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    have hs_le_z : (s : ℚ) ≤ (stateOf m hm).2 := (W_set_subset_Ioc _ _ s hs).2
    have hspec := cutoffState_spec (h_u_ge1 m hm)
      (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))
    have hz_le_u : (stateOf m hm).2 ≤ (n : ℚ) / m := hspec.1.2
    have hms_le : ((m * s : ℕ) : ℚ) ≤ (n : ℚ) := by
      push_cast
      have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
      have h1 := (le_div_iff₀ hm_pos).mp (le_trans hs_le_z hz_le_u)
      linarith
    have hms_le_n : m * s ≤ n := by exact_mod_cast hms_le
    exact ⟨Nat.mul_pos hm1 hs_pos, hms_le_n⟩
  have hA_ff : ForkFree (A : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨m, hm⟩, _, hx_img⟩
    rw [Finset.mem_image] at hx_img
    rcases hx_img with ⟨s, hs, rfl⟩
    have hm_cop : Nat.Coprime m 6 := (Finset.mem_filter.mp hm).2
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hs_sm : isSmooth23 s = true := by
      rw [W_set] at hs; split_ifs at hs
      · simp at hs
      · exact (Finset.mem_filter.mp hs).2.1
    have hspec_m := cutoffState_spec (h_u_ge1 m hm)
      (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))
    have hms_gt8 : (n : ℚ) / 8 < ((m * s : ℕ) : ℚ) := by
      have hs_gt6 : (stateOf m hm).2 / 6 < (s : ℚ) := (W_set_subset_Ioc _ _ s hs).1
      have hz_ge : 3 / 4 * ((n : ℚ) / m) ≤ (stateOf m hm).2 := hspec_m.1.1
      have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
      push_cast
      calc (n : ℚ) / 8 = (m : ℚ) * ((3 / 4 * ((n : ℚ) / m)) / 6) := by field_simp; ring
        _ ≤ (m : ℚ) * ((stateOf m hm).2 / 6) := by gcongr
        _ < (m : ℚ) * (s : ℚ) := by gcongr
    have h_mul_eq : ∀ y ∈ (A : Set ℕ) \ {m * s}, m * s ∣ y →
        ∃ s' ∈ W_set (stateOf m hm).1 (stateOf m hm).2, s' ≠ s ∧ s ∣ s' ∧ y = m * s' := by
      intro y ⟨hy_A, hy_ne⟩ ⟨c, hy_eq⟩
      rw [Finset.mem_coe, Finset.mem_biUnion] at hy_A
      rcases hy_A with ⟨⟨m', hm'⟩, _, hy_img⟩
      rw [Finset.mem_image] at hy_img
      rcases hy_img with ⟨s', hs', hy_eq'⟩
      have hm'_cop : Nat.Coprime m' 6 := (Finset.mem_filter.mp hm').2
      have hs'_sm : isSmooth23 s' = true := by
        rw [W_set] at hs'; split_ifs at hs'
        · simp at hs'
        · exact (Finset.mem_filter.mp hs').2.1
      have hy_mem_A : y ∈ A := Finset.mem_biUnion.mpr
        ⟨⟨m', hm'⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨s', hs', hy_eq'⟩⟩
      have hy_le_n : (y : ℚ) ≤ n := by
        exact_mod_cast (hA_sub (Finset.mem_coe.mpr hy_mem_A)).2
      have hs_ne0 : s ≠ 0 := ((isSmooth23_iff s).mp hs_sm).1
      have hc_ge2 : 2 ≤ c := by
        rcases c with _ | _ | c
        · have hy_pos := (hA_sub (Finset.mem_coe.mpr hy_mem_A)).1
          omega
        · simp at hy_eq; exact absurd hy_eq hy_ne
        · omega
      have hc_lt8 : c < 8 := by
        have hcy : (c : ℚ) * ((m * s : ℕ) : ℚ) ≤ n := by
          have hcy_nat : c * (m * s) ≤ y := by rw [hy_eq]; ring_nf; exact le_rfl
          have hcy_q : ((c * (m * s) : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hcy_nat
          push_cast at hcy_q ⊢
          linarith [hy_le_n]
        have hc_q : (c : ℚ) < 8 := by nlinarith
        exact_mod_cast hc_q
      interval_cases c
      · -- c = 2, 3, 4, 6
        have hcs_sm : isSmooth23 (2 * s) = true := smooth23_mul smooth23_2 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨2, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · have hcs_sm : isSmooth23 (3 * s) = true := smooth23_mul smooth23_3 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨3, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · have hcs_sm : isSmooth23 (4 * s) = true := smooth23_mul smooth23_4 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨4, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · -- c = 5: impossible!
        exfalso
        have hm5_cop : Nat.Coprime (5 * m) 6 := (by decide : Nat.Coprime 5 6).mul_left hm_cop
        have hfeq := factor_coprime6_eq hm5_cop hm'_cop hs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hm'_eq : m' = 5 * m := hfeq.1.symm
        have hs'_eq : s' = s := hfeq.2.symm
        subst hm'_eq; subst hs'_eq
        have heps5 : epsOf (5 * m) = true := by
          simp only [epsOf, decide_eq_true_eq]
          rw [Nat.factorization_mul (by norm_num) (by omega)]
          simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 5)]
        have hu5 : (n : ℚ) / ((5 * m : ℕ) : ℚ) = ((n : ℚ) / m) / 5 := by
          push_cast; ring
        have h5_eq : cutoffState true (((n : ℚ) / m) / 5) =
            some ((stateOf (5 * m) hm').1, (stateOf (5 * m) hm').2) := by
          rw [← hu5, ← heps5]
          exact Option.get_mem (h_succ (epsOf (5 * m)) _ (h_u_ge1 (5 * m) hm'))
        exact W_set_step_contradiction hs hs' (hspec_m.2.2.1 _ _ h5_eq)
      · have hcs_sm : isSmooth23 (6 * s) = true := smooth23_mul smooth23_6 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨6, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · -- c = 7: impossible!
        exfalso
        have hm7_cop : Nat.Coprime (7 * m) 6 := (by decide : Nat.Coprime 7 6).mul_left hm_cop
        have hfeq := factor_coprime6_eq hm7_cop hm'_cop hs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hm'_eq : m' = 7 * m := hfeq.1.symm
        have hs'_eq : s' = s := hfeq.2.symm
        subst hm'_eq; subst hs'_eq
        have heps7 : epsOf (7 * m) = epsOf m := by
          simp only [epsOf]
          rw [Nat.factorization_mul (by norm_num) (by omega)]
          have h75 : (7 : ℕ).factorization 5 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by norm_num)
          simp [h75]
        have hu7 : (n : ℚ) / ((7 * m : ℕ) : ℚ) = ((n : ℚ) / m) / 7 := by
          push_cast; ring
        have h7_eq : cutoffState (epsOf m) (((n : ℚ) / m) / 7) =
            some ((stateOf (7 * m) hm').1, (stateOf (7 * m) hm').2) := by
          rw [← hu7, ← heps7]
          exact Option.get_mem (h_succ (epsOf (7 * m)) _ (h_u_ge1 (7 * m) hm'))
        exact W_set_step_contradiction hs hs' (hspec_m.2.2.2 _ _ h7_eq)
    intro y1 hy1 y2 hy2
    rcases h_mul_eq y1 hy1.1 hy1.2 with ⟨s1, hs1, hs1_ne, hs1_dvd, rfl⟩
    rcases h_mul_eq y2 hy2.1 hy2.2 with ⟨s2, hs2, hs2_ne, hs2_dvd, rfl⟩
    have hff := W_set_forkFree (stateOf m hm).1 (stateOf m hm).2 s hs
    have hs12 : s1 = s2 := hff ⟨⟨hs1, hs1_ne⟩, hs1_dvd⟩ ⟨⟨hs2, hs2_ne⟩, hs2_dvd⟩
    rw [hs12]
  have hA_card : U_val n ≤ A.card := by
    have h_disj : Set.PairwiseDisjoint (M.attach : Set {m // m ∈ M}) fun ⟨m, hm⟩ =>
        (W_set (stateOf m hm).1 (stateOf m hm).2).image (fun s => m * s) := by
      intro ⟨m1, hm1⟩ _ ⟨m2, hm2⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨s1, hs1, rfl⟩
      rcases hx2 with ⟨s2, hs2, heq⟩
      have hm1_cop := (Finset.mem_filter.mp hm1).2
      have hm2_cop := (Finset.mem_filter.mp hm2).2
      have hs1_sm : isSmooth23 s1 = true := by
        rw [W_set] at hs1; split_ifs at hs1
        · simp at hs1
        · exact (Finset.mem_filter.mp hs1).2.1
      have hs2_sm : isSmooth23 s2 = true := by
        rw [W_set] at hs2; split_ifs at hs2
        · simp at hs2
        · exact (Finset.mem_filter.mp hs2).2.1
      have hmm := (factor_coprime6_eq hm1_cop hm2_cop hs1_sm hs2_sm heq.symm).1
      exact hne (Subtype.ext hmm)
    have hcard_eq : A.card = M.sum fun m =>
        if hm : m ∈ M then hp (stateOf m hm).1 (stateOf m hm).2 else 0 := by
      rw [Finset.card_biUnion (fun a ha b hb hab => h_disj ha hb hab)]
      rw [← Finset.sum_attach (f := fun m =>
        if hm : m ∈ M then hp (stateOf m hm).1 (stateOf m hm).2 else 0)]
      refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ => ?_
      rw [dite_eq_left hm, Finset.card_image_of_injective _ (fun a b hab => by
        have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        exact Nat.eq_of_mul_eq_mul_left hm_pos hab)]
      exact W_set_card _ _
    have hcard_kEps : A.card = M.sum fun m => kEps (epsOf m) ((n : ℚ) / m) := by
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [dite_eq_left hm]
      exact (cutoffState_spec (h_u_ge1 m hm)
        (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))).2.1
    rw [hcard_kEps, U_val]
    -- Compare ∑ (R - c_m) with ∑ (R - b_m)
    have hR_ge1 : ∀ m ∈ M, 1 ≤ R_val ((n : ℚ) / m) := by
      intro m hm
      have hu := h_u_ge1 m hm
      rw [R_val, ite_eq_right (not_lt.mpr hu)]
      omega
    have h_sum_c : (M.sum fun m => kEps (epsOf m) ((n : ℚ) / m)) +
        (M.sum fun m => if epsOf m && inB (5 * ((n : ℚ) / m)) then 1 else 0) =
        M.sum fun m => R_val ((n : ℚ) / m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 := hR_ge1 m hm
      dsimp only [kEps]
      split_ifs <;> omega
    have h_sum_b : (M.sum fun m => R_val ((n : ℚ) / m) -
          if inB ((n : ℚ) / m) then 1 else 0) +
        (M.sum fun m => if inB ((n : ℚ) / m) then 1 else 0) =
        M.sum fun m => R_val ((n : ℚ) / m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 := hR_ge1 m hm
      split_ifs <;> omega
    have h_b_le : (M.sum fun m => if epsOf m && inB (5 * ((n : ℚ) / m)) then 1 else 0) ≤
        (M.sum fun m => if inB ((n : ℚ) / m) then 1 else 0) := by
      have h_inj : ∀ m1 ∈ M.filter (fun m => epsOf m && inB (5 * ((n : ℚ) / (m : ℚ)))),
          ∀ m2 ∈ M.filter (fun m => epsOf m && inB (5 * ((n : ℚ) / (m : ℚ)))),
          m1 / 5 = m2 / 5 → m1 = m2 := by
        intro m1 hm1 m2 hm2 heq
        have hm1_pos : m1 ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hm1).1).1).1
          omega
        have hm2_pos : m2 ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hm2).1).1).1
          omega
        have h5_1 : 5 ∣ m1 := by
          have := (Finset.mem_filter.mp hm1).2
          simp only [Bool.and_eq_true, epsOf, decide_eq_true_eq] at this
          exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hm1_pos).mpr this.1
        have h5_2 : 5 ∣ m2 := by
          have := (Finset.mem_filter.mp hm2).2
          simp only [Bool.and_eq_true, epsOf, decide_eq_true_eq] at this
          exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hm2_pos).mpr this.1
        rw [← Nat.mul_div_cancel' h5_1, ← Nat.mul_div_cancel' h5_2, heq]
      have h_map : ∀ m ∈ M.filter (fun m => epsOf m && inB (5 * ((n : ℚ) / (m : ℚ)))),
          m / 5 ∈ M.filter (fun (m : ℕ) => inB ((n : ℚ) / (m : ℚ))) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmM, hcond⟩
        simp only [Bool.and_eq_true, epsOf, decide_eq_true_eq] at hcond
        rcases Finset.mem_filter.mp hmM with ⟨hm_icc, hm_cop⟩
        rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmn⟩
        have h5 : 5 ∣ m :=
          (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (by omega)).mpr hcond.1
        have hm5_pos : 1 ≤ m / 5 := Nat.div_pos (Nat.le_of_dvd hm1 h5) (by norm_num)
        have hm5_le : m / 5 ≤ n := le_trans (Nat.div_le_self m 5) hmn
        have hm5_cop : Nat.Coprime (m / 5) 6 := hm_cop.coprime_dvd_left (Nat.div_dvd_of_dvd h5)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm5_pos, hm5_le⟩, hm5_cop⟩, ?_⟩
        have hu_eq : (n : ℚ) / ((m / 5 : ℕ) : ℚ) = 5 * ((n : ℚ) / (m : ℚ)) := by
          have : ((m / 5 : ℕ) : ℚ) = (m : ℚ) / 5 := by
            have hdiv : 5 * (m / 5) = m := Nat.mul_div_cancel' h5
            have hdiv_q : (5 : ℚ) * ((m / 5 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast hdiv
            linarith
          rw [this]; field_simp
        rw [hu_eq]; exact hcond.2
      have hcard := Finset.card_le_card_of_injOn (· / 5)
        (fun m hm => h_map m hm) (fun m1 hm1 m2 hm2 heq => h_inj m1 hm1 m2 hm2 heq)
      rw [Finset.card_filter, Finset.card_filter] at hcard
      exact hcard
    change M.sum (fun m => R_val ((n : ℚ) / m) - if inB ((n : ℚ) / m) then 1 else 0) ≤
      M.sum (fun m => kEps (epsOf m) ((n : ℚ) / m))
    omega
  have hA_le_n : A.card ≤ n := by
    have hsub : A ⊆ Finset.Icc 1 n :=
      fun x hx => Finset.mem_Icc.mpr (hA_sub (Finset.mem_coe.mpr hx))
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  open scoped Classical in
  exact le_trans hA_card (Nat.le_findGreatest (by omega)
    ⟨(A : Set ℕ), hA_sub, hA_ff, by simp [Set.ncard_coe_finset]⟩)

abbrev QRat := ℤ × ℕ

structure BasePiece where
  l : QRat
  r : QRat
  p : Bool
  a : QRat
  b : QRat
  deriving DecidableEq

structure BaseRow where
  l : QRat
  r : QRat
  p : Bool
  a : QRat
  b : QRat
  mIdx : ℕ
  a2 : ℕ
  j4 : ℕ
  b3 : ℕ
  in4 : Bool
  in3 : Bool
  inB5 : Bool
  b5Case : ℕ
  kb3 : ℕ
  kj4 : ℕ
  idx5 : Option ℕ
  idx7 : Option ℕ
  k : ℕ
  winIdx : ℕ
  failKind : ℕ
  failBranch : ℕ
  deriving DecidableEq

def mergedPieces0 : List BasePiece := [
  ⟨(1, 1), (4, 3), false, (0, 1), (1, 1)⟩,
  ⟨(4, 3), (2, 1), false, (3, 4), (0, 1)⟩,
  ⟨(2, 1), (8, 3), true, (0, 1), (2, 1)⟩,
  ⟨(8, 3), (4, 1), true, (3, 4), (0, 1)⟩,
  ⟨(4, 1), (16, 3), false, (0, 1), (4, 1)⟩,
  ⟨(16, 3), (8, 1), false, (3, 4), (0, 1)⟩,
  ⟨(8, 1), (80, 9), true, (0, 1), (8, 1)⟩,
  ⟨(80, 9), (10, 1), true, (9, 10), (0, 1)⟩,
  ⟨(10, 1), (32, 3), true, (0, 1), (8, 1)⟩,
  ⟨(32, 3), (16, 1), true, (3, 4), (0, 1)⟩,
  ⟨(16, 1), (160, 9), false, (0, 1), (16, 1)⟩,
  ⟨(160, 9), (20, 1), false, (9, 10), (0, 1)⟩,
  ⟨(20, 1), (64, 3), false, (0, 1), (16, 1)⟩,
  ⟨(64, 3), (27, 1), false, (3, 4), (0, 1)⟩,
  ⟨(27, 1), (32, 1), false, (0, 1), (27, 1)⟩,
  ⟨(32, 1), (320, 9), true, (0, 1), (32, 1)⟩,
  ⟨(320, 9), (40, 1), true, (9, 10), (0, 1)⟩,
  ⟨(40, 1), (128, 3), true, (0, 1), (32, 1)⟩,
  ⟨(128, 3), (54, 1), true, (3, 4), (0, 1)⟩,
  ⟨(54, 1), (64, 1), true, (0, 1), (54, 1)⟩,
  ⟨(64, 1), (640, 9), false, (0, 1), (64, 1)⟩,
  ⟨(640, 9), (80, 1), false, (9, 10), (0, 1)⟩,
  ⟨(80, 1), (81, 1), false, (0, 1), (64, 1)⟩,
  ⟨(81, 1), (108, 1), false, (0, 1), (81, 1)⟩,
  ⟨(108, 1), (128, 1), false, (3, 4), (0, 1)⟩,
  ⟨(128, 1), (135, 1), true, (0, 1), (128, 1)⟩,
  ⟨(135, 1), (144, 1), false, (0, 1), (108, 1)⟩,
  ⟨(144, 1), (160, 1), false, (3, 4), (0, 1)⟩,
  ⟨(160, 1), (162, 1), true, (0, 1), (128, 1)⟩,
  ⟨(162, 1), (216, 1), true, (0, 1), (162, 1)⟩,
  ⟨(216, 1), (256, 1), true, (3, 4), (0, 1)⟩,
  ⟨(256, 1), (2560, 9), false, (0, 1), (256, 1)⟩,
  ⟨(2560, 9), (320, 1), false, (9, 10), (0, 1)⟩,
  ⟨(320, 1), (1024, 3), false, (0, 1), (256, 1)⟩,
  ⟨(1024, 3), (378, 1), false, (3, 4), (0, 1)⟩,
  ⟨(378, 1), (432, 1), false, (0, 1), (324, 1)⟩,
  ⟨(432, 1), (512, 1), false, (3, 4), (0, 1)⟩,
  ⟨(512, 1), (5120, 9), true, (0, 1), (512, 1)⟩,
  ⟨(5120, 9), (640, 1), true, (9, 10), (0, 1)⟩,
  ⟨(640, 1), (675, 1), true, (0, 1), (512, 1)⟩,
  ⟨(675, 1), (720, 1), true, (0, 1), (648, 1)⟩,
  ⟨(720, 1), (800, 1), true, (9, 10), (0, 1)⟩,
  ⟨(800, 1), (810, 1), true, (3, 4), (0, 1)⟩,
  ⟨(810, 1), (864, 1), true, (0, 1), (648, 1)⟩,
  ⟨(864, 1), (1024, 1), true, (3, 4), (0, 1)⟩,
  ⟨(1024, 1), (10240, 9), false, (0, 1), (1024, 1)⟩,
  ⟨(10240, 9), (1280, 1), false, (9, 10), (0, 1)⟩,
  ⟨(1280, 1), (4096, 3), false, (0, 1), (1024, 1)⟩,
  ⟨(4096, 3), (2048, 1), false, (3, 4), (0, 1)⟩,
  ⟨(2048, 1), (20480, 9), true, (0, 1), (2048, 1)⟩,
  ⟨(20480, 9), (2560, 1), true, (9, 10), (0, 1)⟩,
  ⟨(2560, 1), (8192, 3), true, (0, 1), (2048, 1)⟩,
  ⟨(8192, 3), (3375, 1), true, (3, 4), (0, 1)⟩,
  ⟨(3375, 1), (3456, 1), true, (0, 1), (2592, 1)⟩,
  ⟨(3456, 1), (4096, 1), true, (3, 4), (0, 1)⟩,
  ⟨(4096, 1), (40960, 9), false, (0, 1), (4096, 1)⟩,
  ⟨(40960, 9), (5120, 1), false, (9, 10), (0, 1)⟩,
  ⟨(5120, 1), (143360, 27), false, (0, 1), (4096, 1)⟩,
  ⟨(143360, 27), (5600, 1), false, (27, 35), (0, 1)⟩,
  ⟨(5600, 1), (6561, 1), false, (3, 4), (0, 1)⟩,
  ⟨(6561, 1), (8192, 1), false, (0, 1), (6561, 1)⟩,
  ⟨(8192, 1), (81920, 9), true, (0, 1), (8192, 1)⟩,
  ⟨(81920, 9), (10240, 1), true, (9, 10), (0, 1)⟩,
  ⟨(10240, 1), (32768, 3), true, (0, 1), (8192, 1)⟩,
  ⟨(32768, 3), (13122, 1), true, (3, 4), (0, 1)⟩,
  ⟨(13122, 1), (16384, 1), true, (0, 1), (13122, 1)⟩,
  ⟨(16384, 1), (163840, 9), false, (0, 1), (16384, 1)⟩,
  ⟨(163840, 9), (19683, 1), false, (9, 10), (0, 1)⟩,
  ⟨(19683, 1), (26244, 1), false, (0, 1), (19683, 1)⟩,
  ⟨(26244, 1), (32768, 1), false, (3, 4), (0, 1)⟩,
  ⟨(32768, 1), (32805, 1), true, (0, 1), (32768, 1)⟩,
  ⟨(32805, 1), (34992, 1), false, (0, 1), (26244, 1)⟩,
  ⟨(34992, 1), (39366, 1), false, (3, 4), (0, 1)⟩,
  ⟨(39366, 1), (52488, 1), true, (0, 1), (39366, 1)⟩,
  ⟨(52488, 1), (65536, 1), true, (3, 4), (0, 1)⟩,
  ⟨(65536, 1), (655360, 9), false, (0, 1), (65536, 1)⟩,
  ⟨(655360, 9), (78732, 1), false, (9, 10), (0, 1)⟩,
  ⟨(78732, 1), (81920, 1), false, (0, 1), (78732, 1)⟩,
  ⟨(81920, 1), (262144, 3), false, (0, 1), (65536, 1)⟩,
  ⟨(262144, 3), (91854, 1), false, (3, 4), (0, 1)⟩,
  ⟨(91854, 1), (104976, 1), false, (0, 1), (78732, 1)⟩,
  ⟨(104976, 1), (131072, 1), false, (3, 4), (0, 1)⟩,
  ⟨(131072, 1), (1310720, 9), true, (0, 1), (131072, 1)⟩,
  ⟨(1310720, 9), (163840, 1), true, (9, 10), (0, 1)⟩,
  ⟨(163840, 1), (164025, 1), true, (0, 1), (131072, 1)⟩,
  ⟨(164025, 1), (174960, 1), true, (0, 1), (157464, 1)⟩,
  ⟨(174960, 1), (196830, 1), true, (9, 10), (0, 1)⟩,
  ⟨(196830, 1), (209952, 1), true, (0, 1), (157464, 1)⟩,
  ⟨(209952, 1), (262144, 1), true, (3, 4), (0, 1)⟩,
  ⟨(262144, 1), (2621440, 9), false, (0, 1), (262144, 1)⟩,
  ⟨(2621440, 9), (327680, 1), false, (9, 10), (0, 1)⟩,
  ⟨(327680, 1), (1048576, 3), false, (0, 1), (262144, 1)⟩,
  ⟨(1048576, 3), (393660, 1), false, (3, 4), (0, 1)⟩,
  ⟨(393660, 1), (409600, 1), false, (0, 1), (314928, 1)⟩,
  ⟨(409600, 1), (524288, 1), false, (3, 4), (0, 1)⟩,
  ⟨(524288, 1), (5242880, 9), true, (0, 1), (524288, 1)⟩,
  ⟨(5242880, 9), (655360, 1), true, (9, 10), (0, 1)⟩,
  ⟨(655360, 1), (2097152, 3), true, (0, 1), (524288, 1)⟩,
  ⟨(2097152, 3), (820125, 1), true, (3, 4), (0, 1)⟩,
  ⟨(820125, 1), (839808, 1), true, (0, 1), (629856, 1)⟩,
  ⟨(839808, 1), (1048576, 1), true, (3, 4), (0, 1)⟩,
  ⟨(1048576, 1), (10485760, 9), false, (0, 1), (1048576, 1)⟩,
  ⟨(10485760, 9), (1310720, 1), false, (9, 10), (0, 1)⟩,
  ⟨(1310720, 1), (36700160, 27), false, (0, 1), (1048576, 1)⟩,
  ⟨(36700160, 27), (1377810, 1), false, (27, 35), (0, 1)⟩,
  ⟨(1377810, 1), (4194304, 3), false, (0, 1), (1048576, 1)⟩,
  ⟨(4194304, 3), (1594323, 1), false, (3, 4), (0, 1)⟩,
  ⟨(1594323, 1), (1647086, 1), false, (0, 1), (1594323, 1)⟩,
]

def mergedPieces1 : List BasePiece := [
  ⟨(1, 1), (4, 3), false, (0, 1), (1, 1)⟩,
  ⟨(4, 3), (2, 1), false, (3, 4), (0, 1)⟩,
  ⟨(2, 1), (8, 3), true, (0, 1), (2, 1)⟩,
  ⟨(8, 3), (4, 1), true, (3, 4), (0, 1)⟩,
  ⟨(4, 1), (16, 3), false, (0, 1), (4, 1)⟩,
  ⟨(16, 3), (8, 1), false, (3, 4), (0, 1)⟩,
  ⟨(8, 1), (80, 9), true, (0, 1), (8, 1)⟩,
  ⟨(80, 9), (10, 1), true, (9, 10), (0, 1)⟩,
  ⟨(10, 1), (32, 3), true, (0, 1), (8, 1)⟩,
  ⟨(32, 3), (16, 1), true, (3, 4), (0, 1)⟩,
  ⟨(16, 1), (160, 9), false, (0, 1), (16, 1)⟩,
  ⟨(160, 9), (20, 1), false, (9, 10), (0, 1)⟩,
  ⟨(20, 1), (64, 3), false, (0, 1), (16, 1)⟩,
  ⟨(64, 3), (27, 1), false, (3, 4), (0, 1)⟩,
  ⟨(27, 1), (32, 1), false, (0, 1), (27, 1)⟩,
  ⟨(32, 1), (320, 9), true, (0, 1), (32, 1)⟩,
  ⟨(320, 9), (40, 1), true, (9, 10), (0, 1)⟩,
  ⟨(40, 1), (128, 3), true, (0, 1), (32, 1)⟩,
  ⟨(128, 3), (64, 1), true, (3, 4), (0, 1)⟩,
  ⟨(64, 1), (640, 9), false, (0, 1), (64, 1)⟩,
  ⟨(640, 9), (80, 1), false, (9, 10), (0, 1)⟩,
  ⟨(80, 1), (81, 1), false, (0, 1), (64, 1)⟩,
  ⟨(81, 1), (108, 1), false, (0, 1), (81, 1)⟩,
  ⟨(108, 1), (128, 1), false, (3, 4), (0, 1)⟩,
  ⟨(128, 1), (135, 1), true, (0, 1), (128, 1)⟩,
  ⟨(135, 1), (144, 1), false, (0, 1), (108, 1)⟩,
  ⟨(144, 1), (160, 1), false, (3, 4), (0, 1)⟩,
  ⟨(160, 1), (162, 1), true, (0, 1), (128, 1)⟩,
  ⟨(162, 1), (216, 1), true, (0, 1), (162, 1)⟩,
  ⟨(216, 1), (256, 1), true, (3, 4), (0, 1)⟩,
  ⟨(256, 1), (2560, 9), false, (0, 1), (256, 1)⟩,
  ⟨(2560, 9), (320, 1), false, (9, 10), (0, 1)⟩,
  ⟨(320, 1), (1024, 3), false, (0, 1), (256, 1)⟩,
  ⟨(1024, 3), (405, 1), false, (3, 4), (0, 1)⟩,
  ⟨(405, 1), (432, 1), false, (0, 1), (324, 1)⟩,
  ⟨(432, 1), (512, 1), false, (3, 4), (0, 1)⟩,
  ⟨(512, 1), (5120, 9), true, (0, 1), (512, 1)⟩,
  ⟨(5120, 9), (640, 1), true, (9, 10), (0, 1)⟩,
  ⟨(640, 1), (675, 1), true, (0, 1), (512, 1)⟩,
  ⟨(675, 1), (720, 1), true, (0, 1), (648, 1)⟩,
  ⟨(720, 1), (800, 1), true, (9, 10), (0, 1)⟩,
  ⟨(800, 1), (810, 1), true, (3, 4), (0, 1)⟩,
  ⟨(810, 1), (864, 1), true, (0, 1), (648, 1)⟩,
  ⟨(864, 1), (1024, 1), true, (3, 4), (0, 1)⟩,
  ⟨(1024, 1), (10240, 9), false, (0, 1), (1024, 1)⟩,
  ⟨(10240, 9), (1280, 1), false, (9, 10), (0, 1)⟩,
  ⟨(1280, 1), (4096, 3), false, (0, 1), (1024, 1)⟩,
  ⟨(4096, 3), (2048, 1), false, (3, 4), (0, 1)⟩,
  ⟨(2048, 1), (20480, 9), true, (0, 1), (2048, 1)⟩,
  ⟨(20480, 9), (2560, 1), true, (9, 10), (0, 1)⟩,
  ⟨(2560, 1), (8192, 3), true, (0, 1), (2048, 1)⟩,
  ⟨(8192, 3), (3375, 1), true, (3, 4), (0, 1)⟩,
  ⟨(3375, 1), (3456, 1), true, (0, 1), (2592, 1)⟩,
  ⟨(3456, 1), (4096, 1), true, (3, 4), (0, 1)⟩,
  ⟨(4096, 1), (40960, 9), false, (0, 1), (4096, 1)⟩,
  ⟨(40960, 9), (5120, 1), false, (9, 10), (0, 1)⟩,
  ⟨(5120, 1), (143360, 27), false, (0, 1), (4096, 1)⟩,
  ⟨(143360, 27), (5600, 1), false, (27, 35), (0, 1)⟩,
  ⟨(5600, 1), (6561, 1), false, (3, 4), (0, 1)⟩,
  ⟨(6561, 1), (8192, 1), false, (0, 1), (6561, 1)⟩,
  ⟨(8192, 1), (81920, 9), true, (0, 1), (8192, 1)⟩,
  ⟨(81920, 9), (10240, 1), true, (9, 10), (0, 1)⟩,
  ⟨(10240, 1), (32768, 3), true, (0, 1), (8192, 1)⟩,
  ⟨(32768, 3), (78732, 5), true, (3, 4), (0, 1)⟩,
  ⟨(78732, 5), (16384, 1), true, (0, 1), (13122, 1)⟩,
  ⟨(16384, 1), (163840, 9), false, (0, 1), (16384, 1)⟩,
  ⟨(163840, 9), (19683, 1), false, (9, 10), (0, 1)⟩,
  ⟨(19683, 1), (26244, 1), false, (0, 1), (19683, 1)⟩,
  ⟨(26244, 1), (32768, 1), false, (3, 4), (0, 1)⟩,
  ⟨(32768, 1), (32805, 1), true, (0, 1), (32768, 1)⟩,
  ⟨(32805, 1), (34992, 1), false, (0, 1), (26244, 1)⟩,
  ⟨(34992, 1), (39366, 1), false, (3, 4), (0, 1)⟩,
  ⟨(39366, 1), (52488, 1), true, (0, 1), (39366, 1)⟩,
  ⟨(52488, 1), (65536, 1), true, (3, 4), (0, 1)⟩,
  ⟨(65536, 1), (655360, 9), false, (0, 1), (65536, 1)⟩,
  ⟨(655360, 9), (78732, 1), false, (9, 10), (0, 1)⟩,
  ⟨(78732, 1), (81920, 1), false, (0, 1), (78732, 1)⟩,
  ⟨(81920, 1), (262144, 3), false, (0, 1), (65536, 1)⟩,
  ⟨(262144, 3), (98415, 1), false, (3, 4), (0, 1)⟩,
  ⟨(98415, 1), (104976, 1), false, (0, 1), (78732, 1)⟩,
  ⟨(104976, 1), (131072, 1), false, (3, 4), (0, 1)⟩,
  ⟨(131072, 1), (1310720, 9), true, (0, 1), (131072, 1)⟩,
  ⟨(1310720, 9), (163840, 1), true, (9, 10), (0, 1)⟩,
  ⟨(163840, 1), (164025, 1), true, (0, 1), (131072, 1)⟩,
  ⟨(164025, 1), (174960, 1), true, (0, 1), (157464, 1)⟩,
  ⟨(174960, 1), (196830, 1), true, (9, 10), (0, 1)⟩,
  ⟨(196830, 1), (209952, 1), true, (0, 1), (157464, 1)⟩,
  ⟨(209952, 1), (262144, 1), true, (3, 4), (0, 1)⟩,
  ⟨(262144, 1), (2621440, 9), false, (0, 1), (262144, 1)⟩,
  ⟨(2621440, 9), (327680, 1), false, (9, 10), (0, 1)⟩,
  ⟨(327680, 1), (1048576, 3), false, (0, 1), (262144, 1)⟩,
  ⟨(1048576, 3), (393660, 1), false, (3, 4), (0, 1)⟩,
  ⟨(393660, 1), (409600, 1), false, (0, 1), (314928, 1)⟩,
  ⟨(409600, 1), (524288, 1), false, (3, 4), (0, 1)⟩,
  ⟨(524288, 1), (5242880, 9), true, (0, 1), (524288, 1)⟩,
  ⟨(5242880, 9), (655360, 1), true, (9, 10), (0, 1)⟩,
  ⟨(655360, 1), (2097152, 3), true, (0, 1), (524288, 1)⟩,
  ⟨(2097152, 3), (820125, 1), true, (3, 4), (0, 1)⟩,
  ⟨(820125, 1), (839808, 1), true, (0, 1), (629856, 1)⟩,
  ⟨(839808, 1), (1048576, 1), true, (3, 4), (0, 1)⟩,
  ⟨(1048576, 1), (10485760, 9), false, (0, 1), (1048576, 1)⟩,
  ⟨(10485760, 9), (1310720, 1), false, (9, 10), (0, 1)⟩,
  ⟨(1310720, 1), (36700160, 27), false, (0, 1), (1048576, 1)⟩,
  ⟨(36700160, 27), (1377810, 1), false, (27, 35), (0, 1)⟩,
  ⟨(1377810, 1), (4194304, 3), false, (0, 1), (1048576, 1)⟩,
  ⟨(4194304, 3), (1594323, 1), false, (3, 4), (0, 1)⟩,
  ⟨(1594323, 1), (1647086, 1), false, (0, 1), (1594323, 1)⟩,
]

def baseRows0 : List BaseRow := [
  ⟨(1, 1), (4, 3), false, (0, 1), (1, 1),
   0, 0, 0, 0, false, false, false, 0, 0, 0,
   none, none, 1, 1, 0, 0⟩,
  ⟨(4, 3), (2, 1), false, (3, 4), (0, 1),
   1, 0, 0, 0, false, false, false, 0, 0, 0,
   none, none, 1, 0, 0, 0⟩,
  ⟨(2, 1), (12, 5), true, (0, 1), (2, 1),
   2, 1, 0, 0, true, true, false, 3, 0, 1,
   none, none, 2, 1, 0, 0⟩,
  ⟨(12, 5), (8, 3), true, (0, 1), (2, 1),
   2, 1, 0, 0, true, true, false, 2, 0, 1,
   none, none, 2, 1, 0, 0⟩,
  ⟨(8, 3), (3, 1), true, (3, 4), (0, 1),
   3, 1, 0, 0, true, true, false, 2, 0, 1,
   none, none, 2, 0, 0, 0⟩,
  ⟨(3, 1), (16, 5), true, (3, 4), (0, 1),
   3, 1, 0, 1, true, false, false, 2, 0, 1,
   none, none, 2, 0, 0, 0⟩,
  ⟨(16, 5), (4, 1), true, (3, 4), (0, 1),
   3, 1, 0, 1, true, false, false, 2, 0, 2,
   none, none, 2, 0, 0, 0⟩,
  ⟨(4, 1), (5, 1), false, (0, 1), (4, 1),
   4, 2, 1, 1, false, false, false, 2, 0, 2,
   none, none, 3, 1, 0, 0⟩,
  ⟨(5, 1), (16, 3), false, (0, 1), (4, 1),
   4, 2, 1, 1, false, false, false, 2, 0, 2,
   some 0, none, 3, 1, 0, 0⟩,
  ⟨(16, 3), (6, 1), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, false, false, 2, 0, 2,
   some 0, none, 3, 0, 0, 0⟩,
  ⟨(6, 1), (20, 3), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 3, 1, 2,
   some 0, none, 3, 0, 0, 0⟩,
  ⟨(20, 3), (7, 1), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 3, 1, 2,
   some 1, none, 3, 0, 0, 0⟩,
  ⟨(7, 1), (36, 5), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 3, 1, 2,
   some 1, some 0, 3, 0, 0, 0⟩,
  ⟨(36, 5), (8, 1), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 2, 1, 2,
   some 1, some 0, 3, 0, 0, 0⟩,
  ⟨(8, 1), (80, 9), true, (0, 1), (8, 1),
   6, 3, 1, 1, true, true, false, 2, 1, 2,
   some 1, some 0, 4, 1, 0, 0⟩,
  ⟨(80, 9), (9, 1), true, (9, 10), (0, 1),
   7, 3, 1, 1, true, true, false, 2, 1, 2,
   some 1, some 0, 4, 2, 0, 0⟩,
  ⟨(9, 1), (28, 3), true, (9, 10), (0, 1),
   7, 3, 1, 2, true, false, false, 2, 1, 2,
   some 1, some 0, 4, 2, 0, 0⟩,
  ⟨(28, 3), (10, 1), true, (9, 10), (0, 1),
   7, 3, 1, 2, true, false, false, 2, 1, 2,
   some 1, some 1, 4, 2, 0, 0⟩,
  ⟨(10, 1), (32, 3), true, (0, 1), (8, 1),
   8, 3, 1, 2, true, false, false, 2, 1, 2,
   some 2, some 1, 4, 1, 0, 0⟩,
  ⟨(32, 3), (64, 5), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 2,
   some 2, some 1, 4, 0, 0, 0⟩,
  ⟨(64, 5), (40, 3), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 3,
   some 2, some 1, 4, 0, 0, 0⟩,
  ⟨(40, 3), (14, 1), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 3,
   some 3, some 1, 4, 0, 0, 0⟩,
  ⟨(14, 1), (16, 1), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 3,
   some 3, some 2, 4, 0, 0, 0⟩,
  ⟨(16, 1), (160, 9), false, (0, 1), (16, 1),
   10, 4, 2, 2, false, false, false, 2, 1, 3,
   some 3, some 2, 5, 1, 0, 0⟩,
  ⟨(160, 9), (18, 1), false, (9, 10), (0, 1),
   11, 4, 2, 2, false, false, false, 2, 1, 3,
   some 3, some 2, 5, 2, 0, 0⟩,
  ⟨(18, 1), (56, 3), false, (9, 10), (0, 1),
   11, 4, 2, 2, false, true, false, 3, 2, 3,
   some 3, some 2, 5, 2, 0, 0⟩,
  ⟨(56, 3), (20, 1), false, (9, 10), (0, 1),
   11, 4, 2, 2, false, true, false, 3, 2, 3,
   some 3, some 3, 5, 2, 0, 0⟩,
  ⟨(20, 1), (64, 3), false, (0, 1), (16, 1),
   12, 4, 2, 2, false, true, false, 3, 2, 3,
   some 4, some 3, 5, 1, 0, 0⟩,
  ⟨(64, 3), (108, 5), false, (3, 4), (0, 1),
   13, 4, 2, 2, false, true, false, 3, 2, 3,
   some 4, some 3, 5, 0, 0, 0⟩,
  ⟨(108, 5), (80, 3), false, (3, 4), (0, 1),
   13, 4, 2, 2, false, true, false, 2, 2, 3,
   some 4, some 3, 5, 0, 0, 0⟩,
  ⟨(80, 3), (27, 1), false, (3, 4), (0, 1),
   13, 4, 2, 2, false, true, false, 2, 2, 3,
   some 5, some 3, 5, 0, 0, 0⟩,
  ⟨(27, 1), (28, 1), false, (0, 1), (27, 1),
   14, 4, 2, 3, false, false, false, 2, 2, 3,
   some 5, some 3, 6, 1, 0, 0⟩,
  ⟨(28, 1), (32, 1), false, (0, 1), (27, 1),
   14, 4, 2, 3, false, false, false, 2, 2, 3,
   some 5, some 4, 6, 1, 0, 0⟩,
  ⟨(32, 1), (320, 9), true, (0, 1), (32, 1),
   15, 5, 2, 3, true, false, false, 2, 2, 3,
   some 5, some 4, 6, 1, 0, 0⟩,
  ⟨(320, 9), (112, 3), true, (9, 10), (0, 1),
   16, 5, 2, 3, true, false, false, 2, 2, 3,
   some 5, some 4, 6, 2, 0, 0⟩,
  ⟨(112, 3), (40, 1), true, (9, 10), (0, 1),
   16, 5, 2, 3, true, false, false, 2, 2, 3,
   some 5, some 5, 6, 2, 0, 0⟩,
  ⟨(40, 1), (128, 3), true, (0, 1), (32, 1),
   17, 5, 2, 3, true, false, false, 2, 2, 3,
   some 6, some 5, 6, 1, 0, 0⟩,
  ⟨(128, 3), (400, 9), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 3,
   some 6, some 5, 6, 0, 0, 0⟩,
  ⟨(400, 9), (50, 1), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 3,
   some 7, some 5, 6, 0, 0, 0⟩,
  ⟨(50, 1), (256, 5), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 3,
   some 8, some 5, 6, 0, 0, 0⟩,
  ⟨(256, 5), (160, 3), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 4,
   some 8, some 5, 6, 0, 0, 0⟩,
  ⟨(160, 3), (54, 1), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 4,
   some 9, some 5, 6, 0, 0, 0⟩,
  ⟨(54, 1), (56, 1), true, (0, 1), (54, 1),
   19, 5, 2, 3, true, true, true, 1, 3, 4,
   some 9, some 5, 7, 1, 0, 0⟩,
  ⟨(56, 1), (560, 9), true, (0, 1), (54, 1),
   19, 5, 2, 3, true, true, true, 1, 3, 4,
   some 9, some 6, 7, 1, 0, 0⟩,
  ⟨(560, 9), (64, 1), true, (0, 1), (54, 1),
   19, 5, 2, 3, true, true, true, 1, 3, 4,
   some 9, some 7, 7, 1, 0, 0⟩,
  ⟨(64, 1), (324, 5), false, (0, 1), (64, 1),
   20, 6, 3, 3, false, true, false, 3, 3, 4,
   some 9, some 7, 7, 1, 0, 0⟩,
  ⟨(324, 5), (70, 1), false, (0, 1), (64, 1),
   20, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 7, 7, 1, 0, 0⟩,
  ⟨(70, 1), (640, 9), false, (0, 1), (64, 1),
   20, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 8, 7, 1, 0, 0⟩,
  ⟨(640, 9), (224, 3), false, (9, 10), (0, 1),
   21, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 8, 7, 2, 0, 0⟩,
  ⟨(224, 3), (80, 1), false, (9, 10), (0, 1),
   21, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 9, 7, 2, 0, 0⟩,
  ⟨(80, 1), (81, 1), false, (0, 1), (64, 1),
   22, 6, 3, 3, false, true, false, 2, 3, 4,
   some 10, some 9, 7, 1, 0, 0⟩,
  ⟨(81, 1), (800, 9), false, (0, 1), (81, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 10, some 9, 8, 1, 0, 0⟩,
  ⟨(800, 9), (100, 1), false, (0, 1), (81, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 11, some 9, 8, 1, 0, 0⟩,
  ⟨(100, 1), (320, 3), false, (0, 1), (81, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 12, some 9, 8, 1, 0, 0⟩,
  ⟨(320, 3), (108, 1), false, (0, 1), (81, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 9, 8, 1, 0, 0⟩,
  ⟨(108, 1), (112, 1), false, (3, 4), (0, 1),
   24, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 9, 8, 0, 0, 0⟩,
  ⟨(112, 1), (1120, 9), false, (3, 4), (0, 1),
   24, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 10, 8, 0, 0, 0⟩,
  ⟨(1120, 9), (128, 1), false, (3, 4), (0, 1),
   24, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 11, 8, 0, 0, 0⟩,
  ⟨(128, 1), (135, 1), true, (0, 1), (128, 1),
   25, 7, 3, 4, true, false, false, 2, 3, 4,
   some 13, some 11, 8, 1, 0, 0⟩,
  ⟨(135, 1), (140, 1), false, (0, 1), (108, 1),
   26, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 11, 8, 2, 2, 2⟩,
  ⟨(140, 1), (144, 1), false, (0, 1), (108, 1),
   26, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 12, 8, 2, 2, 2⟩,
  ⟨(144, 1), (448, 3), false, (3, 4), (0, 1),
   27, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 12, 8, 0, 2, 2⟩,
  ⟨(448, 3), (160, 1), false, (3, 4), (0, 1),
   27, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 13, 8, 0, 2, 2⟩,
  ⟨(160, 1), (162, 1), true, (0, 1), (128, 1),
   28, 7, 3, 4, true, false, false, 2, 3, 4,
   some 15, some 13, 8, 1, 0, 0⟩,
  ⟨(162, 1), (1600, 9), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 3, 4, 4,
   some 15, some 13, 9, 1, 0, 0⟩,
  ⟨(1600, 9), (189, 1), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 3, 4, 4,
   some 16, some 13, 9, 1, 0, 0⟩,
  ⟨(189, 1), (972, 5), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 3, 4, 4,
   some 16, some 14, 9, 1, 0, 0⟩,
  ⟨(972, 5), (200, 1), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 2, 4, 4,
   some 16, some 14, 9, 1, 0, 0⟩,
  ⟨(200, 1), (1024, 5), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 2, 4, 4,
   some 17, some 14, 9, 1, 0, 0⟩,
  ⟨(1024, 5), (640, 3), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 2, 4, 5,
   some 17, some 14, 9, 1, 0, 0⟩,
  ⟨(640, 3), (216, 1), true, (0, 1), (162, 1),
   29, 7, 3, 4, true, true, false, 2, 4, 5,
   some 18, some 14, 9, 1, 0, 0⟩,
  ⟨(216, 1), (224, 1), true, (3, 4), (0, 1),
   30, 7, 3, 4, true, true, false, 2, 4, 5,
   some 18, some 14, 9, 0, 0, 0⟩,
  ⟨(224, 1), (243, 1), true, (3, 4), (0, 1),
   30, 7, 3, 4, true, true, false, 2, 4, 5,
   some 18, some 15, 9, 0, 0, 0⟩,
  ⟨(243, 1), (2240, 9), true, (3, 4), (0, 1),
   30, 7, 3, 5, true, false, false, 2, 4, 5,
   some 18, some 15, 9, 0, 0, 0⟩,
  ⟨(2240, 9), (256, 1), true, (3, 4), (0, 1),
   30, 7, 3, 5, true, false, false, 2, 4, 5,
   some 18, some 16, 9, 0, 0, 0⟩,
  ⟨(256, 1), (280, 1), false, (0, 1), (256, 1),
   31, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 16, 10, 1, 0, 0⟩,
  ⟨(280, 1), (2560, 9), false, (0, 1), (256, 1),
   31, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 17, 10, 1, 0, 0⟩,
  ⟨(2560, 9), (896, 3), false, (9, 10), (0, 1),
   32, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 17, 10, 2, 0, 0⟩,
  ⟨(896, 3), (320, 1), false, (9, 10), (0, 1),
   32, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 18, 10, 2, 0, 0⟩,
  ⟨(320, 1), (1024, 3), false, (0, 1), (256, 1),
   33, 8, 4, 5, false, false, false, 2, 4, 5,
   some 19, some 18, 10, 1, 0, 0⟩,
  ⟨(1024, 3), (3200, 9), false, (3, 4), (0, 1),
   34, 8, 4, 5, false, false, false, 2, 4, 5,
   some 19, some 18, 10, 0, 0, 0⟩,
  ⟨(3200, 9), (378, 1), false, (3, 4), (0, 1),
   34, 8, 4, 5, false, false, false, 2, 4, 5,
   some 20, some 18, 10, 0, 0, 0⟩,
  ⟨(378, 1), (400, 1), false, (0, 1), (324, 1),
   35, 8, 4, 5, false, false, false, 2, 4, 5,
   some 20, some 19, 10, 3, 0, 0⟩,
  ⟨(400, 1), (405, 1), false, (0, 1), (324, 1),
   35, 8, 4, 5, false, false, false, 2, 4, 5,
   some 21, some 19, 10, 3, 0, 0⟩,
  ⟨(405, 1), (432, 1), false, (0, 1), (324, 1),
   35, 8, 4, 5, false, false, false, 2, 4, 5,
   some 22, some 19, 10, 2, 0, 0⟩,
  ⟨(432, 1), (448, 1), false, (3, 4), (0, 1),
   36, 8, 4, 5, false, false, false, 2, 4, 5,
   some 22, some 19, 10, 0, 0, 0⟩,
  ⟨(448, 1), (486, 1), false, (3, 4), (0, 1),
   36, 8, 4, 5, false, false, false, 2, 4, 5,
   some 22, some 20, 10, 0, 0, 0⟩,
  ⟨(486, 1), (4480, 9), false, (3, 4), (0, 1),
   36, 8, 4, 5, false, true, false, 3, 5, 5,
   some 22, some 20, 10, 0, 0, 0⟩,
  ⟨(4480, 9), (512, 1), false, (3, 4), (0, 1),
   36, 8, 4, 5, false, true, false, 3, 5, 5,
   some 22, some 21, 10, 0, 0, 0⟩,
  ⟨(512, 1), (540, 1), true, (0, 1), (512, 1),
   37, 9, 4, 5, true, true, false, 3, 5, 5,
   some 22, some 21, 11, 1, 0, 0⟩,
  ⟨(540, 1), (560, 1), true, (0, 1), (512, 1),
   37, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 21, 11, 1, 0, 0⟩,
  ⟨(560, 1), (567, 1), true, (0, 1), (512, 1),
   37, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 22, 11, 1, 0, 0⟩,
  ⟨(567, 1), (5120, 9), true, (0, 1), (512, 1),
   37, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 23, 11, 1, 0, 0⟩,
  ⟨(5120, 9), (2916, 5), true, (9, 10), (0, 1),
   38, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 23, 11, 2, 0, 0⟩,
  ⟨(2916, 5), (640, 1), true, (9, 10), (0, 1),
   38, 9, 4, 5, true, true, false, 2, 5, 5,
   some 23, some 23, 11, 2, 0, 0⟩,
  ⟨(640, 1), (675, 1), true, (0, 1), (512, 1),
   39, 9, 4, 5, true, true, false, 2, 5, 5,
   some 24, some 23, 11, 1, 0, 0⟩,
  ⟨(675, 1), (720, 1), true, (0, 1), (648, 1),
   40, 9, 4, 5, true, true, false, 2, 5, 5,
   some 25, some 23, 11, 2, 0, 0⟩,
  ⟨(720, 1), (729, 1), true, (9, 10), (0, 1),
   41, 9, 4, 5, true, true, false, 2, 5, 5,
   some 26, some 23, 11, 2, 0, 0⟩,
  ⟨(729, 1), (756, 1), true, (9, 10), (0, 1),
   41, 9, 4, 6, true, false, false, 2, 5, 5,
   some 26, some 23, 11, 2, 0, 0⟩,
  ⟨(756, 1), (800, 1), true, (9, 10), (0, 1),
   41, 9, 4, 6, true, false, false, 2, 5, 5,
   some 26, some 24, 11, 2, 0, 0⟩,
  ⟨(800, 1), (810, 1), true, (3, 4), (0, 1),
   42, 9, 4, 6, true, false, false, 2, 5, 5,
   some 27, some 24, 11, 0, 0, 0⟩,
  ⟨(810, 1), (4096, 5), true, (0, 1), (648, 1),
   43, 9, 4, 6, true, false, false, 2, 5, 5,
   some 28, some 24, 11, 2, 0, 0⟩,
  ⟨(4096, 5), (864, 1), true, (0, 1), (648, 1),
   43, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 24, 11, 2, 0, 0⟩,
  ⟨(864, 1), (896, 1), true, (3, 4), (0, 1),
   44, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 24, 11, 0, 0, 0⟩,
  ⟨(896, 1), (945, 1), true, (3, 4), (0, 1),
   44, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 25, 11, 0, 0, 0⟩,
  ⟨(945, 1), (1008, 1), true, (3, 4), (0, 1),
   44, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 26, 11, 0, 0, 0⟩,
  ⟨(1008, 1), (1024, 1), true, (3, 4), (0, 1),
   44, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 27, 11, 0, 0, 0⟩,
  ⟨(1024, 1), (1080, 1), false, (0, 1), (1024, 1),
   45, 10, 5, 6, false, false, false, 2, 5, 6,
   some 28, some 27, 12, 1, 0, 0⟩,
  ⟨(1080, 1), (1120, 1), false, (0, 1), (1024, 1),
   45, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 27, 12, 1, 0, 0⟩,
  ⟨(1120, 1), (1134, 1), false, (0, 1), (1024, 1),
   45, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 28, 12, 1, 0, 0⟩,
  ⟨(1134, 1), (10240, 9), false, (0, 1), (1024, 1),
   45, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 29, 12, 1, 0, 0⟩,
  ⟨(10240, 9), (1280, 1), false, (9, 10), (0, 1),
   46, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 29, 12, 2, 0, 0⟩,
  ⟨(1280, 1), (4096, 3), false, (0, 1), (1024, 1),
   47, 10, 5, 6, false, false, false, 2, 5, 6,
   some 30, some 29, 12, 1, 0, 0⟩,
  ⟨(4096, 3), (12800, 9), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, false, false, 2, 5, 6,
   some 30, some 29, 12, 0, 0, 0⟩,
  ⟨(12800, 9), (1458, 1), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, false, false, 2, 5, 6,
   some 31, some 29, 12, 0, 0, 0⟩,
  ⟨(1458, 1), (1512, 1), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 3, 6, 6,
   some 31, some 29, 12, 0, 0, 0⟩,
  ⟨(1512, 1), (1600, 1), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 3, 6, 6,
   some 31, some 30, 12, 0, 0, 0⟩,
  ⟨(1600, 1), (5120, 3), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 3, 6, 6,
   some 32, some 30, 12, 0, 0, 0⟩,
  ⟨(5120, 3), (8748, 5), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 3, 6, 6,
   some 33, some 30, 12, 0, 0, 0⟩,
  ⟨(8748, 5), (1792, 1), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 2, 6, 6,
   some 33, some 30, 12, 0, 0, 0⟩,
  ⟨(1792, 1), (17920, 9), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 2, 6, 6,
   some 33, some 31, 12, 0, 0, 0⟩,
  ⟨(17920, 9), (2025, 1), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 2, 6, 6,
   some 33, some 32, 12, 0, 0, 0⟩,
  ⟨(2025, 1), (2048, 1), false, (3, 4), (0, 1),
   48, 10, 5, 6, false, true, false, 2, 6, 6,
   some 34, some 32, 12, 0, 0, 0⟩,
  ⟨(2048, 1), (2160, 1), true, (0, 1), (2048, 1),
   49, 11, 5, 6, true, true, false, 2, 6, 6,
   some 34, some 32, 13, 1, 0, 0⟩,
  ⟨(2160, 1), (2187, 1), true, (0, 1), (2048, 1),
   49, 11, 5, 6, true, true, false, 2, 6, 6,
   some 35, some 32, 13, 1, 0, 0⟩,
  ⟨(2187, 1), (2240, 1), true, (0, 1), (2048, 1),
   49, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 32, 13, 1, 0, 0⟩,
  ⟨(2240, 1), (20480, 9), true, (0, 1), (2048, 1),
   49, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 33, 13, 1, 0, 0⟩,
  ⟨(20480, 9), (7168, 3), true, (9, 10), (0, 1),
   50, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 33, 13, 2, 0, 0⟩,
  ⟨(7168, 3), (2560, 1), true, (9, 10), (0, 1),
   50, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 34, 13, 2, 0, 0⟩,
  ⟨(2560, 1), (2646, 1), true, (0, 1), (2048, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 36, some 34, 13, 1, 0, 0⟩,
  ⟨(2646, 1), (8192, 3), true, (0, 1), (2048, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 36, some 35, 13, 1, 0, 0⟩,
  ⟨(8192, 3), (25600, 9), true, (3, 4), (0, 1),
   52, 11, 5, 7, true, false, false, 2, 6, 6,
   some 36, some 35, 13, 0, 0, 0⟩,
  ⟨(25600, 9), (3024, 1), true, (3, 4), (0, 1),
   52, 11, 5, 7, true, false, false, 2, 6, 6,
   some 37, some 35, 13, 0, 0, 0⟩,
  ⟨(3024, 1), (3200, 1), true, (3, 4), (0, 1),
   52, 11, 5, 7, true, false, false, 2, 6, 6,
   some 37, some 36, 13, 0, 0, 0⟩,
  ⟨(3200, 1), (16384, 5), true, (3, 4), (0, 1),
   52, 11, 5, 7, true, false, false, 2, 6, 6,
   some 38, some 36, 13, 0, 0, 0⟩,
  ⟨(16384, 5), (3375, 1), true, (3, 4), (0, 1),
   52, 11, 5, 7, true, false, false, 2, 6, 7,
   some 38, some 36, 13, 0, 0, 0⟩,
  ⟨(3375, 1), (3456, 1), true, (0, 1), (2592, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 39, some 36, 13, 2, 0, 0⟩,
  ⟨(3456, 1), (3584, 1), true, (3, 4), (0, 1),
   54, 11, 5, 7, true, false, false, 2, 6, 7,
   some 39, some 36, 13, 0, 0, 0⟩,
  ⟨(3584, 1), (3600, 1), true, (3, 4), (0, 1),
   54, 11, 5, 7, true, false, false, 2, 6, 7,
   some 39, some 37, 13, 0, 0, 0⟩,
  ⟨(3600, 1), (35840, 9), true, (3, 4), (0, 1),
   54, 11, 5, 7, true, false, false, 2, 6, 7,
   some 40, some 37, 13, 0, 0, 0⟩,
  ⟨(35840, 9), (4000, 1), true, (3, 4), (0, 1),
   54, 11, 5, 7, true, false, false, 2, 6, 7,
   some 40, some 38, 13, 0, 0, 0⟩,
  ⟨(4000, 1), (4050, 1), true, (3, 4), (0, 1),
   54, 11, 5, 7, true, false, false, 2, 6, 7,
   some 41, some 38, 13, 0, 0, 0⟩,
  ⟨(4050, 1), (4096, 1), true, (3, 4), (0, 1),
   54, 11, 5, 7, true, false, false, 2, 6, 7,
   some 42, some 38, 13, 0, 0, 0⟩,
  ⟨(4096, 1), (4320, 1), false, (0, 1), (4096, 1),
   55, 12, 6, 7, false, false, false, 2, 6, 7,
   some 42, some 38, 14, 1, 0, 0⟩,
  ⟨(4320, 1), (4374, 1), false, (0, 1), (4096, 1),
   55, 12, 6, 7, false, false, false, 2, 6, 7,
   some 43, some 38, 14, 1, 0, 0⟩,
  ⟨(4374, 1), (4480, 1), false, (0, 1), (4096, 1),
   55, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 38, 14, 1, 0, 0⟩,
  ⟨(4480, 1), (40960, 9), false, (0, 1), (4096, 1),
   55, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 39, 14, 1, 0, 0⟩,
  ⟨(40960, 9), (4725, 1), false, (9, 10), (0, 1),
   56, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 39, 14, 2, 0, 0⟩,
  ⟨(4725, 1), (5040, 1), false, (9, 10), (0, 1),
   56, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 40, 14, 2, 0, 0⟩,
  ⟨(5040, 1), (5120, 1), false, (9, 10), (0, 1),
   56, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 41, 14, 2, 0, 0⟩,
  ⟨(5120, 1), (26244, 5), false, (0, 1), (4096, 1),
   57, 12, 6, 7, false, true, false, 3, 7, 7,
   some 44, some 41, 14, 1, 0, 0⟩,
  ⟨(26244, 5), (143360, 27), false, (0, 1), (4096, 1),
   57, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 41, 14, 1, 0, 0⟩,
  ⟨(143360, 27), (5600, 1), false, (27, 35), (0, 1),
   58, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 41, 14, 3, 0, 0⟩,
  ⟨(5600, 1), (5670, 1), false, (3, 4), (0, 1),
   59, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 42, 14, 0, 0, 0⟩,
  ⟨(5670, 1), (51200, 9), false, (3, 4), (0, 1),
   59, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 43, 14, 0, 0, 0⟩,
  ⟨(51200, 9), (6048, 1), false, (3, 4), (0, 1),
   59, 12, 6, 7, false, true, false, 2, 7, 7,
   some 45, some 43, 14, 0, 0, 0⟩,
  ⟨(6048, 1), (6400, 1), false, (3, 4), (0, 1),
   59, 12, 6, 7, false, true, false, 2, 7, 7,
   some 45, some 44, 14, 0, 0, 0⟩,
  ⟨(6400, 1), (6561, 1), false, (3, 4), (0, 1),
   59, 12, 6, 7, false, true, false, 2, 7, 7,
   some 46, some 44, 14, 0, 0, 0⟩,
  ⟨(6561, 1), (20480, 3), false, (0, 1), (6561, 1),
   60, 12, 6, 8, false, false, false, 2, 7, 7,
   some 46, some 44, 15, 1, 0, 0⟩,
  ⟨(20480, 3), (7168, 1), false, (0, 1), (6561, 1),
   60, 12, 6, 8, false, false, false, 2, 7, 7,
   some 47, some 44, 15, 1, 0, 0⟩,
  ⟨(7168, 1), (71680, 9), false, (0, 1), (6561, 1),
   60, 12, 6, 8, false, false, false, 2, 7, 7,
   some 47, some 45, 15, 1, 0, 0⟩,
  ⟨(71680, 9), (8192, 1), false, (0, 1), (6561, 1),
   60, 12, 6, 8, false, false, false, 2, 7, 7,
   some 47, some 46, 15, 1, 0, 0⟩,
  ⟨(8192, 1), (8960, 1), true, (0, 1), (8192, 1),
   61, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 46, 15, 1, 0, 0⟩,
  ⟨(8960, 1), (81920, 9), true, (0, 1), (8192, 1),
   61, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 47, 15, 1, 0, 0⟩,
  ⟨(81920, 9), (28672, 3), true, (9, 10), (0, 1),
   62, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 47, 15, 2, 0, 0⟩,
  ⟨(28672, 3), (10240, 1), true, (9, 10), (0, 1),
   62, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 48, 15, 2, 0, 0⟩,
  ⟨(10240, 1), (32768, 3), true, (0, 1), (8192, 1),
   63, 13, 6, 8, true, false, false, 2, 7, 7,
   some 48, some 48, 15, 1, 0, 0⟩,
  ⟨(32768, 3), (102400, 9), true, (3, 4), (0, 1),
   64, 13, 6, 8, true, false, false, 2, 7, 7,
   some 48, some 48, 15, 0, 0, 0⟩,
  ⟨(102400, 9), (12800, 1), true, (3, 4), (0, 1),
   64, 13, 6, 8, true, false, false, 2, 7, 7,
   some 49, some 48, 15, 0, 0, 0⟩,
  ⟨(12800, 1), (65536, 5), true, (3, 4), (0, 1),
   64, 13, 6, 8, true, false, false, 2, 7, 7,
   some 50, some 48, 15, 0, 0, 0⟩,
  ⟨(65536, 5), (13122, 1), true, (3, 4), (0, 1),
   64, 13, 6, 8, true, false, false, 2, 7, 8,
   some 50, some 48, 15, 0, 0, 0⟩,
  ⟨(13122, 1), (40960, 3), true, (0, 1), (13122, 1),
   65, 13, 6, 8, true, true, true, 1, 8, 8,
   some 50, some 48, 16, 1, 0, 0⟩,
  ⟨(40960, 3), (14336, 1), true, (0, 1), (13122, 1),
   65, 13, 6, 8, true, true, true, 1, 8, 8,
   some 51, some 48, 16, 1, 0, 0⟩,
  ⟨(14336, 1), (78732, 5), true, (0, 1), (13122, 1),
   65, 13, 6, 8, true, true, true, 1, 8, 8,
   some 51, some 49, 16, 1, 0, 0⟩,
  ⟨(78732, 5), (143360, 9), true, (0, 1), (13122, 1),
   65, 13, 6, 8, true, true, false, 2, 8, 8,
   some 51, some 49, 16, 1, 0, 0⟩,
  ⟨(143360, 9), (16384, 1), true, (0, 1), (13122, 1),
   65, 13, 6, 8, true, true, false, 2, 8, 8,
   some 51, some 50, 16, 1, 0, 0⟩,
  ⟨(16384, 1), (16875, 1), false, (0, 1), (16384, 1),
   66, 14, 7, 8, false, true, false, 2, 8, 8,
   some 51, some 50, 16, 1, 0, 0⟩,
  ⟨(16875, 1), (17280, 1), false, (0, 1), (16384, 1),
   66, 14, 7, 8, false, true, false, 2, 8, 8,
   some 52, some 50, 16, 1, 0, 0⟩,
  ⟨(17280, 1), (17920, 1), false, (0, 1), (16384, 1),
   66, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 50, 16, 1, 0, 0⟩,
  ⟨(17920, 1), (163840, 9), false, (0, 1), (16384, 1),
   66, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 51, 16, 1, 0, 0⟩,
  ⟨(163840, 9), (57344, 3), false, (9, 10), (0, 1),
   67, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 51, 16, 2, 0, 0⟩,
  ⟨(57344, 3), (19683, 1), false, (9, 10), (0, 1),
   67, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 52, 16, 2, 0, 0⟩,
  ⟨(19683, 1), (20480, 1), false, (0, 1), (19683, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 53, some 52, 17, 1, 0, 0⟩,
  ⟨(20480, 1), (204800, 9), false, (0, 1), (19683, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 54, some 52, 17, 1, 0, 0⟩,
  ⟨(204800, 9), (23625, 1), false, (0, 1), (19683, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 55, some 52, 17, 1, 0, 0⟩,
  ⟨(23625, 1), (24192, 1), false, (0, 1), (19683, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 55, some 53, 17, 1, 0, 0⟩,
  ⟨(24192, 1), (25600, 1), false, (0, 1), (19683, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 55, some 54, 17, 1, 0, 0⟩,
  ⟨(25600, 1), (26244, 1), false, (0, 1), (19683, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 56, some 54, 17, 1, 0, 0⟩,
  ⟨(26244, 1), (716800, 27), false, (3, 4), (0, 1),
   69, 14, 7, 9, false, false, false, 2, 8, 8,
   some 56, some 54, 17, 0, 0, 0⟩,
  ⟨(716800, 27), (28000, 1), false, (3, 4), (0, 1),
   69, 14, 7, 9, false, false, false, 2, 8, 8,
   some 57, some 54, 17, 0, 0, 0⟩,
  ⟨(28000, 1), (28672, 1), false, (3, 4), (0, 1),
   69, 14, 7, 9, false, false, false, 2, 8, 8,
   some 58, some 54, 17, 0, 0, 0⟩,
  ⟨(28672, 1), (286720, 9), false, (3, 4), (0, 1),
   69, 14, 7, 9, false, false, false, 2, 8, 8,
   some 58, some 55, 17, 0, 0, 0⟩,
  ⟨(286720, 9), (32768, 1), false, (3, 4), (0, 1),
   69, 14, 7, 9, false, false, false, 2, 8, 8,
   some 58, some 56, 17, 0, 0, 0⟩,
  ⟨(32768, 1), (32805, 1), true, (0, 1), (32768, 1),
   70, 15, 7, 9, true, false, false, 2, 8, 8,
   some 58, some 56, 17, 1, 0, 0⟩,
  ⟨(32805, 1), (34992, 1), false, (0, 1), (26244, 1),
   71, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 56, 17, 2, 2, 2⟩,
  ⟨(34992, 1), (35840, 1), false, (3, 4), (0, 1),
   72, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 56, 17, 0, 2, 2⟩,
  ⟨(35840, 1), (1003520, 27), false, (3, 4), (0, 1),
   72, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 57, 17, 0, 2, 2⟩,
  ⟨(1003520, 27), (39200, 1), false, (3, 4), (0, 1),
   72, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 58, 17, 0, 2, 2⟩,
  ⟨(39200, 1), (39366, 1), false, (3, 4), (0, 1),
   72, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 59, 17, 0, 2, 2⟩,
  ⟨(39366, 1), (40960, 1), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 3, 9, 8,
   some 59, some 59, 18, 1, 0, 0⟩,
  ⟨(40960, 1), (409600, 9), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 3, 9, 8,
   some 60, some 59, 18, 1, 0, 0⟩,
  ⟨(409600, 9), (45927, 1), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 3, 9, 8,
   some 61, some 59, 18, 1, 0, 0⟩,
  ⟨(45927, 1), (236196, 5), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 3, 9, 8,
   some 61, some 60, 18, 1, 0, 0⟩,
  ⟨(236196, 5), (51200, 1), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 2, 9, 8,
   some 61, some 60, 18, 1, 0, 0⟩,
  ⟨(51200, 1), (262144, 5), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 2, 9, 8,
   some 62, some 60, 18, 1, 0, 0⟩,
  ⟨(262144, 5), (52488, 1), true, (0, 1), (39366, 1),
   73, 15, 7, 9, true, true, false, 2, 9, 9,
   some 62, some 60, 18, 1, 0, 0⟩,
  ⟨(52488, 1), (163840, 3), true, (3, 4), (0, 1),
   74, 15, 7, 9, true, true, false, 2, 9, 9,
   some 62, some 60, 18, 0, 0, 0⟩,
  ⟨(163840, 3), (57344, 1), true, (3, 4), (0, 1),
   74, 15, 7, 9, true, true, false, 2, 9, 9,
   some 63, some 60, 18, 0, 0, 0⟩,
  ⟨(57344, 1), (59049, 1), true, (3, 4), (0, 1),
   74, 15, 7, 9, true, true, false, 2, 9, 9,
   some 63, some 61, 18, 0, 0, 0⟩,
  ⟨(59049, 1), (573440, 9), true, (3, 4), (0, 1),
   74, 15, 7, 10, true, false, false, 2, 9, 9,
   some 63, some 61, 18, 0, 0, 0⟩,
  ⟨(573440, 9), (65536, 1), true, (3, 4), (0, 1),
   74, 15, 7, 10, true, false, false, 2, 9, 9,
   some 63, some 62, 18, 0, 0, 0⟩,
  ⟨(65536, 1), (71680, 1), false, (0, 1), (65536, 1),
   75, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 62, 19, 1, 0, 0⟩,
  ⟨(71680, 1), (655360, 9), false, (0, 1), (65536, 1),
   75, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 63, 19, 1, 0, 0⟩,
  ⟨(655360, 9), (229376, 3), false, (9, 10), (0, 1),
   76, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 63, 19, 2, 0, 0⟩,
  ⟨(229376, 3), (78732, 1), false, (9, 10), (0, 1),
   76, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 64, 19, 2, 0, 0⟩,
  ⟨(78732, 1), (81920, 1), false, (0, 1), (78732, 1),
   77, 16, 8, 10, false, false, false, 2, 9, 9,
   some 64, some 64, 19, 2, 0, 0⟩,
  ⟨(81920, 1), (262144, 3), false, (0, 1), (65536, 1),
   78, 16, 8, 10, false, false, false, 2, 9, 9,
   some 65, some 64, 19, 1, 0, 0⟩,
  ⟨(262144, 3), (819200, 9), false, (3, 4), (0, 1),
   79, 16, 8, 10, false, false, false, 2, 9, 9,
   some 65, some 64, 19, 0, 0, 0⟩,
  ⟨(819200, 9), (91854, 1), false, (3, 4), (0, 1),
   79, 16, 8, 10, false, false, false, 2, 9, 9,
   some 66, some 64, 19, 0, 0, 0⟩,
  ⟨(91854, 1), (98415, 1), false, (0, 1), (78732, 1),
   80, 16, 8, 10, false, false, false, 2, 9, 9,
   some 66, some 65, 19, 3, 0, 0⟩,
  ⟨(98415, 1), (104976, 1), false, (0, 1), (78732, 1),
   80, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 65, 19, 2, 0, 0⟩,
  ⟨(104976, 1), (114688, 1), false, (3, 4), (0, 1),
   81, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 65, 19, 0, 0, 0⟩,
  ⟨(114688, 1), (118098, 1), false, (3, 4), (0, 1),
   81, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 66, 19, 0, 0, 0⟩,
  ⟨(118098, 1), (1146880, 9), false, (3, 4), (0, 1),
   81, 16, 8, 10, false, true, false, 3, 10, 9,
   some 67, some 66, 19, 0, 0, 0⟩,
  ⟨(1146880, 9), (131072, 1), false, (3, 4), (0, 1),
   81, 16, 8, 10, false, true, false, 3, 10, 9,
   some 67, some 67, 19, 0, 0, 0⟩,
  ⟨(131072, 1), (131220, 1), true, (0, 1), (131072, 1),
   82, 17, 8, 10, true, true, false, 3, 10, 9,
   some 67, some 67, 20, 1, 0, 0⟩,
  ⟨(131220, 1), (137781, 1), true, (0, 1), (131072, 1),
   82, 17, 8, 10, true, true, false, 3, 10, 9,
   some 68, some 67, 20, 1, 0, 0⟩,
  ⟨(137781, 1), (708588, 5), true, (0, 1), (131072, 1),
   82, 17, 8, 10, true, true, false, 3, 10, 9,
   some 68, some 68, 20, 1, 0, 0⟩,
  ⟨(708588, 5), (1310720, 9), true, (0, 1), (131072, 1),
   82, 17, 8, 10, true, true, false, 2, 10, 9,
   some 68, some 68, 20, 1, 0, 0⟩,
  ⟨(1310720, 9), (163840, 1), true, (9, 10), (0, 1),
   83, 17, 8, 10, true, true, false, 2, 10, 9,
   some 68, some 68, 20, 2, 0, 0⟩,
  ⟨(163840, 1), (164025, 1), true, (0, 1), (131072, 1),
   84, 17, 8, 10, true, true, false, 2, 10, 9,
   some 69, some 68, 20, 1, 0, 0⟩,
  ⟨(164025, 1), (174960, 1), true, (0, 1), (157464, 1),
   85, 17, 8, 10, true, true, false, 2, 10, 9,
   some 70, some 68, 20, 2, 0, 0⟩,
  ⟨(174960, 1), (177147, 1), true, (9, 10), (0, 1),
   86, 17, 8, 10, true, true, false, 2, 10, 9,
   some 71, some 68, 20, 2, 0, 0⟩,
  ⟨(177147, 1), (183708, 1), true, (9, 10), (0, 1),
   86, 17, 8, 11, true, false, false, 2, 10, 9,
   some 71, some 68, 20, 2, 0, 0⟩,
  ⟨(183708, 1), (196830, 1), true, (9, 10), (0, 1),
   86, 17, 8, 11, true, false, false, 2, 10, 9,
   some 71, some 69, 20, 2, 0, 0⟩,
  ⟨(196830, 1), (1048576, 5), true, (0, 1), (157464, 1),
   87, 17, 8, 11, true, false, false, 2, 10, 9,
   some 72, some 69, 20, 2, 0, 0⟩,
  ⟨(1048576, 5), (209952, 1), true, (0, 1), (157464, 1),
   87, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 69, 20, 2, 0, 0⟩,
  ⟨(209952, 1), (229376, 1), true, (3, 4), (0, 1),
   88, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 69, 20, 0, 0, 0⟩,
  ⟨(229376, 1), (229635, 1), true, (3, 4), (0, 1),
   88, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 70, 20, 0, 0, 0⟩,
  ⟨(229635, 1), (244944, 1), true, (3, 4), (0, 1),
   88, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 71, 20, 0, 0, 0⟩,
  ⟨(244944, 1), (262144, 1), true, (3, 4), (0, 1),
   88, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 72, 20, 0, 0, 0⟩,
  ⟨(262144, 1), (262440, 1), false, (0, 1), (262144, 1),
   89, 18, 9, 11, false, false, false, 2, 10, 10,
   some 72, some 72, 21, 1, 0, 0⟩,
  ⟨(262440, 1), (275562, 1), false, (0, 1), (262144, 1),
   89, 18, 9, 11, false, false, false, 2, 10, 10,
   some 73, some 72, 21, 1, 0, 0⟩,
  ⟨(275562, 1), (2621440, 9), false, (0, 1), (262144, 1),
   89, 18, 9, 11, false, false, false, 2, 10, 10,
   some 73, some 73, 21, 1, 0, 0⟩,
  ⟨(2621440, 9), (327680, 1), false, (9, 10), (0, 1),
   90, 18, 9, 11, false, false, false, 2, 10, 10,
   some 73, some 73, 21, 2, 0, 0⟩,
  ⟨(327680, 1), (1048576, 3), false, (0, 1), (262144, 1),
   91, 18, 9, 11, false, false, false, 2, 10, 10,
   some 74, some 73, 21, 1, 0, 0⟩,
  ⟨(1048576, 3), (354294, 1), false, (3, 4), (0, 1),
   92, 18, 9, 11, false, false, false, 2, 10, 10,
   some 74, some 73, 21, 0, 0, 0⟩,
  ⟨(354294, 1), (3276800, 9), false, (3, 4), (0, 1),
   92, 18, 9, 11, false, true, false, 3, 11, 10,
   some 74, some 73, 21, 0, 0, 0⟩,
  ⟨(3276800, 9), (367416, 1), false, (3, 4), (0, 1),
   92, 18, 9, 11, false, true, false, 3, 11, 10,
   some 75, some 73, 21, 0, 0, 0⟩,
  ⟨(367416, 1), (393660, 1), false, (3, 4), (0, 1),
   92, 18, 9, 11, false, true, false, 3, 11, 10,
   some 75, some 74, 21, 0, 0, 0⟩,
  ⟨(393660, 1), (409600, 1), false, (0, 1), (314928, 1),
   93, 18, 9, 11, false, true, false, 3, 11, 10,
   some 76, some 74, 21, 2, 0, 0⟩,
  ⟨(409600, 1), (2125764, 5), false, (3, 4), (0, 1),
   94, 18, 9, 11, false, true, false, 3, 11, 10,
   some 77, some 74, 21, 0, 0, 0⟩,
  ⟨(2125764, 5), (1310720, 3), false, (3, 4), (0, 1),
   94, 18, 9, 11, false, true, false, 2, 11, 10,
   some 77, some 74, 21, 0, 0, 0⟩,
  ⟨(1310720, 3), (458752, 1), false, (3, 4), (0, 1),
   94, 18, 9, 11, false, true, false, 2, 11, 10,
   some 78, some 74, 21, 0, 0, 0⟩,
  ⟨(458752, 1), (492075, 1), false, (3, 4), (0, 1),
   94, 18, 9, 11, false, true, false, 2, 11, 10,
   some 78, some 75, 21, 0, 0, 0⟩,
  ⟨(492075, 1), (4587520, 9), false, (3, 4), (0, 1),
   94, 18, 9, 11, false, true, false, 2, 11, 10,
   some 79, some 75, 21, 0, 0, 0⟩,
  ⟨(4587520, 9), (524288, 1), false, (3, 4), (0, 1),
   94, 18, 9, 11, false, true, false, 2, 11, 10,
   some 79, some 76, 21, 0, 0, 0⟩,
  ⟨(524288, 1), (524880, 1), true, (0, 1), (524288, 1),
   95, 19, 9, 11, true, true, false, 2, 11, 10,
   some 79, some 76, 22, 1, 0, 0⟩,
  ⟨(524880, 1), (531441, 1), true, (0, 1), (524288, 1),
   95, 19, 9, 11, true, true, false, 2, 11, 10,
   some 80, some 76, 22, 1, 0, 0⟩,
  ⟨(531441, 1), (551124, 1), true, (0, 1), (524288, 1),
   95, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 76, 22, 1, 0, 0⟩,
  ⟨(551124, 1), (573440, 1), true, (0, 1), (524288, 1),
   95, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 77, 22, 1, 0, 0⟩,
  ⟨(573440, 1), (5242880, 9), true, (0, 1), (524288, 1),
   95, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 78, 22, 1, 0, 0⟩,
  ⟨(5242880, 9), (1835008, 3), true, (9, 10), (0, 1),
   96, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 78, 22, 2, 0, 0⟩,
  ⟨(1835008, 3), (642978, 1), true, (9, 10), (0, 1),
   96, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 79, 22, 2, 0, 0⟩,
  ⟨(642978, 1), (655360, 1), true, (9, 10), (0, 1),
   96, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 80, 22, 2, 0, 0⟩,
  ⟨(655360, 1), (2097152, 3), true, (0, 1), (524288, 1),
   97, 19, 9, 12, true, false, false, 2, 11, 10,
   some 81, some 80, 22, 1, 0, 0⟩,
  ⟨(2097152, 3), (6553600, 9), true, (3, 4), (0, 1),
   98, 19, 9, 12, true, false, false, 2, 11, 10,
   some 81, some 80, 22, 0, 0, 0⟩,
  ⟨(6553600, 9), (734832, 1), true, (3, 4), (0, 1),
   98, 19, 9, 12, true, false, false, 2, 11, 10,
   some 82, some 80, 22, 0, 0, 0⟩,
  ⟨(734832, 1), (819200, 1), true, (3, 4), (0, 1),
   98, 19, 9, 12, true, false, false, 2, 11, 10,
   some 82, some 81, 22, 0, 0, 0⟩,
  ⟨(819200, 1), (820125, 1), true, (3, 4), (0, 1),
   98, 19, 9, 12, true, false, false, 2, 11, 10,
   some 83, some 81, 22, 0, 0, 0⟩,
  ⟨(820125, 1), (4194304, 5), true, (0, 1), (629856, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 10,
   some 84, some 81, 22, 2, 0, 0⟩,
  ⟨(4194304, 5), (839808, 1), true, (0, 1), (629856, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 11,
   some 84, some 81, 22, 2, 0, 0⟩,
  ⟨(839808, 1), (874800, 1), true, (3, 4), (0, 1),
   100, 19, 9, 12, true, false, false, 2, 11, 11,
   some 84, some 81, 22, 0, 0, 0⟩,
  ⟨(874800, 1), (917504, 1), true, (3, 4), (0, 1),
   100, 19, 9, 12, true, false, false, 2, 11, 11,
   some 85, some 81, 22, 0, 0, 0⟩,
  ⟨(917504, 1), (984150, 1), true, (3, 4), (0, 1),
   100, 19, 9, 12, true, false, false, 2, 11, 11,
   some 85, some 82, 22, 0, 0, 0⟩,
  ⟨(984150, 1), (9175040, 9), true, (3, 4), (0, 1),
   100, 19, 9, 12, true, false, false, 2, 11, 11,
   some 86, some 82, 22, 0, 0, 0⟩,
  ⟨(9175040, 9), (1048576, 1), true, (3, 4), (0, 1),
   100, 19, 9, 12, true, false, false, 2, 11, 11,
   some 86, some 83, 22, 0, 0, 0⟩,
  ⟨(1048576, 1), (1049760, 1), false, (0, 1), (1048576, 1),
   101, 20, 10, 12, false, false, false, 2, 11, 11,
   some 86, some 83, 23, 1, 0, 0⟩,
  ⟨(1049760, 1), (1062882, 1), false, (0, 1), (1048576, 1),
   101, 20, 10, 12, false, false, false, 2, 11, 11,
   some 87, some 83, 23, 1, 0, 0⟩,
  ⟨(1062882, 1), (1146880, 1), false, (0, 1), (1048576, 1),
   101, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 83, 23, 1, 0, 0⟩,
  ⟨(1146880, 1), (1148175, 1), false, (0, 1), (1048576, 1),
   101, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 84, 23, 1, 0, 0⟩,
  ⟨(1148175, 1), (10485760, 9), false, (0, 1), (1048576, 1),
   101, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 85, 23, 1, 0, 0⟩,
  ⟨(10485760, 9), (1224720, 1), false, (9, 10), (0, 1),
   102, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 85, 23, 2, 0, 0⟩,
  ⟨(1224720, 1), (6377292, 5), false, (9, 10), (0, 1),
   102, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 86, 23, 2, 0, 0⟩,
  ⟨(6377292, 5), (1310720, 1), false, (9, 10), (0, 1),
   102, 20, 10, 12, false, true, false, 2, 12, 11,
   some 87, some 86, 23, 2, 0, 0⟩,
  ⟨(1310720, 1), (36700160, 27), false, (0, 1), (1048576, 1),
   103, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 86, 23, 1, 0, 0⟩,
  ⟨(36700160, 27), (1377810, 1), false, (27, 35), (0, 1),
   104, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 86, 23, 3, 0, 0⟩,
  ⟨(1377810, 1), (4194304, 3), false, (0, 1), (1048576, 1),
   105, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 87, 23, 1, 0, 0⟩,
  ⟨(4194304, 3), (13107200, 9), false, (3, 4), (0, 1),
   106, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 87, 23, 0, 0, 0⟩,
  ⟨(13107200, 9), (1469664, 1), false, (3, 4), (0, 1),
   106, 20, 10, 12, false, true, false, 2, 12, 11,
   some 89, some 87, 23, 0, 0, 0⟩,
  ⟨(1469664, 1), (1594323, 1), false, (3, 4), (0, 1),
   106, 20, 10, 12, false, true, false, 2, 12, 11,
   some 89, some 88, 23, 0, 0, 0⟩,
  ⟨(1594323, 1), (1638400, 1), false, (0, 1), (1594323, 1),
   107, 20, 10, 13, false, false, false, 2, 12, 11,
   some 89, some 88, 24, 1, 0, 0⟩,
  ⟨(1638400, 1), (1647086, 1), false, (0, 1), (1594323, 1),
   107, 20, 10, 13, false, false, false, 2, 12, 11,
   some 90, some 88, 24, 1, 0, 0⟩,
]

def baseRows1 : List BaseRow := [
  ⟨(1, 1), (4, 3), false, (0, 1), (1, 1),
   0, 0, 0, 0, false, false, false, 0, 0, 0,
   none, none, 1, 1, 0, 0⟩,
  ⟨(4, 3), (2, 1), false, (3, 4), (0, 1),
   1, 0, 0, 0, false, false, false, 0, 0, 0,
   none, none, 1, 0, 0, 0⟩,
  ⟨(2, 1), (12, 5), true, (0, 1), (2, 1),
   2, 1, 0, 0, true, true, false, 3, 0, 1,
   none, none, 2, 1, 0, 0⟩,
  ⟨(12, 5), (8, 3), true, (0, 1), (2, 1),
   2, 1, 0, 0, true, true, false, 2, 0, 1,
   none, none, 2, 1, 0, 0⟩,
  ⟨(8, 3), (3, 1), true, (3, 4), (0, 1),
   3, 1, 0, 0, true, true, false, 2, 0, 1,
   none, none, 2, 0, 0, 0⟩,
  ⟨(3, 1), (16, 5), true, (3, 4), (0, 1),
   3, 1, 0, 1, true, false, false, 2, 0, 1,
   none, none, 2, 0, 0, 0⟩,
  ⟨(16, 5), (4, 1), true, (3, 4), (0, 1),
   3, 1, 0, 1, true, false, false, 2, 0, 2,
   none, none, 2, 0, 0, 0⟩,
  ⟨(4, 1), (5, 1), false, (0, 1), (4, 1),
   4, 2, 1, 1, false, false, false, 2, 0, 2,
   none, none, 3, 1, 0, 0⟩,
  ⟨(5, 1), (16, 3), false, (0, 1), (4, 1),
   4, 2, 1, 1, false, false, false, 2, 0, 2,
   some 0, none, 3, 1, 0, 0⟩,
  ⟨(16, 3), (6, 1), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, false, false, 2, 0, 2,
   some 0, none, 3, 0, 0, 0⟩,
  ⟨(6, 1), (20, 3), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 3, 1, 2,
   some 0, none, 3, 0, 0, 0⟩,
  ⟨(20, 3), (7, 1), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 3, 1, 2,
   some 1, none, 3, 0, 0, 0⟩,
  ⟨(7, 1), (36, 5), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 3, 1, 2,
   some 1, some 0, 3, 0, 0, 0⟩,
  ⟨(36, 5), (8, 1), false, (3, 4), (0, 1),
   5, 2, 1, 1, false, true, false, 2, 1, 2,
   some 1, some 0, 3, 0, 0, 0⟩,
  ⟨(8, 1), (80, 9), true, (0, 1), (8, 1),
   6, 3, 1, 1, true, true, false, 2, 1, 2,
   some 1, some 0, 4, 1, 0, 0⟩,
  ⟨(80, 9), (9, 1), true, (9, 10), (0, 1),
   7, 3, 1, 1, true, true, false, 2, 1, 2,
   some 1, some 0, 4, 2, 0, 0⟩,
  ⟨(9, 1), (28, 3), true, (9, 10), (0, 1),
   7, 3, 1, 2, true, false, false, 2, 1, 2,
   some 1, some 0, 4, 2, 0, 0⟩,
  ⟨(28, 3), (10, 1), true, (9, 10), (0, 1),
   7, 3, 1, 2, true, false, false, 2, 1, 2,
   some 1, some 1, 4, 2, 0, 0⟩,
  ⟨(10, 1), (32, 3), true, (0, 1), (8, 1),
   8, 3, 1, 2, true, false, false, 2, 1, 2,
   some 2, some 1, 4, 1, 0, 0⟩,
  ⟨(32, 3), (64, 5), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 2,
   some 2, some 1, 4, 0, 0, 0⟩,
  ⟨(64, 5), (40, 3), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 3,
   some 2, some 1, 4, 0, 0, 0⟩,
  ⟨(40, 3), (14, 1), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 3,
   some 3, some 1, 4, 0, 0, 0⟩,
  ⟨(14, 1), (16, 1), true, (3, 4), (0, 1),
   9, 3, 1, 2, true, false, false, 2, 1, 3,
   some 3, some 2, 4, 0, 0, 0⟩,
  ⟨(16, 1), (160, 9), false, (0, 1), (16, 1),
   10, 4, 2, 2, false, false, false, 2, 1, 3,
   some 3, some 2, 5, 1, 0, 0⟩,
  ⟨(160, 9), (18, 1), false, (9, 10), (0, 1),
   11, 4, 2, 2, false, false, false, 2, 1, 3,
   some 3, some 2, 5, 2, 0, 0⟩,
  ⟨(18, 1), (56, 3), false, (9, 10), (0, 1),
   11, 4, 2, 2, false, true, false, 3, 2, 3,
   some 3, some 2, 5, 2, 0, 0⟩,
  ⟨(56, 3), (20, 1), false, (9, 10), (0, 1),
   11, 4, 2, 2, false, true, false, 3, 2, 3,
   some 3, some 3, 5, 2, 0, 0⟩,
  ⟨(20, 1), (64, 3), false, (0, 1), (16, 1),
   12, 4, 2, 2, false, true, false, 3, 2, 3,
   some 4, some 3, 5, 1, 0, 0⟩,
  ⟨(64, 3), (108, 5), false, (3, 4), (0, 1),
   13, 4, 2, 2, false, true, false, 3, 2, 3,
   some 4, some 3, 5, 0, 0, 0⟩,
  ⟨(108, 5), (80, 3), false, (3, 4), (0, 1),
   13, 4, 2, 2, false, true, false, 2, 2, 3,
   some 4, some 3, 5, 0, 0, 0⟩,
  ⟨(80, 3), (27, 1), false, (3, 4), (0, 1),
   13, 4, 2, 2, false, true, false, 2, 2, 3,
   some 5, some 3, 5, 0, 0, 0⟩,
  ⟨(27, 1), (28, 1), false, (0, 1), (27, 1),
   14, 4, 2, 3, false, false, false, 2, 2, 3,
   some 5, some 3, 6, 1, 0, 0⟩,
  ⟨(28, 1), (32, 1), false, (0, 1), (27, 1),
   14, 4, 2, 3, false, false, false, 2, 2, 3,
   some 5, some 4, 6, 1, 0, 0⟩,
  ⟨(32, 1), (320, 9), true, (0, 1), (32, 1),
   15, 5, 2, 3, true, false, false, 2, 2, 3,
   some 5, some 4, 6, 1, 0, 0⟩,
  ⟨(320, 9), (112, 3), true, (9, 10), (0, 1),
   16, 5, 2, 3, true, false, false, 2, 2, 3,
   some 5, some 4, 6, 2, 0, 0⟩,
  ⟨(112, 3), (40, 1), true, (9, 10), (0, 1),
   16, 5, 2, 3, true, false, false, 2, 2, 3,
   some 5, some 5, 6, 2, 0, 0⟩,
  ⟨(40, 1), (128, 3), true, (0, 1), (32, 1),
   17, 5, 2, 3, true, false, false, 2, 2, 3,
   some 6, some 5, 6, 1, 0, 0⟩,
  ⟨(128, 3), (400, 9), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 3,
   some 6, some 5, 6, 0, 0, 0⟩,
  ⟨(400, 9), (50, 1), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 3,
   some 7, some 5, 6, 0, 0, 0⟩,
  ⟨(50, 1), (256, 5), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 3,
   some 8, some 5, 6, 0, 0, 0⟩,
  ⟨(256, 5), (160, 3), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 4,
   some 8, some 5, 6, 0, 0, 0⟩,
  ⟨(160, 3), (54, 1), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, false, false, 2, 2, 4,
   some 9, some 5, 6, 0, 0, 0⟩,
  ⟨(54, 1), (56, 1), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, true, true, 1, 3, 4,
   some 9, some 5, 6, 0, 0, 0⟩,
  ⟨(56, 1), (560, 9), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, true, true, 1, 3, 4,
   some 9, some 6, 6, 0, 0, 0⟩,
  ⟨(560, 9), (64, 1), true, (3, 4), (0, 1),
   18, 5, 2, 3, true, true, true, 1, 3, 4,
   some 9, some 7, 6, 0, 0, 0⟩,
  ⟨(64, 1), (324, 5), false, (0, 1), (64, 1),
   19, 6, 3, 3, false, true, false, 3, 3, 4,
   some 9, some 7, 7, 1, 0, 0⟩,
  ⟨(324, 5), (70, 1), false, (0, 1), (64, 1),
   19, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 7, 7, 1, 0, 0⟩,
  ⟨(70, 1), (640, 9), false, (0, 1), (64, 1),
   19, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 8, 7, 1, 0, 0⟩,
  ⟨(640, 9), (224, 3), false, (9, 10), (0, 1),
   20, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 8, 7, 2, 0, 0⟩,
  ⟨(224, 3), (80, 1), false, (9, 10), (0, 1),
   20, 6, 3, 3, false, true, false, 2, 3, 4,
   some 9, some 9, 7, 2, 0, 0⟩,
  ⟨(80, 1), (81, 1), false, (0, 1), (64, 1),
   21, 6, 3, 3, false, true, false, 2, 3, 4,
   some 10, some 9, 7, 1, 0, 0⟩,
  ⟨(81, 1), (800, 9), false, (0, 1), (81, 1),
   22, 6, 3, 4, false, false, false, 2, 3, 4,
   some 10, some 9, 8, 1, 0, 0⟩,
  ⟨(800, 9), (100, 1), false, (0, 1), (81, 1),
   22, 6, 3, 4, false, false, false, 2, 3, 4,
   some 11, some 9, 8, 1, 0, 0⟩,
  ⟨(100, 1), (320, 3), false, (0, 1), (81, 1),
   22, 6, 3, 4, false, false, false, 2, 3, 4,
   some 12, some 9, 8, 1, 0, 0⟩,
  ⟨(320, 3), (108, 1), false, (0, 1), (81, 1),
   22, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 9, 8, 1, 0, 0⟩,
  ⟨(108, 1), (112, 1), false, (3, 4), (0, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 9, 8, 0, 0, 0⟩,
  ⟨(112, 1), (1120, 9), false, (3, 4), (0, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 10, 8, 0, 0, 0⟩,
  ⟨(1120, 9), (128, 1), false, (3, 4), (0, 1),
   23, 6, 3, 4, false, false, false, 2, 3, 4,
   some 13, some 11, 8, 0, 0, 0⟩,
  ⟨(128, 1), (135, 1), true, (0, 1), (128, 1),
   24, 7, 3, 4, true, false, false, 2, 3, 4,
   some 13, some 11, 8, 1, 0, 0⟩,
  ⟨(135, 1), (140, 1), false, (0, 1), (108, 1),
   25, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 11, 8, 2, 2, 2⟩,
  ⟨(140, 1), (144, 1), false, (0, 1), (108, 1),
   25, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 12, 8, 2, 2, 2⟩,
  ⟨(144, 1), (448, 3), false, (3, 4), (0, 1),
   26, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 12, 8, 0, 2, 2⟩,
  ⟨(448, 3), (160, 1), false, (3, 4), (0, 1),
   26, 7, 3, 4, true, false, false, 2, 3, 4,
   some 14, some 13, 8, 0, 2, 2⟩,
  ⟨(160, 1), (162, 1), true, (0, 1), (128, 1),
   27, 7, 3, 4, true, false, false, 2, 3, 4,
   some 15, some 13, 8, 1, 0, 0⟩,
  ⟨(162, 1), (1600, 9), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 3, 4, 4,
   some 15, some 13, 9, 1, 0, 0⟩,
  ⟨(1600, 9), (189, 1), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 3, 4, 4,
   some 16, some 13, 9, 1, 0, 0⟩,
  ⟨(189, 1), (972, 5), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 3, 4, 4,
   some 16, some 14, 9, 1, 0, 0⟩,
  ⟨(972, 5), (200, 1), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 2, 4, 4,
   some 16, some 14, 9, 1, 0, 0⟩,
  ⟨(200, 1), (1024, 5), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 2, 4, 4,
   some 17, some 14, 9, 1, 0, 0⟩,
  ⟨(1024, 5), (640, 3), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 2, 4, 5,
   some 17, some 14, 9, 1, 0, 0⟩,
  ⟨(640, 3), (216, 1), true, (0, 1), (162, 1),
   28, 7, 3, 4, true, true, false, 2, 4, 5,
   some 18, some 14, 9, 1, 0, 0⟩,
  ⟨(216, 1), (224, 1), true, (3, 4), (0, 1),
   29, 7, 3, 4, true, true, false, 2, 4, 5,
   some 18, some 14, 9, 0, 0, 0⟩,
  ⟨(224, 1), (243, 1), true, (3, 4), (0, 1),
   29, 7, 3, 4, true, true, false, 2, 4, 5,
   some 18, some 15, 9, 0, 0, 0⟩,
  ⟨(243, 1), (2240, 9), true, (3, 4), (0, 1),
   29, 7, 3, 5, true, false, false, 2, 4, 5,
   some 18, some 15, 9, 0, 0, 0⟩,
  ⟨(2240, 9), (256, 1), true, (3, 4), (0, 1),
   29, 7, 3, 5, true, false, false, 2, 4, 5,
   some 18, some 16, 9, 0, 0, 0⟩,
  ⟨(256, 1), (280, 1), false, (0, 1), (256, 1),
   30, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 16, 10, 1, 0, 0⟩,
  ⟨(280, 1), (2560, 9), false, (0, 1), (256, 1),
   30, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 17, 10, 1, 0, 0⟩,
  ⟨(2560, 9), (896, 3), false, (9, 10), (0, 1),
   31, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 17, 10, 2, 0, 0⟩,
  ⟨(896, 3), (320, 1), false, (9, 10), (0, 1),
   31, 8, 4, 5, false, false, false, 2, 4, 5,
   some 18, some 18, 10, 2, 0, 0⟩,
  ⟨(320, 1), (1024, 3), false, (0, 1), (256, 1),
   32, 8, 4, 5, false, false, false, 2, 4, 5,
   some 19, some 18, 10, 1, 0, 0⟩,
  ⟨(1024, 3), (3200, 9), false, (3, 4), (0, 1),
   33, 8, 4, 5, false, false, false, 2, 4, 5,
   some 19, some 18, 10, 0, 0, 0⟩,
  ⟨(3200, 9), (400, 1), false, (3, 4), (0, 1),
   33, 8, 4, 5, false, false, false, 2, 4, 5,
   some 20, some 18, 10, 0, 0, 0⟩,
  ⟨(400, 1), (405, 1), false, (3, 4), (0, 1),
   33, 8, 4, 5, false, false, false, 2, 4, 5,
   some 21, some 18, 10, 0, 0, 0⟩,
  ⟨(405, 1), (432, 1), false, (0, 1), (324, 1),
   34, 8, 4, 5, false, false, false, 2, 4, 5,
   some 22, some 18, 10, 2, 0, 0⟩,
  ⟨(432, 1), (448, 1), false, (3, 4), (0, 1),
   35, 8, 4, 5, false, false, false, 2, 4, 5,
   some 22, some 18, 10, 0, 0, 0⟩,
  ⟨(448, 1), (486, 1), false, (3, 4), (0, 1),
   35, 8, 4, 5, false, false, false, 2, 4, 5,
   some 22, some 19, 10, 0, 0, 0⟩,
  ⟨(486, 1), (4480, 9), false, (3, 4), (0, 1),
   35, 8, 4, 5, false, true, false, 3, 5, 5,
   some 22, some 19, 10, 0, 0, 0⟩,
  ⟨(4480, 9), (512, 1), false, (3, 4), (0, 1),
   35, 8, 4, 5, false, true, false, 3, 5, 5,
   some 22, some 20, 10, 0, 0, 0⟩,
  ⟨(512, 1), (540, 1), true, (0, 1), (512, 1),
   36, 9, 4, 5, true, true, false, 3, 5, 5,
   some 22, some 20, 11, 1, 0, 0⟩,
  ⟨(540, 1), (560, 1), true, (0, 1), (512, 1),
   36, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 20, 11, 1, 0, 0⟩,
  ⟨(560, 1), (567, 1), true, (0, 1), (512, 1),
   36, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 21, 11, 1, 0, 0⟩,
  ⟨(567, 1), (5120, 9), true, (0, 1), (512, 1),
   36, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 22, 11, 1, 0, 0⟩,
  ⟨(5120, 9), (2916, 5), true, (9, 10), (0, 1),
   37, 9, 4, 5, true, true, false, 3, 5, 5,
   some 23, some 22, 11, 2, 0, 0⟩,
  ⟨(2916, 5), (640, 1), true, (9, 10), (0, 1),
   37, 9, 4, 5, true, true, false, 2, 5, 5,
   some 23, some 22, 11, 2, 0, 0⟩,
  ⟨(640, 1), (675, 1), true, (0, 1), (512, 1),
   38, 9, 4, 5, true, true, false, 2, 5, 5,
   some 24, some 22, 11, 1, 0, 0⟩,
  ⟨(675, 1), (720, 1), true, (0, 1), (648, 1),
   39, 9, 4, 5, true, true, false, 2, 5, 5,
   some 25, some 22, 11, 2, 0, 0⟩,
  ⟨(720, 1), (729, 1), true, (9, 10), (0, 1),
   40, 9, 4, 5, true, true, false, 2, 5, 5,
   some 26, some 22, 11, 2, 0, 0⟩,
  ⟨(729, 1), (756, 1), true, (9, 10), (0, 1),
   40, 9, 4, 6, true, false, false, 2, 5, 5,
   some 26, some 22, 11, 2, 0, 0⟩,
  ⟨(756, 1), (800, 1), true, (9, 10), (0, 1),
   40, 9, 4, 6, true, false, false, 2, 5, 5,
   some 26, some 23, 11, 2, 0, 0⟩,
  ⟨(800, 1), (810, 1), true, (3, 4), (0, 1),
   41, 9, 4, 6, true, false, false, 2, 5, 5,
   some 27, some 23, 11, 0, 0, 0⟩,
  ⟨(810, 1), (4096, 5), true, (0, 1), (648, 1),
   42, 9, 4, 6, true, false, false, 2, 5, 5,
   some 28, some 23, 11, 2, 0, 0⟩,
  ⟨(4096, 5), (864, 1), true, (0, 1), (648, 1),
   42, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 23, 11, 2, 0, 0⟩,
  ⟨(864, 1), (896, 1), true, (3, 4), (0, 1),
   43, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 23, 11, 0, 0, 0⟩,
  ⟨(896, 1), (945, 1), true, (3, 4), (0, 1),
   43, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 24, 11, 0, 0, 0⟩,
  ⟨(945, 1), (1008, 1), true, (3, 4), (0, 1),
   43, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 25, 11, 0, 0, 0⟩,
  ⟨(1008, 1), (1024, 1), true, (3, 4), (0, 1),
   43, 9, 4, 6, true, false, false, 2, 5, 6,
   some 28, some 26, 11, 0, 0, 0⟩,
  ⟨(1024, 1), (1080, 1), false, (0, 1), (1024, 1),
   44, 10, 5, 6, false, false, false, 2, 5, 6,
   some 28, some 26, 12, 1, 0, 0⟩,
  ⟨(1080, 1), (1120, 1), false, (0, 1), (1024, 1),
   44, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 26, 12, 1, 0, 0⟩,
  ⟨(1120, 1), (1134, 1), false, (0, 1), (1024, 1),
   44, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 27, 12, 1, 0, 0⟩,
  ⟨(1134, 1), (10240, 9), false, (0, 1), (1024, 1),
   44, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 28, 12, 1, 0, 0⟩,
  ⟨(10240, 9), (1280, 1), false, (9, 10), (0, 1),
   45, 10, 5, 6, false, false, false, 2, 5, 6,
   some 29, some 28, 12, 2, 0, 0⟩,
  ⟨(1280, 1), (4096, 3), false, (0, 1), (1024, 1),
   46, 10, 5, 6, false, false, false, 2, 5, 6,
   some 30, some 28, 12, 1, 0, 0⟩,
  ⟨(4096, 3), (12800, 9), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, false, false, 2, 5, 6,
   some 30, some 28, 12, 0, 0, 0⟩,
  ⟨(12800, 9), (1458, 1), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, false, false, 2, 5, 6,
   some 31, some 28, 12, 0, 0, 0⟩,
  ⟨(1458, 1), (1512, 1), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 3, 6, 6,
   some 31, some 28, 12, 0, 0, 0⟩,
  ⟨(1512, 1), (1600, 1), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 3, 6, 6,
   some 31, some 29, 12, 0, 0, 0⟩,
  ⟨(1600, 1), (5120, 3), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 3, 6, 6,
   some 32, some 29, 12, 0, 0, 0⟩,
  ⟨(5120, 3), (8748, 5), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 3, 6, 6,
   some 33, some 29, 12, 0, 0, 0⟩,
  ⟨(8748, 5), (1792, 1), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 2, 6, 6,
   some 33, some 29, 12, 0, 0, 0⟩,
  ⟨(1792, 1), (17920, 9), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 2, 6, 6,
   some 33, some 30, 12, 0, 0, 0⟩,
  ⟨(17920, 9), (2025, 1), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 2, 6, 6,
   some 33, some 31, 12, 0, 0, 0⟩,
  ⟨(2025, 1), (2048, 1), false, (3, 4), (0, 1),
   47, 10, 5, 6, false, true, false, 2, 6, 6,
   some 34, some 31, 12, 0, 0, 0⟩,
  ⟨(2048, 1), (2160, 1), true, (0, 1), (2048, 1),
   48, 11, 5, 6, true, true, false, 2, 6, 6,
   some 34, some 31, 13, 1, 0, 0⟩,
  ⟨(2160, 1), (2187, 1), true, (0, 1), (2048, 1),
   48, 11, 5, 6, true, true, false, 2, 6, 6,
   some 35, some 31, 13, 1, 0, 0⟩,
  ⟨(2187, 1), (2240, 1), true, (0, 1), (2048, 1),
   48, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 31, 13, 1, 0, 0⟩,
  ⟨(2240, 1), (20480, 9), true, (0, 1), (2048, 1),
   48, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 32, 13, 1, 0, 0⟩,
  ⟨(20480, 9), (7168, 3), true, (9, 10), (0, 1),
   49, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 32, 13, 2, 0, 0⟩,
  ⟨(7168, 3), (2560, 1), true, (9, 10), (0, 1),
   49, 11, 5, 7, true, false, false, 2, 6, 6,
   some 35, some 33, 13, 2, 0, 0⟩,
  ⟨(2560, 1), (8192, 3), true, (0, 1), (2048, 1),
   50, 11, 5, 7, true, false, false, 2, 6, 6,
   some 36, some 33, 13, 1, 0, 0⟩,
  ⟨(8192, 3), (2835, 1), true, (3, 4), (0, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 36, some 33, 13, 0, 0, 0⟩,
  ⟨(2835, 1), (25600, 9), true, (3, 4), (0, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 36, some 34, 13, 0, 0, 0⟩,
  ⟨(25600, 9), (3024, 1), true, (3, 4), (0, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 37, some 34, 13, 0, 0, 0⟩,
  ⟨(3024, 1), (3200, 1), true, (3, 4), (0, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 37, some 35, 13, 0, 0, 0⟩,
  ⟨(3200, 1), (16384, 5), true, (3, 4), (0, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 6,
   some 38, some 35, 13, 0, 0, 0⟩,
  ⟨(16384, 5), (3375, 1), true, (3, 4), (0, 1),
   51, 11, 5, 7, true, false, false, 2, 6, 7,
   some 38, some 35, 13, 0, 0, 0⟩,
  ⟨(3375, 1), (3456, 1), true, (0, 1), (2592, 1),
   52, 11, 5, 7, true, false, false, 2, 6, 7,
   some 39, some 35, 13, 2, 0, 0⟩,
  ⟨(3456, 1), (3584, 1), true, (3, 4), (0, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 39, some 35, 13, 0, 0, 0⟩,
  ⟨(3584, 1), (3600, 1), true, (3, 4), (0, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 39, some 36, 13, 0, 0, 0⟩,
  ⟨(3600, 1), (35840, 9), true, (3, 4), (0, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 40, some 36, 13, 0, 0, 0⟩,
  ⟨(35840, 9), (4000, 1), true, (3, 4), (0, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 40, some 37, 13, 0, 0, 0⟩,
  ⟨(4000, 1), (4050, 1), true, (3, 4), (0, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 41, some 37, 13, 0, 0, 0⟩,
  ⟨(4050, 1), (4096, 1), true, (3, 4), (0, 1),
   53, 11, 5, 7, true, false, false, 2, 6, 7,
   some 42, some 37, 13, 0, 0, 0⟩,
  ⟨(4096, 1), (4320, 1), false, (0, 1), (4096, 1),
   54, 12, 6, 7, false, false, false, 2, 6, 7,
   some 42, some 37, 14, 1, 0, 0⟩,
  ⟨(4320, 1), (4374, 1), false, (0, 1), (4096, 1),
   54, 12, 6, 7, false, false, false, 2, 6, 7,
   some 43, some 37, 14, 1, 0, 0⟩,
  ⟨(4374, 1), (4480, 1), false, (0, 1), (4096, 1),
   54, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 37, 14, 1, 0, 0⟩,
  ⟨(4480, 1), (40960, 9), false, (0, 1), (4096, 1),
   54, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 38, 14, 1, 0, 0⟩,
  ⟨(40960, 9), (4725, 1), false, (9, 10), (0, 1),
   55, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 38, 14, 2, 0, 0⟩,
  ⟨(4725, 1), (5040, 1), false, (9, 10), (0, 1),
   55, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 39, 14, 2, 0, 0⟩,
  ⟨(5040, 1), (5120, 1), false, (9, 10), (0, 1),
   55, 12, 6, 7, false, true, false, 3, 7, 7,
   some 43, some 40, 14, 2, 0, 0⟩,
  ⟨(5120, 1), (26244, 5), false, (0, 1), (4096, 1),
   56, 12, 6, 7, false, true, false, 3, 7, 7,
   some 44, some 40, 14, 1, 0, 0⟩,
  ⟨(26244, 5), (143360, 27), false, (0, 1), (4096, 1),
   56, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 40, 14, 1, 0, 0⟩,
  ⟨(143360, 27), (5600, 1), false, (27, 35), (0, 1),
   57, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 40, 14, 3, 0, 0⟩,
  ⟨(5600, 1), (5670, 1), false, (3, 4), (0, 1),
   58, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 41, 14, 0, 0, 0⟩,
  ⟨(5670, 1), (51200, 9), false, (3, 4), (0, 1),
   58, 12, 6, 7, false, true, false, 2, 7, 7,
   some 44, some 42, 14, 0, 0, 0⟩,
  ⟨(51200, 9), (6048, 1), false, (3, 4), (0, 1),
   58, 12, 6, 7, false, true, false, 2, 7, 7,
   some 45, some 42, 14, 0, 0, 0⟩,
  ⟨(6048, 1), (6400, 1), false, (3, 4), (0, 1),
   58, 12, 6, 7, false, true, false, 2, 7, 7,
   some 45, some 43, 14, 0, 0, 0⟩,
  ⟨(6400, 1), (6561, 1), false, (3, 4), (0, 1),
   58, 12, 6, 7, false, true, false, 2, 7, 7,
   some 46, some 43, 14, 0, 0, 0⟩,
  ⟨(6561, 1), (20480, 3), false, (0, 1), (6561, 1),
   59, 12, 6, 8, false, false, false, 2, 7, 7,
   some 46, some 43, 15, 1, 0, 0⟩,
  ⟨(20480, 3), (7168, 1), false, (0, 1), (6561, 1),
   59, 12, 6, 8, false, false, false, 2, 7, 7,
   some 47, some 43, 15, 1, 0, 0⟩,
  ⟨(7168, 1), (71680, 9), false, (0, 1), (6561, 1),
   59, 12, 6, 8, false, false, false, 2, 7, 7,
   some 47, some 44, 15, 1, 0, 0⟩,
  ⟨(71680, 9), (8192, 1), false, (0, 1), (6561, 1),
   59, 12, 6, 8, false, false, false, 2, 7, 7,
   some 47, some 45, 15, 1, 0, 0⟩,
  ⟨(8192, 1), (8960, 1), true, (0, 1), (8192, 1),
   60, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 45, 15, 1, 0, 0⟩,
  ⟨(8960, 1), (81920, 9), true, (0, 1), (8192, 1),
   60, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 46, 15, 1, 0, 0⟩,
  ⟨(81920, 9), (28672, 3), true, (9, 10), (0, 1),
   61, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 46, 15, 2, 0, 0⟩,
  ⟨(28672, 3), (10240, 1), true, (9, 10), (0, 1),
   61, 13, 6, 8, true, false, false, 2, 7, 7,
   some 47, some 47, 15, 2, 0, 0⟩,
  ⟨(10240, 1), (32768, 3), true, (0, 1), (8192, 1),
   62, 13, 6, 8, true, false, false, 2, 7, 7,
   some 48, some 47, 15, 1, 0, 0⟩,
  ⟨(32768, 3), (102400, 9), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, false, false, 2, 7, 7,
   some 48, some 47, 15, 0, 0, 0⟩,
  ⟨(102400, 9), (12800, 1), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, false, false, 2, 7, 7,
   some 49, some 47, 15, 0, 0, 0⟩,
  ⟨(12800, 1), (65536, 5), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, false, false, 2, 7, 7,
   some 50, some 47, 15, 0, 0, 0⟩,
  ⟨(65536, 5), (13122, 1), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, false, false, 2, 7, 8,
   some 50, some 47, 15, 0, 0, 0⟩,
  ⟨(13122, 1), (40960, 3), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, true, true, 1, 8, 8,
   some 50, some 47, 15, 0, 0, 0⟩,
  ⟨(40960, 3), (14336, 1), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, true, true, 1, 8, 8,
   some 51, some 47, 15, 0, 0, 0⟩,
  ⟨(14336, 1), (78732, 5), true, (3, 4), (0, 1),
   63, 13, 6, 8, true, true, true, 1, 8, 8,
   some 51, some 48, 15, 0, 0, 0⟩,
  ⟨(78732, 5), (143360, 9), true, (0, 1), (13122, 1),
   64, 13, 6, 8, true, true, false, 2, 8, 8,
   some 51, some 48, 16, 1, 0, 0⟩,
  ⟨(143360, 9), (16384, 1), true, (0, 1), (13122, 1),
   64, 13, 6, 8, true, true, false, 2, 8, 8,
   some 51, some 49, 16, 1, 0, 0⟩,
  ⟨(16384, 1), (16875, 1), false, (0, 1), (16384, 1),
   65, 14, 7, 8, false, true, false, 2, 8, 8,
   some 51, some 49, 16, 1, 0, 0⟩,
  ⟨(16875, 1), (17280, 1), false, (0, 1), (16384, 1),
   65, 14, 7, 8, false, true, false, 2, 8, 8,
   some 52, some 49, 16, 1, 0, 0⟩,
  ⟨(17280, 1), (17920, 1), false, (0, 1), (16384, 1),
   65, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 49, 16, 1, 0, 0⟩,
  ⟨(17920, 1), (163840, 9), false, (0, 1), (16384, 1),
   65, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 50, 16, 1, 0, 0⟩,
  ⟨(163840, 9), (57344, 3), false, (9, 10), (0, 1),
   66, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 50, 16, 2, 0, 0⟩,
  ⟨(57344, 3), (19683, 1), false, (9, 10), (0, 1),
   66, 14, 7, 8, false, true, false, 2, 8, 8,
   some 53, some 51, 16, 2, 0, 0⟩,
  ⟨(19683, 1), (20480, 1), false, (0, 1), (19683, 1),
   67, 14, 7, 9, false, false, false, 2, 8, 8,
   some 53, some 51, 17, 1, 0, 0⟩,
  ⟨(20480, 1), (204800, 9), false, (0, 1), (19683, 1),
   67, 14, 7, 9, false, false, false, 2, 8, 8,
   some 54, some 51, 17, 1, 0, 0⟩,
  ⟨(204800, 9), (23625, 1), false, (0, 1), (19683, 1),
   67, 14, 7, 9, false, false, false, 2, 8, 8,
   some 55, some 51, 17, 1, 0, 0⟩,
  ⟨(23625, 1), (24192, 1), false, (0, 1), (19683, 1),
   67, 14, 7, 9, false, false, false, 2, 8, 8,
   some 55, some 52, 17, 1, 0, 0⟩,
  ⟨(24192, 1), (25600, 1), false, (0, 1), (19683, 1),
   67, 14, 7, 9, false, false, false, 2, 8, 8,
   some 55, some 53, 17, 1, 0, 0⟩,
  ⟨(25600, 1), (26244, 1), false, (0, 1), (19683, 1),
   67, 14, 7, 9, false, false, false, 2, 8, 8,
   some 56, some 53, 17, 1, 0, 0⟩,
  ⟨(26244, 1), (716800, 27), false, (3, 4), (0, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 56, some 53, 17, 0, 0, 0⟩,
  ⟨(716800, 27), (28000, 1), false, (3, 4), (0, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 57, some 53, 17, 0, 0, 0⟩,
  ⟨(28000, 1), (28672, 1), false, (3, 4), (0, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 58, some 53, 17, 0, 0, 0⟩,
  ⟨(28672, 1), (286720, 9), false, (3, 4), (0, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 58, some 54, 17, 0, 0, 0⟩,
  ⟨(286720, 9), (32768, 1), false, (3, 4), (0, 1),
   68, 14, 7, 9, false, false, false, 2, 8, 8,
   some 58, some 55, 17, 0, 0, 0⟩,
  ⟨(32768, 1), (32805, 1), true, (0, 1), (32768, 1),
   69, 15, 7, 9, true, false, false, 2, 8, 8,
   some 58, some 55, 17, 1, 0, 0⟩,
  ⟨(32805, 1), (34992, 1), false, (0, 1), (26244, 1),
   70, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 55, 17, 2, 2, 2⟩,
  ⟨(34992, 1), (35840, 1), false, (3, 4), (0, 1),
   71, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 55, 17, 0, 2, 2⟩,
  ⟨(35840, 1), (1003520, 27), false, (3, 4), (0, 1),
   71, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 56, 17, 0, 2, 2⟩,
  ⟨(1003520, 27), (39200, 1), false, (3, 4), (0, 1),
   71, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 57, 17, 0, 2, 2⟩,
  ⟨(39200, 1), (39366, 1), false, (3, 4), (0, 1),
   71, 15, 7, 9, true, false, false, 2, 8, 8,
   some 59, some 58, 17, 0, 2, 2⟩,
  ⟨(39366, 1), (40960, 1), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 3, 9, 8,
   some 59, some 58, 18, 1, 0, 0⟩,
  ⟨(40960, 1), (409600, 9), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 3, 9, 8,
   some 60, some 58, 18, 1, 0, 0⟩,
  ⟨(409600, 9), (45927, 1), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 3, 9, 8,
   some 61, some 58, 18, 1, 0, 0⟩,
  ⟨(45927, 1), (236196, 5), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 3, 9, 8,
   some 61, some 59, 18, 1, 0, 0⟩,
  ⟨(236196, 5), (51200, 1), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 2, 9, 8,
   some 61, some 59, 18, 1, 0, 0⟩,
  ⟨(51200, 1), (262144, 5), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 2, 9, 8,
   some 62, some 59, 18, 1, 0, 0⟩,
  ⟨(262144, 5), (52488, 1), true, (0, 1), (39366, 1),
   72, 15, 7, 9, true, true, false, 2, 9, 9,
   some 62, some 59, 18, 1, 0, 0⟩,
  ⟨(52488, 1), (163840, 3), true, (3, 4), (0, 1),
   73, 15, 7, 9, true, true, false, 2, 9, 9,
   some 62, some 59, 18, 0, 0, 0⟩,
  ⟨(163840, 3), (57344, 1), true, (3, 4), (0, 1),
   73, 15, 7, 9, true, true, false, 2, 9, 9,
   some 63, some 59, 18, 0, 0, 0⟩,
  ⟨(57344, 1), (59049, 1), true, (3, 4), (0, 1),
   73, 15, 7, 9, true, true, false, 2, 9, 9,
   some 63, some 60, 18, 0, 0, 0⟩,
  ⟨(59049, 1), (573440, 9), true, (3, 4), (0, 1),
   73, 15, 7, 10, true, false, false, 2, 9, 9,
   some 63, some 60, 18, 0, 0, 0⟩,
  ⟨(573440, 9), (65536, 1), true, (3, 4), (0, 1),
   73, 15, 7, 10, true, false, false, 2, 9, 9,
   some 63, some 61, 18, 0, 0, 0⟩,
  ⟨(65536, 1), (71680, 1), false, (0, 1), (65536, 1),
   74, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 61, 19, 1, 0, 0⟩,
  ⟨(71680, 1), (655360, 9), false, (0, 1), (65536, 1),
   74, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 62, 19, 1, 0, 0⟩,
  ⟨(655360, 9), (229376, 3), false, (9, 10), (0, 1),
   75, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 62, 19, 2, 0, 0⟩,
  ⟨(229376, 3), (78732, 1), false, (9, 10), (0, 1),
   75, 16, 8, 10, false, false, false, 2, 9, 9,
   some 63, some 63, 19, 2, 0, 0⟩,
  ⟨(78732, 1), (81920, 1), false, (0, 1), (78732, 1),
   76, 16, 8, 10, false, false, false, 2, 9, 9,
   some 64, some 63, 19, 2, 0, 0⟩,
  ⟨(81920, 1), (262144, 3), false, (0, 1), (65536, 1),
   77, 16, 8, 10, false, false, false, 2, 9, 9,
   some 65, some 63, 19, 1, 0, 0⟩,
  ⟨(262144, 3), (819200, 9), false, (3, 4), (0, 1),
   78, 16, 8, 10, false, false, false, 2, 9, 9,
   some 65, some 63, 19, 0, 0, 0⟩,
  ⟨(819200, 9), (98415, 1), false, (3, 4), (0, 1),
   78, 16, 8, 10, false, false, false, 2, 9, 9,
   some 66, some 63, 19, 0, 0, 0⟩,
  ⟨(98415, 1), (104976, 1), false, (0, 1), (78732, 1),
   79, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 63, 19, 2, 0, 0⟩,
  ⟨(104976, 1), (551124, 5), false, (3, 4), (0, 1),
   80, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 63, 19, 0, 0, 0⟩,
  ⟨(551124, 5), (114688, 1), false, (3, 4), (0, 1),
   80, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 64, 19, 0, 0, 0⟩,
  ⟨(114688, 1), (118098, 1), false, (3, 4), (0, 1),
   80, 16, 8, 10, false, false, false, 2, 9, 9,
   some 67, some 65, 19, 0, 0, 0⟩,
  ⟨(118098, 1), (1146880, 9), false, (3, 4), (0, 1),
   80, 16, 8, 10, false, true, false, 3, 10, 9,
   some 67, some 65, 19, 0, 0, 0⟩,
  ⟨(1146880, 9), (131072, 1), false, (3, 4), (0, 1),
   80, 16, 8, 10, false, true, false, 3, 10, 9,
   some 67, some 66, 19, 0, 0, 0⟩,
  ⟨(131072, 1), (131220, 1), true, (0, 1), (131072, 1),
   81, 17, 8, 10, true, true, false, 3, 10, 9,
   some 67, some 66, 20, 1, 0, 0⟩,
  ⟨(131220, 1), (137781, 1), true, (0, 1), (131072, 1),
   81, 17, 8, 10, true, true, false, 3, 10, 9,
   some 68, some 66, 20, 1, 0, 0⟩,
  ⟨(137781, 1), (708588, 5), true, (0, 1), (131072, 1),
   81, 17, 8, 10, true, true, false, 3, 10, 9,
   some 68, some 67, 20, 1, 0, 0⟩,
  ⟨(708588, 5), (1310720, 9), true, (0, 1), (131072, 1),
   81, 17, 8, 10, true, true, false, 2, 10, 9,
   some 68, some 67, 20, 1, 0, 0⟩,
  ⟨(1310720, 9), (163840, 1), true, (9, 10), (0, 1),
   82, 17, 8, 10, true, true, false, 2, 10, 9,
   some 68, some 67, 20, 2, 0, 0⟩,
  ⟨(163840, 1), (164025, 1), true, (0, 1), (131072, 1),
   83, 17, 8, 10, true, true, false, 2, 10, 9,
   some 69, some 67, 20, 1, 0, 0⟩,
  ⟨(164025, 1), (174960, 1), true, (0, 1), (157464, 1),
   84, 17, 8, 10, true, true, false, 2, 10, 9,
   some 70, some 67, 20, 2, 0, 0⟩,
  ⟨(174960, 1), (177147, 1), true, (9, 10), (0, 1),
   85, 17, 8, 10, true, true, false, 2, 10, 9,
   some 71, some 67, 20, 2, 0, 0⟩,
  ⟨(177147, 1), (183708, 1), true, (9, 10), (0, 1),
   85, 17, 8, 11, true, false, false, 2, 10, 9,
   some 71, some 67, 20, 2, 0, 0⟩,
  ⟨(183708, 1), (196830, 1), true, (9, 10), (0, 1),
   85, 17, 8, 11, true, false, false, 2, 10, 9,
   some 71, some 68, 20, 2, 0, 0⟩,
  ⟨(196830, 1), (1048576, 5), true, (0, 1), (157464, 1),
   86, 17, 8, 11, true, false, false, 2, 10, 9,
   some 72, some 68, 20, 2, 0, 0⟩,
  ⟨(1048576, 5), (209952, 1), true, (0, 1), (157464, 1),
   86, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 68, 20, 2, 0, 0⟩,
  ⟨(209952, 1), (229376, 1), true, (3, 4), (0, 1),
   87, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 68, 20, 0, 0, 0⟩,
  ⟨(229376, 1), (229635, 1), true, (3, 4), (0, 1),
   87, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 69, 20, 0, 0, 0⟩,
  ⟨(229635, 1), (244944, 1), true, (3, 4), (0, 1),
   87, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 70, 20, 0, 0, 0⟩,
  ⟨(244944, 1), (262144, 1), true, (3, 4), (0, 1),
   87, 17, 8, 11, true, false, false, 2, 10, 10,
   some 72, some 71, 20, 0, 0, 0⟩,
  ⟨(262144, 1), (262440, 1), false, (0, 1), (262144, 1),
   88, 18, 9, 11, false, false, false, 2, 10, 10,
   some 72, some 71, 21, 1, 0, 0⟩,
  ⟨(262440, 1), (275562, 1), false, (0, 1), (262144, 1),
   88, 18, 9, 11, false, false, false, 2, 10, 10,
   some 73, some 71, 21, 1, 0, 0⟩,
  ⟨(275562, 1), (2621440, 9), false, (0, 1), (262144, 1),
   88, 18, 9, 11, false, false, false, 2, 10, 10,
   some 73, some 72, 21, 1, 0, 0⟩,
  ⟨(2621440, 9), (327680, 1), false, (9, 10), (0, 1),
   89, 18, 9, 11, false, false, false, 2, 10, 10,
   some 73, some 72, 21, 2, 0, 0⟩,
  ⟨(327680, 1), (1048576, 3), false, (0, 1), (262144, 1),
   90, 18, 9, 11, false, false, false, 2, 10, 10,
   some 74, some 72, 21, 1, 0, 0⟩,
  ⟨(1048576, 3), (354294, 1), false, (3, 4), (0, 1),
   91, 18, 9, 11, false, false, false, 2, 10, 10,
   some 74, some 72, 21, 0, 0, 0⟩,
  ⟨(354294, 1), (3276800, 9), false, (3, 4), (0, 1),
   91, 18, 9, 11, false, true, false, 3, 11, 10,
   some 74, some 72, 21, 0, 0, 0⟩,
  ⟨(3276800, 9), (367416, 1), false, (3, 4), (0, 1),
   91, 18, 9, 11, false, true, false, 3, 11, 10,
   some 75, some 72, 21, 0, 0, 0⟩,
  ⟨(367416, 1), (393660, 1), false, (3, 4), (0, 1),
   91, 18, 9, 11, false, true, false, 3, 11, 10,
   some 75, some 73, 21, 0, 0, 0⟩,
  ⟨(393660, 1), (409600, 1), false, (0, 1), (314928, 1),
   92, 18, 9, 11, false, true, false, 3, 11, 10,
   some 76, some 73, 21, 2, 0, 0⟩,
  ⟨(409600, 1), (2125764, 5), false, (3, 4), (0, 1),
   93, 18, 9, 11, false, true, false, 3, 11, 10,
   some 77, some 73, 21, 0, 0, 0⟩,
  ⟨(2125764, 5), (1310720, 3), false, (3, 4), (0, 1),
   93, 18, 9, 11, false, true, false, 2, 11, 10,
   some 77, some 73, 21, 0, 0, 0⟩,
  ⟨(1310720, 3), (458752, 1), false, (3, 4), (0, 1),
   93, 18, 9, 11, false, true, false, 2, 11, 10,
   some 78, some 73, 21, 0, 0, 0⟩,
  ⟨(458752, 1), (492075, 1), false, (3, 4), (0, 1),
   93, 18, 9, 11, false, true, false, 2, 11, 10,
   some 78, some 74, 21, 0, 0, 0⟩,
  ⟨(492075, 1), (4587520, 9), false, (3, 4), (0, 1),
   93, 18, 9, 11, false, true, false, 2, 11, 10,
   some 79, some 74, 21, 0, 0, 0⟩,
  ⟨(4587520, 9), (524288, 1), false, (3, 4), (0, 1),
   93, 18, 9, 11, false, true, false, 2, 11, 10,
   some 79, some 75, 21, 0, 0, 0⟩,
  ⟨(524288, 1), (524880, 1), true, (0, 1), (524288, 1),
   94, 19, 9, 11, true, true, false, 2, 11, 10,
   some 79, some 75, 22, 1, 0, 0⟩,
  ⟨(524880, 1), (531441, 1), true, (0, 1), (524288, 1),
   94, 19, 9, 11, true, true, false, 2, 11, 10,
   some 80, some 75, 22, 1, 0, 0⟩,
  ⟨(531441, 1), (551124, 1), true, (0, 1), (524288, 1),
   94, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 75, 22, 1, 0, 0⟩,
  ⟨(551124, 1), (573440, 1), true, (0, 1), (524288, 1),
   94, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 76, 22, 1, 0, 0⟩,
  ⟨(573440, 1), (5242880, 9), true, (0, 1), (524288, 1),
   94, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 77, 22, 1, 0, 0⟩,
  ⟨(5242880, 9), (1835008, 3), true, (9, 10), (0, 1),
   95, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 77, 22, 2, 0, 0⟩,
  ⟨(1835008, 3), (655360, 1), true, (9, 10), (0, 1),
   95, 19, 9, 12, true, false, false, 2, 11, 10,
   some 80, some 78, 22, 2, 0, 0⟩,
  ⟨(655360, 1), (688905, 1), true, (0, 1), (524288, 1),
   96, 19, 9, 12, true, false, false, 2, 11, 10,
   some 81, some 78, 22, 1, 0, 0⟩,
  ⟨(688905, 1), (2097152, 3), true, (0, 1), (524288, 1),
   96, 19, 9, 12, true, false, false, 2, 11, 10,
   some 81, some 79, 22, 1, 0, 0⟩,
  ⟨(2097152, 3), (6553600, 9), true, (3, 4), (0, 1),
   97, 19, 9, 12, true, false, false, 2, 11, 10,
   some 81, some 79, 22, 0, 0, 0⟩,
  ⟨(6553600, 9), (734832, 1), true, (3, 4), (0, 1),
   97, 19, 9, 12, true, false, false, 2, 11, 10,
   some 82, some 79, 22, 0, 0, 0⟩,
  ⟨(734832, 1), (819200, 1), true, (3, 4), (0, 1),
   97, 19, 9, 12, true, false, false, 2, 11, 10,
   some 82, some 80, 22, 0, 0, 0⟩,
  ⟨(819200, 1), (820125, 1), true, (3, 4), (0, 1),
   97, 19, 9, 12, true, false, false, 2, 11, 10,
   some 83, some 80, 22, 0, 0, 0⟩,
  ⟨(820125, 1), (4194304, 5), true, (0, 1), (629856, 1),
   98, 19, 9, 12, true, false, false, 2, 11, 10,
   some 84, some 80, 22, 2, 0, 0⟩,
  ⟨(4194304, 5), (839808, 1), true, (0, 1), (629856, 1),
   98, 19, 9, 12, true, false, false, 2, 11, 11,
   some 84, some 80, 22, 2, 0, 0⟩,
  ⟨(839808, 1), (874800, 1), true, (3, 4), (0, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 11,
   some 84, some 80, 22, 0, 0, 0⟩,
  ⟨(874800, 1), (917504, 1), true, (3, 4), (0, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 11,
   some 85, some 80, 22, 0, 0, 0⟩,
  ⟨(917504, 1), (984150, 1), true, (3, 4), (0, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 11,
   some 85, some 81, 22, 0, 0, 0⟩,
  ⟨(984150, 1), (9175040, 9), true, (3, 4), (0, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 11,
   some 86, some 81, 22, 0, 0, 0⟩,
  ⟨(9175040, 9), (1048576, 1), true, (3, 4), (0, 1),
   99, 19, 9, 12, true, false, false, 2, 11, 11,
   some 86, some 82, 22, 0, 0, 0⟩,
  ⟨(1048576, 1), (1049760, 1), false, (0, 1), (1048576, 1),
   100, 20, 10, 12, false, false, false, 2, 11, 11,
   some 86, some 82, 23, 1, 0, 0⟩,
  ⟨(1049760, 1), (1062882, 1), false, (0, 1), (1048576, 1),
   100, 20, 10, 12, false, false, false, 2, 11, 11,
   some 87, some 82, 23, 1, 0, 0⟩,
  ⟨(1062882, 1), (1146880, 1), false, (0, 1), (1048576, 1),
   100, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 82, 23, 1, 0, 0⟩,
  ⟨(1146880, 1), (1148175, 1), false, (0, 1), (1048576, 1),
   100, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 83, 23, 1, 0, 0⟩,
  ⟨(1148175, 1), (10485760, 9), false, (0, 1), (1048576, 1),
   100, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 84, 23, 1, 0, 0⟩,
  ⟨(10485760, 9), (1224720, 1), false, (9, 10), (0, 1),
   101, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 84, 23, 2, 0, 0⟩,
  ⟨(1224720, 1), (6377292, 5), false, (9, 10), (0, 1),
   101, 20, 10, 12, false, true, false, 3, 12, 11,
   some 87, some 85, 23, 2, 0, 0⟩,
  ⟨(6377292, 5), (1310720, 1), false, (9, 10), (0, 1),
   101, 20, 10, 12, false, true, false, 2, 12, 11,
   some 87, some 85, 23, 2, 0, 0⟩,
  ⟨(1310720, 1), (36700160, 27), false, (0, 1), (1048576, 1),
   102, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 85, 23, 1, 0, 0⟩,
  ⟨(36700160, 27), (1377810, 1), false, (27, 35), (0, 1),
   103, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 85, 23, 3, 0, 0⟩,
  ⟨(1377810, 1), (4194304, 3), false, (0, 1), (1048576, 1),
   104, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 86, 23, 1, 0, 0⟩,
  ⟨(4194304, 3), (13107200, 9), false, (3, 4), (0, 1),
   105, 20, 10, 12, false, true, false, 2, 12, 11,
   some 88, some 86, 23, 0, 0, 0⟩,
  ⟨(13107200, 9), (1469664, 1), false, (3, 4), (0, 1),
   105, 20, 10, 12, false, true, false, 2, 12, 11,
   some 89, some 86, 23, 0, 0, 0⟩,
  ⟨(1469664, 1), (1594323, 1), false, (3, 4), (0, 1),
   105, 20, 10, 12, false, true, false, 2, 12, 11,
   some 89, some 87, 23, 0, 0, 0⟩,
  ⟨(1594323, 1), (1638400, 1), false, (0, 1), (1594323, 1),
   106, 20, 10, 13, false, false, false, 2, 12, 11,
   some 89, some 87, 24, 1, 0, 0⟩,
  ⟨(1638400, 1), (1647086, 1), false, (0, 1), (1594323, 1),
   106, 20, 10, 13, false, false, false, 2, 12, 11,
   some 90, some 87, 24, 1, 0, 0⟩,
]

def lsCache25Lit : List (Option (ℚ × ℚ) × Option (ℚ × ℚ)) := [
  (some (0, 1), some (0, 2)),
  (some (1, 3), none),
  (some (3, 4), some (2, 6)),
  (some (4, 9), some (6, 8)),
  (some (9, 16), some (8, 18)),
  (some (16, 27), some (18, 32)),
  (some (27, 64), some (32, 54)),
  (some (64, 81), some (54, 128)),
  (some (81, 243), some (128, 162)),
  (some (243, 256), some (162, 486)),
  (some (256, 729), some (486, 512)),
  (some (729, 1024), some (512, 1458)),
  (some (1024, 2187), some (1458, 2048)),
  (some (2187, 4096), some (2048, 4374)),
  (some (4096, 6561), some (4374, 8192)),
  (some (6561, 16384), some (8192, 13122)),
  (some (16384, 19683), some (13122, 32768)),
  (some (19683, 59049), some (32768, 39366)),
  (some (59049, 65536), some (39366, 118098)),
  (some (65536, 177147), some (118098, 131072)),
  (some (177147, 262144), some (131072, 354294)),
  (some (262144, 531441), some (354294, 524288)),
  (some (531441, 1048576), some (524288, 1062882)),
  (some (1048576, 1594323), some (1062882, 2097152)),
  (some (1594323, 4194304), some (2097152, 3188646)),
]

/-- Threshold `T₀ = 2 · 7^7 = 1647086`. -/
def T0 : ℕ := 2 * 7 ^ 7

def lsCache25 : List (Option (ℚ × ℚ) × Option (ℚ × ℚ)) :=
  (List.range 25).map (fun k => (levelSet false k, levelSet true k))

lemma lsCache25_eq : lsCache25 = lsCache25Lit := by decide +kernel

def listGet {α : Type*} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet xs k

def lsGet (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))) (p : Bool) (k : ℕ) :
    Option (ℚ × ℚ) :=
  match listGet c k with
  | some (f0, f1) => if p then f1 else f0
  | none => none

def toQ (q : QRat) : ℚ := (q.1 : ℚ) / (q.2 : ℚ)

def qPos (q : QRat) : Bool := decide (0 < q.2)
def qLe (x y : QRat) : Bool := decide (x.1 * (y.2 : ℤ) ≤ y.1 * (x.2 : ℤ))
def qLt (x y : QRat) : Bool := decide (x.1 * (y.2 : ℤ) < y.1 * (x.2 : ℤ))
def qEq (x y : QRat) : Bool := decide (x.1 * (y.2 : ℤ) = y.1 * (x.2 : ℤ))

def qDivLe (x : QRat) (d : ℕ) (y : QRat) : Bool :=
  decide (x.1 * (y.2 : ℤ) ≤ y.1 * (d : ℤ) * (x.2 : ℤ))

def qLeDiv (y : QRat) (x : QRat) (d : ℕ) : Bool :=
  decide (y.1 * (d : ℤ) * (x.2 : ℤ) ≤ x.1 * (y.2 : ℤ))

def qMulLeNat (c : ℕ) (x : QRat) (n : ℕ) : Bool :=
  decide ((c : ℤ) * x.1 ≤ (n : ℤ) * (x.2 : ℤ))

def natLeMulQ (n : ℕ) (c : ℕ) (x : QRat) : Bool :=
  decide ((n : ℤ) * (x.2 : ℤ) ≤ (c : ℤ) * x.1)

def affLe (mn1 : ℤ) (md1 : ℕ) (cn1 : ℤ) (cd1 : ℕ)
    (mn2 : ℤ) (md2 : ℕ) (cn2 : ℤ) (cd2 : ℕ) (x : QRat) : Bool :=
  let lhs := (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) *
    (md2 : ℤ) * (cd2 : ℤ)
  let rhs := (mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) *
    (md1 : ℤ) * (cd1 : ℤ)
  decide (lhs ≤ rhs)

def affLt (mn1 : ℤ) (md1 : ℕ) (cn1 : ℤ) (cd1 : ℕ)
    (mn2 : ℤ) (md2 : ℕ) (cn2 : ℤ) (cd2 : ℕ) (x : QRat) : Bool :=
  let lhs := (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) *
    (md2 : ℤ) * (cd2 : ℤ)
  let rhs := (mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) *
    (md1 : ℤ) * (cd1 : ℤ)
  decide (lhs < rhs)

def b5Ok (r : BaseRow) : Bool :=
  if r.b5Case == 0 then !r.inB5 && qMulLeNat 5 r.r 10
  else if r.b5Case == 1 then
    r.inB5 &&
    natLeMulQ (10 * 3 ^ r.kb3) 5 r.l && qMulLeNat 5 r.r (12 * 3 ^ r.kb3) &&
    natLeMulQ (4 ^ r.kj4) 5 r.l && qMulLeNat 20 r.r (5 * 4 ^ r.kj4)
  else if r.b5Case == 2 then
    !r.inB5 &&
    natLeMulQ (12 * 3 ^ r.kb3) 5 r.l && qMulLeNat 5 r.r (10 * 3 ^ (r.kb3 + 1))
  else if r.b5Case == 3 then
    !r.inB5 &&
    natLeMulQ (5 * 4 ^ r.kj4) 20 r.l && qMulLeNat 5 r.r (4 ^ (r.kj4 + 1))
  else false

def branchZ (lam : ℚ) (p5 : Bool) (a5 b5 : QRat) (p7 : Bool) (a7 b7 : QRat)
    (p : Bool) (i : ℕ) : ℤ × ℕ × ℤ × ℕ :=
  if i == 0 then (3, 4, 0, 1)
  else if i == 1 then (0, 1, lam.num, lam.den)
  else if i == 2 then
    let g5 : ℤ := if p == p5 then 4 else 6
    (g5 * a5.1, 5 * a5.2, g5 * b5.1, b5.2)
  else
    let g7 : ℤ := if p == p7 then 4 else 6
    (g7 * a7.1, 7 * a7.2, g7 * b7.1, b7.2)

def branchEqQRat (w : ℤ × ℕ × ℤ × ℕ) (a b : QRat) : Bool :=
  decide (w.1 * (a.2 : ℤ) = a.1 * (w.2.1 : ℤ)) &&
  decide (w.2.2.1 * (b.2 : ℤ) = b.1 * (w.2.2.2 : ℤ))

def checkBasePiece (mp : BasePiece) : Bool :=
  qPos mp.l && qPos mp.r && qPos mp.a && qPos mp.b &&
  qLe (1, 1) mp.l && qLt mp.l mp.r

def piecesChain : List BasePiece → Bool
  | [] => true
  | [x] => checkBasePiece x
  | x :: y :: rest => checkBasePiece x && qLe x.r y.l && piecesChain (y :: rest)

def rowOk5 (r : BaseRow) : Bool :=
  match r.idx5 with
  | none => qMulLeNat 1 r.r 5
  | some i => match listGet mergedPieces1 i with
    | some mp => qLeDiv mp.l r.l 5 && qDivLe r.r 5 mp.r
    | none => false

def rowChild5 (r : BaseRow) : Bool × QRat × QRat :=
  match r.idx5 with
  | none => (false, ((0 : ℤ), (1 : ℕ)), ((0 : ℤ), (1 : ℕ)))
  | some i => match listGet mergedPieces1 i with
    | some mp => (mp.p, mp.a, mp.b)
    | none => (false, (0, 1), (0, 1))

def rowOk7 (t7 : List BasePiece) (r : BaseRow) : Bool :=
  match r.idx7 with
  | none => qMulLeNat 1 r.r 7
  | some i => match listGet t7 i with
    | some mp => qLeDiv mp.l r.l 7 && qDivLe r.r 7 mp.r
    | none => false

def rowChild7 (t7 : List BasePiece) (r : BaseRow) : Bool × QRat × QRat :=
  match r.idx7 with
  | none => (false, ((0 : ℤ), (1 : ℕ)), ((0 : ℤ), (1 : ℕ)))
  | some i => match listGet t7 i with
    | some mp => (mp.p, mp.a, mp.b)
    | none => (false, (0, 1), (0, 1))

def rowWin (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ)))
    (t7 : List BasePiece) (r : BaseRow) : Bool :=
  let (p5, a5, b5) := rowChild5 r
  let (p7, a7, b7) := rowChild7 t7 r
  match lsGet c r.p r.k with
  | none => false
  | some (lam, mu) =>
    let br := branchZ lam p5 a5 b5 p7 a7 b7 r.p
    let w := br r.winIdx
    decide (r.winIdx < 4) && branchEqQRat w r.a r.b &&
    ([0, 1, 2, 3].all fun i =>
      let bi := br i
      affLe bi.1 bi.2.1 bi.2.2.1 bi.2.2.2 r.a.1 r.a.2 r.b.1 r.b.2 r.l &&
      affLe bi.1 bi.2.1 bi.2.2.1 bi.2.2.2 r.a.1 r.a.2 r.b.1 r.b.2 r.r) &&
    affLe r.a.1 r.a.2 r.b.1 r.b.2 1 1 0 1 r.l &&
    affLe r.a.1 r.a.2 r.b.1 r.b.2 1 1 0 1 r.r &&
    affLt r.a.1 r.a.2 r.b.1 r.b.2 0 1 mu.num mu.den r.l &&
    affLe r.a.1 r.a.2 r.b.1 r.b.2 0 1 mu.num mu.den r.r

def rowFail (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ)))
    (t7 : List BasePiece) (r : BaseRow) : Bool :=
  let (p5, a5, b5) := rowChild5 r
  let (p7, a7, b7) := rowChild7 t7 r
  let pref := (r.a2 % 2 == 1)
  if r.p == pref then true
  else
    match lsGet c pref r.k with
    | none => r.failKind == 1
    | some (lp, mp) =>
      let br := branchZ lp p5 a5 b5 p7 a7 b7 pref
      let fb := br r.failBranch
      decide (r.failBranch < 4) &&
      if r.failKind == 2 then
        affLt 1 1 0 1 fb.1 fb.2.1 fb.2.2.1 fb.2.2.2 r.l &&
        affLe 1 1 0 1 fb.1 fb.2.1 fb.2.2.1 fb.2.2.2 r.r
      else if r.failKind == 3 then
        affLe 0 1 mp.num mp.den fb.1 fb.2.1 fb.2.2.1 fb.2.2.2 r.l &&
        affLe 0 1 mp.num mp.den fb.1 fb.2.1 fb.2.2.1 fb.2.2.2 r.r
      else false

def checkBaseRow (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))) (eps : Bool)
    (tSelf t7 : List BasePiece) (r : BaseRow) : Bool :=
  qPos r.a && qPos r.b &&
  qLt r.l r.r &&
  natLeMulQ (2 ^ r.a2) 1 r.l && qMulLeNat 1 r.r (2 ^ (r.a2 + 1)) &&
  natLeMulQ (4 ^ r.j4) 1 r.l && qMulLeNat 1 r.r (4 ^ (r.j4 + 1)) &&
  (if r.in4 then natLeMulQ (2 * 4 ^ r.j4) 1 r.l
   else qMulLeNat 1 r.r (2 * 4 ^ r.j4)) &&
  natLeMulQ (3 ^ r.b3) 1 r.l && qMulLeNat 1 r.r (3 ^ (r.b3 + 1)) &&
  (if r.in3 then natLeMulQ (2 * 3 ^ r.b3) 1 r.l
   else qMulLeNat 1 r.r (2 * 3 ^ r.b3)) &&
  b5Ok r &&
  decide (r.k = 1 + r.j4 + r.b3 + (if r.in4 && r.in3 then 1 else 0) -
    (if eps && r.inB5 then 1 else 0)) &&
  (match listGet tSelf r.mIdx with
   | some mp => qLe mp.l r.l && qLe r.r mp.r && mp.p == r.p &&
       qEq mp.a r.a && qEq mp.b r.b
   | none => false) &&
  rowOk5 r &&
  rowOk7 t7 r &&
  rowWin c t7 r &&
  rowFail c t7 r &&
  qPos r.l && qPos r.r

def checkRowsChainGo (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))) (eps : Bool)
    (tSelf t7 : List BasePiece) (hi : QRat)
    (prevR : BaseRow) (rest : List BaseRow) : Bool :=
  match rest with
  | [] => checkBaseRow c eps tSelf t7 prevR && qEq prevR.r hi
  | nxt :: tl =>
    checkBaseRow c eps tSelf t7 prevR && qEq prevR.r nxt.l &&
      checkRowsChainGo c eps tSelf t7 hi nxt tl

def checkRowsChain (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))) (eps : Bool)
    (tSelf t7 : List BasePiece) (lo hi : QRat) (rows : List BaseRow) : Bool :=
  match rows with
  | [] => false
  | r :: rs => qEq r.l lo && checkRowsChainGo c eps tSelf t7 hi r rs

lemma pieces_pos_ok :
    piecesChain mergedPieces0 = true ∧
    piecesChain mergedPieces1 = true := by
  decide +kernel

def checkRowLinksGo (hi : QRat) (prevR : BaseRow) : List BaseRow → Bool
  | [] => qEq prevR.r hi
  | nxt :: tl => qEq prevR.r nxt.l && checkRowLinksGo hi nxt tl

def checkRowLinks (lo hi : QRat) : List BaseRow → Bool
  | [] => false
  | r :: rs => qEq r.l lo && checkRowLinksGo hi r rs

private lemma checkRowsChainGo_of_all_and_links
    (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))) (eps : Bool)
    (tSelf t7 : List BasePiece) (hi : QRat) (r : BaseRow) (rs : List BaseRow)
    (hall : (r :: rs).all (checkBaseRow c eps tSelf t7) = true)
    (hlinks : checkRowLinksGo hi r rs = true) :
    checkRowsChainGo c eps tSelf t7 hi r rs = true := by
  induction rs generalizing r with
  | nil =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
    simp only [checkRowLinksGo] at hlinks
    simp [checkRowsChainGo, hall, hlinks]
  | cons nxt tl ih =>
    rw [List.all_cons, Bool.and_eq_true] at hall
    simp only [checkRowLinksGo, Bool.and_eq_true] at hlinks
    simp only [checkRowsChainGo, Bool.and_eq_true]
    exact ⟨⟨hall.1, hlinks.1⟩, ih nxt hall.2 hlinks.2⟩

private lemma checkRowsChain_of_all_and_links
    (c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))) (eps : Bool)
    (tSelf t7 : List BasePiece) (lo hi : QRat) (rows : List BaseRow)
    (hall : rows.all (checkBaseRow c eps tSelf t7) = true)
    (hlinks : checkRowLinks lo hi rows = true) :
    checkRowsChain c eps tSelf t7 lo hi rows = true := by
  cases rows with
  | nil => simp [checkRowLinks] at hlinks
  | cons r rs =>
    simp only [checkRowLinks, Bool.and_eq_true] at hlinks
    simp only [checkRowsChain, Bool.and_eq_true]
    exact ⟨hlinks.1, checkRowsChainGo_of_all_and_links c eps tSelf t7 hi r rs hall hlinks.2⟩

private lemma drop_drop_add_rows {α : Type*} (l : List α) (s n : Nat) :
    (l.drop s).drop n = l.drop (s + n) := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    cases l with
    | nil => simp
    | cons _ tl => simp only [List.drop_succ_cons, Nat.succ_add]; exact ih tl

private lemma list_all_drop_step {α : Type*} {p : α → Bool} {l : List α} {s n : Nat}
    (h1 : ((l.drop s).take n).all p = true)
    (h2 : (l.drop (s + n)).all p = true) :
    (l.drop s).all p = true := by
  have hsplit : (l.drop s).take n ++ l.drop (s + n) = l.drop s := by
    rw [← drop_drop_add_rows, List.take_append_drop]
  rw [← hsplit, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private lemma baseRows1_links_ok : checkRowLinks (1, 1) (T0, 1) baseRows1 = true := by decide +kernel
private lemma baseRows1_c0 : ((baseRows1.drop 0).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c1 : ((baseRows1.drop 20).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c2 : ((baseRows1.drop 40).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c3 : ((baseRows1.drop 60).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c4 : ((baseRows1.drop 80).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c5 : ((baseRows1.drop 100).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c6 : ((baseRows1.drop 120).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c7 : ((baseRows1.drop 140).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c8 : ((baseRows1.drop 160).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c9 : ((baseRows1.drop 180).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c10 : ((baseRows1.drop 200).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c11 : ((baseRows1.drop 220).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c12 : ((baseRows1.drop 240).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c13 : ((baseRows1.drop 260).take 20).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel
private lemma baseRows1_c14 : (baseRows1.drop 280).all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by decide +kernel

private lemma baseRows0_links_ok : checkRowLinks (1, 1) (T0, 1) baseRows0 = true := by decide +kernel
private lemma baseRows0_c0 : ((baseRows0.drop 0).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c1 : ((baseRows0.drop 20).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c2 : ((baseRows0.drop 40).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c3 : ((baseRows0.drop 60).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c4 : ((baseRows0.drop 80).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c5 : ((baseRows0.drop 100).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c6 : ((baseRows0.drop 120).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c7 : ((baseRows0.drop 140).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c8 : ((baseRows0.drop 160).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c9 : ((baseRows0.drop 180).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c10 : ((baseRows0.drop 200).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c11 : ((baseRows0.drop 220).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c12 : ((baseRows0.drop 240).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c13 : ((baseRows0.drop 260).take 20).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel
private lemma baseRows0_c14 : (baseRows0.drop 280).all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by decide +kernel

lemma base_cert_ok :
    checkRowsChain lsCache25Lit true mergedPieces1 mergedPieces1
      (1, 1) (T0, 1) baseRows1 = true ∧
    checkRowsChain lsCache25Lit false mergedPieces0 mergedPieces0
      (1, 1) (T0, 1) baseRows0 = true := by
  have hall1 : baseRows1.all (checkBaseRow lsCache25Lit true mergedPieces1 mergedPieces1) = true := by
    have h := list_all_drop_step baseRows1_c0 (list_all_drop_step baseRows1_c1
      (list_all_drop_step baseRows1_c2 (list_all_drop_step baseRows1_c3
      (list_all_drop_step baseRows1_c4 (list_all_drop_step baseRows1_c5
      (list_all_drop_step baseRows1_c6 (list_all_drop_step baseRows1_c7
      (list_all_drop_step baseRows1_c8 (list_all_drop_step baseRows1_c9
      (list_all_drop_step baseRows1_c10 (list_all_drop_step baseRows1_c11
      (list_all_drop_step baseRows1_c12 (list_all_drop_step baseRows1_c13
      baseRows1_c14)))))))))))))
    simpa using h
  have hall0 : baseRows0.all (checkBaseRow lsCache25Lit false mergedPieces0 mergedPieces0) = true := by
    have h := list_all_drop_step baseRows0_c0 (list_all_drop_step baseRows0_c1
      (list_all_drop_step baseRows0_c2 (list_all_drop_step baseRows0_c3
      (list_all_drop_step baseRows0_c4 (list_all_drop_step baseRows0_c5
      (list_all_drop_step baseRows0_c6 (list_all_drop_step baseRows0_c7
      (list_all_drop_step baseRows0_c8 (list_all_drop_step baseRows0_c9
      (list_all_drop_step baseRows0_c10 (list_all_drop_step baseRows0_c11
      (list_all_drop_step baseRows0_c12 (list_all_drop_step baseRows0_c13
      baseRows0_c14)))))))))))))
    simpa using h
  exact ⟨checkRowsChain_of_all_and_links _ _ _ _ _ _ _ hall1 baseRows1_links_ok,
    checkRowsChain_of_all_and_links _ _ _ _ _ _ _ hall0 baseRows0_links_ok⟩

lemma listGet_eq_getElem? {α : Type*} (l : List α) (k : ℕ) :
    listGet l k = l[k]? := by
  induction l generalizing k with
  | nil => simp [listGet]
  | cons x xs ih =>
    cases k with
    | zero => simp [listGet]
    | succ k => simp [listGet, ih]

lemma listGet_mem {α : Type*} {l : List α} {k : ℕ} {x : α}
    (h : listGet l k = some x) : x ∈ l := by
  rw [listGet_eq_getElem?] at h
  exact List.mem_of_getElem? h

lemma lsGet_some_iff (p : Bool) (k : ℕ) (res : ℚ × ℚ) :
    lsGet lsCache25Lit p k = some res → k < 25 ∧ levelSet p k = some res := by
  rw [← lsCache25_eq, lsGet, listGet_eq_getElem?, lsCache25, List.getElem?_map]
  by_cases hk : k < 25
  · rw [List.getElem?_range hk]; cases p <;> simp [hk]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hk)]; simp

lemma lsGet_none_of_lt (p : Bool) {k : ℕ} (hk : k < 25)
    (h : lsGet lsCache25Lit p k = none) : levelSet p k = none := by
  rw [← lsCache25_eq, lsGet, listGet_eq_getElem?, lsCache25, List.getElem?_map,
    List.getElem?_range hk] at h
  cases p <;> simpa using h

lemma qPos_iff {x : QRat} : qPos x = true ↔ 0 < x.2 := by
  simp [qPos]

lemma qLe_iff {x y : QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qLe x y = true ↔ toQ x ≤ toQ y := by
  simp only [qLe, decide_eq_true_eq, toQ]
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have hy' : (0 : ℚ) < (y.2 : ℚ) := by exact_mod_cast hy
  rw [div_le_div_iff₀ hx' hy']
  exact_mod_cast Iff.rfl

lemma qLt_iff {x y : QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qLt x y = true ↔ toQ x < toQ y := by
  simp only [qLt, decide_eq_true_eq, toQ]
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have hy' : (0 : ℚ) < (y.2 : ℚ) := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hx' hy']
  exact_mod_cast Iff.rfl

lemma qEq_iff {x y : QRat} (hx : 0 < x.2) (hy : 0 < y.2) :
    qEq x y = true ↔ toQ x = toQ y := by
  simp only [qEq, decide_eq_true_eq, toQ]
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have hy' : (0 : ℚ) < (y.2 : ℚ) := by exact_mod_cast hy
  rw [div_eq_div_iff hx'.ne' hy'.ne']
  exact_mod_cast Iff.rfl

lemma qDivLe_iff {x : QRat} {d : ℕ} {y : QRat}
    (hx : 0 < x.2) (hd : 0 < d) (hy : 0 < y.2) :
    qDivLe x d y = true ↔ toQ x / (d : ℚ) ≤ toQ y := by
  simp only [qDivLe, decide_eq_true_eq, toQ, div_div]
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hy' : (0 : ℚ) < (y.2 : ℚ) := by exact_mod_cast hy
  have hdx : (0 : ℚ) < (x.2 : ℚ) * (d : ℚ) := mul_pos hx' hd'
  rw [div_le_div_iff₀ hdx hy', mul_comm (x.2 : ℚ) (d : ℚ), ← mul_assoc]
  exact_mod_cast Iff.rfl

lemma qLeDiv_iff {y x : QRat} {d : ℕ}
    (hy : 0 < y.2) (hx : 0 < x.2) (hd : 0 < d) :
    qLeDiv y x d = true ↔ toQ y ≤ toQ x / (d : ℚ) := by
  simp only [qLeDiv, decide_eq_true_eq, toQ, div_div]
  have hy' : (0 : ℚ) < (y.2 : ℚ) := by exact_mod_cast hy
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdx : (0 : ℚ) < (x.2 : ℚ) * (d : ℚ) := mul_pos hx' hd'
  rw [div_le_div_iff₀ hy' hdx, mul_comm (x.2 : ℚ) (d : ℚ), ← mul_assoc]
  exact_mod_cast Iff.rfl

lemma qMulLeNat_iff {c : ℕ} {x : QRat} {n : ℕ} (hx : 0 < x.2) :
    qMulLeNat c x n = true ↔ (c : ℚ) * toQ x ≤ (n : ℚ) := by
  simp only [qMulLeNat, decide_eq_true_eq, toQ]
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  rw [mul_div_assoc', div_le_iff₀ hx']
  exact_mod_cast Iff.rfl

lemma natLeMulQ_iff {n c : ℕ} {x : QRat} (hx : 0 < x.2) :
    natLeMulQ n c x = true ↔ (n : ℚ) ≤ (c : ℚ) * toQ x := by
  simp only [natLeMulQ, decide_eq_true_eq, toQ]
  have hx' : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hx
  rw [mul_div_assoc', le_div_iff₀ hx']
  exact_mod_cast Iff.rfl

lemma affLe_iff {mn1 : ℤ} {md1 : ℕ} {cn1 : ℤ} {cd1 : ℕ}
    {mn2 : ℤ} {md2 : ℕ} {cn2 : ℤ} {cd2 : ℕ} {x : QRat}
    (hmd1 : 0 < md1) (hcd1 : 0 < cd1) (hmd2 : 0 < md2) (hcd2 : 0 < cd2)
    (hx : 0 < x.2) :
    affLe mn1 md1 cn1 cd1 mn2 md2 cn2 cd2 x = true ↔
      ((mn1 : ℚ) / md1) * toQ x + ((cn1 : ℚ) / cd1) ≤
        ((mn2 : ℚ) / md2) * toQ x + ((cn2 : ℚ) / cd2) := by
  simp only [affLe, decide_eq_true_eq, toQ]
  have h1 : (0 : ℚ) < md1 := by exact_mod_cast hmd1
  have h2 : (0 : ℚ) < cd1 := by exact_mod_cast hcd1
  have h3 : (0 : ℚ) < md2 := by exact_mod_cast hmd2
  have h4 : (0 : ℚ) < cd2 := by exact_mod_cast hcd2
  have h5 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hden : (0 : ℚ) < (md1 : ℚ) * cd1 * md2 * cd2 * x.2 := by positivity
  have hid :
      (((mn2 : ℚ) / md2) * ((x.1 : ℚ) / x.2) + (cn2 : ℚ) / cd2) -
      (((mn1 : ℚ) / md1) * ((x.1 : ℚ) / x.2) + (cn1 : ℚ) / cd1) =
      (((mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) * (md1 : ℤ) * (cd1 : ℤ) -
        (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) * (md2 : ℤ) * (cd2 : ℤ) : ℤ) : ℚ) /
      ((md1 : ℚ) * cd1 * md2 * cd2 * x.2) := by
    push_cast; field_simp
  conv_rhs => rw [← sub_nonneg, hid, div_nonneg_iff]
  constructor
  · intro h; left; refine ⟨?_, hden.le⟩
    exact_mod_cast (by omega :
      0 ≤ (mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) * (md1 : ℤ) * (cd1 : ℤ) -
        (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) * (md2 : ℤ) * (cd2 : ℤ))
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · have h' : (0 : ℤ) ≤
          (mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) * (md1 : ℤ) * (cd1 : ℤ) -
          (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) * (md2 : ℤ) * (cd2 : ℤ) := by
        exact_mod_cast h
      omega
    · linarith

lemma affLt_iff {mn1 : ℤ} {md1 : ℕ} {cn1 : ℤ} {cd1 : ℕ}
    {mn2 : ℤ} {md2 : ℕ} {cn2 : ℤ} {cd2 : ℕ} {x : QRat}
    (hmd1 : 0 < md1) (hcd1 : 0 < cd1) (hmd2 : 0 < md2) (hcd2 : 0 < cd2)
    (hx : 0 < x.2) :
    affLt mn1 md1 cn1 cd1 mn2 md2 cn2 cd2 x = true ↔
      ((mn1 : ℚ) / md1) * toQ x + ((cn1 : ℚ) / cd1) <
        ((mn2 : ℚ) / md2) * toQ x + ((cn2 : ℚ) / cd2) := by
  simp only [affLt, decide_eq_true_eq, toQ]
  have h1 : (0 : ℚ) < md1 := by exact_mod_cast hmd1
  have h2 : (0 : ℚ) < cd1 := by exact_mod_cast hcd1
  have h3 : (0 : ℚ) < md2 := by exact_mod_cast hmd2
  have h4 : (0 : ℚ) < cd2 := by exact_mod_cast hcd2
  have h5 : (0 : ℚ) < x.2 := by exact_mod_cast hx
  have hden : (0 : ℚ) < (md1 : ℚ) * cd1 * md2 * cd2 * x.2 := by positivity
  have hid :
      (((mn2 : ℚ) / md2) * ((x.1 : ℚ) / x.2) + (cn2 : ℚ) / cd2) -
      (((mn1 : ℚ) / md1) * ((x.1 : ℚ) / x.2) + (cn1 : ℚ) / cd1) =
      (((mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) * (md1 : ℤ) * (cd1 : ℤ) -
        (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) * (md2 : ℤ) * (cd2 : ℤ) : ℤ) : ℚ) /
      ((md1 : ℚ) * cd1 * md2 * cd2 * x.2) := by
    push_cast; field_simp
  conv_rhs => rw [← sub_pos, hid, div_pos_iff]
  constructor
  · intro h; left; refine ⟨?_, hden⟩
    exact_mod_cast (by omega :
      0 < (mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) * (md1 : ℤ) * (cd1 : ℤ) -
        (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) * (md2 : ℤ) * (cd2 : ℤ))
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · have h' : (0 : ℤ) <
          (mn2 * x.1 * (cd2 : ℤ) + cn2 * (md2 : ℤ) * (x.2 : ℤ)) * (md1 : ℤ) * (cd1 : ℤ) -
          (mn1 * x.1 * (cd1 : ℤ) + cn1 * (md1 : ℤ) * (x.2 : ℤ)) * (md2 : ℤ) * (cd2 : ℤ) := by
        exact_mod_cast h
      omega
    · linarith

lemma nat_log_eq_of_pow_le_lt {b k : ℕ} (hb : 1 < b) {u : ℚ}
    (hlo : (b ^ k : ℚ) ≤ u) (hhi : u < (b ^ (k + 1) : ℚ)) :
    Nat.log b ⌊u⌋₊ = k := by
  have hpow : (1 : ℚ) ≤ (b ^ k : ℚ) := by
    exact_mod_cast Nat.one_le_pow k b (by omega)
  have hu1 : 1 ≤ u := le_trans hpow hlo
  have hfl : ⌊u⌋₊ ≠ 0 := (Nat.floor_pos.mpr hu1).ne'
  rw [Nat.log_eq_iff (Or.inr ⟨hb, hfl⟩)]
  exact ⟨(Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hlo),
    (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hhi)⟩

lemma lin_le_of_endpoints {l r u a1 b1 a2 b2 : ℚ}
    (hlu : l ≤ u) (hur : u ≤ r) (hlr : l < r)
    (hl : a1 * l + b1 ≤ a2 * l + b2) (hr : a1 * r + b1 ≤ a2 * r + b2) :
    a1 * u + b1 ≤ a2 * u + b2 := by
  have h1 : 0 ≤ (r - u) * ((a2 * l + b2) - (a1 * l + b1)) :=
    mul_nonneg (sub_nonneg.mpr hur) (sub_nonneg.mpr hl)
  have h2 : 0 ≤ (u - l) * ((a2 * r + b2) - (a1 * r + b1)) :=
    mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hr)
  have hpos : 0 < r - l := sub_pos.mpr hlr
  nlinarith

lemma lin_lt_of_endpoints {l r u a1 b1 a2 b2 : ℚ}
    (hlu : l ≤ u) (hur : u < r)
    (hl : a1 * l + b1 < a2 * l + b2) (hr : a1 * r + b1 ≤ a2 * r + b2) :
    a1 * u + b1 < a2 * u + b2 := by
  have h1 : 0 < (r - u) * ((a2 * l + b2) - (a1 * l + b1)) :=
    mul_pos (sub_pos.mpr hur) (sub_pos.mpr hl)
  have h2 : 0 ≤ (u - l) * ((a2 * r + b2) - (a1 * r + b1)) :=
    mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hr)
  have hpos : 0 < r - l := sub_pos.mpr (lt_of_le_of_lt hlu hur)
  nlinarith

lemma branchEqQRat_spec {w : ℤ × ℕ × ℤ × ℕ} {a b : QRat}
    (hw1 : 0 < w.2.1) (hw2 : 0 < w.2.2.2) (ha : 0 < a.2) (hb : 0 < b.2)
    (h : branchEqQRat w a b = true) :
    (w.1 : ℚ) / w.2.1 = toQ a ∧ (w.2.2.1 : ℚ) / w.2.2.2 = toQ b := by
  simp only [branchEqQRat, Bool.and_eq_true, decide_eq_true_eq] at h
  have hw1' : (0 : ℚ) < w.2.1 := by exact_mod_cast hw1
  have hw2' : (0 : ℚ) < w.2.2.2 := by exact_mod_cast hw2
  have ha' : (0 : ℚ) < a.2 := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b.2 := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · rw [toQ, div_eq_div_iff hw1'.ne' ha'.ne']; exact_mod_cast h.1
  · rw [toQ, div_eq_div_iff hw2'.ne' hb'.ne']; exact_mod_cast h.2

lemma branchZ_pos {lam : ℚ} {p5 : Bool} {a5 b5 : QRat}
    {p7 : Bool} {a7 b7 : QRat} {p : Bool} {i : ℕ}
    (ha5 : 0 < a5.2) (hb5 : 0 < b5.2) (ha7 : 0 < a7.2) (hb7 : 0 < b7.2) :
    let w := branchZ lam p5 a5 b5 p7 a7 b7 p i
    0 < w.2.1 ∧ 0 < w.2.2.2 := by
  simp only [branchZ]
  have hlam := Nat.pos_of_ne_zero lam.den_nz
  split_ifs <;> simp_all

lemma branchZ_eval {lam : ℚ} {p5 : Bool} {a5 b5 : QRat}
    {p7 : Bool} {a7 b7 : QRat} {p : Bool} (u : ℚ) :
    let b0 := branchZ lam p5 a5 b5 p7 a7 b7 p 0
    let b1 := branchZ lam p5 a5 b5 p7 a7 b7 p 1
    let b2 := branchZ lam p5 a5 b5 p7 a7 b7 p 2
    let b3 := branchZ lam p5 a5 b5 p7 a7 b7 p 3
    ((b0.1 : ℚ) / b0.2.1 * u + (b0.2.2.1 : ℚ) / b0.2.2.2 = 3 / 4 * u) ∧
    ((b1.1 : ℚ) / b1.2.1 * u + (b1.2.2.1 : ℚ) / b1.2.2.2 = lam) ∧
    ((b2.1 : ℚ) / b2.2.1 * u + (b2.2.2.1 : ℚ) / b2.2.2.2 =
      (if p == p5 then (4 : ℚ) else 6) * (toQ a5 * (u / 5) + toQ b5)) ∧
    ((b3.1 : ℚ) / b3.2.1 * u + (b3.2.2.1 : ℚ) / b3.2.2.2 =
      (if p == p7 then (4 : ℚ) else 6) * (toQ a7 * (u / 7) + toQ b7)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [branchZ]
  · simp [branchZ, Rat.num_div_den]
  · simp only [branchZ, show (2 == 0) = false by rfl,
      show (2 == 1) = false by rfl, show (2 == 2) = true by rfl, ↓reduceIte, toQ]
    cases h : (p == p5) <;> simp <;> (try ring)
  · simp only [branchZ, show (3 == 0) = false by rfl,
      show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, toQ]
    cases h : (p == p7) <;> simp <;> (try ring)

lemma b5Ok_sound {r : BaseRow} {u : ℚ}
    (hl : 0 < r.l.2) (hr : 0 < r.r.2)
    (hlu : toQ r.l ≤ u) (hur : u < toQ r.r) (hb5 : b5Ok r = true) :
    inB (5 * u) = r.inB5 := by
  simp only [b5Ok] at hb5
  split_ifs at hb5 with hc0 hc1 hc2 hc3
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb5
    rw [qMulLeNat_iff hr] at hb5
    have h5r : (5 : ℚ) * toQ r.r ≤ 10 := by exact_mod_cast hb5.2
    have hlt : 5 * u < 10 := by linarith
    rw [inB, ite_eq_left hlt, hb5.1]
  · simp only [Bool.and_eq_true] at hb5
    rcases hb5 with ⟨⟨⟨⟨hin, h1⟩, h2⟩, h3⟩, h4⟩
    rw [natLeMulQ_iff hl] at h1 h3
    rw [qMulLeNat_iff hr] at h2 h4
    push_cast at h1 h2 h3 h4
    have h1' : (10 : ℚ) * 3 ^ r.kb3 ≤ 5 * toQ r.l := by exact_mod_cast h1
    have h2' : (5 : ℚ) * toQ r.r ≤ 12 * 3 ^ r.kb3 := by exact_mod_cast h2
    have h3' : (4 ^ r.kj4 : ℚ) ≤ 5 * toQ r.l := by exact_mod_cast h3
    have h4' : (20 : ℚ) * toQ r.r ≤ 5 * 4 ^ r.kj4 := by exact_mod_cast h4
    have h3pos : (1 : ℚ) ≤ 3 ^ r.kb3 := by
      exact_mod_cast Nat.one_le_pow r.kb3 3 (by norm_num)
    have h4pos : (1 : ℚ) ≤ 4 ^ r.kj4 := by
      exact_mod_cast Nat.one_le_pow r.kj4 4 (by norm_num)
    have h5u_ge10 : ¬ (5 * u < 10) := by linarith
    have hlog3 : Nat.log 3 ⌊(5 * u) / 10⌋₊ = r.kb3 := by
      apply nat_log_eq_of_pow_le_lt (by norm_num)
      · linarith
      · have : (3 ^ (r.kb3 + 1) : ℚ) = 3 * (3 ^ r.kb3 : ℚ) := pow_succ' 3 r.kb3
        linarith
    have h3'' : (((4 : ℕ) : ℚ) ^ r.kj4) ≤ 5 * toQ r.l := by norm_num; exact h3'
    have h4'' : (20 : ℚ) * toQ r.r ≤ 5 * (((4 : ℕ) : ℚ) ^ r.kj4) := by norm_num; exact h4'
    have hlog4 : Nat.log 4 ⌊5 * u⌋₊ = r.kj4 := by
      apply nat_log_eq_of_pow_le_lt (by norm_num)
      · linarith
      · have hpow : (((4 : ℕ) : ℚ) ^ (r.kj4 + 1)) = 4 * (((4 : ℕ) : ℚ) ^ r.kj4) :=
          pow_succ' _ r.kj4
        linarith
    rw [inB, ite_eq_right h5u_ge10, hin]
    dsimp only
    rw [hlog3, hlog4, decide_eq_true_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb5
    rcases hb5 with ⟨⟨hin, h1⟩, h2⟩
    rw [natLeMulQ_iff hl] at h1
    rw [qMulLeNat_iff hr] at h2
    push_cast at h1 h2
    have h3pos : (1 : ℚ) ≤ 3 ^ r.kb3 := by
      exact_mod_cast Nat.one_le_pow r.kb3 3 (by norm_num)
    have h5u_ge10 : ¬ (5 * u < 10) := by linarith
    have hlog3 : Nat.log 3 ⌊(5 * u) / 10⌋₊ = r.kb3 := by
      apply nat_log_eq_of_pow_le_lt (by norm_num)
      · linarith
      · linarith
    rw [inB, ite_eq_right h5u_ge10, hin]
    dsimp only
    rw [hlog3, decide_eq_false_iff_not]
    intro hcontra
    linarith
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb5
    rcases hb5 with ⟨⟨hin, h1⟩, h2⟩
    rw [natLeMulQ_iff hl] at h1
    rw [qMulLeNat_iff hr] at h2
    push_cast at h1 h2
    by_cases hlt10 : 5 * u < 10
    · rw [inB, ite_eq_left hlt10, hin]
    · have h4pos : (1 : ℚ) ≤ 4 ^ r.kj4 := by
        exact_mod_cast Nat.one_le_pow r.kj4 4 (by norm_num)
      have h1' : (5 : ℚ) * (((4 : ℕ) : ℚ) ^ r.kj4) ≤ 20 * toQ r.l := by
        norm_num; exact_mod_cast h1
      have h2' : (5 : ℚ) * toQ r.r ≤ (((4 : ℕ) : ℚ) ^ (r.kj4 + 1)) := by
        norm_num; exact_mod_cast h2
      have hlog4 : Nat.log 4 ⌊5 * u⌋₊ = r.kj4 := by
        apply nat_log_eq_of_pow_le_lt (by norm_num)
        · linarith
        · linarith
      rw [inB, ite_eq_right hlt10, hin]
      dsimp only
      rw [hlog4, decide_eq_false_iff_not]
      intro hcontra
      linarith [h1']

lemma max_four_eq {x0 x1 x2 x3 m : ℚ}
    (h0 : x0 ≤ m) (h1 : x1 ≤ m) (h2 : x2 ≤ m) (h3 : x3 ≤ m)
    (hm : m = x0 ∨ m = x1 ∨ m = x2 ∨ m = x3) :
    max x0 (max x1 (max x2 x3)) = m := by
  have hle : max x0 (max x1 (max x2 x3)) ≤ m :=
    max_le h0 (max_le h1 (max_le h2 h3))
  have hge : m ≤ max x0 (max x1 (max x2 x3)) := by
    rcases hm with rfl | rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  exact le_antisymm hle hge

lemma base_row_sound {eps : Bool} {tSelf t7 : List BasePiece} {r : BaseRow} {u : ℚ}
    (htSelf : tSelf.all checkBasePiece = true)
    (ht7 : t7.all checkBasePiece = true)
    (hm1 : mergedPieces1.all checkBasePiece = true)
    (hrow : checkBaseRow lsCache25Lit eps tSelf t7 r = true)
    (hlu : toQ r.l ≤ u) (hur : u < toQ r.r)
    (hs5 : ∀ mp ∈ mergedPieces1, toQ mp.l ≤ u / 5 → u / 5 < toQ mp.r →
      cutoffState true (u / 5) = some (mp.p, toQ mp.a * (u / 5) + toQ mp.b))
    (hs7 : ∀ mp ∈ t7, toQ mp.l ≤ u / 7 → u / 7 < toQ mp.r →
      cutoffState eps (u / 7) = some (mp.p, toQ mp.a * (u / 7) + toQ mp.b)) :
    ∃ mp ∈ tSelf, toQ mp.l ≤ u ∧ u < toQ mp.r ∧
      cutoffState eps u = some (mp.p, toQ mp.a * u + toQ mp.b) := by
  -- Unpack checkBaseRow
  rw [checkBaseRow] at hrow
  simp only [Bool.and_eq_true] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpa, hpb⟩, hlt⟩, ha2l⟩, ha2r⟩, hj4l⟩, hj4r⟩, hin4⟩,
    hb3l⟩, hb3r⟩, hin3⟩, hb5⟩, hk⟩, hmIdx⟩, hok5⟩, hok7⟩, hwin⟩, hfail⟩, hpl⟩, hpr⟩
  rw [qPos_iff] at hpl hpr hpa hpb
  have hlr : toQ r.l < toQ r.r := (qLt_iff hpl hpr).mp hlt
  -- Bounds on u
  rw [natLeMulQ_iff hpl] at ha2l hj4l hb3l
  rw [qMulLeNat_iff hpr] at ha2r hj4r hb3r
  push_cast at ha2l ha2r hj4l hj4r hb3l hb3r
  have hu_ge1 : 1 ≤ u := by
    have h1 : (1 : ℚ) ≤ 2 ^ r.a2 := by
      exact_mod_cast Nat.one_le_pow r.a2 2 (by norm_num)
    linarith
  have hnot_u_lt1 : ¬ (u < 1) := not_lt.mpr hu_ge1
  -- Logs on [l, r)
  have hlog2 : Nat.log 2 ⌊u⌋₊ = r.a2 :=
    nat_log_eq_of_pow_le_lt (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hlog4 : Nat.log 4 ⌊u⌋₊ = r.j4 :=
    nat_log_eq_of_pow_le_lt (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hlog3 : Nat.log 3 ⌊u⌋₊ = r.b3 :=
    nat_log_eq_of_pow_le_lt (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have haStar : aStarParity u = (r.a2 % 2 == 1) := by
    rw [aStarParity, ite_eq_right hnot_u_lt1, hlog2]
  -- inE u = (r.in4 && r.in3)
  have hin4_eq : decide (2 * (4 ^ r.j4 : ℚ) ≤ u) = r.in4 := by
    by_cases h4 : r.in4 = true
    · simp only [h4, ↓reduceIte] at hin4
      rw [natLeMulQ_iff hpl] at hin4; push_cast at hin4
      rw [h4]; exact decide_eq_true (by linarith)
    · have h4f : r.in4 = false := Bool.eq_false_iff.mpr h4
      simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hin4
      rw [qMulLeNat_iff hpr] at hin4; push_cast at hin4
      rw [h4f]; exact decide_eq_false (by linarith)
  have hin3_eq : decide (2 * (3 ^ r.b3 : ℚ) ≤ u) = r.in3 := by
    by_cases h3 : r.in3 = true
    · simp only [h3, ↓reduceIte] at hin3
      rw [natLeMulQ_iff hpl] at hin3; push_cast at hin3
      rw [h3]; exact decide_eq_true (by linarith)
    · have h3f : r.in3 = false := Bool.eq_false_iff.mpr h3
      simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hin3
      rw [qMulLeNat_iff hpr] at hin3; push_cast at hin3
      rw [h3f]; exact decide_eq_false (by linarith)
  have hinE_eq : inE u = (r.in4 && r.in3) := by
    rw [inE, ite_eq_right hnot_u_lt1, hlog4, hlog3]
    dsimp only
    rw [← hin4_eq, ← hin3_eq]
    simp [Bool.decide_and]
  have hinB5_eq : inB (5 * u) = r.inB5 := b5Ok_sound hpl hpr hlu hur hb5
  have hk_val : kEps eps u = r.k := by
    rw [kEps, R_val, ite_eq_right hnot_u_lt1, hlog4, hlog3, hinE_eq, hinB5_eq]
    rw [decide_eq_true_eq] at hk
    simpa [Bool.and_eq_true] using hk.symm
  -- s5 and s7
  have h_s5 : ∃ p5 a5 b5, 0 < a5.2 ∧ 0 < b5.2 ∧
      cutoffState true (u / 5) = some (p5, toQ a5 * (u / 5) + toQ b5) ∧
      (p5, a5, b5) = rowChild5 r := by
    cases hidx5 : r.idx5 with
    | none =>
      simp only [rowOk5, rowChild5, hidx5] at hok5 ⊢
      rw [qMulLeNat_iff hpr] at hok5; push_cast at hok5
      have hu5 : u / 5 < 1 := by linarith
      refine ⟨false, (0, 1), (0, 1), by norm_num, by norm_num, ?_, rfl⟩
      rw [cutoffState, dite_eq_left hu5]; simp [toQ]
    | some i =>
      simp only [rowOk5, rowChild5, hidx5] at hok5 ⊢
      cases hget : listGet mergedPieces1 i with
      | none => simp [hget] at hok5
      | some mp =>
        simp only [hget, Bool.and_eq_true] at hok5
        have hmem := listGet_mem hget
        have hchk := List.all_eq_true.mp hm1 mp hmem
        simp only [checkBasePiece, Bool.and_eq_true, qPos_iff] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨hmpl, hmpr⟩, hmpa⟩, hmpb⟩, _⟩, _⟩
        rw [qLeDiv_iff hmpl hpl (by norm_num)] at hok5
        rw [qDivLe_iff hpr (by norm_num) hmpr] at hok5
        refine ⟨mp.p, mp.a, mp.b, hmpa, hmpb, ?_, rfl⟩
        exact hs5 mp hmem (by linarith) (by linarith)
  rcases h_s5 with ⟨p5, a5, b5, ha5, hb5, hcs5, hs5_eq⟩
  have h_s7 : ∃ p7 a7 b7, 0 < a7.2 ∧ 0 < b7.2 ∧
      cutoffState eps (u / 7) = some (p7, toQ a7 * (u / 7) + toQ b7) ∧
      (p7, a7, b7) = rowChild7 t7 r := by
    cases hidx7 : r.idx7 with
    | none =>
      simp only [rowOk7, rowChild7, hidx7] at hok7 ⊢
      rw [qMulLeNat_iff hpr] at hok7; push_cast at hok7
      have hu7 : u / 7 < 1 := by linarith
      refine ⟨false, (0, 1), (0, 1), by norm_num, by norm_num, ?_, rfl⟩
      rw [cutoffState, dite_eq_left hu7]; simp [toQ]
    | some i =>
      simp only [rowOk7, rowChild7, hidx7] at hok7 ⊢
      cases hget : listGet t7 i with
      | none => simp [hget] at hok7
      | some mp =>
        simp only [hget, Bool.and_eq_true] at hok7
        have hmem := listGet_mem hget
        have hchk := List.all_eq_true.mp ht7 mp hmem
        simp only [checkBasePiece, Bool.and_eq_true, qPos_iff] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨hmpl, hmpr⟩, hmpa⟩, hmpb⟩, _⟩, _⟩
        rw [qLeDiv_iff hmpl hpl (by norm_num)] at hok7
        rw [qDivLe_iff hpr (by norm_num) hmpr] at hok7
        refine ⟨mp.p, mp.a, mp.b, hmpa, hmpb, ?_, rfl⟩
        exact hs7 mp hmem (by linarith) (by linarith)
  rcases h_s7 with ⟨p7, a7, b7, ha7, hb7, hcs7, hs7_eq⟩
  -- Unpack hwin
  rw [rowWin, ← hs5_eq, ← hs7_eq] at hwin
  dsimp only at hwin
  rw [rowFail, ← hs5_eq, ← hs7_eq] at hfail
  dsimp only at hfail
  cases hls : lsGet lsCache25Lit r.p r.k with
  | none => simp [hls] at hwin
  | some lm =>
    rcases lm with ⟨lam, mu⟩
    obtain ⟨hk_lt25, hls_eq⟩ := lsGet_some_iff r.p r.k (lam, mu) hls
    simp only [hls, Bool.and_eq_true] at hwin
    rcases hwin with ⟨⟨⟨⟨⟨⟨hwi, hbeq⟩, hall⟩, hle_l⟩, hle_r⟩, hmu_l⟩, hmu_r⟩
    rw [decide_eq_true_eq] at hwi
    have hbr_pos : ∀ i, let bi := branchZ lam p5 a5 b5 p7 a7 b7 r.p i
        0 < bi.2.1 ∧ 0 < bi.2.2.2 := fun i => branchZ_pos ha5 hb5 ha7 hb7
    have hw_eq := branchEqQRat_spec (hbr_pos r.winIdx).1 (hbr_pos r.winIdx).2 hpa hpb hbeq
    have hall' : ∀ i ∈ [0, 1, 2, 3],
        let bi := branchZ lam p5 a5 b5 p7 a7 b7 r.p i
        ((bi.1 : ℚ) / bi.2.1 * u + (bi.2.2.1 : ℚ) / bi.2.2.2 ≤ toQ r.a * u + toQ r.b) := by
      intro i hi
      have hbi := List.all_eq_true.mp hall i hi
      simp only [Bool.and_eq_true] at hbi
      rw [affLe_iff (hbr_pos i).1 (hbr_pos i).2 hpa hpb hpl] at hbi
      rw [affLe_iff (hbr_pos i).1 (hbr_pos i).2 hpa hpb hpr] at hbi
      exact lin_le_of_endpoints hlu hur.le hlr hbi.1 hbi.2
    obtain ⟨he0, he1, he2, he3⟩ := branchZ_eval (lam := lam) (p5 := p5) (a5 := a5)
      (b5 := b5) (p7 := p7) (a7 := a7) (b7 := b7) (p := r.p) u
    have hzeta_eq :
        max (3 / 4 * u) (max lam (max ((if r.p == p5 then (4 : ℚ) else 6) *
          (toQ a5 * (u / 5) + toQ b5))
          ((if r.p == p7 then (4 : ℚ) else 6) * (toQ a7 * (u / 7) + toQ b7)))) =
        toQ r.a * u + toQ r.b := by
      rw [← he0, ← he1, ← he2, ← he3]
      apply max_four_eq (hall' 0 (by simp)) (hall' 1 (by simp))
        (hall' 2 (by simp)) (hall' 3 (by simp))
      have hcases : r.winIdx = 0 ∨ r.winIdx = 1 ∨ r.winIdx = 2 ∨ r.winIdx = 3 := by omega
      rcases hcases with h0 | h0 | h0 | h0 <;> simp [h0] at hw_eq
      · left; rw [hw_eq.1, hw_eq.2]
      · right; left; rw [hw_eq.1, hw_eq.2]
      · right; right; left; rw [hw_eq.1, hw_eq.2]
      · right; right; right; rw [hw_eq.1, hw_eq.2]
    rw [affLe_iff hpa hpb (by norm_num) (by norm_num) hpl] at hle_l
    rw [affLe_iff hpa hpb (by norm_num) (by norm_num) hpr] at hle_r
    have hzeta_le_u : toQ r.a * u + toQ r.b ≤ u := by
      have hl' : toQ r.a * toQ r.l + toQ r.b ≤ 1 * toQ r.l + 0 := by simpa [toQ] using hle_l
      have hr' : toQ r.a * toQ r.r + toQ r.b ≤ 1 * toQ r.r + 0 := by simpa [toQ] using hle_r
      linarith [lin_le_of_endpoints hlu hur.le hlr hl' hr']
    rw [affLt_iff hpa hpb (by norm_num) (Nat.pos_of_ne_zero mu.den_nz) hpl] at hmu_l
    rw [affLe_iff hpa hpb (by norm_num) (Nat.pos_of_ne_zero mu.den_nz) hpr] at hmu_r
    have hzeta_lt_mu : toQ r.a * u + toQ r.b < mu := by
      have hl' : toQ r.a * toQ r.l + toQ r.b < 0 * toQ r.l + mu := by
        simpa [toQ, Rat.num_div_den] using hmu_l
      have hr' : toQ r.a * toQ r.r + toQ r.b ≤ 0 * toQ r.r + mu := by
        simpa [toQ, Rat.num_div_den] using hmu_r
      linarith [lin_lt_of_endpoints hlu hur hl' hr']
    have htry_rp : tryParity eps u (p5, toQ a5 * (u / 5) + toQ b5)
        (p7, toQ a7 * (u / 7) + toQ b7) r.p = some (r.p, toQ r.a * u + toQ r.b) := by
      rw [tryParity, hk_val, hls_eq]
      dsimp only
      rw [hzeta_eq, ite_eq_left ⟨hzeta_le_u, hzeta_lt_mu⟩]
    -- Now show cutoffState eps u = some (r.p, toQ r.a * u + toQ r.b)
    have hcs_eq : cutoffState eps u = some (r.p, toQ r.a * u + toQ r.b) := by
      rw [cutoffState, dite_eq_right hnot_u_lt1, hcs5, hcs7]
      dsimp only
      rw [haStar]
      set pref := (r.a2 % 2 == 1)
      by_cases hp : r.p = pref
      · rw [← hp, htry_rp]
      · have hp_beq : (r.p == pref) = false := beq_false_of_ne hp
        have hnot_pref : (!pref) = r.p := by
          revert hp; cases r.p <;> cases pref <;> decide
        rw [ite_eq_right (by simp [hp_beq])] at hfail
        have htry_pref : tryParity eps u (p5, toQ a5 * (u / 5) + toQ b5)
            (p7, toQ a7 * (u / 7) + toQ b7) pref = none := by
          cases hlsp : lsGet lsCache25Lit pref r.k with
          | none =>
            have hnone := lsGet_none_of_lt pref hk_lt25 hlsp
            rw [tryParity, hk_val, hnone]
          | some lmp =>
            rcases lmp with ⟨lp, mp⟩
            obtain ⟨_, hlsp_eq⟩ := lsGet_some_iff pref r.k (lp, mp) hlsp
            rw [hlsp] at hfail
            dsimp only at hfail
            rw [Bool.and_eq_true] at hfail
            rcases hfail with ⟨hfb_lt, hfk⟩
            rw [decide_eq_true_eq] at hfb_lt
            have hbrp_pos : ∀ i, let bi := branchZ lp p5 a5 b5 p7 a7 b7 pref i
                0 < bi.2.1 ∧ 0 < bi.2.2.2 := fun i => branchZ_pos ha5 hb5 ha7 hb7
            obtain ⟨hf0, hf1, hf2, hf3⟩ := branchZ_eval (lam := lp) (p5 := p5) (a5 := a5)
              (b5 := b5) (p7 := p7) (a7 := a7) (b7 := b7) (p := pref) u
            have hfb_le_zeta :
                let fb := branchZ lp p5 a5 b5 p7 a7 b7 pref r.failBranch
                ((fb.1 : ℚ) / fb.2.1 * u + (fb.2.2.1 : ℚ) / fb.2.2.2) ≤
                max (3 / 4 * u) (max lp (max ((if pref == p5 then (4 : ℚ) else 6) *
                  (toQ a5 * (u / 5) + toQ b5))
                  ((if pref == p7 then (4 : ℚ) else 6) * (toQ a7 * (u / 7) + toQ b7)))) := by
              have hcases : r.failBranch = 0 ∨ r.failBranch = 1 ∨
                  r.failBranch = 2 ∨ r.failBranch = 3 := by omega
              rcases hcases with h0 | h0 | h0 | h0 <;> simp only [h0]
              · rw [hf0]; exact le_max_left _ _
              · rw [hf1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
              · rw [hf2]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                  (le_max_right _ _)
              · rw [hf3]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
                  (le_max_right _ _)
            rw [tryParity, hk_val, hlsp_eq]
            dsimp only
            split_ifs at hfk with hk2 hk3
            · simp only [Bool.and_eq_true] at hfk
              rw [affLt_iff (by norm_num) (by norm_num)
                (hbrp_pos r.failBranch).1 (hbrp_pos r.failBranch).2 hpl] at hfk
              rw [affLe_iff (by norm_num) (by norm_num)
                (hbrp_pos r.failBranch).1 (hbrp_pos r.failBranch).2 hpr] at hfk
              have hult := lin_lt_of_endpoints hlu hur hfk.1 hfk.2
              have hgt : u < max (3 / 4 * u) (max lp (max ((if pref == p5 then (4 : ℚ) else 6) *
                  (toQ a5 * (u / 5) + toQ b5))
                  ((if pref == p7 then (4 : ℚ) else 6) * (toQ a7 * (u / 7) + toQ b7)))) := by
                have hu_id : ((1 : ℤ) : ℚ) / (1 : ℕ) * u + ((0 : ℤ) : ℚ) / (1 : ℕ) = u := by
                  norm_num
                linarith [hult, hfb_le_zeta]
              rw [ite_eq_right (fun h => not_le_of_gt hgt h.1)]
            · simp only [Bool.and_eq_true] at hfk
              rw [affLe_iff (by norm_num) (Nat.pos_of_ne_zero mp.den_nz)
                (hbrp_pos r.failBranch).1 (hbrp_pos r.failBranch).2 hpl] at hfk
              rw [affLe_iff (by norm_num) (Nat.pos_of_ne_zero mp.den_nz)
                (hbrp_pos r.failBranch).1 (hbrp_pos r.failBranch).2 hpr] at hfk
              have hmple := lin_le_of_endpoints hlu hur.le hlr hfk.1 hfk.2
              have hge : mp ≤ max (3 / 4 * u) (max lp (max ((if pref == p5 then (4 : ℚ) else 6) *
                  (toQ a5 * (u / 5) + toQ b5))
                  ((if pref == p7 then (4 : ℚ) else 6) * (toQ a7 * (u / 7) + toQ b7)))) := by
                have hmp_id : ((0 : ℤ) : ℚ) / (1 : ℕ) * u + (mp.num : ℚ) / mp.den = mp := by
                  simp [Rat.num_div_den]
                linarith [hmple, hfb_le_zeta]
              rw [ite_eq_right (fun h => not_lt_of_ge hge h.2)]
        rw [htry_pref, hnot_pref, htry_rp]
    -- Finally match r.mIdx in tSelf
    cases hget : listGet tSelf r.mIdx with
    | none => simp [hget] at hmIdx
    | some mp =>
      simp only [hget, Bool.and_eq_true, beq_iff_eq] at hmIdx
      rcases hmIdx with ⟨⟨⟨⟨hml, hmr⟩, hmp⟩, hma⟩, hmb⟩
      have hmem := listGet_mem hget
      have hchk := List.all_eq_true.mp htSelf mp hmem
      simp only [checkBasePiece, Bool.and_eq_true, qPos_iff] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hmpl, hmpr⟩, hmpa⟩, hmpb⟩, _⟩, _⟩
      rw [qLe_iff hmpl hpl] at hml
      rw [qLe_iff hpr hmpr] at hmr
      rw [qEq_iff hmpa hpa] at hma
      rw [qEq_iff hmpb hpb] at hmb
      exact ⟨mp, hmem, by linarith, by linarith, by rw [hcs_eq, hmp, hma, hmb]⟩

lemma checkBaseRow_pos {c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))} {eps : Bool}
    {tSelf t7 : List BasePiece} {r : BaseRow}
    (h : checkBaseRow c eps tSelf t7 r = true) :
    0 < r.l.2 ∧ 0 < r.r.2 := by
  rw [checkBaseRow, Bool.and_eq_true, Bool.and_eq_true, qPos_iff, qPos_iff] at h
  exact ⟨h.1.2, h.2⟩

lemma checkRowsChain_go_nil {c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))} {eps : Bool}
    {tSelf t7 : List BasePiece} {hi : QRat} {prevR : BaseRow} :
    checkRowsChainGo c eps tSelf t7 hi prevR [] =
      (checkBaseRow c eps tSelf t7 prevR && qEq prevR.r hi) := rfl

lemma checkRowsChain_go_cons {c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))} {eps : Bool}
    {tSelf t7 : List BasePiece} {hi : QRat} {prevR nxt : BaseRow} {tl : List BaseRow} :
    checkRowsChainGo c eps tSelf t7 hi prevR (nxt :: tl) =
      (checkBaseRow c eps tSelf t7 prevR &&
        qEq prevR.r nxt.l && checkRowsChainGo c eps tSelf t7 hi nxt tl) := rfl

lemma checkRowsChain_go_mem {c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))} {eps : Bool}
    {tSelf t7 : List BasePiece} {hi : QRat} (hhi : 0 < hi.2)
    (prevR : BaseRow) (rest : List BaseRow)
    (hgo : checkRowsChainGo c eps tSelf t7 hi prevR rest = true)
    {u : ℚ} (hlo : toQ prevR.l ≤ u) (hur : u < toQ hi) :
    ∃ r ∈ prevR :: rest, checkBaseRow c eps tSelf t7 r = true ∧
      toQ r.l ≤ u ∧ u < toQ r.r := by
  induction rest generalizing prevR with
  | nil =>
    rw [checkRowsChain_go_nil, Bool.and_eq_true] at hgo
    have hpr : 0 < prevR.r.2 := (checkBaseRow_pos hgo.1).2
    rw [qEq_iff hpr hhi] at hgo
    exact ⟨prevR, List.mem_cons_self, hgo.1, hlo, hgo.2 ▸ hur⟩
  | cons nxt tl ih =>
    rw [checkRowsChain_go_cons, Bool.and_eq_true, Bool.and_eq_true] at hgo
    rcases hgo with ⟨⟨hchk, heq⟩, hrest⟩
    have hpr : 0 < prevR.r.2 := (checkBaseRow_pos hchk).2
    have hnl : 0 < nxt.l.2 := by
      cases tl
      · rw [checkRowsChain_go_nil, Bool.and_eq_true] at hrest
        exact (checkBaseRow_pos hrest.1).1
      · rw [checkRowsChain_go_cons, Bool.and_eq_true, Bool.and_eq_true] at hrest
        exact (checkBaseRow_pos hrest.1.1).1
    rw [qEq_iff hpr hnl] at heq
    by_cases hlt : u < toQ prevR.r
    · exact ⟨prevR, List.mem_cons_self, hchk, hlo, hlt⟩
    · have hle : toQ nxt.l ≤ u := by rw [← heq]; exact le_of_not_gt hlt
      obtain ⟨r, hr_mem, hr_chk, hr_lo, hr_hi⟩ := ih nxt hrest hle
      exact ⟨r, List.mem_cons_of_mem _ hr_mem, hr_chk, hr_lo, hr_hi⟩

lemma checkRowsChain_mem {c : List (Option (ℚ × ℚ) × Option (ℚ × ℚ))} {eps : Bool}
    {tSelf t7 : List BasePiece} {lo hi : QRat} (hlo_pos : 0 < lo.2) (hhi_pos : 0 < hi.2)
    {rows : List BaseRow}
    (hchain : checkRowsChain c eps tSelf t7 lo hi rows = true)
    {u : ℚ} (hlo : toQ lo ≤ u) (hur : u < toQ hi) :
    ∃ r ∈ rows, checkBaseRow c eps tSelf t7 r = true ∧
      toQ r.l ≤ u ∧ u < toQ r.r := by
  cases rows with
  | nil => simp [checkRowsChain] at hchain
  | cons r rs =>
    simp only [checkRowsChain, Bool.and_eq_true] at hchain
    rcases hchain with ⟨heq, hgo⟩
    have hrl : 0 < r.l.2 := by
      cases rs
      · rw [checkRowsChain_go_nil, Bool.and_eq_true] at hgo
        exact (checkBaseRow_pos hgo.1).1
      · rw [checkRowsChain_go_cons, Bool.and_eq_true, Bool.and_eq_true] at hgo
        exact (checkBaseRow_pos hgo.1.1).1
    rw [qEq_iff hrl hlo_pos] at heq
    exact checkRowsChain_go_mem hhi_pos r rs hgo (by rw [heq]; exact hlo) hur

lemma checkBasePiece_pos {mp : BasePiece} (h : checkBasePiece mp = true) :
    0 < mp.l.2 ∧ 0 < mp.r.2 ∧ 0 < mp.a.2 ∧ 0 < mp.b.2 ∧
      1 ≤ toQ mp.l ∧ toQ mp.l < toQ mp.r := by
  simp only [checkBasePiece, Bool.and_eq_true, qPos_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hl, hr⟩, ha⟩, hb⟩, h1⟩, hlt⟩
  rw [qLe_iff (by norm_num) hl] at h1
  rw [qLt_iff hl hr] at hlt
  simp only [toQ, Int.cast_one, Nat.cast_one, div_one] at h1
  exact ⟨hl, hr, ha, hb, h1, hlt⟩

lemma piecesChain_all {l : List BasePiece} (h : piecesChain l = true) :
    l.all checkBasePiece = true := by
  rw [List.all_eq_true]
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact h
    | cons b rest =>
      simp only [piecesChain, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1.1
      · exact ih h.2 x hx'

lemma piecesChain_head_le {h : BasePiece} {t : List BasePiece}
    (hc : piecesChain (h :: t) = true) :
    ∀ y ∈ t, toQ h.r ≤ toQ y.l := by
  induction t generalizing h with
  | nil => intro y hy; simp at hy
  | cons b rest ih =>
    simp only [piecesChain, Bool.and_eq_true] at hc
    have hch := checkBasePiece_pos hc.1.1
    have hcb := checkBasePiece_pos (List.all_eq_true.mp (piecesChain_all hc.2) b List.mem_cons_self)
    have hle : toQ h.r ≤ toQ b.l := (qLe_iff hch.2.1 hcb.1).mp hc.1.2
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hle
    · have hle2 := ih hc.2 y hy'
      linarith [hcb.2.2.2.2.2]

lemma piecesChain_unique {l : List BasePiece} (hc : piecesChain l = true)
    {x y : BasePiece} (hx : x ∈ l) (hy : y ∈ l) {u : ℚ}
    (hxl : toQ x.l ≤ u) (hxr : u < toQ x.r)
    (hyl : toQ y.l ≤ u) (hyr : u < toQ y.r) :
    x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · have hle := piecesChain_head_le hc y hy'
        linarith
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hle := piecesChain_head_le hc x hx'
        linarith
      · have hc' : piecesChain t = true := by
          cases t with
          | nil => simp at hx'
          | cons b rest =>
            simp only [piecesChain, Bool.and_eq_true] at hc
            exact hc.2
        exact ih hc' hx' hy'

lemma base_range_ind (N : ℕ) :
    ∀ u : ℚ, ⌊u⌋₊ ≤ N → 1 ≤ u → u < (T0 : ℚ) →
      (∃ mp ∈ mergedPieces1, toQ mp.l ≤ u ∧ u < toQ mp.r ∧
        cutoffState true u = some (mp.p, toQ mp.a * u + toQ mp.b)) ∧
      (∃ mp ∈ mergedPieces0, toQ mp.l ≤ u ∧ u < toQ mp.r ∧
        cutoffState false u = some (mp.p, toQ mp.a * u + toQ mp.b)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u huN hu1 huT0
    have hcert := base_cert_ok
    have hpos := pieces_pos_ok
    have hm0 := piecesChain_all hpos.1
    have hm1 := piecesChain_all hpos.2
    have hT0_pos : 0 < (1 : ℕ) := by norm_num
    have hs5 : ∀ mp ∈ mergedPieces1, toQ mp.l ≤ u / 5 → u / 5 < toQ mp.r →
        cutoffState true (u / 5) = some (mp.p, toQ mp.a * (u / 5) + toQ mp.b) := by
      intro mp hmp hlo hhi
      have hchk := checkBasePiece_pos (List.all_eq_true.mp hm1 mp hmp)
      have h1 : 1 ≤ u / 5 := le_trans hchk.2.2.2.2.1 hlo
      have hfl : ⌊u / 5⌋₊ < ⌊u⌋₊ := floor_div_lt_floor hu1 (by norm_num)
      have hT : u / 5 < (T0 : ℚ) := by linarith
      obtain ⟨mp', hmp', hlo', hhi', hcs'⟩ :=
        (ih ⌊u / 5⌋₊ (by omega) (u / 5) le_rfl h1 hT).1
      have heq := piecesChain_unique hpos.2 hmp hmp' hlo hhi hlo' hhi'
      rwa [heq]
    have hs7_1 : ∀ mp ∈ mergedPieces1, toQ mp.l ≤ u / 7 → u / 7 < toQ mp.r →
        cutoffState true (u / 7) = some (mp.p, toQ mp.a * (u / 7) + toQ mp.b) := by
      intro mp hmp hlo hhi
      have hchk := checkBasePiece_pos (List.all_eq_true.mp hm1 mp hmp)
      have h1 : 1 ≤ u / 7 := le_trans hchk.2.2.2.2.1 hlo
      have hfl : ⌊u / 7⌋₊ < ⌊u⌋₊ := floor_div_lt_floor hu1 (by norm_num)
      have hT : u / 7 < (T0 : ℚ) := by linarith
      obtain ⟨mp', hmp', hlo', hhi', hcs'⟩ :=
        (ih ⌊u / 7⌋₊ (by omega) (u / 7) le_rfl h1 hT).1
      have heq := piecesChain_unique hpos.2 hmp hmp' hlo hhi hlo' hhi'
      rwa [heq]
    have hs7_0 : ∀ mp ∈ mergedPieces0, toQ mp.l ≤ u / 7 → u / 7 < toQ mp.r →
        cutoffState false (u / 7) = some (mp.p, toQ mp.a * (u / 7) + toQ mp.b) := by
      intro mp hmp hlo hhi
      have hchk := checkBasePiece_pos (List.all_eq_true.mp hm0 mp hmp)
      have h1 : 1 ≤ u / 7 := le_trans hchk.2.2.2.2.1 hlo
      have hfl : ⌊u / 7⌋₊ < ⌊u⌋₊ := floor_div_lt_floor hu1 (by norm_num)
      have hT : u / 7 < (T0 : ℚ) := by linarith
      obtain ⟨mp', hmp', hlo', hhi', hcs'⟩ :=
        (ih ⌊u / 7⌋₊ (by omega) (u / 7) le_rfl h1 hT).2
      have heq := piecesChain_unique hpos.1 hmp hmp' hlo hhi hlo' hhi'
      rwa [heq]
    have hu_lo : toQ ((1 : ℤ), (1 : ℕ)) ≤ u := by simpa [toQ] using hu1
    have hu_hi : u < toQ ((T0 : ℤ), (1 : ℕ)) := by simpa [toQ] using huT0
    refine ⟨?_, ?_⟩
    · obtain ⟨r, _, hr_chk, hr_lo, hr_hi⟩ :=
        checkRowsChain_mem hT0_pos hT0_pos hcert.1 hu_lo hu_hi
      exact base_row_sound hm1 hm1 hm1 hr_chk hr_lo hr_hi hs5 hs7_1
    · obtain ⟨r, _, hr_chk, hr_lo, hr_hi⟩ :=
        checkRowsChain_mem hT0_pos hT0_pos hcert.2 hu_lo hu_hi
      exact base_row_sound hm0 hm0 hm1 hr_chk hr_lo hr_hi hs5 hs7_0

/-- Base-range verification: the cutoff recursion succeeds on `[1, T₀)`. -/
lemma base_range_succeeds (eps : Bool) (u : ℚ) (hu1 : 1 ≤ u) (huT0 : u < (T0 : ℚ)) :
    (cutoffState eps u).isSome = true := by
  have h := base_range_ind ⌊u⌋₊ u le_rfl hu1 huT0
  cases eps
  · obtain ⟨mp, _, _, _, hcs⟩ := h.2
    simp [hcs]
  · obtain ⟨mp, _, _, _, hcs⟩ := h.1
    simp [hcs]

end Erdos1062Lower
