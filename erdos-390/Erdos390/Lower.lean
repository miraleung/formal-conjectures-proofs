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
# Erdős Problem 390: Asymptotic Lower Bound

This file proves the asymptotic lower bound
`f n - 2 * n ≥ (C0 - ε) * n / log n` eventually for every `ε > 0`, conditional on
the Prime Number Theorem for `Nat.primeCounting`, where
`C0 = 4029639598 / 25970038185 = (∑ k ∈ Icc 1 13, 1 / ((k + 1) * (2 * k + 1))) / (∑ q ∈ P, 1 / (q - 1))`
and `P = {2, 3, 5, 7, 11, 13, 17, 19, 23}`.
-/

@[expose] public section

open scoped Nat
open Filter Asymptotics Real

namespace Erdos390Lower

/-- The exact asymptotic constant `C0 = 4029639598 / 25970038185` for Erdős Problem 390. -/
noncomputable def C0 : ℝ := (4029639598 : ℝ) / 25970038185

/-- The set of primes up to 27. -/
def smallPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

/-- Numerator sum `∑ k ∈ Icc 1 13, 1 / ((k + 1) * (2 * k + 1))`. -/
noncomputable def N0 : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) 13, (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))

/-- Denominator sum `∑ q ∈ smallPrimes, 1 / (q - 1)`. -/
noncomputable def D0 : ℝ := ∑ q ∈ smallPrimes, (1 : ℝ) / ((q : ℝ) - 1)

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by
  decide

private lemma smallPrimes_card : smallPrimes.card = 9 := by
  decide

private lemma exists_smallPrime_dvd_Icc :
    ∀ m ∈ Finset.Icc 2 27, ∃ q ∈ smallPrimes, q ∣ m := by
  decide

private lemma N0_eq_rat : N0 = (2014819799 : ℝ) / 5736673800 := by
  norm_num [N0, Finset.sum_Icc_succ_top]

private lemma D0_eq_rat : D0 = (17927 : ℝ) / 7920 := by
  norm_num [D0, smallPrimes]

private lemma D0_pos : 0 < D0 := by
  rw [D0_eq_rat]
  norm_num

private lemma C0_eq_div : C0 = N0 / D0 := by
  rw [C0, N0_eq_rat, D0_eq_rat]
  norm_num

private lemma C0_pos : 0 < C0 := by
  rw [C0]
  norm_num

private lemma C0_lt_one : C0 < 1 := by
  rw [C0]
  norm_num

/-! ### Step 1: Nonemptiness and Finset Extraction -/

/-- For `n ≥ 3`, the set defining `f n` is nonempty (witnessed by the singleton `{n!}`). -/
theorem f_set_nonempty {n : ℕ} (hn : 3 ≤ n) :
    {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧ n < g 0 ∧ g (k - 1) = m ∧
      ∏ i < k, g i = Nat.factorial n}.Nonempty := by
  refine ⟨Nat.factorial n, 1, fun i => Nat.factorial n + i, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.add_lt_add_left hab _
  · have h1 : 2 ≤ (n - 1)! := by
      have h2 : 2 ≤ n - 1 := by omega
      calc
        2 = 2! := by decide
        _ ≤ (n - 1)! := Nat.factorial_le h2
    have hfac : n * (n - 1)! = n ! := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    calc
      n < n * 2 := by omega
      _ ≤ n * (n - 1)! := Nat.mul_le_mul_left n h1
      _ = n ! + 0 := by rw [hfac, add_zero]
  · simp
  · have hIio : Finset.Iio 1 = {0} := by
      ext i
      simp
    rw [hIio]
    simp

/-- Convert a strictly monotone product witness for `n!` into a `Finset ℕ` inside `Ioc n m`. -/
theorem exists_finset_of_strictMono {n m k : ℕ} {g : ℕ → ℕ}
    (hn : 3 ≤ n) (hg : StrictMono g) (h0 : n < g 0) (hm : g (k - 1) = m)
    (hprod : ∏ i ∈ Finset.Iio k, g i = Nat.factorial n) :
    ∃ S : Finset ℕ, S ⊆ Finset.Ioc n m ∧ ∏ a ∈ S, a = Nat.factorial n := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    have hfac : 2 ≤ n ! := by
      calc
        2 = 2! := by decide
        _ ≤ n ! := Nat.factorial_le (by omega)
    simp at hprod
    omega
  refine ⟨(Finset.Iio k).image g, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rw [Finset.mem_Iio] at hi
    rw [Finset.mem_Ioc]
    refine ⟨lt_of_lt_of_le h0 (hg.monotone (Nat.zero_le i)), ?_⟩
    rw [← hm]
    exact hg.monotone (by omega)
  · rw [Finset.prod_image (fun x _ y _ h => hg.injective h)]
    exact hprod

/-! ### Step 2: Exact Product Identity in `ℕ` -/

private lemma prod_Ioc_zero_eq_factorial (k : ℕ) :
    ∏ a ∈ Finset.Ioc 0 k, a = k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIoc : Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) := by
      ext a
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Ioc 0 k := by simp
    rw [hIoc, Finset.prod_insert hnot, ih, Nat.factorial_succ]

private lemma prod_Ioc_mul_factorial {a b : ℕ} (hab : a ≤ b) :
    (∏ x ∈ Finset.Ioc a b, x) * a ! = b ! := by
  have hunion : Finset.Ioc 0 a ∪ Finset.Ioc a b = Finset.Ioc 0 b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ioc] at hx1 hx2
    omega
  rw [← prod_Ioc_zero_eq_factorial a, ← prod_Ioc_zero_eq_factorial b, ← hunion,
    Finset.prod_union hdisj, mul_comm]

/-- For any finite set `S` whose product is `n!`, the complement `T = Ioc n (2*n) \ S`
and overflow `U = S \ Ioc n (2*n)` satisfy `∏ b ∈ T, b = choose (2*n) n * ∏ u ∈ U, u`. -/
theorem prod_T_eq_choose_mul_prod_U {n : ℕ} {S : Finset ℕ}
    (hprod : ∏ a ∈ S, a = Nat.factorial n) :
    ∏ b ∈ (Finset.Ioc n (2 * n) \ S), b =
      Nat.choose (2 * n) n * ∏ u ∈ (S \ Finset.Ioc n (2 * n)), u := by
  set I := Finset.Ioc n (2 * n)
  set T := I \ S
  set U := S \ I
  have hI_fac : (∏ a ∈ I, a) * n ! = (2 * n)! := prod_Ioc_mul_factorial (by omega)
  have hchoose : Nat.choose (2 * n) n * n ! * n ! = (2 * n)! := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    simpa [hsub] using hc
  have hI_eq : ∏ a ∈ I, a = Nat.choose (2 * n) n * n ! := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    rw [hI_fac, ← hchoose]
  have hI_split : ∏ a ∈ I, a = (∏ a ∈ I ∩ S, a) * (∏ b ∈ T, b) := by
    have hu : (I ∩ S) ∪ T = I := by
      ext x
      simp only [T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hd : Disjoint (I ∩ S) T := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [T, Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2 hx1.2
    rw [← Finset.prod_union hd, hu]
  have hS_split : n ! = (∏ a ∈ I ∩ S, a) * (∏ u ∈ U, u) := by
    have hu : (I ∩ S) ∪ U = S := by
      ext x
      simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hd : Disjoint (I ∩ S) U := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [U, Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2 hx1.1
    rw [← hprod, ← Finset.prod_union hd, hu]
  have hpos : 0 < ∏ a ∈ I ∩ S, a := by
    apply Finset.prod_pos
    intro a ha
    have haI : a ∈ I := (Finset.mem_inter.mp ha).1
    rw [Finset.mem_Ioc] at haI
    omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (∏ a ∈ I ∩ S, a) * (∏ b ∈ T, b) = ∏ a ∈ I, a := hI_split.symm
    _ = Nat.choose (2 * n) n * n ! := hI_eq
    _ = Nat.choose (2 * n) n * ((∏ a ∈ I ∩ S, a) * (∏ u ∈ U, u)) := by rw [hS_split]
    _ = (∏ a ∈ I ∩ S, a) * (Nat.choose (2 * n) n * ∏ u ∈ U, u) := by ring

private lemma sdiff_Ioc_subset {n m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ioc n m) :
    S \ Finset.Ioc n (2 * n) ⊆ Finset.Ioc (2 * n) (2 * n + (m - 2 * n)) := by
  intro u hu
  rw [Finset.mem_sdiff] at hu
  have huS := Finset.mem_Ioc.mp (hS hu.1)
  have huNot := hu.2
  rw [Finset.mem_Ioc] at huNot ⊢
  omega

/-! ### Step 3: Prime-Interval Lower Bound on Small-Prime Valuations of `∏ b ∈ T, b` -/

/-- Primes in the `k`-th interval `(n / (k + 1), 2 * n / (2 * k + 1)]`. -/
private def primeBlock (n k : ℕ) : Finset ℕ :=
  (Finset.Ioc (n / (k + 1)) (2 * n / (2 * k + 1))).filter Nat.Prime

/-- Disjoint union of the first 13 prime blocks. -/
private def Qset (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 13).biUnion (primeBlock n)

private lemma div_endpoints_le (n k : ℕ) : n / (k + 1) ≤ 2 * n / (2 * k + 1) := by
  have h1 : n / (k + 1) = (2 * n) / (2 * (k + 1)) :=
    (Nat.mul_div_mul_left n (k + 1) (by omega : 0 < 2)).symm
  rw [h1]
  exact Nat.div_le_div_left (by omega) (by omega)

private lemma primeBlock_disjoint (n : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 13 : Set ℕ) (primeBlock n) := by
  intro k1 _ k2 _ hne
  change Disjoint (primeBlock n k1) (primeBlock n k2)
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbound : 2 * n / (2 * k2 + 1) ≤ n / (k1 + 1) := by
      have h1 : n / (k1 + 1) = (2 * n) / (2 * (k1 + 1)) :=
        (Nat.mul_div_mul_left n (k1 + 1) (by omega : 0 < 2)).symm
      rw [h1]
      exact Nat.div_le_div_left (by omega) (by omega)
    omega
  · have hbound : 2 * n / (2 * k1 + 1) ≤ n / (k2 + 1) := by
      have h1 : n / (k2 + 1) = (2 * n) / (2 * (k2 + 1)) :=
        (Nat.mul_div_mul_left n (k2 + 1) (by omega : 0 < 2)).symm
      rw [h1]
      exact Nat.div_le_div_left (by omega) (by omega)
    omega

private lemma Qset_card (n : ℕ) :
    (Qset n).card = ∑ k ∈ Finset.Icc 1 13, (primeBlock n k).card := by
  exact Finset.card_biUnion (primeBlock_disjoint n)

private lemma card_Ioc_filter_prime {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hEq : (Finset.Ioc a b).filter Nat.Prime =
      (Finset.range (b + 1)).filter Nat.Prime \ (Finset.range (a + 1)).filter Nat.Prime := by
    ext x
    by_cases hp : x.Prime
    · simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range, hp,
        and_true]
      omega
    · simp [hp]
  have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆ (Finset.range (b + 1)).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma Qset_card_cast (n : ℕ) :
    ((Qset n).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 13,
        ((Nat.primeCounting (2 * n / (2 * k + 1)) : ℝ) -
          (Nat.primeCounting (n / (k + 1)) : ℝ)) := by
  rw [Qset_card, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hab : n / (k + 1) ≤ 2 * n / (2 * k + 1) := div_endpoints_le n k
  rw [primeBlock, card_Ioc_filter_prime hab,
    Nat.cast_sub (Nat.monotone_primeCounting hab)]

private lemma primeBlock_props {n k p : ℕ} (hk : k ∈ Finset.Icc 1 13)
    (hp_mem : p ∈ primeBlock n k) :
    p.Prime ∧ n < (k + 1) * p ∧ (2 * k + 1) * p ≤ 2 * n ∧ k * p < n ∧
      n / p = k ∧ (2 * n) / p = 2 * k + 1 ∧ n < 14 * p := by
  simp only [Finset.mem_Icc] at hk
  simp only [primeBlock, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
  rcases hp_mem with ⟨⟨hlo, hhi⟩, hp⟩
  have h1 : n < (k + 1) * p := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < k + 1 by omega)).mp hlo
    linarith
  have h2 : (2 * k + 1) * p ≤ 2 * n := by
    have := (Nat.le_div_iff_mul_le (show 0 < 2 * k + 1 by omega)).mp hhi
    linarith
  have hp_pos : 0 < p := hp.pos
  have h3 : k * p < n := by nlinarith
  have h4 : n / p = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp_pos).mpr (by linarith))
    · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
  have h5 : (2 * n) / p = 2 * k + 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp_pos).mpr (by linarith))
    · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
  have h6 : n < 14 * p := by nlinarith
  exact ⟨hp, h1, h2, h3, h4, h5, h6⟩

private lemma mul_gt_two_mul_of_lt_fourteen_mul {n p1 p2 : ℕ}
    (hn : 400 ≤ n) (h1 : n < 14 * p1) (h2 : n < 14 * p2) :
    2 * n < p1 * p2 := by
  have hprod : n * n < (14 * p1) * (14 * p2) := Nat.mul_lt_mul'' h1 h2
  nlinarith

private lemma prime_dvd_centralBinom_of_mem_primeBlock {n k p : ℕ}
    (hn : 400 ≤ n) (hk : k ∈ Finset.Icc 1 13) (hp_mem : p ∈ primeBlock n k) :
    p ∣ Nat.choose (2 * n) n := by
  obtain ⟨hp, _, _, _, hdiv1, hdiv2, h14⟩ := primeBlock_props hk hp_mem
  have hsq : 2 * n < p ^ 2 := by
    rw [sq]
    exact mul_gt_two_mul_of_lt_fourteen_mul hn h14 h14
  have hlog2 : Nat.log p (2 * n) < 2 :=
    Nat.log_lt_of_lt_pow (by omega) hsq
  have hlog1 : Nat.log p n < 2 :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2
  have hfac2 : ((2 * n)!).factorization p = 2 * k + 1 := by
    rw [Nat.factorization_factorial hp hlog2]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco]
    simpa using hdiv2
  have hfac1 : (n !).factorization p = k := by
    rw [Nat.factorization_factorial hp hlog1]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco]
    simpa using hdiv1
  have hchoose_eq : Nat.choose (2 * n) n * n ! * n ! = (2 * n)! := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    simpa [hsub] using hc
  have hchoose_ne : Nat.choose (2 * n) n ≠ 0 :=
    ne_of_gt (Nat.choose_pos (by omega))
  have hval : (Nat.choose (2 * n) n).factorization p = 1 := by
    have hmul := congrArg (fun x => x.factorization p) hchoose_eq
    simp only [Nat.factorization_mul hchoose_ne (Nat.factorial_ne_zero n),
      Nat.factorization_mul (mul_ne_zero hchoose_ne (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n),
      Finsupp.coe_add, Pi.add_apply, hfac1, hfac2] at hmul
    omega
  exact (hp.dvd_iff_one_le_factorization hchoose_ne).mpr (by omega)

private lemma one_le_smallPrimes_sum_of_primeBlock {n k p b : ℕ}
    (hk : k ∈ Finset.Icc 1 13) (hp_mem : p ∈ primeBlock n k)
    (hb : b ∈ Finset.Ioc n (2 * n)) (hdvd : p ∣ b) :
    1 ≤ ∑ q ∈ smallPrimes, b.factorization q := by
  obtain ⟨_, h1, _, h3, _, _, _⟩ := primeBlock_props hk hp_mem
  have hk_bounds := Finset.mem_Icc.mp hk
  have hb_bounds := Finset.mem_Ioc.mp hb
  set m := b / p
  have hm_eq : m * p = b := Nat.div_mul_cancel hdvd
  have hkm : k < m := Nat.lt_of_mul_lt_mul_right (lt_trans h3 (hm_eq.symm ▸ hb_bounds.1))
  have hm_lt : m < 2 * k + 2 := by
    have hlt2 : m * p < (2 * k + 2) * p := by
      have h21 : 2 * n < 2 * ((k + 1) * p) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h22 : 2 * ((k + 1) * p) = (2 * k + 2) * p := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt2
  have hm_lo : 2 ≤ m := by omega
  have hm_hi : m ≤ 27 := by omega
  obtain ⟨q, hqP, hqm⟩ := exists_smallPrime_dvd_Icc m (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩)
  have hq_prime : q.Prime := smallPrimes_prime q hqP
  have hq_dvd_b : q ∣ b := dvd_trans hqm (hm_eq ▸ dvd_mul_right m p)
  have h1_le : 1 ≤ b.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization (by omega)).mp hq_dvd_b
  exact le_trans h1_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqP)

private lemma card_le_sum_factorization_prod {Q T P : Finset ℕ} {β : ℕ → ℕ}
    (hβ_mem : ∀ p ∈ Q, β p ∈ T)
    (hβ_inj : Set.InjOn β (Q : Set ℕ))
    (hβ_val : ∀ p ∈ Q, 1 ≤ ∑ q ∈ P, (β p).factorization q)
    (hT_ne : ∀ b ∈ T, b ≠ 0) :
    Q.card ≤ ∑ q ∈ P, (∏ b ∈ T, b).factorization q := by
  have hsub_img : Q.image β ⊆ T := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨p, hpQ, rfl⟩
    exact hβ_mem p hpQ
  calc
    Q.card = ∑ _p ∈ Q, 1 := by simp
    _ ≤ ∑ p ∈ Q, ∑ q ∈ P, (β p).factorization q := Finset.sum_le_sum hβ_val
    _ = ∑ b ∈ Q.image β, ∑ q ∈ P, b.factorization q :=
      (Finset.sum_image (f := fun b => ∑ q ∈ P, b.factorization q) hβ_inj).symm
    _ ≤ ∑ b ∈ T, ∑ q ∈ P, b.factorization q := Finset.sum_le_sum_of_subset hsub_img
    _ = ∑ q ∈ P, ∑ b ∈ T, b.factorization q := Finset.sum_comm
    _ = ∑ q ∈ P, (∏ b ∈ T, b).factorization q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      exact (Nat.factorization_prod_apply hT_ne).symm

private lemma Qset_card_le_smallPrimes_factorization {n : ℕ} {S : Finset ℕ}
    (hn : 400 ≤ n) (hprod : ∏ a ∈ S, a = Nat.factorial n) :
    (Qset n).card ≤ ∑ q ∈ smallPrimes, (∏ b ∈ (Finset.Ioc n (2 * n) \ S), b).factorization q := by
  have hT_eq : ∏ b ∈ (Finset.Ioc n (2 * n) \ S), b =
      Nat.choose (2 * n) n * ∏ u ∈ (S \ Finset.Ioc n (2 * n)), u :=
    prod_T_eq_choose_mul_prod_U hprod
  have h_all : ∀ p : ℕ, ∃ b : ℕ, (b ∈ Finset.Ioc n (2 * n) \ S ∧ p ∣ b) ∨ p ∉ Qset n := by
    intro p
    by_cases hpQ : p ∈ Qset n
    · rcases Finset.mem_biUnion.mp hpQ with ⟨k, hk, hpk⟩
      have hp : p.Prime := (primeBlock_props hk hpk).1
      have hdvd_choose : p ∣ Nat.choose (2 * n) n :=
        prime_dvd_centralBinom_of_mem_primeBlock hn hk hpk
      have hdvd_prod : p ∣ ∏ b ∈ (Finset.Ioc n (2 * n) \ S), b := by
        rw [hT_eq]
        exact dvd_mul_of_dvd_left hdvd_choose _
      obtain ⟨b, hbT, hpb⟩ := hp.prime.exists_mem_finset_dvd hdvd_prod
      exact ⟨b, Or.inl ⟨hbT, hpb⟩⟩
    · exact ⟨0, Or.inr hpQ⟩
  choose β hβ_or using h_all
  have hβ : ∀ p ∈ Qset n, β p ∈ Finset.Ioc n (2 * n) \ S ∧ p ∣ β p := fun p hpQ =>
    (hβ_or p).resolve_right (not_not.mpr hpQ)
  refine card_le_sum_factorization_prod
    (fun p hpQ => (hβ p hpQ).1) ?_ ?_ ?_
  · intro p1 hp1 p2 hp2 heq
    by_contra hne
    rcases Finset.mem_biUnion.mp hp1 with ⟨k1, hk1, hpk1⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨k2, hk2, hpk2⟩
    have hp1' := primeBlock_props hk1 hpk1
    have hp2' := primeBlock_props hk2 hpk2
    have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1'.1 hp2'.1).mpr hne
    have hmul_dvd : p1 * p2 ∣ β p1 :=
      hcop.mul_dvd_of_dvd_of_dvd (hβ p1 hp1).2 (heq ▸ (hβ p2 hp2).2)
    have hβT := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (hβ p1 hp1).1).1
    have hle : p1 * p2 ≤ β p1 := Nat.le_of_dvd (by omega) hmul_dvd
    have hgt : 2 * n < p1 * p2 :=
      mul_gt_two_mul_of_lt_fourteen_mul hn hp1'.2.2.2.2.2.2 hp2'.2.2.2.2.2.2
    omega
  · intro p hpQ
    rcases Finset.mem_biUnion.mp hpQ with ⟨k, hk, hpk⟩
    exact one_le_smallPrimes_sum_of_primeBlock hk hpk
      (Finset.mem_sdiff.mp (hβ p hpQ).1).1 (hβ p hpQ).2
  · intro b hb
    have hbI := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hb).1
    omega

/-! ### Step 4: Upper Bound on Small-Prime Valuations of `choose (2*n) n * ∏ u ∈ U, u` -/

private lemma add_div_le_div_add_div_add_one (a t d : ℕ) (hd : 0 < d) :
    (a + t) / d ≤ a / d + t / d + 1 := by
  have ha := Nat.div_add_mod a d
  have ht := Nat.div_add_mod t d
  have hma : a % d < d := Nat.mod_lt a hd
  have hmt : t % d < d := Nat.mod_lt t hd
  have hlt : a + t < d * (a / d + t / d + 2) := by nlinarith
  have hdiv : (a + t) / d < a / d + t / d + 2 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
  omega

private lemma factorization_prod_Ioc_le {q a t : ℕ} (hq : q.Prime) :
    (∏ u ∈ Finset.Ioc a (a + t), u).factorization q ≤ t / (q - 1) + Nat.log q (a + t) := by
  set L := Nat.log q (a + t) + 1
  have hL2 : Nat.log q (a + t) < L := Nat.lt_succ_self _
  have hL1 : Nat.log q a < L := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right a t)) hL2
  have hfac_eq : (∏ u ∈ Finset.Ioc a (a + t), u) * a ! = (a + t)! :=
    prod_Ioc_mul_factorial (Nat.le_add_right a t)
  have hprod_ne : (∏ u ∈ Finset.Ioc a (a + t), u) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro u hu
    rw [Finset.mem_Ioc] at hu
    omega
  have hadd : (∏ u ∈ Finset.Ioc a (a + t), u).factorization q + (a !).factorization q =
      ((a + t)!).factorization q := by
    have h := congrArg (fun x => x.factorization q) hfac_eq
    simpa [Nat.factorization_mul hprod_ne (Nat.factorial_ne_zero a)] using h
  have hsum_le : ((a + t)!).factorization q ≤
      (a !).factorization q + (∑ j ∈ Finset.Ico 1 L, t / q ^ j) + Nat.log q (a + t) := by
    rw [Nat.factorization_factorial hq hL2, Nat.factorization_factorial hq hL1]
    calc
      ∑ j ∈ Finset.Ico 1 L, (a + t) / q ^ j
        ≤ ∑ j ∈ Finset.Ico 1 L, (a / q ^ j + t / q ^ j + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact add_div_le_div_add_div_add_one a t (q ^ j) (pow_pos hq.pos j)
      _ = (∑ j ∈ Finset.Ico 1 L, a / q ^ j) + (∑ j ∈ Finset.Ico 1 L, t / q ^ j) +
            (Finset.Ico 1 L).card := by
          simp [Finset.sum_add_distrib]
      _ = (∑ j ∈ Finset.Ico 1 L, a / q ^ j) + (∑ j ∈ Finset.Ico 1 L, t / q ^ j) +
            Nat.log q (a + t) := by
          simp [L, Nat.card_Ico]
  have hgeom : ∑ j ∈ Finset.Ico 1 L, t / q ^ j ≤ t / (q - 1) :=
    Nat.geom_sum_Ico_le hq.two_le t L
  omega

private lemma nat_log_le_log2 {q m : ℕ} (hq : 2 ≤ q) :
    Nat.log q m ≤ Nat.log 2 m := by
  by_cases hm : m = 0
  · subst hm; simp
  · apply Nat.le_log_of_pow_le (by omega)
    calc
      2 ^ Nat.log q m ≤ q ^ Nat.log q m := Nat.pow_le_pow_left hq _
      _ ≤ m := Nat.pow_log_le_self q hm

private lemma deterministic_lower_bound {n m : ℕ} {S : Finset ℕ}
    (hn : 400 ≤ n) (hS : S ⊆ Finset.Ioc n m) (hprod : ∏ a ∈ S, a = Nat.factorial n)
    (ht : m - 2 * n < n) :
    (1 / D0) * ((Qset n).card : ℝ) - (18 / D0) * (Nat.log 2 (3 * n) : ℝ) ≤
      ((m - 2 * n : ℕ) : ℝ) := by
  set t := m - 2 * n
  set T := Finset.Ioc n (2 * n) \ S
  set U := S \ Finset.Ioc n (2 * n)
  have hT_eq : ∏ b ∈ T, b = Nat.choose (2 * n) n * ∏ u ∈ U, u :=
    prod_T_eq_choose_mul_prod_U hprod
  have hU_sub : U ⊆ Finset.Ioc (2 * n) (2 * n + t) := sdiff_Ioc_subset hS
  have hIoc_ne : ∀ u ∈ Finset.Ioc (2 * n) (2 * n + t), u ≠ 0 := by
    intro u hu
    rw [Finset.mem_Ioc] at hu
    omega
  have hU_ne : (∏ u ∈ U, u) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro u hu
    have hu' := Finset.mem_Ioc.mp (hU_sub hu)
    omega
  have hchoose_ne : Nat.choose (2 * n) n ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
  have h_each : ∀ q ∈ smallPrimes,
      (((∏ b ∈ T, b).factorization q : ℕ) : ℝ) ≤
        (t : ℝ) / ((q : ℝ) - 1) + 2 * (Nat.log 2 (3 * n) : ℝ) := by
    intro q hqP
    have hq : q.Prime := smallPrimes_prime q hqP
    have hq2 : 2 ≤ q := hq.two_le
    have hsplit : (∏ b ∈ T, b).factorization q =
        (Nat.choose (2 * n) n).factorization q + (∏ u ∈ U, u).factorization q := by
      rw [hT_eq, Nat.factorization_mul hchoose_ne hU_ne]
      rfl
    have h1 : (Nat.choose (2 * n) n).factorization q ≤ Nat.log 2 (3 * n) :=
      le_trans Nat.factorization_choose_le_log
        (le_trans (nat_log_le_log2 hq2) (Nat.log_mono_right (by omega)))
    have h2 : (∏ u ∈ U, u).factorization q ≤ t / (q - 1) + Nat.log 2 (3 * n) := by
      have hU_le : (∏ u ∈ U, u).factorization q ≤
          (∏ u ∈ Finset.Ioc (2 * n) (2 * n + t), u).factorization q := by
        rw [Nat.factorization_prod_apply (fun u hu => hIoc_ne u (hU_sub hu)),
          Nat.factorization_prod_apply hIoc_ne]
        exact Finset.sum_le_sum_of_subset hU_sub
      have hlog_le : Nat.log q (2 * n + t) ≤ Nat.log 2 (3 * n) :=
        le_trans (nat_log_le_log2 hq2) (Nat.log_mono_right (by omega))
      exact le_trans hU_le (le_trans (factorization_prod_Ioc_le hq) (by omega))
    have hnat : (∏ b ∈ T, b).factorization q ≤ t / (q - 1) + 2 * Nat.log 2 (3 * n) := by
      omega
    have hdiv_cast : ((t / (q - 1) : ℕ) : ℝ) ≤ (t : ℝ) / ((q : ℝ) - 1) := by
      have hsub_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
      rw [← hsub_cast]
      exact Nat.cast_div_le
    calc
      (((∏ b ∈ T, b).factorization q : ℕ) : ℝ)
        ≤ ((t / (q - 1) + 2 * Nat.log 2 (3 * n) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ((t / (q - 1) : ℕ) : ℝ) + 2 * (Nat.log 2 (3 * n) : ℝ) := by push_cast; ring
      _ ≤ (t : ℝ) / ((q : ℝ) - 1) + 2 * (Nat.log 2 (3 * n) : ℝ) := by linarith
  have hQ_le : ((Qset n).card : ℝ) ≤ (t : ℝ) * D0 + 18 * (Nat.log 2 (3 * n) : ℝ) := by
    have hQ_nat := Qset_card_le_smallPrimes_factorization hn hprod
    have hQ_real : ((Qset n).card : ℝ) ≤
        ∑ q ∈ smallPrimes, (((∏ b ∈ T, b).factorization q : ℕ) : ℝ) := by
      exact_mod_cast hQ_nat
    calc
      ((Qset n).card : ℝ)
        ≤ ∑ q ∈ smallPrimes, (((∏ b ∈ T, b).factorization q : ℕ) : ℝ) := hQ_real
      _ ≤ ∑ q ∈ smallPrimes, ((t : ℝ) / ((q : ℝ) - 1) + 2 * (Nat.log 2 (3 * n) : ℝ)) :=
        Finset.sum_le_sum h_each
      _ = (t : ℝ) * D0 + (smallPrimes.card : ℝ) * (2 * (Nat.log 2 (3 * n) : ℝ)) := by
        rw [Finset.sum_add_distrib, D0, Finset.mul_sum]
        simp only [div_eq_mul_inv, one_mul, Finset.sum_const, nsmul_eq_mul]
      _ = (t : ℝ) * D0 + 18 * (Nat.log 2 (3 * n) : ℝ) := by
        rw [smallPrimes_card]
        norm_num
        ring
  have hD : 0 < D0 := D0_pos
  have hdiv : (((Qset n).card : ℝ) - 18 * (Nat.log 2 (3 * n) : ℝ)) / D0 ≤ (t : ℝ) := by
    rw [div_le_iff₀ hD]
    linarith
  calc
    (1 / D0) * ((Qset n).card : ℝ) - (18 / D0) * (Nat.log 2 (3 * n) : ℝ)
      = (((Qset n).card : ℝ) - 18 * (Nat.log 2 (3 * n) : ℝ)) / D0 := by ring
    _ ≤ (t : ℝ) := hdiv

/-! ### Step 5: Asymptotic Deduction from PNT -/

private lemma tendsto_scaled_div_ratio {a b : ℕ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((a * n / b : ℕ) : ℝ) / (n : ℝ)) atTop
      (nhds ((a : ℝ) / (b : ℝ))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlo : Tendsto (fun n : ℕ => (a : ℝ) / (b : ℝ) - 1 / (n : ℝ)) atTop
      (nhds ((a : ℝ) / (b : ℝ))) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmod : a * n < b * (a * n / b) + b := by
      have h1 := Nat.div_add_mod (a * n) b
      have h2 := Nat.mod_lt (a * n) hb
      omega
    have hmodR : (a : ℝ) * (n : ℝ) ≤ (b : ℝ) * ((a * n / b : ℕ) : ℝ) + (b : ℝ) := by
      exact_mod_cast (le_of_lt hmod)
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hb_pos hn_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : b * (a * n / b) ≤ a * n := Nat.mul_div_le (a * n) b
    have hleR : (b : ℝ) * ((a * n / b : ℕ) : ℝ) ≤ (a : ℝ) * (n : ℝ) := by exact_mod_cast hle
    rw [div_le_div_iff₀ hn_pos hb_pos]
    linarith

private lemma primeCounting_div_tendsto
    (hPNT : (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto
      (fun n : ℕ => (Nat.primeCounting (a * n / b) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds ((a : ℝ) / (b : ℝ))) := by
  set g : ℕ → ℕ := fun n => a * n / b
  have hg_atTop : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨b * M, fun n hn => ?_⟩
    have h1 : b * M ≤ a * n := by
      calc
        b * M ≤ n := by nlinarith
        _ ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact (Nat.le_div_iff_mul_le hb).mpr (by linarith)
  have hratio : Tendsto (fun n : ℕ => (g n : ℝ) / (n : ℝ)) atTop (nhds ((a : ℝ) / (b : ℝ))) :=
    tendsto_scaled_div_ratio hb
  have hr_pos : 0 < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log (g n : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hlog_gn : Tendsto (fun n : ℕ => Real.log ((g n : ℝ) / (n : ℝ))) atTop
        (nhds (Real.log ((a : ℝ) / (b : ℝ)))) :=
      (Real.continuousAt_log (ne_of_gt hr_pos)).tendsto.comp hratio
    have hdiv0 : Tendsto (fun n : ℕ => Real.log ((g n : ℝ) / (n : ℝ)) / Real.log (n : ℝ))
        atTop (nhds 0) :=
      hlog_gn.div_atTop hlog_atTop
    have hadd1 : Tendsto (fun n : ℕ => Real.log ((g n : ℝ) / (n : ℝ)) / Real.log (n : ℝ) + 1)
        atTop (nhds 1) := by
      simpa using hdiv0.add tendsto_const_nhds
    refine hadd1.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 * b))] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnb : 2 * b ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgn_ge : 2 ≤ g n := by
      have h1 : 2 * b ≤ a * n := by
        calc
          2 * b ≤ n := hnb
          _ ≤ a * n := Nat.le_mul_of_pos_left n ha
      exact (Nat.le_div_iff_mul_le hb).mpr (by linarith)
    have hgn_pos : (0 : ℝ) < (g n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    rw [Real.log_div (ne_of_gt hgn_pos) (ne_of_gt hn_pos), sub_div, div_self hlog_ne]
    ring
  have hlog_inv : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (g n : ℝ)) atTop (nhds 1) := by
    have hinv := hlog_ratio.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    exact hinv.congr fun n => by rw [inv_div]
  have hpnt_comp :
      Tendsto (fun n : ℕ => (Nat.primeCounting (g n) : ℝ) / ((g n : ℝ) / Real.log (g n : ℝ)))
        atTop (nhds 1) := by
    have heq := hPNT.comp_tendsto hg_atTop
    have hne : ∀ᶠ n : ℕ in atTop, (g n : ℝ) / Real.log (g n : ℝ) ≠ 0 := by
      filter_upwards [hg_atTop.eventually (eventually_ge_atTop 2)] with n hgn
      have hgn_pos : (0 : ℝ) < (g n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (g n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < g n by omega))
      exact div_ne_zero (ne_of_gt hgn_pos) (ne_of_gt hlog_pos)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hprod_lim :
      Tendsto
        (fun n : ℕ =>
          ((Nat.primeCounting (g n) : ℝ) / ((g n : ℝ) / Real.log (g n : ℝ))) *
            (((g n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) / Real.log (g n : ℝ))))
        atTop (nhds ((a : ℝ) / (b : ℝ))) := by
    simpa using hpnt_comp.mul (hratio.mul hlog_inv)
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * b))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnb : 2 * b ≤ n := le_trans (le_max_right _ _) hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgn_ge : 2 ≤ g n := by
    have h1 : 2 * b ≤ a * n := by
      calc
        2 * b ≤ n := hnb
        _ ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact (Nat.le_div_iff_mul_le hb).mpr (by linarith)
  have hgn_ne : (g n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hloggn_ne : Real.log (g n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < g n by omega)))
  field_simp
  rfl

private lemma log2_error_tendsto_zero :
    Tendsto
      (fun n : ℕ => (Nat.log 2 (3 * n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hhi : Tendsto
      (fun n : ℕ => (2 / Real.log 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (nhds 0) := by
    simpa using hpow.const_mul (2 / Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact div_nonneg (Nat.cast_nonneg _) (div_nonneg (le_of_lt hn_pos) (le_of_lt hlog_pos))
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 (3 * n)) ≤ (3 * n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 3 * n ≠ 0)
    have hlog_bound : (Nat.log 2 (3 * n) : ℝ) * Real.log 2 ≤ Real.log (3 * n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by norm_num) _) hpow_le
    have hlog3 : Real.log (3 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog3n : Real.log (3 * n : ℝ) = Real.log 3 + Real.log (n : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hn_pos)
    have hnat_log_le : (Nat.log 2 (3 * n) : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      have h1 : (Nat.log 2 (3 * n) : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith
    have hrewrite :
        (Nat.log 2 (3 * n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) =
          (Nat.log 2 (3 * n) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [div_div_eq_mul_div]
    rw [hrewrite]
    calc
      (Nat.log 2 (3 * n) : ℝ) * Real.log (n : ℝ) / (n : ℝ)
        ≤ ((2 / Real.log 2) * Real.log (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ) := by
          gcongr
      _ = (2 / Real.log 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by ring

private lemma Qset_card_div_tendsto
    (hPNT : (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ))) :
    Tendsto
      (fun n : ℕ => ((Qset n).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds N0) := by
  have hsum :
      Tendsto
        (fun n : ℕ =>
          ∑ k ∈ Finset.Icc (1 : ℕ) 13,
            ((Nat.primeCounting (2 * n / (2 * k + 1)) : ℝ) -
              (Nat.primeCounting (n / (k + 1)) : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (nhds N0) := by
    rw [N0]
    refine tendsto_finsetSum (Finset.Icc (1 : ℕ) 13) fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hA := primeCounting_div_tendsto hPNT (show 0 < 2 by omega) (show 0 < 2 * k + 1 by omega)
    have hB := primeCounting_div_tendsto hPNT (show 0 < 1 by omega) (show 0 < k + 1 by omega)
    have hsub := hA.sub hB
    have hEq :
        ((2 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
          (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
      push_cast
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [hEq] at hsub
    exact hsub.congr fun n => by simp [sub_div]
  exact hsum.congr fun n => by rw [Qset_card_cast, Finset.sum_div]

/-- Main asymptotic lower bound for Erdős Problem 390, conditional on PNT. -/
theorem lower_bound_of_rep
    (hPNT : (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)))
    (f : ℕ → ℕ)
    (hf : ∀ n, 3 ≤ n → ∃ S : Finset ℕ, S ⊆ Finset.Ioc n (f n) ∧ ∏ a ∈ S, a = Nat.factorial n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (C0 - ε) * (n : ℝ) / Real.log (n : ℝ) ≤ (f n : ℝ) - 2 * (n : ℝ) := by
  intro ε hε
  set ε' := min ε (C0 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos C0_pos)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hC0_sub_pos : 0 < C0 - ε' := by
    have : ε' ≤ C0 / 2 := min_le_right _ _
    linarith [C0_pos]
  have hLHS_lim :
      Tendsto
        (fun n : ℕ =>
          ((1 / D0) * ((Qset n).card : ℝ) - (18 / D0) * (Nat.log 2 (3 * n) : ℝ)) /
            ((n : ℝ) / Real.log (n : ℝ)))
        atTop (nhds C0) := by
    have h1 := (Qset_card_div_tendsto hPNT).const_mul (1 / D0)
    have h2 := log2_error_tendsto_zero.const_mul (18 / D0)
    have h3 := h1.sub h2
    have hlim_eq : (1 / D0) * N0 - (18 / D0) * 0 = C0 := by
      rw [C0_eq_div]
      ring
    rw [hlim_eq] at h3
    exact h3.congr fun n => by ring
  have hEv : ∀ᶠ n : ℕ in atTop,
      C0 - ε' ≤
        ((1 / D0) * ((Qset n).card : ℝ) - (18 / D0) * (Nat.log 2 (3 * n) : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)) :=
    hLHS_lim.eventually (Ici_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 400, hEv] with n hn hLHS
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt_one : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog_gt_one
  have hnlog_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  set t : ℕ := f n - 2 * n
  have ht_lb : (C0 - ε') * (n : ℝ) / Real.log (n : ℝ) ≤ (t : ℝ) := by
    by_cases htn : n ≤ t
    · have h1 : (C0 - ε') < 1 := by linarith [C0_lt_one]
      have h2 : (C0 - ε') * (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) / 1 := by
        have hnum : (C0 - ε') * (n : ℝ) ≤ (n : ℝ) := by nlinarith
        exact div_le_div₀ (le_of_lt hn_pos) hnum zero_lt_one (le_of_lt hlog_gt_one)
      have hntR : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast htn
      linarith
    · push Not at htn
      obtain ⟨S, hS_sub, hS_prod⟩ := hf n (by omega)
      have hdet := deterministic_lower_bound hn hS_sub hS_prod htn
      have hLHS' :
          (C0 - ε') * ((n : ℝ) / Real.log (n : ℝ)) ≤
            (1 / D0) * ((Qset n).card : ℝ) - (18 / D0) * (Nat.log 2 (3 * n) : ℝ) :=
        (le_div_iff₀ hnlog_pos).mp hLHS
      have hrew : (C0 - ε') * (n : ℝ) / Real.log (n : ℝ) =
          (C0 - ε') * ((n : ℝ) / Real.log (n : ℝ)) := by ring
      linarith
  have ht_pos_R : (0 : ℝ) < (t : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hC0_sub_pos hn_pos) hlog_pos) ht_lb
  have ht_pos : 0 < t := Nat.cast_pos.mp ht_pos_R
  have h2n_le : 2 * n ≤ f n := by omega
  have ht_cast : (t : ℝ) = (f n : ℝ) - 2 * (n : ℝ) := by
    have hc : ((f n - 2 * n : ℕ) : ℝ) = (f n : ℝ) - ((2 * n : ℕ) : ℝ) := Nat.cast_sub h2n_le
    simpa [t] using hc
  rw [← ht_cast]
  have hmono : (C0 - ε) * (n : ℝ) / Real.log (n : ℝ) ≤ (C0 - ε') * (n : ℝ) / Real.log (n : ℝ) := by
    have : C0 - ε ≤ C0 - ε' := by linarith
    have h1 : (C0 - ε) * (n : ℝ) ≤ (C0 - ε') * (n : ℝ) :=
      mul_le_mul_of_nonneg_right this (le_of_lt hn_pos)
    exact div_le_div_of_nonneg_right h1 (le_of_lt hlog_pos)
  exact le_trans hmono ht_lb

end Erdos390Lower
