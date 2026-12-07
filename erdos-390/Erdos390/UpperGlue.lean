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
public import Erdos390.SmoothU
public import Erdos390.UpperFlow
public import Erdos390.Absorber
public import Erdos390.GadgetTail

/-!
# Algebraic, Disjointness, and P9-Residual Glue for the Erdős Problem 390 Upper Bound

This file provides the algebraic reduction from `∏ T = choose (2n) n * ∏ U` to a
distinct-factor representation of `n!` inside `(n, 2n + t]`, the pairwise disjointness
and product assembly for the six upper-bound stages, and the `P9` residual supply
asymptotics for `smoothU n (t n) M` (`28 ≤ M`) after subtracting Stage 1 + Stage 2 (`T_12 n`).
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Erdos390UpperGlue

/-! ### Section 1: Algebraic Reduction to `n!` -/

/-- Product of `(n, 2n]` equals `n! * choose (2n) n`. -/
theorem prod_Ioc_n_two_mul (n : ℕ) :
    ∏ x ∈ Finset.Ioc n (2 * n), x = n.factorial * Nat.choose (2 * n) n := by
  have h1 : (∏ x ∈ Finset.Ioc n (2 * n), x) * n.factorial = (2 * n).factorial :=
    Erdos390SmoothU.prod_Ioc_mul_factorial (by omega : n ≤ 2 * n)
  have h2 : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    exact h
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  linarith

/-- If `T ⊆ (n, 2n]` and `U ⊆ (2n, 2n + t]` satisfy `∏ T = choose (2n) n * ∏ U`,
then `S := ((n, 2n] \ T) ∪ U` lies in `(n, 2n + t]` and has product `n!`. -/
theorem prod_S_eq_factorial_of_prod_T_eq {n t : ℕ} {T U : Finset ℕ}
    (hT : T ⊆ Finset.Ioc n (2 * n))
    (hU : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    (hprod : ∏ x ∈ T, x = Nat.choose (2 * n) n * ∏ u ∈ U, u) :
    let S := (Finset.Ioc n (2 * n) \ T) ∪ U
    S ⊆ Finset.Ioc n (2 * n + t) ∧ ∏ x ∈ S, x = n.factorial := by
  intro S
  have hS_sub : S ⊆ Finset.Ioc n (2 * n + t) := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc] at hx ⊢
    rcases hx with ⟨⟨h1, h2⟩, _⟩ | hxU
    · exact ⟨h1, by omega⟩
    · have hU' := Finset.mem_Ioc.mp (hU hxU)
      exact ⟨by omega, hU'.2⟩
  have hdisj : Disjoint (Finset.Ioc n (2 * n) \ T) U := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hx1).1
    have h2 := Finset.mem_Ioc.mp (hU hx2)
    omega
  have hT_pos : 0 < ∏ x ∈ T, x := by
    refine Finset.prod_pos fun x hx ↦ ?_
    have := Finset.mem_Ioc.mp (hT hx)
    omega
  have hS_prod : ∏ x ∈ S, x = n.factorial := by
    apply Nat.eq_of_mul_eq_mul_right hT_pos
    calc (∏ x ∈ S, x) * (∏ x ∈ T, x)
      _ = ((∏ x ∈ Finset.Ioc n (2 * n) \ T, x) * (∏ u ∈ U, u)) * (∏ x ∈ T, x) := by
          rw [Finset.prod_union hdisj]
      _ = ((∏ x ∈ Finset.Ioc n (2 * n) \ T, x) * (∏ x ∈ T, x)) * (∏ u ∈ U, u) := by
          ring
      _ = (∏ x ∈ Finset.Ioc n (2 * n), x) * (∏ u ∈ U, u) := by
          rw [Finset.prod_sdiff hT]
      _ = (n.factorial * Nat.choose (2 * n) n) * (∏ u ∈ U, u) := by
          rw [prod_Ioc_n_two_mul]
      _ = n.factorial * (Nat.choose (2 * n) n * ∏ u ∈ U, u) := by
          ring
      _ = n.factorial * (∏ x ∈ T, x) := by
          rw [hprod]
  exact ⟨hS_sub, hS_prod⟩

/-! ### Section 2: Large Prime Factor Property of Stage 1 + Stage 2 (`T_12`) -/

/-- Every element of `Erdos390UpperFlow.T_12 n` has a prime factor strictly greater than `n / 14`. -/
theorem T_12_has_prime_gt {n x : ℕ} (hx : x ∈ Erdos390UpperFlow.T_12 n) :
    ∃ p, p.Prime ∧ p ∣ x ∧ n / 14 < p := by
  unfold Erdos390UpperFlow.T_12 at hx
  rcases Finset.mem_union.mp hx with hx_top | hx_lp
  · unfold Erdos390UpperFlow.T_top at hx_top
    rw [Finset.mem_filter, Finset.mem_Ioc] at hx_top
    refine ⟨x, hx_top.2, dvd_rfl, ?_⟩
    have hdiv : n / 14 ≤ n := Nat.div_le_self n 14
    omega
  · unfold Erdos390UpperFlow.T_LP at hx_lp
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx_lp
    rcases hx_lp with ⟨k, hk, q, _, p, hpS, rfl⟩
    have hpI := Erdos390UpperFlow.S_kq_subset_I_k n k q hpS
    unfold Erdos390UpperFlow.I_k at hpI
    rw [Finset.mem_filter, Finset.mem_Ioc] at hpI
    simp only [Finset.mem_Icc] at hk
    refine ⟨p, hpI.2, dvd_mul_left p q, ?_⟩
    have hdiv : n / 14 ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
    omega

/-! ### Section 3: Six-Stage Pairwise Disjointness and Assembly -/

/-- The six upper-bound stage sets `T_12, T_mid, T_41, T_42, T_tail, T_gad` are pairwise disjoint
under their prime-factor and `4`-divisibility invariants. -/
theorem pairwise_disjoint_six_stages {n Y : ℕ} (hY : Y ≤ n / 14)
    {S_primes R_pool : Finset ℕ}
    (hS_primes : ∀ q ∈ S_primes, q.Prime ∧ 5 ≤ q)
    (hSR_disj : Disjoint S_primes R_pool)
    {T_12 T_mid T_41 T_42 T_tail T_gad : Finset ℕ}
    (hT12 : ∀ x ∈ T_12, ∃ p, p.Prime ∧ p ∣ x ∧ n / 14 < p)
    (hTmid : ∀ x ∈ T_mid, (∀ p, p.Prime → p ∣ x → p ≤ n / 14) ∧ ∃ p, p.Prime ∧ p ∣ x ∧ Y < p)
    (hT41 : ∀ x ∈ T_41, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ ¬(4 ∣ x) ∧
      ∃ q ∈ Erdos390UpperFlow.P9, q ∣ x)
    (hT42 : ∀ x ∈ T_42, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ (∀ p, p.Prime → p ∣ x → 29 ≤ p))
    (hTtail : ∀ x ∈ T_tail, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ (4 ∣ x) ∧
      ∃ q ∈ S_primes, ∀ p, p.Prime → 5 ≤ p → (p ∣ x ↔ p = q))
    (hTgad : ∀ x ∈ T_gad, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ (4 ∣ x) ∧
      ∃ r ∈ R_pool, ∀ p, p.Prime → 5 ≤ p → (p ∣ x ↔ p = r)) :
    Disjoint T_12 T_mid ∧ Disjoint T_12 T_41 ∧ Disjoint T_12 T_42 ∧
      Disjoint T_12 T_tail ∧ Disjoint T_12 T_gad ∧
    Disjoint T_mid T_41 ∧ Disjoint T_mid T_42 ∧ Disjoint T_mid T_tail ∧ Disjoint T_mid T_gad ∧
    Disjoint T_41 T_42 ∧ Disjoint T_41 T_tail ∧ Disjoint T_41 T_gad ∧
    Disjoint T_42 T_tail ∧ Disjoint T_42 T_gad ∧
    Disjoint T_tail T_gad := by
  have h12_mid : Disjoint T_12 T_mid := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hT12 x hx1 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hTmid x hx2).1 p hp hdvd
    omega
  have h12_41 : Disjoint T_12 T_41 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hT12 x hx1 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hT41 x hx2).1 p hp hdvd
    omega
  have h12_42 : Disjoint T_12 T_42 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hT12 x hx1 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hT42 x hx2).1 p hp hdvd
    omega
  have h12_tail : Disjoint T_12 T_tail := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hT12 x hx1 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hTtail x hx2).1 p hp hdvd
    omega
  have h12_gad : Disjoint T_12 T_gad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hT12 x hx1 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hTgad x hx2).1 p hp hdvd
    omega
  have hmid_41 : Disjoint T_mid T_41 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hTmid x hx1).2 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hT41 x hx2).1 p hp hdvd
    omega
  have hmid_42 : Disjoint T_mid T_42 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hTmid x hx1).2 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hT42 x hx2).1 p hp hdvd
    omega
  have hmid_tail : Disjoint T_mid T_tail := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hTmid x hx1).2 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hTtail x hx2).1 p hp hdvd
    omega
  have hmid_gad : Disjoint T_mid T_gad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hTmid x hx1).2 with ⟨p, hp, hdvd, hgt⟩
    have hle := (hTgad x hx2).1 p hp hdvd
    omega
  have h41_42 : Disjoint T_41 T_42 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hT41 x hx1).2.2 with ⟨q, hq, hdvd⟩
    have hqspec := Erdos390UpperFlow.P9_spec q hq
    have hge := (hT42 x hx2).2 q hqspec.1 hdvd
    omega
  have h41_tail : Disjoint T_41 T_tail := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (hT41 x hx1).2.1 (hTtail x hx2).2.1
  have h41_gad : Disjoint T_41 T_gad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (hT41 x hx1).2.1 (hTgad x hx2).2.1
  have h42_tail : Disjoint T_42 T_tail := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h2dvd : 2 ∣ x := dvd_trans (by decide : 2 ∣ 4) (hTtail x hx2).2.1
    have hge := (hT42 x hx1).2 2 Nat.prime_two h2dvd
    omega
  have h42_gad : Disjoint T_42 T_gad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h2dvd : 2 ∣ x := dvd_trans (by decide : 2 ∣ 4) (hTgad x hx2).2.1
    have hge := (hT42 x hx1).2 2 Nat.prime_two h2dvd
    omega
  have htail_gad : Disjoint T_tail T_gad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hTtail x hx1).2.2 with ⟨q, hqS, hqiff⟩
    rcases (hTgad x hx2).2.2 with ⟨r, hrR, hriff⟩
    have ⟨hqP, hq5⟩ := hS_primes q hqS
    have hqdvd : q ∣ x := (hqiff q hqP hq5).mpr rfl
    have hqr : q = r := (hriff q hqP hq5).mp hqdvd
    subst hqr
    exact Finset.disjoint_left.mp hSR_disj hqS hrR
  exact ⟨h12_mid, h12_41, h12_42, h12_tail, h12_gad,
    hmid_41, hmid_42, hmid_tail, hmid_gad,
    h41_42, h41_tail, h41_gad,
    h42_tail, h42_gad,
    htail_gad⟩

/-- Assembling the six disjoint stages yields a subset `S ⊆ (n, 2n + t]` whose product is `n!`. -/
theorem exists_rep_of_six_stages {n t Y : ℕ} (hY : Y ≤ n / 14)
    {U : Finset ℕ} (hU : U ⊆ Finset.Ioc (2 * n) (2 * n + t))
    {S_primes R_pool : Finset ℕ}
    (hS_primes : ∀ q ∈ S_primes, q.Prime ∧ 5 ≤ q)
    (hSR_disj : Disjoint S_primes R_pool)
    {T_12 T_mid T_41 T_42 T_tail T_gad : Finset ℕ}
    (hT12_sub : T_12 ⊆ Finset.Ioc n (2 * n))
    (hTmid_sub : T_mid ⊆ Finset.Ioc n (2 * n))
    (hT41_sub : T_41 ⊆ Finset.Ioc n (2 * n))
    (hT42_sub : T_42 ⊆ Finset.Ioc n (2 * n))
    (hTtail_sub : T_tail ⊆ Finset.Ioc n (2 * n))
    (hTgad_sub : T_gad ⊆ Finset.Ioc n (2 * n))
    (hT12 : ∀ x ∈ T_12, ∃ p, p.Prime ∧ p ∣ x ∧ n / 14 < p)
    (hTmid : ∀ x ∈ T_mid, (∀ p, p.Prime → p ∣ x → p ≤ n / 14) ∧ ∃ p, p.Prime ∧ p ∣ x ∧ Y < p)
    (hT41 : ∀ x ∈ T_41, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ ¬(4 ∣ x) ∧
      ∃ q ∈ Erdos390UpperFlow.P9, q ∣ x)
    (hT42 : ∀ x ∈ T_42, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ (∀ p, p.Prime → p ∣ x → 29 ≤ p))
    (hTtail : ∀ x ∈ T_tail, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ (4 ∣ x) ∧
      ∃ q ∈ S_primes, ∀ p, p.Prime → 5 ≤ p → (p ∣ x ↔ p = q))
    (hTgad : ∀ x ∈ T_gad, (∀ p, p.Prime → p ∣ x → p ≤ Y) ∧ (4 ∣ x) ∧
      ∃ r ∈ R_pool, ∀ p, p.Prime → 5 ≤ p → (p ∣ x ↔ p = r))
    (hfac : ∀ p, p.Prime →
      (∏ x ∈ T_12, x).factorization p + (∏ x ∈ T_mid, x).factorization p +
        (∏ x ∈ T_41, x).factorization p + (∏ x ∈ T_42, x).factorization p +
        (∏ x ∈ T_tail, x).factorization p + (∏ x ∈ T_gad, x).factorization p =
      (Nat.choose (2 * n) n * ∏ u ∈ U, u).factorization p) :
    ∃ S ⊆ Finset.Ioc n (2 * n + t), ∏ x ∈ S, x = n.factorial := by
  have ⟨h12_mid, h12_41, h12_42, h12_tail, h12_gad,
    hmid_41, hmid_42, hmid_tail, hmid_gad,
    h41_42, h41_tail, h41_gad,
    h42_tail, h42_gad,
    htail_gad⟩ :=
    pairwise_disjoint_six_stages hY hS_primes hSR_disj hT12 hTmid hT41 hT42 hTtail hTgad
  set T := ((((T_12 ∪ T_mid) ∪ T_41) ∪ T_42) ∪ T_tail) ∪ T_gad
  have hT_sub : T ⊆ Finset.Ioc n (2 * n) := by
    simp only [T]
    repeat apply Finset.union_subset
    all_goals assumption
  have hd2 : Disjoint (T_12 ∪ T_mid) T_41 :=
    Finset.disjoint_union_left.mpr ⟨h12_41, hmid_41⟩
  have hd3 : Disjoint ((T_12 ∪ T_mid) ∪ T_41) T_42 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h12_42, hmid_42⟩, h41_42⟩
  have hd4 : Disjoint (((T_12 ∪ T_mid) ∪ T_41) ∪ T_42) T_tail :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨h12_tail, hmid_tail⟩, h41_tail⟩, h42_tail⟩
  have hd5 : Disjoint ((((T_12 ∪ T_mid) ∪ T_41) ∪ T_42) ∪ T_tail) T_gad :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨h12_gad, hmid_gad⟩, h41_gad⟩, h42_gad⟩, htail_gad⟩
  have hprod_T : ∏ x ∈ T, x =
      (∏ x ∈ T_12, x) * (∏ x ∈ T_mid, x) * (∏ x ∈ T_41, x) *
        (∏ x ∈ T_42, x) * (∏ x ∈ T_tail, x) * (∏ x ∈ T_gad, x) := by
    simp only [T]
    rw [Finset.prod_union hd5, Finset.prod_union hd4, Finset.prod_union hd3,
      Finset.prod_union hd2, Finset.prod_union h12_mid]
  have hnz_sub : ∀ A : Finset ℕ, A ⊆ Finset.Ioc n (2 * n) → (∏ x ∈ A, x) ≠ 0 := by
    intro A hA
    refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
    have := Finset.mem_Ioc.mp (hA hx)
    omega
  have hnz12 := hnz_sub T_12 hT12_sub
  have hnzmid := hnz_sub T_mid hTmid_sub
  have hnz41 := hnz_sub T_41 hT41_sub
  have hnz42 := hnz_sub T_42 hT42_sub
  have hnztail := hnz_sub T_tail hTtail_sub
  have hnzgad := hnz_sub T_gad hTgad_sub
  have hnzT : (∏ x ∈ T, x) ≠ 0 := hnz_sub T hT_sub
  have hnzRHS : Nat.choose (2 * n) n * ∏ u ∈ U, u ≠ 0 := by
    refine mul_ne_zero (Nat.choose_pos (by omega : n ≤ 2 * n)).ne' ?_
    refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_
    have := Finset.mem_Ioc.mp (hU hu)
    omega
  have hprod_eq : ∏ x ∈ T, x = Nat.choose (2 * n) n * ∏ u ∈ U, u := by
    refine Nat.eq_of_factorization_eq hnzT hnzRHS fun p ↦ ?_
    by_cases hp : p.Prime
    · rw [hprod_T,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hnz12 hnzmid)
          hnz41) hnz42) hnztail) hnzgad,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hnz12 hnzmid)
          hnz41) hnz42) hnztail,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero hnz12 hnzmid) hnz41) hnz42,
        Nat.factorization_mul (mul_ne_zero hnz12 hnzmid) hnz41,
        Nat.factorization_mul hnz12 hnzmid]
      simp only [Finsupp.add_apply]
      exact hfac p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  exact ⟨(Finset.Ioc n (2 * n) \ T) ∪ U,
    prod_S_eq_factorial_of_prod_T_eq hT_sub hU hprod_eq⟩

/-! ### Section 4: Central Binomial Bound and `P9` Residual Asymptotics -/

/-- Kummer/Legendre bound: `v_q(choose (2n) n) ≤ Nat.log q (2n)` for every prime `q`. -/
theorem factorization_choose_le_log (n q : ℕ) (hq : q.Prime) :
    (Nat.choose (2 * n) n).factorization q ≤ Nat.log q (2 * n) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hfac_eq : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    exact h
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_f : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hadd : (Nat.choose (2 * n) n).factorization q + 2 * n.factorial.factorization q =
      (2 * n).factorial.factorization q := by
    have h1 := congrArg (fun x ↦ x.factorization q) hfac_eq
    rw [Nat.factorization_mul (mul_ne_zero hne_ch hne_f) hne_f,
      Nat.factorization_mul hne_ch hne_f, Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  set L := Nat.log q (2 * n) + 1
  have hlog2 : Nat.log q (2 * n) < L := Nat.lt_succ_self _
  have hlog1 : Nat.log q n < L :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2 * n)) hlog2
  rw [Nat.factorization_factorial hq hlog2, Nat.factorization_factorial hq hlog1] at hadd
  have hsum_le : ∑ k ∈ Finset.Ico 1 L, (2 * n) / q ^ k ≤
      2 * (∑ k ∈ Finset.Ico 1 L, n / q ^ k) + Nat.log q (2 * n) := by
    have hsum1 : ∑ _k ∈ Finset.Ico 1 L, (1 : ℕ) = Nat.log q (2 * n) := by
      simp [L]
    rw [Finset.mul_sum, ← hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hqk : 0 < q ^ k := pow_pos hq.pos k
    have hdiv := Nat.div_add_mod n (q ^ k)
    have hmod := Nat.mod_lt n hqk
    have hlt : 2 * n < q ^ k * (2 * (n / q ^ k) + 2) := by nlinarith
    have hdiv_lt : (2 * n) / q ^ k < 2 * (n / q ^ k) + 2 :=
      (Nat.div_lt_iff_lt_mul hqk).mpr (by linarith)
    omega
  omega

/-- For every prime `q`, `v_q(choose (2n) n) / (n / log n) → 0`. -/
theorem tendsto_choose_factorization_div (q : ℕ) (hq : q.Prime) :
    Tendsto
      (fun n : ℕ ↦
        (((Nat.choose (2 * n) n).factorization q : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog2_div_n : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ ↦
      ((Real.log 2 + Real.log (n : ℝ)) / Real.log (q : ℝ)) * Real.log (n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have hcomb : Tendsto (fun n : ℕ ↦
        (Real.log 2 / Real.log (q : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) +
          (1 / Real.log (q : ℝ)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (hlog_div_n.const_mul (Real.log 2 / Real.log (q : ℝ))).add
        (hlog2_div_n.const_mul (1 / Real.log (q : ℝ)))
    refine hcomb.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hle_log : ((Nat.choose (2 * n) n).factorization q : ℝ) ≤ (Nat.log q (2 * n) : ℝ) := by
      exact_mod_cast factorization_choose_le_log n q hq
    have hnat_log_le : (Nat.log q (2 * n) : ℝ) ≤
        (Real.log 2 + Real.log (n : ℝ)) / Real.log (q : ℝ) := by
      have hpow_le : q ^ (Nat.log q (2 * n)) ≤ 2 * n := Nat.pow_log_le_self q (by omega)
      have hpow_leR : ((q : ℝ) ^ (Nat.log q (2 * n))) ≤ 2 * (n : ℝ) := by exact_mod_cast hpow_le
      have hlog_le := Real.log_le_log (by positivity) hpow_leR
      rw [Real.log_pow, Real.log_mul (by norm_num) hn_pos.ne'] at hlog_le
      rwa [le_div_iff₀ hlogq]
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle_log.trans hnat_log_le) hlogn_pos.le) hn_pos.le

/-- Asymptotic `⌊c * n / log n⌋ / (n / log n) → c` for `c > 0`. -/
theorem tendsto_floor_mul_div_n_div_log (c : ℝ) (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        ((Nat.floor (c * (n : ℝ) / Real.log (n : ℝ)) : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ c - Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hlog_div_n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hsub : c * (n : ℝ) / Real.log (n : ℝ) - 1 <
        (Nat.floor (c * (n : ℝ) / Real.log (n : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hdiv := div_le_div_of_nonneg_right hsub.le hden_pos.le
    have heq : (c * (n : ℝ) / Real.log (n : ℝ) - 1) / ((n : ℝ) / Real.log (n : ℝ)) =
        c - Real.log (n : ℝ) / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      field_simp [hn0, hlog0]
    rwa [heq] at hdiv
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hnn : 0 ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
      rw [mul_div_assoc]
      exact mul_nonneg hc.le hden_pos.le
    have hle : (Nat.floor (c * (n : ℝ) / Real.log (n : ℝ)) : ℝ) ≤
        c * (n : ℝ) / Real.log (n : ℝ) :=
      Nat.floor_le hnn
    have hdiv := div_le_div_of_nonneg_right hle hden_pos.le
    have heq : (c * (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) = c := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      field_simp [hn0, hlog0]
    rwa [heq] at hdiv

/-- For `n ≥ 400`, `M ≥ 28`, and any prime `p > n / 14`, `smoothU n t M` contributes `0` to `v_p`,
so `v_p(choose (2n) n * ∏ smoothU n t M) = v_p(∏ T_12 n)`. -/
theorem factorization_rhs_eq_T_12_large {n t p : ℕ} (M : ℕ) (hM : 28 ≤ M)
    (hn : 400 ≤ n) (hp : p.Prime) (hpgt : n / 14 < p) :
    (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t M, u).factorization p =
      (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization p := by
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_U : (∏ u ∈ Erdos390SmoothU.smoothU n t M, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu ↦ (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply]
  have hMle : 2 * n / M ≤ 2 * n / 28 := Nat.div_le_div_left hM (by omega)
  have hMlt : 2 * n / M < p := by omega
  rw [Erdos390SmoothU.factorization_prod_smoothU_eq_zero_of_gt hp hMlt, add_zero]
  exact (Erdos390UpperFlow.factorization_prod_T_12_large hn hp hpgt).symm

/-- Real-valued difference asymptotic for `P9`:
`(v_q(RHS) - v_q(∏ T_12 n)) / (n / log n) → ε / (q - 1)`. -/
private lemma tendsto_P9_residual_real (M : ℕ) (hM : 28 ≤ M)
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : q ∈ Erdos390UpperFlow.P9) :
    let t := fun n : ℕ ↦ Nat.floor ((Erdos390UpperFlow.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    Tendsto
      (fun n : ℕ ↦
        (((Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n (t n) M, u).factorization q : ℝ) -
          ((∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q : ℝ)) /
            ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (ε / ((q : ℝ) - 1))) := by
  intro t
  have hqP : q.Prime := (Erdos390UpperFlow.P9_spec q hq).1
  have hc_pos : 0 < Erdos390UpperFlow.C0 + ε := by linarith [Erdos390UpperFlow.C0_pos]
  have ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (Erdos390UpperFlow.C0 + ε)) :=
    tendsto_floor_mul_div_n_div_log (Erdos390UpperFlow.C0 + ε) hc_pos
  have hU := Erdos390SmoothU.tendsto_factorization_prod_smoothU M (by omega) q hqP
    (Erdos390UpperFlow.C0 + ε) hc_pos t ht
  have hch := tendsto_choose_factorization_div q hqP
  have hT12 := Erdos390UpperFlow.tendsto_T_LP_factorization q hq
  have hcomb := (hch.add hU).sub hT12
  have hlim : 0 + (Erdos390UpperFlow.C0 + ε) / ((q : ℝ) - 1) -
      Erdos390UpperFlow.C0 / ((q : ℝ) - 1) = ε / ((q : ℝ) - 1) := by
    ring
  rw [hlim] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_U : (∏ u ∈ Erdos390SmoothU.smoothU n (t n) M, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu ↦ (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply, Nat.cast_add]
  ring

/-- Part (a) of the `P9` residual supply: for every `M ≥ 28`, `q ∈ P9`, and `ε > 0`, eventually
`v_q(∏ T_12 n) ≤ v_q(choose (2n) n * ∏ smoothU n (t n) M)`. -/
theorem eventually_T_12_factorization_le_rhs (M : ℕ) (hM : 28 ≤ M) {ε : ℝ} (hε : 0 < ε)
    {q : ℕ} (hq : q ∈ Erdos390UpperFlow.P9) :
    let t := fun n : ℕ ↦ Nat.floor ((Erdos390UpperFlow.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    ∀ᶠ n : ℕ in atTop,
      (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q ≤
        (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n (t n) M, u).factorization q := by
  intro t
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Erdos390UpperFlow.P9_spec q hq).2.1
  have hlim_pos : 0 < ε / ((q : ℝ) - 1) := div_pos hε (by linarith)
  have hdiff := tendsto_P9_residual_real M hM hε hq
  filter_upwards [eventually_gt_atTop 1, hdiff.eventually (lt_mem_nhds hlim_pos)] with n hn hpos
  have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
  rw [lt_div_iff₀ hden_pos, zero_mul] at hpos
  exact (Nat.cast_le (α := ℝ)).mp (by linarith)

/-- Part (b) of the `P9` residual supply: for every `M ≥ 28`, `q ∈ P9`, and `ε > 0`, the residual
`ℕ`-subtraction `(v_q(RHS) - v_q(∏ T_12 n)) / (n / log n) → ε / (q - 1)`. -/
theorem tendsto_P9_residual (M : ℕ) (hM : 28 ≤ M) {ε : ℝ} (hε : 0 < ε)
    {q : ℕ} (hq : q ∈ Erdos390UpperFlow.P9) :
    let t := fun n : ℕ ↦ Nat.floor ((Erdos390UpperFlow.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    Tendsto
      (fun n : ℕ ↦
        (((Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n (t n) M, u).factorization q -
            (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q : ℕ) : ℝ) /
              ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (ε / ((q : ℝ) - 1))) := by
  intro t
  refine (tendsto_P9_residual_real M hM hε hq).congr' ?_
  filter_upwards [eventually_T_12_factorization_le_rhs M hM hε hq] with n hle
  rw [Nat.cast_sub hle]

end Erdos390UpperGlue
