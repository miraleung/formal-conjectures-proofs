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
public import Erdos390.PNT

/-!
# PNT Interval Asymptotics and Smooth Upper-Interval Supply

This file builds prime-counting interval asymptotics on top of `Erdos390PNT` and
proves prime-power supply asymptotics for the smooth subset `smoothU n t M`
of `(2n, 2n + t]` consisting of integers whose prime factors are all at most
`2n / M`.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Erdos390SmoothU

/-! ### Prime-counting interval asymptotics -/

/-- General prime-counting asymptotic along any sequence `a n ~ c * n` with `c > 0`. -/
theorem tendsto_primeCounting_of_tendsto_div (a : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (ha : Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting (a n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
  have ha_ge : ∀ᶠ n : ℕ in atTop, (c / 2) * (n : ℝ) ≤ (a n : ℝ) := by
    filter_upwards [ha.eventually (lt_mem_nhds (by linarith : c / 2 < c)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    rw [lt_div_iff₀ hn_pos] at hn
    exact hn.le
  have ha_top : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ha_ge
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((b : ℝ) / (c / 2))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 : (b : ℝ) / (c / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have hc2 : 0 < c / 2 := by positivity
    rw [div_lt_iff₀ hc2] at h2
    have h3 : (b : ℝ) ≤ (a n : ℝ) := by nlinarith
    exact Nat.cast_le.mp h3
  have hpnt : Tendsto (fun k : ℕ ↦ (Nat.primeCounting k : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with k hk
      exact (div_pos (Nat.cast_pos.mpr (by omega))
        (Real.log_pos (by exact_mod_cast hk))).ne')).mp Erdos390PNT.primeCounting_isEquivalent
  have hpnt_a := hpnt.comp ha_top
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (a n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((a n : ℝ) / (n : ℝ))) atTop (𝓝 (Real.log c)) :=
      (Real.continuousAt_log hc.ne').tendsto.comp ha
    have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hq : Tendsto (fun n : ℕ ↦ Real.log ((a n : ℝ) / (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) :=
      hlog_div.div_atTop hlog_n
    have hsum : Tendsto (fun n : ℕ ↦ Real.log ((a n : ℝ) / (n : ℝ)) / Real.log (n : ℝ) + 1)
        atTop (𝓝 1) := by
      simpa using hq.add tendsto_const_nhds
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 1, ha_top.eventually (eventually_gt_atTop 0)] with n hn han
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have han_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr han
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    rw [Real.log_div han_pos.ne' hn_pos.ne', sub_div, div_self hlog_ne, sub_add_cancel]
  have hprod : Tendsto
      (fun n : ℕ ↦ ((Nat.primeCounting (a n) : ℝ) / ((a n : ℝ) / Real.log (a n : ℝ))) *
        ((a n : ℝ) / (n : ℝ)) / (Real.log (a n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((Nat.primeCounting (a n) : ℝ) / ((a n : ℝ) / Real.log (a n : ℝ))) *
          ((a n : ℝ) / (n : ℝ))) atTop (𝓝 (1 * c)) := hpnt_a.mul ha
    have h2 : Tendsto (fun n : ℕ ↦
        ((Nat.primeCounting (a n) : ℝ) / ((a n : ℝ) / Real.log (a n : ℝ))) *
          ((a n : ℝ) / (n : ℝ)) / (Real.log (a n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 (1 * c / 1)) := h1.div hlog_ratio one_ne_zero
    simpa using h2
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 1, ha_top.eventually (eventually_gt_atTop 1)] with n hn han
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have han_ne : (a n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hlog_n : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hlog_a : Real.log (a n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast han)).ne'
  field_simp [hn_ne, han_ne, hlog_n, hlog_a]

/-- `π(⌊c * n⌋₊) / (n / log n) → c` for every `c > 0`. -/
theorem tendsto_primeCounting_floor_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting ⌊c * (n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
  refine tendsto_primeCounting_of_tendsto_div (fun n ↦ ⌊c * (n : ℝ)⌋₊) c hc ?_
  have hinv : Tendsto (fun n : ℕ ↦ c - 1 / (n : ℝ)) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    exact (Nat.sub_one_lt_floor (c * (n : ℝ))).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (by positivity)

/-- `π(n / d) / (n / log n) → 1 / d` for every positive integer `d`. -/
theorem tendsto_primeCounting_nat_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting (n / d) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine tendsto_primeCounting_of_tendsto_div (fun n ↦ n / d) (1 / (d : ℝ)) (by positivity) ?_
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (d : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    have hdiv : n < d * (n / d + 1) := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      nlinarith
    have hdivR : (n : ℝ) < (d : ℝ) * ((n / d : ℕ) + 1) := by exact_mod_cast hdiv
    rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, one_div, inv_mul_eq_div, le_div_iff₀ hd_pos]
    have hdiv : d * (n / d) ≤ n := Nat.mul_div_le n d
    have hdivR : (d : ℝ) * (n / d : ℕ) ≤ (n : ℝ) := by exact_mod_cast hdiv
    linarith

/-- `π(2 * n / d) / (n / log n) → 2 / d` for every positive integer `d`. -/
theorem tendsto_primeCounting_two_mul_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting (2 * n / d) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (2 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine tendsto_primeCounting_of_tendsto_div (fun n ↦ 2 * n / d) (2 / (d : ℝ)) (by positivity) ?_
  have hinv : Tendsto (fun n : ℕ ↦ 2 / (d : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (2 / (d : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    have hdiv : 2 * n < d * (2 * n / d + 1) := by
      have := Nat.div_add_mod (2 * n) d
      have := Nat.mod_lt (2 * n) hd
      nlinarith
    have hdivR : 2 * (n : ℝ) < (d : ℝ) * ((2 * n / d : ℕ) + 1) := by exact_mod_cast hdiv
    rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, div_mul_eq_mul_div, le_div_iff₀ hd_pos]
    have hdiv : d * (2 * n / d) ≤ 2 * n := Nat.mul_div_le (2 * n) d
    have hdivR : (d : ℝ) * (2 * n / d : ℕ) ≤ 2 * (n : ℝ) := by exact_mod_cast hdiv
    linarith

/-- Exact count of primes in `Ioc a b` in terms of `Nat.primeCounting`. -/
lemma card_filter_prime_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hle : Nat.primeCounting a ≤ Nat.primeCounting b := Nat.monotone_primeCounting hab
  have hcard : ∀ k : ℕ, Nat.primeCounting k = ((Finset.range (k + 1)).filter Nat.Prime).card := by
    intro k
    rw [← Nat.primesLE_card_eq_primeCounting]
    rfl
  rw [hcard b, hcard a]
  have hunion : (Finset.range (b + 1)).filter Nat.Prime =
      ((Finset.range (a + 1)).filter Nat.Prime) ∪ ((Finset.Ioc a b).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp_lt, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨h1, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
  have hdisj : Disjoint ((Finset.range (a + 1)).filter Nat.Prime)
      ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

/-- Number of primes in `(2n / m, (2n + t n) / m]` is `o(n / log n)` whenever `t n = o(n)`. -/
theorem tendsto_primes_in_short_interval (m : ℕ) (hm : 0 < m) (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (((Finset.Ioc (2 * n / m) ((2 * n + t n) / m)).filter Nat.Prime).card : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_hi_ratio : Tendsto (fun n : ℕ ↦ (((2 * n + t n) / m : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (2 / (m : ℝ))) := by
    have h_low : Tendsto (fun n : ℕ ↦ (2 + (t n : ℝ) / (n : ℝ)) / (m : ℝ) - 1 / (n : ℝ))
        atTop (𝓝 (2 / (m : ℝ))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ ↦ (2 + (t n : ℝ) / (n : ℝ)) / (m : ℝ))
          atTop (𝓝 (2 / (m : ℝ))) := by
        simpa using (tendsto_const_nhds.add ht).div_const (m : ℝ)
      simpa using h1.sub h0
    have h_up : Tendsto (fun n : ℕ ↦ (2 + (t n : ℝ) / (n : ℝ)) / (m : ℝ))
        atTop (𝓝 (2 / (m : ℝ))) := by
      simpa using (tendsto_const_nhds.add ht).div_const (m : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_up ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv : 2 * n + t n < m * ((2 * n + t n) / m + 1) := by
        have := Nat.div_add_mod (2 * n + t n) m
        have := Nat.mod_lt (2 * n + t n) hm
        nlinarith
      have hdivR : 2 * (n : ℝ) + (t n : ℝ) < (m : ℝ) * (((2 * n + t n) / m : ℕ) + 1) := by
        exact_mod_cast hdiv
      rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne', sub_le_iff_le_add,
        div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      have hmul : (2 + (t n : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * (n : ℝ) + (t n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hmul]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv : m * ((2 * n + t n) / m) ≤ 2 * n + t n := Nat.mul_div_le (2 * n + t n) m
      have hdivR : (m : ℝ) * ((2 * n + t n) / m : ℕ) ≤ 2 * (n : ℝ) + (t n : ℝ) := by
        exact_mod_cast hdiv
      rw [div_le_iff₀ hn_pos, div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      have hmul : (2 + (t n : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * (n : ℝ) + (t n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hmul]
      linarith
  have h_hi := tendsto_primeCounting_of_tendsto_div (fun n ↦ (2 * n + t n) / m)
    (2 / (m : ℝ)) (by positivity) h_hi_ratio
  have h_lo := tendsto_primeCounting_two_mul_div m hm
  have hdiff : Tendsto (fun n : ℕ ↦
      (Nat.primeCounting ((2 * n + t n) / m) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) -
        (Nat.primeCounting (2 * n / m) : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa using h_hi.sub h_lo
  refine hdiff.congr fun n ↦ ?_
  have hle : 2 * n / m ≤ (2 * n + t n) / m := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [card_filter_prime_Ioc _ _ hle, Nat.cast_sub (Nat.monotone_primeCounting hle), sub_div]

/-! ### Smooth upper-interval `smoothU` and prime-power supply asymptotics -/

/-- Elements of `(2n, 2n + t]` all of whose prime factors are at most `2n / M`. -/
noncomputable def smoothU (n t M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (2 * n) (2 * n + t)).filter (fun u ↦ ∀ p, p.Prime → p ∣ u → p ≤ 2 * n / M)

lemma mem_smoothU {n t M u : ℕ} :
    u ∈ smoothU n t M ↔
      u ∈ Finset.Ioc (2 * n) (2 * n + t) ∧ ∀ p, p.Prime → p ∣ u → p ≤ 2 * n / M := by
  classical
  simp [smoothU]

lemma smoothU_subset (n t M : ℕ) : smoothU n t M ⊆ Finset.Ioc (2 * n) (2 * n + t) :=
  fun _ hu ↦ (mem_smoothU.mp hu).1

lemma mem_smoothU_pos {n t M u : ℕ} (hu : u ∈ smoothU n t M) : 0 < u := by
  have h := (Finset.mem_Ioc.mp (smoothU_subset n t M hu)).1
  omega

/-- No prime exceeding `2n / M` divides the product of `smoothU n t M`. -/
theorem factorization_prod_smoothU_eq_zero_of_gt {n t M p : ℕ} (hp : p.Prime)
    (hgt : 2 * n / M < p) :
    (∏ u ∈ smoothU n t M, u).factorization p = 0 := by
  have hne : ∀ u ∈ smoothU n t M, u ≠ 0 := fun u hu ↦ (mem_smoothU_pos hu).ne'
  rw [Nat.factorization_prod_apply hne]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hnotdvd : ¬ p ∣ u := by
    intro hdvd
    have hle := (mem_smoothU.mp hu).2 p hp hdvd
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hnotdvd

/-- Upper bound on the number of elements removed from `(2n, 2n + t]` by smoothness cutoff `M`. -/
theorem card_sdiff_smoothU_le (n t M : ℕ) (hM : 1 ≤ M) (ht : t ≤ 2 * n) :
    (Finset.Ioc (2 * n) (2 * n + t) \ smoothU n t M).card ≤
      ∑ m ∈ Finset.Icc 1 (2 * M + 2),
        ((Finset.Ioc (2 * n / m) ((2 * n + t) / m)).filter Nat.Prime).card := by
  let B : Finset ℕ := (Finset.Icc 1 (2 * M + 2)).biUnion fun m ↦
    ((Finset.Ioc (2 * n / m) ((2 * n + t) / m)).filter Nat.Prime).image (fun p ↦ m * p)
  have hsub : Finset.Ioc (2 * n) (2 * n + t) \ smoothU n t M ⊆ B := by
    intro u hu
    simp only [Finset.mem_sdiff, mem_smoothU, Finset.mem_Ioc] at hu
    obtain ⟨⟨hu_lo, hu_hi⟩, hnot⟩ := hu
    push Not at hnot
    obtain ⟨p, hp, hdvd, hpgt⟩ := hnot ⟨hu_lo, hu_hi⟩
    obtain ⟨m, rfl⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hu_lo
      · omega
    have hMp : 2 * n < M * p := by
      have h1 : 2 * n / M + 1 ≤ p := hpgt
      have h2 : M * (2 * n / M + 1) ≤ M * p := Nat.mul_le_mul_left M h1
      have h3 : 2 * n < M * (2 * n / M + 1) := by
        have := Nat.div_add_mod (2 * n) M
        have := Nat.mod_lt (2 * n) (by omega : 0 < M)
        nlinarith
      omega
    have hm_lt : m < 2 * M := by
      have hpm : p * m ≤ 4 * n := by omega
      have h4n : 4 * n < 2 * M * p := by nlinarith
      nlinarith [hp.pos]
    have hp_lo : 2 * n / m < p := by
      have h1 : m * (2 * n / m) ≤ 2 * n := Nat.mul_div_le (2 * n) m
      nlinarith
    have hp_hi : p ≤ (2 * n + t) / m := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
      linarith
    simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Ioc]
    refine ⟨m, ⟨hm_pos, by omega⟩, p, ⟨⟨hp_lo, hp_hi⟩, hp⟩, mul_comm m p⟩
  calc (Finset.Ioc (2 * n) (2 * n + t) \ smoothU n t M).card
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M + 2),
          (((Finset.Ioc (2 * n / m) ((2 * n + t) / m)).filter Nat.Prime).image (fun p ↦ m * p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M + 2),
          ((Finset.Ioc (2 * n / m) ((2 * n + t) / m)).filter Nat.Prime).card := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.card_image_le

/-- Exact upper bound on removed multiples of `q ^ j` from `(2n, 2n + t]`. -/
theorem card_sdiff_smoothU_filter_dvd_le (n t M q j : ℕ) (hM : 1 ≤ M) (ht : t ≤ 2 * n) :
    ((Finset.Ioc (2 * n) (2 * n + t) \ smoothU n t M).filter (fun u ↦ q ^ j ∣ u)).card ≤
      ∑ m ∈ Finset.Icc 1 (2 * M + 2),
        ((Finset.Ioc (2 * n / m) ((2 * n + t) / m)).filter Nat.Prime).card :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_sdiff_smoothU_le n t M hM ht)

/-- For `t n = o(n)`, the removed count `(2n, 2n + t n] \ smoothU` is `o(n / log n)`. -/
theorem tendsto_card_sdiff_smoothU_div (M : ℕ) (hM : 1 ≤ M) (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ m ∈ Finset.Icc 1 (2 * M + 2),
        (((Finset.Ioc (2 * n / m) ((2 * n + t n) / m)).filter Nat.Prime).card : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.Icc 1 (2 * M + 2)) fun m hm ↦
      tendsto_primes_in_short_interval m (by simp only [Finset.mem_Icc] at hm; omega) t ht
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  · filter_upwards [eventually_gt_atTop 1, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))]
      with n hn htn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos hn_pos (Real.log_pos (by exact_mod_cast hn))
    have ht_le : t n ≤ 2 * n := by
      rw [div_lt_iff₀ hn_pos] at htn
      exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
    have hbd := card_sdiff_smoothU_le n (t n) M hM ht_le
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact_mod_cast hbd

/-- If `t n / (n / log n) → c`, then `t n / n → 0`. -/
private lemma tendsto_div_n_of_tendsto_div_n_div_log {c : ℝ} {t : ℕ → ℕ}
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hmul : Tendsto (fun n : ℕ ↦
      ((t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) * (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ht.mul hlog
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  field_simp [hn_ne, hlog_ne]

/-- The cardinality of `smoothU n (t n) M` satisfies `|smoothU| / (n / log n) → c`. -/
theorem tendsto_card_smoothU (M : ℕ) (hM : 1 ≤ M) (c : ℝ) (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((smoothU n (t n) M).card : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
  have hsdiff := tendsto_card_sdiff_smoothU_div M hM t (tendsto_div_n_of_tendsto_div_n_div_log ht)
  have hsub : Tendsto (fun n : ℕ ↦
      (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) -
        ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c) := by
    simpa using ht.sub hsdiff
  refine hsub.congr fun n ↦ ?_
  have hle : (smoothU n (t n) M).card ≤ (Finset.Ioc (2 * n) (2 * n + t n)).card :=
    Finset.card_le_card (smoothU_subset n (t n) M)
  have hcard_sdiff : (Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card =
      t n - (smoothU n (t n) M).card := by
    rw [Finset.card_sdiff_of_subset (smoothU_subset n (t n) M), Nat.card_Ioc, Nat.add_sub_cancel_left]
  rw [hcard_sdiff, Nat.cast_sub (by simpa [Nat.card_Ioc] using hle), sub_div]
  ring

/-! ### Exact prime-power factorization identities and bounds -/

/-- The product over `Ioc a b` times `a!` equals `b!` for `a ≤ b`. -/
lemma prod_Ioc_mul_factorial {a b : ℕ} (hab : a ≤ b) :
    (∏ u ∈ Finset.Ioc a b, u) * a.factorial = b.factorial := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext u
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Ioc a k := by simp
    rw [hIoc, Finset.prod_insert hnot, mul_assoc, ih, Nat.factorial_succ]

/-- Exact factorial-difference identity for `v_p(∏_{u ∈ Ioc a b} u)`. -/
theorem factorization_prod_Ioc_eq_factorial_sub {a b : ℕ} (hab : a ≤ b) (p : ℕ) :
    (∏ u ∈ Finset.Ioc a b, u).factorization p =
      b.factorial.factorization p - a.factorial.factorization p := by
  have hprod_ne : (∏ u ∈ Finset.Ioc a b, u) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    have := (Finset.mem_Ioc.mp hu).1
    omega
  have hfac_ne : a.factorial ≠ 0 := Nat.factorial_ne_zero a
  have hmul := congr_arg (fun m ↦ m.factorization p) (prod_Ioc_mul_factorial hab)
  rw [Nat.factorization_mul hprod_ne hfac_ne, Finsupp.add_apply] at hmul
  omega

/-- Upper bound on `v_p(∏_{u ∈ smoothU} u)` by the factorial difference `(2n+t)! / (2n)!`. -/
theorem factorization_prod_smoothU_le_factorial_sub (n t M p : ℕ) :
    (∏ u ∈ smoothU n t M, u).factorization p ≤
      (2 * n + t).factorial.factorization p - (2 * n).factorial.factorization p := by
  rw [← factorization_prod_Ioc_eq_factorial_sub (Nat.le_add_right (2 * n) t) p]
  have hdvd : (∏ u ∈ smoothU n t M, u) ∣ (∏ u ∈ Finset.Ioc (2 * n) (2 * n + t), u) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (smoothU_subset n t M)
  have hne : (∏ u ∈ Finset.Ioc (2 * n) (2 * n + t), u) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    have := (Finset.mem_Ioc.mp hu).1
    omega
  exact (Nat.factorization_le_iff_dvd (by
    rw [Finset.prod_ne_zero_iff]
    exact fun u hu ↦ (mem_smoothU_pos hu).ne') hne).mpr hdvd p

/-- Count of multiples of `d > 0` in `Ioc a b` equals `b / d - a / d`. -/
lemma card_filter_dvd_Ioc (a b d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc a b).filter (fun u ↦ d ∣ u)).card = b / d - a / d := by
  have heq : (Finset.Ioc a b).filter (fun u ↦ d ∣ u) =
      (Finset.Ioc (a / d) (b / d)).image (fun k ↦ d * k) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · have := Nat.mul_div_le a d; nlinarith
      · rw [Nat.le_div_iff_mul_le hd]; linarith
    · rintro ⟨k, ⟨ha, hb⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · have h1 : a < d * (a / d + 1) := by
          have := Nat.div_add_mod a d
          have := Nat.mod_lt a hd
          nlinarith
        nlinarith
      · rw [Nat.le_div_iff_mul_le hd] at hb; linarith
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Ioc]

/-- Prime-power sum formula for `v_q(∏_{u ∈ S} u)` for any `S ⊆ Ioc a b`. -/
lemma factorization_prod_eq_sum_card_filter {S : Finset ℕ} {a b q : ℕ}
    (hq : q.Prime) (hS : S ⊆ Finset.Ioc a b) :
    (∏ u ∈ S, u).factorization q =
      ∑ j ∈ Finset.Icc 1 (Nat.log q b), (S.filter (fun u ↦ q ^ j ∣ u)).card := by
  have hpos : ∀ u ∈ S, u ≠ 0 := fun u hu ↦ by
    have := (Finset.mem_Ioc.mp (hS hu)).1; omega
  rw [Nat.factorization_prod_apply hpos]
  have hcard_sum : ∀ j : ℕ, (S.filter (fun u ↦ q ^ j ∣ u)).card =
      ∑ u ∈ S, if q ^ j ∣ u then 1 else 0 := by
    intro j
    rw [Finset.card_filter]
  simp_rw [hcard_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_ne : u ≠ 0 := hpos u hu
  have hu_le : u ≤ b := (Finset.mem_Ioc.mp (hS hu)).2
  have hle_log : u.factorization q ≤ Nat.log q b := by
    have hpow : q ^ (u.factorization q) ≤ u :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hu_ne) (Nat.ordProj_dvd u q)
    exact Nat.le_log_of_pow_le hq.one_lt (hpow.trans hu_le)
  have hrewrite : ∀ j ∈ Finset.Icc 1 (Nat.log q b),
      (if q ^ j ∣ u then 1 else 0) = (if j ≤ u.factorization q then 1 else 0) := by
    intro j _
    simp [hq.pow_dvd_iff_le_factorization hu_ne]
  rw [Finset.sum_congr rfl hrewrite, ← Finset.card_filter]
  have hfilt : (Finset.Icc 1 (Nat.log q b)).filter (fun j ↦ j ≤ u.factorization q) =
      Finset.Icc 1 (u.factorization q) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- If `p > t` and `2n + t < p^2`, then `v_p(∏_{u ∈ smoothU} u) ≤ 1`. -/
theorem factorization_prod_smoothU_le_one (n t M p : ℕ) (hp : p.Prime)
    (hpt : t < p) (hp2 : 2 * n + t < p ^ 2) :
    (∏ u ∈ smoothU n t M, u).factorization p ≤ 1 := by
  rw [factorization_prod_eq_sum_card_filter hp (smoothU_subset n t M)]
  have hlog : Nat.log p (2 * n + t) ≤ 1 := by
    rcases eq_or_ne (2 * n + t) 0 with h0 | hne
    · simp [h0]
    · have hlt : Nat.log p (2 * n + t) < 2 := Nat.log_lt_of_lt_pow hne hp2
      omega
  have hsum_le : ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n + t)),
        ((smoothU n t M).filter (fun u ↦ p ^ j ∣ u)).card ≤
      ((smoothU n t M).filter (fun u ↦ p ^ 1 ∣ u)).card := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlog with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  refine hsum_le.trans ?_
  have hsub : ((smoothU n t M).filter (fun u ↦ p ^ 1 ∣ u)).card ≤
      ((Finset.Ioc (2 * n) (2 * n + t)).filter (fun u ↦ p ∣ u)).card := by
    simp only [pow_one]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (smoothU_subset n t M))
  refine hsub.trans ?_
  rw [card_filter_dvd_Ioc _ _ p hp.pos]
  have h1 : 2 * n + t < p * (2 * n / p + 2) := by
    have := Nat.div_add_mod (2 * n) p
    have := Nat.mod_lt (2 * n) hp.pos
    nlinarith
  have h2 : (2 * n + t) / p < 2 * n / p + 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
  omega

/-- Geometric tail helper: `∑ j ∈ Icc 1 K, ((q : ℝ) ^ j)⁻¹ = (1 - (q : ℝ)⁻¹ ^ K) / (q - 1)`. -/
private lemma sum_inv_pow_Icc {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((q : ℝ) ^ j)⁻¹ = (1 - ((q : ℝ)⁻¹) ^ K) / ((q : ℝ) - 1) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h1q : 1 - (q : ℝ) ≠ 0 := by linarith
  have hinv_ne : (q : ℝ)⁻¹ ≠ 1 := by
    intro h
    have : (q : ℝ) = 1 := by
      have := congr_arg Inv.inv h
      simpa using this
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 K, ((q : ℝ) ^ j)⁻¹ =
      (q : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((q : ℝ)⁻¹) ^ k := by
    induction K with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, mul_add, inv_pow, pow_succ']
      ring
  rw [hsum, geom_sum_eq hinv_ne]
  field_simp [hq0, hq1, h1q, sub_ne_zero.mpr hinv_ne]
  ring

/-- `Nat.log q (2n + t n) / (n / log n) → 0` when `t n = o(n)`. -/
private lemma tendsto_nat_log_div_n_div_log {q : ℕ} (hq : q.Prime) {t : ℕ → ℕ}
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Nat.log q (2 * n + t n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ ↦
      ((Real.log 4 + Real.log (n : ℝ)) / Real.log (q : ℝ)) * Real.log (n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
      exact h2.comp tendsto_natCast_atTop_atTop
    have hcomb : Tendsto (fun n : ℕ ↦
        (Real.log 4 / Real.log (q : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) +
          (1 / Real.log (q : ℝ)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (hlog_div_n.const_mul (Real.log 4 / Real.log (q : ℝ))).add
        (hpow.const_mul (1 / Real.log (q : ℝ)))
    refine hcomb.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hden : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  · filter_upwards [eventually_gt_atTop 1, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))]
      with n hn htn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have ht_le : t n ≤ 2 * n := by
      rw [div_lt_iff₀ hn_pos] at htn
      exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
    have hnat_log_le : (Nat.log q (2 * n + t n) : ℝ) ≤
        (Real.log 4 + Real.log (n : ℝ)) / Real.log (q : ℝ) := by
      have hpow_le : q ^ (Nat.log q (2 * n + t n)) ≤ 2 * n + t n :=
        Nat.pow_log_le_self q (by omega)
      have hpow_le4 : ((q : ℝ) ^ (Nat.log q (2 * n + t n))) ≤ 4 * (n : ℝ) := by
        have : q ^ (Nat.log q (2 * n + t n)) ≤ 4 * n := hpow_le.trans (by omega)
        exact_mod_cast this
      have hlog_le := Real.log_le_log (by positivity) hpow_le4
      rw [Real.log_pow, Real.log_mul (by norm_num) hn_pos.ne'] at hlog_le
      rwa [le_div_iff₀ hlogq]
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnat_log_le hlogn_pos.le) hn_pos.le

/-- Exact asymptotic for `v_q(∏_{u ∈ smoothU n (t n) M} u)` for any fixed prime `q` and `M ≥ 1`. -/
theorem tendsto_factorization_prod_smoothU
    (M : ℕ) (hM : 1 ≤ M) (q : ℕ) (hq : q.Prime) (c : ℝ) (hc : 0 < c)
    (t : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c)) :
    Tendsto
      (fun n : ℕ ↦
        ((∏ u ∈ smoothU n (t n) M, u).factorization q : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (c / ((q : ℝ) - 1))) := by
  have _ := hc
  have hq2 : 2 ≤ q := hq.two_le
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have ht_o_n : Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_div_n_of_tendsto_div_n_div_log ht
  have hlog_o : Tendsto (fun n : ℕ ↦
      (Nat.log q (2 * n + t n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_nat_log_div_n_div_log hq ht_o_n
  have hsdiff_o := tendsto_card_sdiff_smoothU_div M hM t ht_o_n
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound: eventually `< c / (q - 1) + ε`.
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((∏ u ∈ smoothU n (t n) M, u).factorization q : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) <
        c / ((q : ℝ) - 1) + ε := by
    have hmain : Tendsto (fun n : ℕ ↦
        (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) / ((q : ℝ) - 1) +
          (Nat.log q (2 * n + t n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 (c / ((q : ℝ) - 1))) := by
      simpa using (ht.div_const ((q : ℝ) - 1)).add hlog_o
    filter_upwards [eventually_gt_atTop 1,
      hmain.eventually (gt_mem_nhds (by linarith : c / ((q : ℝ) - 1) < c / ((q : ℝ) - 1) + ε))]
      with n hn hmain_lt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hval_le : ((∏ u ∈ smoothU n (t n) M, u).factorization q : ℝ) ≤
        (t n : ℝ) / ((q : ℝ) - 1) + (Nat.log q (2 * n + t n) : ℝ) := by
      rw [factorization_prod_eq_sum_card_filter hq (smoothU_subset n (t n) M), Nat.cast_sum]
      calc ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t n)),
            (((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card : ℝ)
        _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t n)),
              (((Finset.Ioc (2 * n) (2 * n + t n)).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr ?_
            exact Finset.card_le_card (Finset.filter_subset_filter _ (smoothU_subset n (t n) M))
        _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t n)),
              ((t n : ℝ) * ((q : ℝ) ^ j)⁻¹ + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hqjp : 0 < q ^ j := pow_pos hq.pos j
            have hqjpR : (0 : ℝ) < (q : ℝ) ^ j := by positivity
            rw [card_filter_dvd_Ioc _ _ _ hqjp]
            have hle_div : 2 * n / q ^ j ≤ (2 * n + t n) / q ^ j :=
              Nat.div_le_div_right (Nat.le_add_right _ _)
            rw [Nat.cast_sub hle_div]
            have hhi : (((2 * n + t n) / q ^ j : ℕ) : ℝ) ≤ (2 * (n : ℝ) + (t n : ℝ)) / (q : ℝ) ^ j := by
              rw [le_div_iff₀ hqjpR]
              have : q ^ j * ((2 * n + t n) / q ^ j) ≤ 2 * n + t n := Nat.mul_div_le _ _
              have hR : ((q : ℝ) ^ j) * (((2 * n + t n) / q ^ j : ℕ) : ℝ) ≤
                  2 * (n : ℝ) + (t n : ℝ) := by exact_mod_cast this
              linarith
            have hlo : 2 * (n : ℝ) / (q : ℝ) ^ j - 1 < ((2 * n / q ^ j : ℕ) : ℝ) := by
              have h1 : 2 * n < q ^ j * (2 * n / q ^ j + 1) := by
                have := Nat.div_add_mod (2 * n) (q ^ j)
                have := Nat.mod_lt (2 * n) hqjp
                nlinarith
              have hR : 2 * (n : ℝ) < ((q : ℝ) ^ j) * (((2 * n / q ^ j : ℕ) : ℝ) + 1) := by
                exact_mod_cast h1
              rw [sub_lt_iff_lt_add, div_lt_iff₀ hqjpR]
              linarith
            rw [← div_eq_mul_inv, add_div] at *
            linarith
        _ = (t n : ℝ) * (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t n)), ((q : ℝ) ^ j)⁻¹) +
              (Nat.log q (2 * n + t n) : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
            simp
        _ ≤ (t n : ℝ) / ((q : ℝ) - 1) + (Nat.log q (2 * n + t n) : ℝ) := by
            rw [sum_inv_pow_Icc hq2]
            have hgeom : (1 - ((q : ℝ)⁻¹) ^ (Nat.log q (2 * n + t n))) / ((q : ℝ) - 1) ≤
                1 / ((q : ℝ) - 1) := by
              refine div_le_div_of_nonneg_right ?_ hq1_pos.le
              have : 0 ≤ ((q : ℝ)⁻¹) ^ (Nat.log q (2 * n + t n)) := by positivity
              linarith
            have hmul := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg (t n))
            rw [mul_one_div] at hmul
            linarith
    have hdiv_le : ((∏ u ∈ smoothU n (t n) M, u).factorization q : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)) ≤
        (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) / ((q : ℝ) - 1) +
          (Nat.log q (2 * n + t n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hval_le hden_pos.le
      rw [add_div, div_right_comm] at h1
      exact h1
    exact hdiv_le.trans_lt hmain_lt
  -- Lower bound: eventually `> c / (q - 1) - ε`.
  have hlower : ∀ᶠ n : ℕ in atTop,
      c / ((q : ℝ) - 1) - ε <
        ((∏ u ∈ smoothU n (t n) M, u).factorization q : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) := by
    have hpow_lim : Tendsto (fun J : ℕ ↦ ((q : ℝ)⁻¹) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt))
    have hJ_lim : Tendsto (fun J : ℕ ↦ c * ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1)))
        atTop (𝓝 (c / ((q : ℝ) - 1))) := by
      have h1 : Tendsto (fun J : ℕ ↦ (1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1))
          atTop (𝓝 ((1 - 0) / ((q : ℝ) - 1))) :=
        (tendsto_const_nhds.sub hpow_lim).div_const ((q : ℝ) - 1)
      rw [sub_zero] at h1
      have h2 := h1.const_mul c
      rwa [mul_one_div] at h2
    obtain ⟨J, hJ⟩ := (hJ_lim.eventually (lt_mem_nhds
      (by linarith : c / ((q : ℝ) - 1) - ε / 2 < c / ((q : ℝ) - 1)))).exists
    have hconst_o : Tendsto (fun n : ℕ ↦ (J : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (by simpa using h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
          tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun n : ℕ ↦ (J : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using h2.const_mul (J : ℝ)
      refine h3.congr fun n ↦ by rw [div_div_eq_mul_div, mul_div_assoc]
    have hlb_lim : Tendsto (fun n : ℕ ↦
        ((t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) *
            ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1)) -
          (J : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) -
          (J : ℝ) * (((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ) /
            ((n : ℝ) / Real.log (n : ℝ))))
        atTop (𝓝 (c * ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1)))) := by
      have h1 := ht.mul_const ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1))
      have h2 := h1.sub hconst_o
      have h3 := h2.sub (hsdiff_o.const_mul (J : ℝ))
      simpa using h3
    filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (q ^ J),
      hlb_lim.eventually (lt_mem_nhds (by linarith :
        c / ((q : ℝ) - 1) - ε < c * ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1))))]
      with n hn hnq hlb_gt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hJ_le_log : J ≤ Nat.log q (2 * n + t n) :=
      Nat.le_log_of_pow_le hq.one_lt (by omega)
    have hval_ge : (t n : ℝ) * ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1)) - (J : ℝ) -
          (J : ℝ) * ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ) ≤
        ((∏ u ∈ smoothU n (t n) M, u).factorization q : ℝ) := by
      rw [factorization_prod_eq_sum_card_filter hq (smoothU_subset n (t n) M), Nat.cast_sum]
      have hsub_sum : ∑ j ∈ Finset.Icc 1 J,
            (((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t n)),
            (((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hJ_le_log)
          (fun _ _ _ ↦ Nat.cast_nonneg _)
      refine le_trans ?_ hsub_sum
      have hterm : ∀ j ∈ Finset.Icc 1 J,
          (t n : ℝ) * ((q : ℝ) ^ j)⁻¹ - 1 -
              ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ) ≤
            (((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) := by
        intro j _
        have hqjp : 0 < q ^ j := pow_pos hq.pos j
        have hqjpR : (0 : ℝ) < (q : ℝ) ^ j := by positivity
        have hpart : ((Finset.Ioc (2 * n) (2 * n + t n)).filter (fun u ↦ q ^ j ∣ u)).card ≤
            ((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card +
              (Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card := by
          have hunion : (Finset.Ioc (2 * n) (2 * n + t n)).filter (fun u ↦ q ^ j ∣ u) ⊆
              ((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)) ∪
                (Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hu ⊢
            by_cases hus : u ∈ smoothU n (t n) M
            · exact Or.inl ⟨hus, hu.2⟩
            · exact Or.inr ⟨hu.1, hus⟩
          exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
        have hpartR : (((Finset.Ioc (2 * n) (2 * n + t n)).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) ≤
            (((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) +
              ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ) := by
          exact_mod_cast hpart
        have hcard_ge : (t n : ℝ) * ((q : ℝ) ^ j)⁻¹ - 1 ≤
            (((Finset.Ioc (2 * n) (2 * n + t n)).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) := by
          rw [card_filter_dvd_Ioc _ _ _ hqjp]
          have hle_div : 2 * n / q ^ j ≤ (2 * n + t n) / q ^ j :=
            Nat.div_le_div_right (Nat.le_add_right _ _)
          rw [Nat.cast_sub hle_div]
          have hhi : (2 * (n : ℝ) + (t n : ℝ)) / (q : ℝ) ^ j - 1 <
              (((2 * n + t n) / q ^ j : ℕ) : ℝ) := by
            have h1 : 2 * n + t n < q ^ j * ((2 * n + t n) / q ^ j + 1) := by
              have := Nat.div_add_mod (2 * n + t n) (q ^ j)
              have := Nat.mod_lt (2 * n + t n) hqjp
              nlinarith
            have hR : 2 * (n : ℝ) + (t n : ℝ) <
                ((q : ℝ) ^ j) * ((((2 * n + t n) / q ^ j : ℕ) : ℝ) + 1) := by
              exact_mod_cast h1
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hqjpR]
            linarith
          have hlo : ((2 * n / q ^ j : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (q : ℝ) ^ j := by
            rw [le_div_iff₀ hqjpR]
            have : q ^ j * (2 * n / q ^ j) ≤ 2 * n := Nat.mul_div_le _ _
            have hR : ((q : ℝ) ^ j) * ((2 * n / q ^ j : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
              exact_mod_cast this
            linarith
          rw [← div_eq_mul_inv, add_div] at *
          linarith
        linarith
      calc (t n : ℝ) * ((1 - ((q : ℝ)⁻¹) ^ J) / ((q : ℝ) - 1)) - (J : ℝ) -
              (J : ℝ) * ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ)
        _ = ∑ j ∈ Finset.Icc 1 J, ((t n : ℝ) * ((q : ℝ) ^ j)⁻¹ - 1 -
              ((Finset.Ioc (2 * n) (2 * n + t n) \ smoothU n (t n) M).card : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              sum_inv_pow_Icc hq2, Finset.sum_const, Finset.sum_const, Nat.card_Icc]
            simp
        _ ≤ ∑ j ∈ Finset.Icc 1 J,
              (((smoothU n (t n) M).filter (fun u ↦ q ^ j ∣ u)).card : ℝ) :=
            Finset.sum_le_sum hterm
    have hdiv_ge := div_le_div_of_nonneg_right hval_ge hden_pos.le
    rw [sub_div, sub_div, mul_div_right_comm, mul_div_assoc] at hdiv_ge
    exact hlb_gt.trans_le hdiv_ge
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hupper.and hlower)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN n hn
  constructor <;> linarith

end Erdos390SmoothU
