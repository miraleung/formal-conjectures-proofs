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

public import Erdos308.Defs

/-!
# Erdős Problem 308: Small-Prime Clearing Reservoirs and Forbidden Prime-Power Loss

Defines the explicit small-prime clearing reservoirs `smallRes N p e` for `3 ≤ p ≤ √N` with
`p^{e+1} ≤ N`, verifies their structural/disjointness invariants, and proves elementary
analytic upper bounds on both the forbidden odd prime-power loss `E_power(N)` and the
small-prime reservoir harmonic sum `R_small(N)` for all `N ≥ 70000`.
-/

@[expose] public section

namespace Erdos308Ws53SmallLoss

/-! ### 1. Small-Prime Clearing Reservoir Definitions and Structural Invariants -/

/-- Number of consecutive residues below `p` used to build the clearing reservoir for `p`. -/
def smallK (p : ℕ) : ℕ :=
  if p = 3 then 2 else if p = 5 then 4 else Nat.sqrt (4 * p - 4) + 1

/-- Power-of-two shift scaling `smallRes N p e` close to `N / p^e`. -/
def smallShift (N p e : ℕ) : ℕ :=
  Nat.log 2 ((N / p ^ e) / (p - 1))

/-- Explicit small-prime clearing reservoir for prime `p` and exponent `e`. -/
def smallRes (N p e : ℕ) : Finset ℕ :=
  (Finset.Icc (p - smallK p) (p - 1)).image (fun m => 2 ^ smallShift N p e * m)

/-- Bounds on `smallK p` for odd primes `p ≥ 3`. -/
lemma smallK_bounds {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (1 ≤ smallK p ∧ smallK p ≤ p - 1) ∧
    ((p = 3 ∧ 2 ≤ smallK p) ∨ (p = 5 ∧ 4 ≤ smallK p) ∨
      (7 ≤ p ∧ 4 * p - 3 ≤ (smallK p) ^ 2)) := by
  by_cases h3 : p = 3
  · subst h3
    simp [smallK]
  · by_cases h5 : p = 5
    · subst h5
      simp [smallK]
    · have hp7 : 7 ≤ p := by
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hK : smallK p = Nat.sqrt (4 * p - 4) + 1 := by
        simp [smallK, h3, h5]
      refine ⟨⟨by omega, ?_⟩, Or.inr (Or.inr ⟨hp7, ?_⟩)⟩
      · rw [hK]
        have hsq : Nat.sqrt (4 * p - 4) ≤ p - 2 := by
          by_contra hgt
          push Not at hgt
          have h1 : p - 1 ≤ Nat.sqrt (4 * p - 4) := by omega
          have h2 : (p - 1) * (p - 1) ≤ 4 * p - 4 :=
            le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le (4 * p - 4))
          have h3' : 4 * p - 4 < (p - 1) * (p - 1) := by
            zify [show 1 ≤ p by omega, show 4 ≤ 4 * p by omega]
            nlinarith
          omega
        omega
      · rw [hK]
        have hlt := Nat.lt_succ_sqrt (4 * p - 4)
        rw [Nat.succ_eq_add_one] at hlt
        rw [sq]
        omega

/-- Every element of `smallRes N p e` is at least `1`. -/
lemma smallRes_mem_pos {N p e m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : m ∈ smallRes N p e) : 1 ≤ m := by
  rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
  have hKb := (smallK_bounds hp hp3).1.2
  have hm₀_lo : p - smallK p ≤ m₀ := (Finset.mem_Icc.mp hm₀).1
  have hm₀_pos : 0 < m₀ := by omega
  have h2_pos : 0 < 2 ^ smallShift N p e := pow_pos (by omega) _
  exact Nat.mul_pos h2_pos hm₀_pos

/-- Every `m ∈ smallRes N p e` satisfies `p ^ e * m ≤ N`. -/
lemma smallRes_mul_le {N p e m : ℕ} (hp3 : 3 ≤ p) (hpe : p ^ (e + 1) ≤ N)
    (hm : m ∈ smallRes N p e) : p ^ e * m ≤ N := by
  rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
  have hm₀_hi : m₀ ≤ p - 1 := (Finset.mem_Icc.mp hm₀).2
  have hpe_pos : 0 < p ^ e := pow_pos (by omega) e
  have hM : p ≤ N / p ^ e := by
    rw [Nat.le_div_iff_mul_le hpe_pos]
    calc p * p ^ e = p ^ (e + 1) := by rw [pow_succ']
      _ ≤ N := hpe
  have hq_pos : 0 < (N / p ^ e) / (p - 1) :=
    Nat.div_pos (by omega) (by omega)
  have hpow : 2 ^ smallShift N p e ≤ (N / p ^ e) / (p - 1) :=
    Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ smallShift N p e * m₀ ≤ N / p ^ e := by
    calc 2 ^ smallShift N p e * m₀
        ≤ ((N / p ^ e) / (p - 1)) * (p - 1) := Nat.mul_le_mul hpow hm₀_hi
      _ ≤ N / p ^ e := Nat.div_mul_le_self _ _
  calc p ^ e * (2 ^ smallShift N p e * m₀)
      ≤ p ^ e * (N / p ^ e) := Nat.mul_le_mul_left _ h1
    _ ≤ N := Nat.mul_div_le N (p ^ e)

/-- Every prime factor of `m ∈ smallRes N p e` is strictly less than `p`. -/
lemma smallRes_prime_factors_lt {N p e m q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : m ∈ smallRes N p e) (hq : q.Prime) (hqm : q ∣ m) : q < p := by
  rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
  have hm₀_hi : m₀ ≤ p - 1 := (Finset.mem_Icc.mp hm₀).2
  have hKb := (smallK_bounds hp hp3).1.2
  have hm₀_pos : 0 < m₀ := by
    have := (Finset.mem_Icc.mp hm₀).1
    omega
  rcases hq.dvd_mul.mp hqm with hq2 | hqm₀
  · have hq_dvd_2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2
    have hq_le_2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq_dvd_2
    omega
  · have hq_le_m₀ : q ≤ m₀ := Nat.le_of_dvd hm₀_pos hqm₀
    omega

/-- No element `p ^ e * m` with `m ∈ smallRes N p e` is divisible by a maximal odd prime power
`q ^ f ≤ N < q ^ (f + 1)` with `f ≥ 2`. -/
lemma smallRes_not_forbidden {N p e m q f : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 1 ≤ e) (hpe : p ^ (e + 1) ≤ N) (hm : m ∈ smallRes N p e)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hf : 2 ≤ f)
    (_hqf_le : q ^ f ≤ N) (hN_lt : N < q ^ (f + 1)) :
    ¬ q ^ f ∣ p ^ e * m := by
  intro hdvd
  by_cases hqp : q = p
  · subst hqp
    have hq_ndvd_m : ¬ q ∣ m := by
      intro hqm
      exact absurd (smallRes_prime_factors_lt hp hp3 hm hq hqm) (lt_irrefl q)
    have hcop : Nat.Coprime (q ^ f) m :=
      (hq.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left f
    have hdvd_pe : q ^ f ∣ q ^ e := hcop.dvd_of_dvd_mul_right hdvd
    have hfe : f ≤ e := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hdvd_pe
    have hle : q ^ (f + 1) ≤ q ^ (e + 1) := Nat.pow_le_pow_right hq.pos (by omega)
    omega
  · have hcop_p : Nat.Coprime (q ^ f) (p ^ e) :=
      ((hq.coprime_iff_not_dvd.mpr
        (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))).pow_left f).pow_right e
    have hqf_dvd_m : q ^ f ∣ m := hcop_p.dvd_of_dvd_mul_left hdvd
    rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
    have hm₀_hi : m₀ ≤ p - 1 := (Finset.mem_Icc.mp hm₀).2
    have hKb := (smallK_bounds hp hp3).1.2
    have hm₀_pos : 0 < m₀ := by
      have := (Finset.mem_Icc.mp hm₀).1
      omega
    have hq_ndvd_2 : ¬ q ∣ 2 := by
      intro h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hcop_2 : Nat.Coprime (q ^ f) (2 ^ smallShift N p e) :=
      ((hq.coprime_iff_not_dvd.mpr hq_ndvd_2).pow_left f).pow_right _
    have hqf_dvd_m₀ : q ^ f ∣ m₀ := hcop_2.dvd_of_dvd_mul_left hqf_dvd_m
    have hqf_le_m₀ : q ^ f ≤ m₀ := Nat.le_of_dvd hm₀_pos hqf_dvd_m₀
    have hqf_lt_p : q ^ f < p := by omega
    have hpow_le : q ^ (f + 1) ≤ (q ^ f) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hq.pos (by omega)
    have hp2_le : p ^ 2 ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hsq_lt : (q ^ f) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hqf_lt_p (by omega)
    omega

/-! ### 2. Elementary Analytic Helpers -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := sum_union_le_of_nonneg (t a) (s.biUnion t) f hf
    linarith

/-- Elementary upper bound `∑_{j=1}^M 1/j ≤ log M + 1` for `M ≥ 1`. -/
lemma harmonic_sum_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
      have hinv := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hneg : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos),
            Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
        ring
      have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

/-- Telescoping bound `∑_{k=a}^b √k ≤ (2/3) ((b+1)√(b+1) - a√a)` via pure algebra. -/
lemma sum_sqrt_Icc_le (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, Real.sqrt (k : ℝ) ≤
      (2 : ℝ) / 3 * (((b + 1 : ℕ) : ℝ) * Real.sqrt ((b + 1 : ℕ) : ℝ) -
        (a : ℝ) * Real.sqrt (a : ℝ)) := by
  have hstep : ∀ k : ℕ, Real.sqrt (k : ℝ) ≤
      (2 : ℝ) / 3 * (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) -
        (k : ℝ) * Real.sqrt (k : ℝ)) := by
    intro k
    set x : ℝ := (k : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg k
    have hx1 : 0 ≤ x + 1 := by linarith
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsx1 : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg (x + 1)
    have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hsqx1 : Real.sqrt (x + 1) * Real.sqrt (x + 1) = x + 1 := Real.mul_self_sqrt hx1
    have hprod_sq : (Real.sqrt x * Real.sqrt (x + 1)) ^ 2 = x * (x + 1) := by
      calc (Real.sqrt x * Real.sqrt (x + 1)) ^ 2
          = (Real.sqrt x * Real.sqrt x) * (Real.sqrt (x + 1) * Real.sqrt (x + 1)) := by ring
        _ = x * (x + 1) := by rw [hsqx, hsqx1]
    have hprod : 3 * (x + 1) * (Real.sqrt x * Real.sqrt (x + 1)) ≤ 3 * x ^ 2 + 6 * x + 2 := by
      have h1 : (3 * (x + 1) * (Real.sqrt x * Real.sqrt (x + 1))) ^ 2 ≤
          (3 * x ^ 2 + 6 * x + 2) ^ 2 := by
        have : (3 * (x + 1) * (Real.sqrt x * Real.sqrt (x + 1))) ^ 2 =
            9 * (x + 1) ^ 2 * (Real.sqrt x * Real.sqrt (x + 1)) ^ 2 := by ring
        rw [this, hprod_sq]
        nlinarith
      nlinarith
    have hmain : 3 * Real.sqrt x * ((x + 1) * Real.sqrt (x + 1) + x * Real.sqrt x) ≤
        2 * ((x + 1) ^ 3 - x ^ 3) := by
      have : 3 * Real.sqrt x * ((x + 1) * Real.sqrt (x + 1) + x * Real.sqrt x) =
          3 * (x + 1) * (Real.sqrt x * Real.sqrt (x + 1)) + 3 * x * (Real.sqrt x * Real.sqrt x) := by
        ring
      rw [this, hsqx]
      nlinarith
    have hdiff : ((x + 1) * Real.sqrt (x + 1) - x * Real.sqrt x) *
        ((x + 1) * Real.sqrt (x + 1) + x * Real.sqrt x) = (x + 1) ^ 3 - x ^ 3 := by
      have : ((x + 1) * Real.sqrt (x + 1) - x * Real.sqrt x) *
          ((x + 1) * Real.sqrt (x + 1) + x * Real.sqrt x) =
          (x + 1) ^ 2 * (Real.sqrt (x + 1) * Real.sqrt (x + 1)) -
            x ^ 2 * (Real.sqrt x * Real.sqrt x) := by ring
      rw [this, hsqx, hsqx1]
      ring
    have hpos : 0 < (x + 1) * Real.sqrt (x + 1) + x * Real.sqrt x := by
      have : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
      nlinarith
    have hcast : ((k + 1 : ℕ) : ℝ) = x + 1 := by push_cast; rfl
    rw [hcast]
    nlinarith
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact hstep a
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hsm := hstep (m + 1)
    linarith

/-- Every prime `q ≥ 5` satisfies `q % 6 = 1 ∨ q % 6 = 5`. -/
lemma prime_ge_five_mod_six {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : ¬ 2 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    omega
  have h3 : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  omega

/-- Telescoping bound on `∑ 1/(6k+1)^2` over `k ∈ [k₀, k₁]`. -/
lemma sum_inv_sq_6k_add_1 (k₀ k₁ : ℕ) (hk₀ : 1 ≤ k₀) (hkk : k₀ ≤ k₁) :
    ∑ k ∈ Finset.Icc k₀ k₁, (1 : ℝ) / (((6 * k + 1 : ℕ) : ℝ) ^ 2) ≤
      (1 : ℝ) / (6 * (6 * (k₀ : ℝ) - 2)) - (1 : ℝ) / (6 * (6 * (k₁ : ℝ) + 4)) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / (((6 * k + 1 : ℕ) : ℝ) ^ 2) ≤
        (1 : ℝ) / (6 * (6 * (k : ℝ) - 2)) - (1 : ℝ) / (6 * (6 * (k : ℝ) + 4)) := by
    intro k hk
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h1 : (0 : ℝ) < 6 * (k : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < 6 * (k : ℝ) + 4 := by linarith
    have hdiff : (1 : ℝ) / (6 * (6 * (k : ℝ) - 2)) - (1 : ℝ) / (6 * (6 * (k : ℝ) + 4)) =
        1 / ((6 * (k : ℝ) - 2) * (6 * (k : ℝ) + 4)) := by
      field_simp
      ring
    rw [hdiff]
    apply one_div_le_one_div_of_le (mul_pos h1 h2)
    push_cast
    nlinarith
  induction k₁, hkk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact hstep k₀ hk₀
  | succ m hm ih =>
    have hIcc : Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hsm := hstep (m + 1) (by omega)
    have hcast : 6 * ((m + 1 : ℕ) : ℝ) - 2 = 6 * (m : ℝ) + 4 := by push_cast; ring
    rw [hcast] at hsm
    linarith

/-- Telescoping bound on `∑ 1/(6k+5)^2` over `k ∈ [k₀, k₁]`. -/
lemma sum_inv_sq_6k_add_5 (k₀ k₁ : ℕ) (hkk : k₀ ≤ k₁) :
    ∑ k ∈ Finset.Icc k₀ k₁, (1 : ℝ) / (((6 * k + 5 : ℕ) : ℝ) ^ 2) ≤
      (1 : ℝ) / (6 * (6 * (k₀ : ℝ) + 2)) - (1 : ℝ) / (6 * (6 * (k₁ : ℝ) + 8)) := by
  have hstep : ∀ k : ℕ,
      (1 : ℝ) / (((6 * k + 5 : ℕ) : ℝ) ^ 2) ≤
        (1 : ℝ) / (6 * (6 * (k : ℝ) + 2)) - (1 : ℝ) / (6 * (6 * (k : ℝ) + 8)) := by
    intro k
    have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (0 : ℝ) < 6 * (k : ℝ) + 2 := by linarith
    have h2 : (0 : ℝ) < 6 * (k : ℝ) + 8 := by linarith
    have hdiff : (1 : ℝ) / (6 * (6 * (k : ℝ) + 2)) - (1 : ℝ) / (6 * (6 * (k : ℝ) + 8)) =
        1 / ((6 * (k : ℝ) + 2) * (6 * (k : ℝ) + 8)) := by
      field_simp
      ring
    rw [hdiff]
    apply one_div_le_one_div_of_le (mul_pos h1 h2)
    push_cast
    nlinarith
  induction k₁, hkk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact hstep k₀
  | succ m hm ih =>
    have hIcc : Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hsm := hstep (m + 1)
    have hcast : 6 * ((m + 1 : ℕ) : ℝ) + 2 = 6 * (m : ℝ) + 8 := by push_cast; ring
    rw [hcast] at hsm
    linarith

/-- Lower bounds on `Real.log` of small primes derived from `Real.log_two_gt_d9`. -/
lemma log_prime_lower_bounds :
    (1.03 : ℝ) < Real.log 3 ∧ (1.55 : ℝ) < Real.log 5 ∧
    (1.84 : ℝ) < Real.log 7 ∧ (3.11 : ℝ) < Real.log 23 ∧
    (3.81 : ℝ) < Real.log 53 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    linarith
  · have h : (2 : ℝ) ^ (9 : ℕ) < (5 : ℝ) ^ (4 : ℕ) := by norm_num
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    linarith
  · have h : (2 : ℝ) ^ (8 : ℕ) < (7 : ℝ) ^ (3 : ℕ) := by norm_num
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    linarith
  · have h : (2 : ℝ) ^ (9 : ℕ) < (23 : ℝ) ^ (2 : ℕ) := by norm_num
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    linarith
  · have h : (2 : ℝ) ^ (11 : ℕ) < (53 : ℝ) ^ (2 : ℕ) := by norm_num
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    linarith

/-! ### 3. Analytic Upper Bound on Forbidden Prime-Power Loss `E_power(N)` -/

private lemma sum_inv_sq_primes_gt_cbrt {N : ℕ} (hN : 70000 ≤ N) :
    ∑ q ∈ ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime).filter (fun q => N < q ^ 3),
      (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set P_sq := ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime).filter (fun q => N < q ^ 3)
  set r3 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  set sN : ℝ := Real.sqrt (N : ℝ)
  set v : ℝ := (N : ℝ) ^ ((1 : ℝ) / 6)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hN_pos _
  have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos hN_pos _
  have hv6 : v ^ 6 = (N : ℝ) := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hv2 : v ^ 2 = r3 := by
    dsimp [v, r3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hv3 : v ^ 3 = sN := by
    dsimp [v, sN]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hr3_cube : r3 ^ 3 = (N : ℝ) := by
    dsimp [r3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hsN_sq : sN ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
  have hv_ge : (6.4 : ℝ) ≤ v := by
    have h6 : (6.4 : ℝ) ^ 6 ≤ v ^ 6 := by
      have hN68720 : (68720 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 68720 ≤ N)
      rw [hv6]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (le_of_lt hv_pos) h6
  have hr3_ge : (40.96 : ℝ) ≤ r3 := by rw [← hv2]; nlinarith
  set M := ⌊r3⌋₊
  have hM_le : (M : ℝ) ≤ r3 := Nat.floor_le (le_of_lt hr3_pos)
  have hr3_lt_M1 : r3 < (M : ℝ) + 1 := Nat.lt_floor_add_one r3
  have hM_ge : 40 ≤ M := Nat.le_floor (by norm_num; linarith)
  set k1lo := (M + 5) / 6
  set k5lo := (M + 1) / 6
  set khi := Nat.sqrt N / 6
  have hM_le_sqrt : M + 5 ≤ Nat.sqrt N := by
    have hr3_le_sN : r3 + 6 ≤ sN := by rw [← hv2, ← hv3]; nlinarith
    have hsN_lt : sN < (Nat.sqrt N : ℝ) + 1 := by
      have hlt : N < (Nat.sqrt N + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
      have hltR : sN ^ 2 < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
        rw [hsN_sq]; exact_mod_cast hlt
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hltR
    have : ((M + 5 : ℕ) : ℝ) < ((Nat.sqrt N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hltN : M + 5 < Nat.sqrt N + 1 := by exact_mod_cast this
    omega
  have hk1_ge : 1 ≤ k1lo := by omega
  have hk1_le : k1lo ≤ khi := Nat.div_le_div_right hM_le_sqrt
  have hk5_le : k5lo ≤ khi := Nat.div_le_div_right (by omega)
  set S1 : Finset ℕ := (Finset.Icc k1lo khi).image (fun k : ℕ => 6 * k + 1)
  set S5 : Finset ℕ := (Finset.Icc k5lo khi).image (fun k : ℕ => 6 * k + 5)
  have hsub_mod6 : P_sq ⊆ S1 ∪ S5 := by
    intro q hqS
    have hqP := (Finset.mem_filter.mp hqS).1
    have hN_lt_q3 : N < q ^ 3 := (Finset.mem_filter.mp hqS).2
    have hq := (Finset.mem_filter.mp hqP).2
    have hq_le : q ≤ Nat.sqrt N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).2
    have hq_gt_M : M < q := by
      have hq3_gt : r3 ^ 3 < (q : ℝ) ^ 3 := by rw [hr3_cube]; exact_mod_cast hN_lt_q3
      have hr3_lt_q : r3 < (q : ℝ) := lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg q) hq3_gt
      have : (M : ℝ) < (q : ℝ) := lt_of_le_of_lt hM_le hr3_lt_q
      exact_mod_cast this
    have hq5 : 5 ≤ q := by omega
    rw [Finset.mem_union]
    rcases prime_ge_five_mod_six hq hq5 with h1 | h5
    · left
      exact Finset.mem_image.mpr ⟨q / 6, Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hq_le⟩,
        by omega⟩
    · right
      exact Finset.mem_image.mpr ⟨q / 6, Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hq_le⟩,
        by omega⟩
  have h1_sum : ∑ q ∈ P_sq, (1 : ℝ) / ((q : ℝ) ^ 2) ≤
      (∑ k ∈ Finset.Icc k1lo khi, (1 : ℝ) / (((6 * k + 1 : ℕ) : ℝ) ^ 2)) +
      (∑ k ∈ Finset.Icc k5lo khi, (1 : ℝ) / (((6 * k + 5 : ℕ) : ℝ) ^ 2)) := by
    calc ∑ q ∈ P_sq, (1 : ℝ) / ((q : ℝ) ^ 2)
        ≤ ∑ q ∈ S1 ∪ S5, (1 : ℝ) / ((q : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_mod6 (fun _ _ _ => by positivity)
      _ ≤ (∑ q ∈ S1, (1 : ℝ) / ((q : ℝ) ^ 2)) + (∑ q ∈ S5, (1 : ℝ) / ((q : ℝ) ^ 2)) :=
          sum_union_le_of_nonneg S1 S5 _ (fun _ => by positivity)
      _ = (∑ k ∈ Finset.Icc k1lo khi, (1 : ℝ) / (((6 * k + 1 : ℕ) : ℝ) ^ 2)) +
          (∑ k ∈ Finset.Icc k5lo khi, (1 : ℝ) / (((6 * k + 5 : ℕ) : ℝ) ^ 2)) := by
          congr 1
          · exact Finset.sum_image (fun a _ b _ hab => by omega)
          · exact Finset.sum_image (fun a _ b _ hab => by omega)
  have ht1 := sum_inv_sq_6k_add_1 k1lo khi hk1_ge hk1_le
  have ht5 := sum_inv_sq_6k_add_5 k5lo khi hk5_le
  have hlo1 : r3 - 3 ≤ 6 * (k1lo : ℝ) - 2 := by
    have hMR : (M : ℝ) ≤ 6 * (k1lo : ℝ) := by exact_mod_cast (show M ≤ 6 * k1lo by omega)
    linarith
  have hlo5 : r3 - 3 ≤ 6 * (k5lo : ℝ) + 2 := by
    have hM4R : ((M - 4 : ℕ) : ℝ) ≤ ((6 * k5lo : ℕ) : ℝ) := by
      exact_mod_cast (show M - 4 ≤ 6 * k5lo by omega)
    rw [Nat.cast_sub (by omega)] at hM4R
    push_cast at hM4R
    linarith
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ sN := by
    have : (Nat.sqrt N : ℝ) ^ 2 ≤ sN ^ 2 := by rw [hsN_sq, sq]; exact_mod_cast Nat.sqrt_le N
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg (N : ℝ)) this
  have h6khi : 6 * (khi : ℝ) ≤ sN := by
    have h1R : 6 * (khi : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast Nat.mul_div_le (Nat.sqrt N) 6
    linarith
  have hcomb : ∑ q ∈ P_sq, (1 : ℝ) / ((q : ℝ) ^ 2) ≤
      1 / (3 * (r3 - 3)) - 1 / (3 * (sN + 8)) := by
    have hb1 : 1 / (6 * (6 * (k1lo : ℝ) - 2)) ≤ 1 / (6 * (r3 - 3)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hb5 : 1 / (6 * (6 * (k5lo : ℝ) + 2)) ≤ 1 / (6 * (r3 - 3)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hc1 : 1 / (6 * (sN + 8)) ≤ 1 / (6 * (6 * (khi : ℝ) + 4)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hc5 : 1 / (6 * (sN + 8)) ≤ 1 / (6 * (6 * (khi : ℝ) + 8)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsum_eq : 1 / (6 * (r3 - 3)) - 1 / (6 * (sN + 8)) +
        (1 / (6 * (r3 - 3)) - 1 / (6 * (sN + 8))) =
        1 / (3 * (r3 - 3)) - 1 / (3 * (sN + 8)) := by
      field_simp; ring
    linarith
  have hpoly : 3 * (sN + 8) ≤ r3 * (r3 - 3) := by
    rw [← hv2, ← hv3]
    nlinarith [sq_nonneg v]
  have hd1 : 0 < 3 * (r3 - 3) := by linarith
  have hd2 : 0 < 3 * (sN + 8) := by positivity
  have hd3 : 0 < 3 * r3 := by linarith
  have hfinal : 1 / (3 * (r3 - 3)) - 1 / (3 * (sN + 8)) ≤ 1 / (3 * r3) := by
    rw [div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
    nlinarith
  exact le_trans hcomb hfinal

private lemma sum_forbidden_hi_le {N : ℕ} (hN : 70000 ≤ N) :
    ∑ q ∈ ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime).filter (fun q => ¬ N < q ^ 3),
      ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ))
    ≤ (Real.log N / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set P_hi := ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime).filter (fun q => ¬ N < q ^ 3)
  set r3 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos hN_pos _
  have hr3_cube : r3 ^ 3 = (N : ℝ) := by
    dsimp [r3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hcard : (P_hi.card : ℝ) ≤ r3 := by
    have hsub_hi : P_hi ⊆ Finset.Icc 1 ⌊r3⌋₊ := by
      intro q hqH
      have hqP := (Finset.mem_filter.mp hqH).1
      have hq3_le : q ^ 3 ≤ N := not_lt.mp (Finset.mem_filter.mp hqH).2
      have hq3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).1
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
      have h3R : (q : ℝ) ^ 3 ≤ r3 ^ 3 := by rw [hr3_cube]; exact_mod_cast hq3_le
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (le_of_lt hr3_pos) h3R
    calc (P_hi.card : ℝ)
        ≤ ((Finset.Icc 1 ⌊r3⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_hi
      _ = (⌊r3⌋₊ : ℝ) := by simp
      _ ≤ r3 := Nat.floor_le (le_of_lt hr3_pos)
  have hterm : ∀ q ∈ P_hi,
      (Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ) ≤
      (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((3 : ℝ) / 4) := by
    intro q hqH
    have hqP := (Finset.mem_filter.mp hqH).1
    have hq := (Finset.mem_filter.mp hqP).2
    have hq3_le : q ^ 3 ≤ N := not_lt.mp (Finset.mem_filter.mp hqH).2
    have hf3 : 3 ≤ Nat.log q N := Nat.le_log_of_pow_le hq.one_lt hq3_le
    have hN_lt : N < q ^ (Nat.log q N + 1) := Nat.lt_pow_succ_log_self hq.one_lt N
    have hqf_gt : (N : ℝ) ^ ((3 : ℝ) / 4) < ((q ^ Nat.log q N : ℕ) : ℝ) := by
      have h4 : N ^ 3 < (q ^ Nat.log q N) ^ 4 := by
        calc N ^ 3 < (q ^ (Nat.log q N + 1)) ^ 3 := Nat.pow_lt_pow_left hN_lt (by omega)
          _ = q ^ ((Nat.log q N + 1) * 3) := by rw [← pow_mul]
          _ ≤ q ^ (Nat.log q N * 4) := Nat.pow_le_pow_right hq.pos (by omega)
          _ = (q ^ Nat.log q N) ^ 4 := by rw [pow_mul]
      have h4R : ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) <
          (((q ^ Nat.log q N : ℕ) : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
        norm_num
        exact_mod_cast h4
      exact lt_of_pow_lt_pow_left₀ 4 (Nat.cast_nonneg _) h4R
    have hM_le : ((N / q ^ Nat.log q N : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : ((N / q ^ Nat.log q N : ℕ) : ℝ) ≤ (N : ℝ) / ((q ^ Nat.log q N : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hq.pos _))]
        exact_mod_cast Nat.div_mul_le_self N (q ^ Nat.log q N)
      have h2 : (N : ℝ) / ((q ^ Nat.log q N : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (pow_pos hq.pos _))]
        have hprod : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 4)]
      exact le_trans h1 h2
    have hM_pos : (0 : ℝ) < ((N / q ^ Nat.log q N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.pow_log_le_self q (by omega)) (pow_pos hq.pos _))
    have hlog_le : Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / 4 := by
      have h1 := Real.log_le_log hM_pos hM_le
      have h2 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) = Real.log (N : ℝ) / 4 := by
        rw [Real.log_rpow hN_pos]; ring
      linarith
    have hnum_nonneg : 0 ≤ Real.log (N : ℝ) / 4 + 1 := by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    calc (Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ)
        ≤ (Real.log (N : ℝ) / 4 + 1) / ((q ^ Nat.log q N : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((3 : ℝ) / 4) :=
          div_le_div_of_nonneg_left hnum_nonneg (Real.rpow_pos_of_pos hN_pos _) (le_of_lt hqf_gt)
  calc ∑ q ∈ P_hi, ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ))
      ≤ ∑ _q ∈ P_hi, ((Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((3 : ℝ) / 4)) :=
        Finset.sum_le_sum hterm
    _ = (P_hi.card : ℝ) * ((Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((3 : ℝ) / 4)) := by simp
    _ ≤ r3 * ((Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((3 : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_right hcard
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        positivity
    _ = (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) := by
        have hpow : (N : ℝ) ^ ((5 : ℝ) / 12) * r3 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          dsimp [r3]; rw [← Real.rpow_add hN_pos]; norm_num
        have h512 : 0 < (N : ℝ) ^ ((5 : ℝ) / 12) := Real.rpow_pos_of_pos hN_pos _
        rw [← hpow]
        field_simp

open Classical in
/-- Upper bound on the reciprocal sum of integers in `[1, N]` divisible by a maximal odd
prime power `q ^ f ≤ N < q ^ (f + 1)` with `f ≥ 2`. -/
theorem sum_forbiddenPowSet_le (N y : ℕ) (hN : 70000 ≤ N) (_hy : y ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ q f, q.Prime ∧ 3 ≤ q ∧ q ≤ y ∧ 2 ≤ f ∧
      q ^ f ≤ N ∧ N < q ^ (f + 1) ∧ q ^ f ∣ n),
      (1 : ℝ) / n
    ≤ (Real.log N / 3 + 1) / (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) +
      (Real.log N / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set S_forb := (Finset.Icc 1 N).filter (fun n => ∃ q f, q.Prime ∧ 3 ≤ q ∧ q ≤ y ∧ 2 ≤ f ∧
    q ^ f ≤ N ∧ N < q ^ (f + 1) ∧ q ^ f ∣ n)
  set P_all := (Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime
  have hsub : S_forb ⊆ P_all.biUnion (fun q =>
      (Finset.Icc 1 (N / q ^ Nat.log q N)).image (fun j => q ^ Nat.log q N * j)) := by
    intro n hn
    rw [Finset.mem_biUnion]
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, q, f, hq, hq3, _, hf2, hqf_le, hN_lt, hdvd⟩
    have hf_eq : f = Nat.log q N := by
      have h1 : f ≤ Nat.log q N := Nat.le_log_of_pow_le hq.one_lt hqf_le
      have h2 : Nat.log q N < f + 1 := Nat.log_lt_of_lt_pow (by omega) hN_lt
      omega
    subst hf_eq
    have hq_le_sqrt : q ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc q * q = q ^ 2 := (sq q).symm
        _ ≤ q ^ Nat.log q N := Nat.pow_le_pow_right hq.pos hf2
        _ ≤ N := hqf_le
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hq_le_sqrt⟩, hq⟩, ?_⟩
    rw [Finset.mem_image]
    rcases hdvd with ⟨j, rfl⟩
    have hj_pos : 1 ≤ j := by
      have hn1 := (Finset.mem_Icc.mp hnIcc).1
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at hn1
      · exact hj
    have hj_le : j ≤ N / q ^ Nat.log q N := by
      rw [Nat.le_div_iff_mul_le (pow_pos hq.pos _), mul_comm]
      exact (Finset.mem_Icc.mp hnIcc).2
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩, rfl⟩
  set mult : ℕ → Finset ℕ := fun q =>
    (Finset.Icc 1 (N / q ^ Nat.log q N)).image (fun j => q ^ Nat.log q N * j)
  have h_union : ∑ n ∈ S_forb, (1 : ℝ) / n ≤
      ∑ q ∈ P_all,
        ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ)) := by
    have h1 : ∑ n ∈ S_forb, (1 : ℝ) / n ≤ ∑ n ∈ P_all.biUnion mult, (1 : ℝ) / n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ n ∈ P_all.biUnion mult, (1 : ℝ) / n ≤
        ∑ q ∈ P_all, ∑ n ∈ mult q, (1 : ℝ) / n :=
      sum_biUnion_le_of_nonneg P_all mult (fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
    have h3 : ∑ q ∈ P_all, ∑ n ∈ mult q, (1 : ℝ) / n ≤
        ∑ q ∈ P_all,
          ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hqP
      have hq := (Finset.mem_filter.mp hqP).2
      have hpow_pos : 0 < q ^ Nat.log q N := pow_pos hq.pos _
      have hpow_le : q ^ Nat.log q N ≤ N := Nat.pow_log_le_self q (by omega)
      have hM_pos : 1 ≤ N / q ^ Nat.log q N := Nat.div_pos hpow_le hpow_pos
      dsimp only [mult]
      rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hpow_pos hab)]
      have hfac : ∑ j ∈ Finset.Icc 1 (N / q ^ Nat.log q N),
          (1 : ℝ) / ((q ^ Nat.log q N * j : ℕ) : ℝ) =
          (∑ j ∈ Finset.Icc 1 (N / q ^ Nat.log q N), (1 : ℝ) / (j : ℝ)) /
            ((q ^ Nat.log q N : ℕ) : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        push_cast; ring
      rw [hfac]
      exact div_le_div_of_nonneg_right (harmonic_sum_le_log_add_one _ hM_pos) (by positivity)
    exact le_trans (le_trans h1 h2) h3
  have hsplit : ∑ q ∈ P_all,
      ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ)) =
      (∑ q ∈ P_all.filter (fun q => N < q ^ 3),
        ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ))) +
      (∑ q ∈ P_all.filter (fun q => ¬ N < q ^ 3),
        ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not P_all (fun q => N < q ^ 3) _).symm
  set r3 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos hN_pos _
  have hr3_cube : r3 ^ 3 = (N : ℝ) := by
    dsimp [r3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have h_sq : ∑ q ∈ P_all.filter (fun q => N < q ^ 3),
      ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ))
      ≤ (Real.log N / 3 + 1) / (3 * r3) := by
    have hterm : ∑ q ∈ P_all.filter (fun q => N < q ^ 3),
        ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ)) ≤
        (Real.log N / 3 + 1) *
          ∑ q ∈ P_all.filter (fun q => N < q ^ 3), (1 : ℝ) / ((q : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hqS
      have hqP := (Finset.mem_filter.mp hqS).1
      have hN_lt_q3 : N < q ^ 3 := (Finset.mem_filter.mp hqS).2
      have hq := (Finset.mem_filter.mp hqP).2
      have hq_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).2
      have hq2_le : q ^ 2 ≤ N := by rw [sq]; exact Nat.le_sqrt.mp hq_le
      have hlog_eq : Nat.log q N = 2 := by
        have h1 : 2 ≤ Nat.log q N := Nat.le_log_of_pow_le hq.one_lt hq2_le
        have h2 : Nat.log q N < 3 := Nat.log_lt_of_lt_pow (by omega) hN_lt_q3
        omega
      rw [hlog_eq]
      have hq3_gt : r3 ^ 3 < (q : ℝ) ^ 3 := by rw [hr3_cube]; exact_mod_cast hN_lt_q3
      have hr3_lt_q : r3 < (q : ℝ) := lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg q) hq3_gt
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
      have hdiv_le : ((N / q ^ 2 : ℕ) : ℝ) ≤ r3 := by
        have h1 : ((N / q ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N (q ^ 2)
        have h2 : (N : ℝ) / (q : ℝ) ^ 2 ≤ r3 := by
          rw [div_le_iff₀ (by positivity)]
          calc (N : ℝ) = r3 ^ 3 := hr3_cube.symm
            _ = r3 * r3 ^ 2 := by ring
            _ ≤ r3 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hr3_pos)
        exact le_trans h1 h2
      have hM_pos : (0 : ℝ) < ((N / q ^ 2 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos hq2_le (pow_pos hq.pos 2))
      have hlog_le : Real.log ((N / q ^ 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / 3 := by
        have h1 := Real.log_le_log hM_pos hdiv_le
        have h2 : Real.log r3 = Real.log (N : ℝ) / 3 := by
          dsimp [r3]; rw [Real.log_rpow hN_pos]; ring
        linarith
      have hpow_cast : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; rfl
      rw [hpow_cast]
      have : (Real.log ((N / q ^ 2 : ℕ) : ℝ) + 1) / (q : ℝ) ^ 2 ≤
          (Real.log (N : ℝ) / 3 + 1) / (q : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show (Real.log (N : ℝ) / 3 + 1) * (1 / (q : ℝ) ^ 2) =
        (Real.log (N : ℝ) / 3 + 1) / (q : ℝ) ^ 2 by ring]
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) / 3 + 1 := by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    calc ∑ q ∈ P_all.filter (fun q => N < q ^ 3),
          ((Real.log ((N / q ^ Nat.log q N : ℕ) : ℝ) + 1) / ((q ^ Nat.log q N : ℕ) : ℝ))
        ≤ (Real.log (N : ℝ) / 3 + 1) *
            ∑ q ∈ P_all.filter (fun q => N < q ^ 3), (1 : ℝ) / ((q : ℝ) ^ 2) := hterm
      _ ≤ (Real.log (N : ℝ) / 3 + 1) * (1 / (3 * r3)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_primes_gt_cbrt hN) hlog_nonneg
      _ = (Real.log (N : ℝ) / 3 + 1) / (3 * r3) := by ring
  have h_hi := sum_forbidden_hi_le hN
  linarith

/-! ### 4. Analytic Upper Bound on Small-Prime Reservoir Sum `R_small(N)` -/

/-- Lower bound `N < 2 * (p^e * 2^(smallShift N p e) * (p - 1))` in pure `ℕ`. -/
private lemma smallShift_lower_bound {N p e : ℕ} (hp3 : 3 ≤ p) (hpe : p ^ (e + 1) ≤ N) :
    N < 2 * (p ^ e * 2 ^ smallShift N p e * (p - 1)) := by
  have hpe_pos : 0 < p ^ e := pow_pos (by omega) e
  have hM : p ≤ N / p ^ e := by
    rw [Nat.le_div_iff_mul_le hpe_pos]
    calc p * p ^ e = p ^ (e + 1) := by rw [pow_succ']
      _ ≤ N := hpe
  have hlt_log : (N / p ^ e) / (p - 1) < 2 ^ (smallShift N p e + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) _
  have hge_div : (N / p ^ e) / (p - 1) + 1 ≤ 2 ^ (smallShift N p e + 1) := by omega
  have h1 : N / p ^ e < 2 ^ (smallShift N p e + 1) * (p - 1) := by
    calc N / p ^ e
        < ((N / p ^ e) / (p - 1) + 1) * (p - 1) := by
          have hdm := Nat.div_add_mod (N / p ^ e) (p - 1)
          have hmod := Nat.mod_lt (N / p ^ e) (show 0 < p - 1 by omega)
          nlinarith
      _ ≤ 2 ^ (smallShift N p e + 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) hge_div
  have h2 : N / p ^ e + 1 ≤ 2 ^ (smallShift N p e + 1) * (p - 1) := by omega
  have h3 : N < p ^ e * (N / p ^ e + 1) := by
    have hdm := Nat.div_add_mod N (p ^ e)
    have hmod := Nat.mod_lt N hpe_pos
    nlinarith
  calc N < p ^ e * (N / p ^ e + 1) := h3
    _ ≤ p ^ e * (2 ^ (smallShift N p e + 1) * (p - 1)) := Nat.mul_le_mul_left _ h2
    _ = 2 * (p ^ e * 2 ^ smallShift N p e * (p - 1)) := by rw [pow_succ']; ring

/-- General per-`(p, e)` bound in terms of `C_p = (p - 1) * ∑_{m₀ = p - K}^{p - 1} 1 / m₀`. -/
private lemma smallRes_sum_le_general {N p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpe : p ^ (e + 1) ≤ N) :
    ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
      (2 : ℝ) / (N : ℝ) *
        (((p - 1 : ℕ) : ℝ) * ∑ m₀ ∈ Finset.Icc (p - smallK p) (p - 1), (1 : ℝ) / (m₀ : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos hp.pos _) hpe)
  have h2_pos : 0 < 2 ^ smallShift N p e := pow_pos (by omega) _
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_gt : (N : ℝ) < 2 * (((p ^ e : ℕ) : ℝ) * ((2 ^ smallShift N p e : ℕ) : ℝ) *
      ((p - 1 : ℕ) : ℝ)) := by
    exact_mod_cast smallShift_lower_bound hp3 hpe
  rw [smallRes, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left h2_pos hab)]
  have hfac : ∑ m₀ ∈ Finset.Icc (p - smallK p) (p - 1),
      (1 : ℝ) / ((p ^ e * (2 ^ smallShift N p e * m₀) : ℕ) : ℝ) =
      (1 : ℝ) / (((p ^ e : ℕ) : ℝ) * ((2 ^ smallShift N p e : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) *
        (((p - 1 : ℕ) : ℝ) * ∑ m₀ ∈ Finset.Icc (p - smallK p) (p - 1), (1 : ℝ) / (m₀ : ℝ)) := by
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m₀ _
    push_cast
    field_simp
  rw [hfac]
  have hinv_le : (1 : ℝ) / (((p ^ e : ℕ) : ℝ) * ((2 ^ smallShift N p e : ℕ) : ℝ) *
      ((p - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    linarith
  exact mul_le_mul_of_nonneg_right hinv_le (by positivity)

/-- Coarse per-`(p, e)` bound `≤ (2 / N) * (smallK p * (p - 1) / (p - smallK p))`. -/
private lemma smallRes_sum_le_coarse {N p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpe : p ^ (e + 1) ≤ N) :
    ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
      (2 : ℝ) / (N : ℝ) *
        (((smallK p : ℝ) * ((p - 1 : ℕ) : ℝ)) / ((p - smallK p : ℕ) : ℝ)) := by
  have hKb := smallK_bounds hp hp3
  have hpK_pos : (0 : ℝ) < ((p - smallK p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ m₀ ∈ Finset.Icc (p - smallK p) (p - 1), (1 : ℝ) / (m₀ : ℝ) ≤
      (smallK p : ℝ) / ((p - smallK p : ℕ) : ℝ) := by
    calc ∑ m₀ ∈ Finset.Icc (p - smallK p) (p - 1), (1 : ℝ) / (m₀ : ℝ)
        ≤ ∑ _m₀ ∈ Finset.Icc (p - smallK p) (p - 1), (1 : ℝ) / ((p - smallK p : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro m₀ hm₀
          exact one_div_le_one_div_of_le hpK_pos (Nat.cast_le.mpr (Finset.mem_Icc.mp hm₀).1)
      _ = ((Finset.Icc (p - smallK p) (p - 1)).card : ℝ) *
            ((1 : ℝ) / ((p - smallK p : ℕ) : ℝ)) := by simp
      _ = (smallK p : ℝ) / ((p - smallK p : ℕ) : ℝ) := by
          have hcard : (Finset.Icc (p - smallK p) (p - 1)).card = smallK p := by
            rw [Nat.card_Icc]; omega
          rw [hcard]; ring
  calc ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
      ≤ (2 : ℝ) / (N : ℝ) *
          (((p - 1 : ℕ) : ℝ) * ∑ m₀ ∈ Finset.Icc (p - smallK p) (p - 1), (1 : ℝ) / (m₀ : ℝ)) :=
        smallRes_sum_le_general hp hp3 hpe
    _ ≤ (2 : ℝ) / (N : ℝ) * (((p - 1 : ℕ) : ℝ) * ((smallK p : ℝ) / ((p - smallK p : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)) (by positivity)
    _ = (2 : ℝ) / (N : ℝ) * (((smallK p : ℝ) * ((p - 1 : ℕ) : ℝ)) / ((p - smallK p : ℕ) : ℝ)) := by
        ring

/-- For every prime `p ≥ 53`, the reservoir factor satisfies `K * (p - 1) / (p - K) ≤ 3 * √p`. -/
private lemma smallK_factor_le_three_sqrt {p : ℕ} (hp : p.Prime) (hp53 : 53 ≤ p) :
    ((smallK p : ℝ) * ((p - 1 : ℕ) : ℝ)) / ((p - smallK p : ℕ) : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by omega
  have hK_eq : smallK p = Nat.sqrt (4 * p - 4) + 1 := by
    simp [smallK, show p ≠ 3 by omega, show p ≠ 5 by omega]
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hs_ge : (7.28 : ℝ) ≤ s := by
    have : (7.28 : ℝ) ^ 2 ≤ s ^ 2 := by
      have hp53R : (53 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp53
      rw [hs_sq]; linarith
    nlinarith
  have hK_le : (smallK p : ℝ) ≤ 2 * s + 1 := by
    rw [hK_eq]
    have hsq_nat : (Nat.sqrt (4 * p - 4) : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by
      have h1 : (Nat.sqrt (4 * p - 4)) ^ 2 ≤ 4 * p - 4 := by
        rw [sq]; exact Nat.sqrt_le (4 * p - 4)
      have h1R : ((Nat.sqrt (4 * p - 4) : ℝ)) ^ 2 ≤ ((4 * p - 4 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at h1R
      push_cast at h1R
      nlinarith [hs_sq]
    have hsq_le : (Nat.sqrt (4 * p - 4) : ℝ) ≤ 2 * s :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq_nat
    push_cast
    linarith
  have hKb := (smallK_bounds hp hp3).1.2
  have hpK_pos : (0 : ℝ) < ((p - smallK p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpK_cast : ((p - smallK p : ℕ) : ℝ) = (p : ℝ) - (smallK p : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [div_le_iff₀ hpK_pos, hpK_cast, hp1_cast]
  have hK_nonneg : 0 ≤ (smallK p : ℝ) := Nat.cast_nonneg _
  have hmain : (2 * s + 1) * (s ^ 2 - 1) ≤ 3 * s * (s ^ 2 - (2 * s + 1)) := by nlinarith
  have h1 : (smallK p : ℝ) * (s ^ 2 - 1) ≤ (2 * s + 1) * (s ^ 2 - 1) := by nlinarith
  have h2 : 3 * s * (s ^ 2 - (2 * s + 1)) ≤ 3 * s * (s ^ 2 - (smallK p : ℝ)) := by nlinarith
  rw [← hs_sq]
  linarith

/-- Sum of `√p` over primes `53 ≤ p ≤ B` via `p % 6 ∈ {1, 5}` and `sum_sqrt_Icc_le`. -/
private lemma sum_sqrt_primes_ge_53 (B : ℕ) (hB : 53 ≤ B) :
    ∑ p ∈ (Finset.Icc 53 B).filter Nat.Prime, Real.sqrt (p : ℝ) ≤
      (4 : ℝ) / 3 * Real.sqrt 6 *
        (((B / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((B / 6 + 2 : ℕ) : ℝ) - 27) := by
  set M := B / 6
  have hM8 : 8 ≤ M := by omega
  set S1 : Finset ℕ := (Finset.Icc 8 M).image (fun k : ℕ => 6 * k + 1)
  set S5 : Finset ℕ := (Finset.Icc 8 M).image (fun k : ℕ => 6 * k + 5)
  have hsub : (Finset.Icc 53 B).filter Nat.Prime ⊆ S1 ∪ S5 := by
    intro p hp
    have hpIcc := (Finset.mem_filter.mp hp).1
    have hpPrime := (Finset.mem_filter.mp hp).2
    have hp53 := (Finset.mem_Icc.mp hpIcc).1
    have hpB := (Finset.mem_Icc.mp hpIcc).2
    rw [Finset.mem_union]
    rcases prime_ge_five_mod_six hpPrime (by omega) with h1 | h5
    · left
      exact Finset.mem_image.mpr ⟨p / 6, Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hpB⟩,
        by omega⟩
    · right
      exact Finset.mem_image.mpr ⟨p / 6, Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hpB⟩,
        by omega⟩
  have h1 : ∑ p ∈ (Finset.Icc 53 B).filter Nat.Prime, Real.sqrt (p : ℝ) ≤
      (∑ k ∈ Finset.Icc 8 M, Real.sqrt ((6 * k + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.Icc 8 M, Real.sqrt ((6 * k + 5 : ℕ) : ℝ)) := by
    calc ∑ p ∈ (Finset.Icc 53 B).filter Nat.Prime, Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ S1 ∪ S5, Real.sqrt (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
      _ ≤ (∑ p ∈ S1, Real.sqrt (p : ℝ)) + (∑ p ∈ S5, Real.sqrt (p : ℝ)) :=
          sum_union_le_of_nonneg S1 S5 _ (fun _ => Real.sqrt_nonneg _)
      _ = (∑ k ∈ Finset.Icc 8 M, Real.sqrt ((6 * k + 1 : ℕ) : ℝ)) +
          (∑ k ∈ Finset.Icc 8 M, Real.sqrt ((6 * k + 5 : ℕ) : ℝ)) := by
          congr 1
          · exact Finset.sum_image (fun a _ b _ hab => by omega)
          · exact Finset.sum_image (fun a _ b _ hab => by omega)
  have hbound1 : ∑ k ∈ Finset.Icc 8 M, Real.sqrt ((6 * k + 1 : ℕ) : ℝ) ≤
      Real.sqrt 6 * ∑ j ∈ Finset.Icc 9 (M + 1), Real.sqrt (j : ℝ) := by
    have hshift : ∑ j ∈ Finset.Icc 9 (M + 1), Real.sqrt (j : ℝ) =
        ∑ k ∈ Finset.Icc 8 M, Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      apply Finset.sum_bij (fun j _ => j - 1)
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    rw [hshift, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    apply Real.sqrt_le_sqrt
    push_cast; linarith
  have hbound5 : ∑ k ∈ Finset.Icc 8 M, Real.sqrt ((6 * k + 5 : ℕ) : ℝ) ≤
      Real.sqrt 6 * ∑ j ∈ Finset.Icc 9 (M + 1), Real.sqrt (j : ℝ) := by
    have hshift : ∑ j ∈ Finset.Icc 9 (M + 1), Real.sqrt (j : ℝ) =
        ∑ k ∈ Finset.Icc 8 M, Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      apply Finset.sum_bij (fun j _ => j - 1)
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    rw [hshift, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    apply Real.sqrt_le_sqrt
    push_cast; linarith
  have ht := sum_sqrt_Icc_le 9 (M + 1) (by omega)
  have h9 : ((9 : ℕ) : ℝ) * Real.sqrt ((9 : ℕ) : ℝ) = 27 := by
    have : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast; linarith
  rw [h9] at ht
  have hs6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  nlinarith

/-- Elementary algebraic upper bound `(x + 2) * √(x + 2) - 27 ≤ (5/4) * x * √x` for all `x ≥ 0`. -/
private lemma shift_pow32_sub_27_le (x : ℝ) (hx : 0 ≤ x) :
    (x + 2) * Real.sqrt (x + 2) - 27 ≤ (5 : ℝ) / 4 * (x * Real.sqrt x) := by
  have hx2 : 0 ≤ x + 2 := by linarith
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsx2 : 0 ≤ Real.sqrt (x + 2) := Real.sqrt_nonneg (x + 2)
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have hsqx2 : Real.sqrt (x + 2) * Real.sqrt (x + 2) = x + 2 := Real.mul_self_sqrt hx2
  by_cases h7 : x ≤ 7
  · have hcube : ((x + 2) * Real.sqrt (x + 2)) ^ 2 ≤ 27 ^ 2 := by
      have : ((x + 2) * Real.sqrt (x + 2)) ^ 2 = (x + 2) ^ 2 * (Real.sqrt (x + 2) * Real.sqrt (x + 2)) := by ring
      rw [this, hsqx2]
      nlinarith
    have hle : (x + 2) * Real.sqrt (x + 2) ≤ 27 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hcube
    have hnn : 0 ≤ x * Real.sqrt x := mul_nonneg hx hsx
    linarith
  · push Not at h7
    by_cases h15 : x ≤ 15
    · have hsx_ge : (2.6 : ℝ) ≤ Real.sqrt x := by
        have : (2.6 : ℝ) ^ 2 ≤ Real.sqrt x * Real.sqrt x := by rw [hsqx]; norm_num; linarith
        nlinarith
      have hlin : (x + 2) * Real.sqrt (x + 2) ≤ 3.25 * x + 27 := by
        have hsq : ((x + 2) * Real.sqrt (x + 2)) ^ 2 ≤ (3.25 * x + 27) ^ 2 := by
          have : ((x + 2) * Real.sqrt (x + 2)) ^ 2 =
              (x + 2) ^ 2 * (Real.sqrt (x + 2) * Real.sqrt (x + 2)) := by ring
          rw [this, hsqx2]
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith) hsq
      nlinarith
    · push Not at h15
      have hsq : ((x + 2) * Real.sqrt (x + 2)) ^ 2 ≤ ((5 : ℝ) / 4 * (x * Real.sqrt x)) ^ 2 := by
        have hL : ((x + 2) * Real.sqrt (x + 2)) ^ 2 =
            (x + 2) ^ 2 * (Real.sqrt (x + 2) * Real.sqrt (x + 2)) := by ring
        have hR : ((5 : ℝ) / 4 * (x * Real.sqrt x)) ^ 2 =
            (25 : ℝ) / 16 * x ^ 2 * (Real.sqrt x * Real.sqrt x) := by ring
        rw [hL, hR, hsqx, hsqx2]
        nlinarith
      have hle : (x + 2) * Real.sqrt (x + 2) ≤ (5 : ℝ) / 4 * (x * Real.sqrt x) :=
        le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      linarith

/-- Bound on the `p ≤ 52` contribution to `R_small(N)`. -/
private lemma sum_smallPrimeRes_le_small {N : ℕ} (hN : 70000 ≤ N) :
    ∑ p ∈ ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime).filter (fun p => p ≤ 52),
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
    ≤ 205 * Real.log (N : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogs := log_prime_lower_bounds
  -- Helper: number of e ∈ Icc 1 (Nat.log 2 N) with p^(e+1) ≤ N is ≤ log(N) / log(p).
  have hcard_e : ∀ p : ℕ, 3 ≤ p →
      (((Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)).card : ℝ) ≤
        Real.log (N : ℝ) / Real.log (p : ℝ) := by
    intro p hp3
    set E := (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)
    have hsubE : E ⊆ Finset.Icc 1 (Nat.log p N) := by
      intro e he
      have he1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hpe := (Finset.mem_filter.mp he).2
      have hpe' : p ^ e ≤ N := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpe
      exact Finset.mem_Icc.mpr ⟨he1, Nat.le_log_of_pow_le (by omega) hpe'⟩
    have h1 : E.card ≤ Nat.log p N := by
      calc E.card ≤ (Finset.Icc 1 (Nat.log p N)).card := Finset.card_le_card hsubE
        _ = Nat.log p N := by simp
    have hpow : ((p : ℝ)) ^ (Nat.log p N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have h2 : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (pow_pos (by positivity) _) hpow
      rw [Real.log_pow] at this
      exact this
    calc (E.card : ℝ) ≤ (Nat.log p N : ℝ) := by exact_mod_cast h1
      _ ≤ Real.log (N : ℝ) / Real.log (p : ℝ) := (le_div_iff₀ hlogp_pos).mpr h2
  -- Partition the primes ≤ 52 into {3}, {5}, [7, 19], and [23, 52].
  set P_sm := ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime).filter (fun p => p ≤ 52)
  have hsub_Psm : P_sm ⊆ (Finset.Icc 3 52).filter Nat.Prime := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2.1).1, h1.2⟩, h2.2⟩
  -- For every prime p ∈ (Icc 3 52).filter Nat.Prime, bound its inner sum directly.
  have hle_full : ∑ p ∈ P_sm,
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 3 52).filter Nat.Prime,
        ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
          ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Psm (fun _ _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by positivity)))
  -- Enumerate (Icc 3 52).filter Nat.Prime explicitly via `decide`!
  have hlist : (Finset.Icc 3 52).filter Nat.Prime =
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} := by decide
  rw [hlist] at hle_full
  -- Bound each prime p individually using exact Cp for p=3, 5 and coarse bound for p ≥ 7.
  have hp_bound : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ C : ℝ, 0 ≤ C →
      (∀ e, p ^ (e + 1) ≤ N →
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤ (2 : ℝ) / (N : ℝ) * C) →
      ∀ L : ℝ, 0 < L → L ≤ Real.log (p : ℝ) →
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
      ≤ (2 * C / L) * (Real.log (N : ℝ) / (N : ℝ)) := by
    intro p _ hp3 C hC hper L hL hLp
    set E := (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)
    calc ∑ e ∈ E, ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
        ≤ ∑ _e ∈ E, ((2 : ℝ) / (N : ℝ) * C) :=
          Finset.sum_le_sum (fun e he => hper e (Finset.mem_filter.mp he).2)
      _ = (E.card : ℝ) * ((2 : ℝ) / (N : ℝ) * C) := by simp
      _ ≤ (Real.log (N : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) / (N : ℝ) * C) :=
          mul_le_mul_of_nonneg_right (hcard_e p hp3) (by positivity)
      _ ≤ (Real.log (N : ℝ) / L) * ((2 : ℝ) / (N : ℝ) * C) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left hlogN_nonneg hL hLp
      _ = (2 * C / L) * (Real.log (N : ℝ) / (N : ℝ)) := by ring
  have h3 : ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => 3 ^ (e + 1) ≤ N),
      ∑ m ∈ smallRes N 3 e, (1 : ℝ) / ((3 ^ e * m : ℕ) : ℝ) ≤
      (2 * 3 / 1.03) * (Real.log (N : ℝ) / (N : ℝ)) := by
    apply hp_bound 3 (by decide) (by omega) 3 (by norm_num) _ 1.03 (by norm_num) (le_of_lt hlogs.1)
    intro e hpe
    have h := smallRes_sum_le_general (by decide : Nat.Prime 3) (by omega) hpe
    have hval : ((3 - 1 : ℕ) : ℝ) * ∑ m₀ ∈ Finset.Icc (3 - smallK 3) (3 - 1), (1 : ℝ) / (m₀ : ℝ) = 3 := by
      have hIcc : Finset.Icc (3 - smallK 3) (3 - 1) = {1, 2} := by decide
      rw [hIcc]; norm_num
    rw [hval] at h; exact h
  have h5 : ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => 5 ^ (e + 1) ≤ N),
      ∑ m ∈ smallRes N 5 e, (1 : ℝ) / ((5 ^ e * m : ℕ) : ℝ) ≤
      (2 * 8.5 / 1.55) * (Real.log (N : ℝ) / (N : ℝ)) := by
    apply hp_bound 5 (by decide) (by omega) 8.5 (by norm_num) _ 1.55 (by norm_num) (le_of_lt hlogs.2.1)
    intro e hpe
    have h := smallRes_sum_le_general (by decide : Nat.Prime 5) (by omega) hpe
    have hval : ((5 - 1 : ℕ) : ℝ) * ∑ m₀ ∈ Finset.Icc (5 - smallK 5) (5 - 1), (1 : ℝ) / (m₀ : ℝ) ≤ 8.5 := by
      have hIcc : Finset.Icc (5 - smallK 5) (5 - 1) = {1, 2, 3, 4} := by decide
      rw [hIcc]; norm_num
    exact le_trans h (mul_le_mul_of_nonneg_left hval (by positivity))
  have hmid : ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ C : ℝ, 0 ≤ C →
      (((smallK p : ℝ) * ((p - 1 : ℕ) : ℝ)) / ((p - smallK p : ℕ) : ℝ) ≤ C) →
      ∀ L : ℝ, 0 < L → L ≤ Real.log (p : ℝ) →
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
      (2 * C / L) * (Real.log (N : ℝ) / (N : ℝ)) := by
    intro p hp hp7 C hC hub L hL hLp
    apply hp_bound p hp (by omega) C hC _ L hL hLp
    intro e hpe
    exact le_trans (smallRes_sum_le_coarse hp (by omega) hpe)
      (mul_le_mul_of_nonneg_left hub (by positivity))
  have h7_le : ∀ p : ℕ, 7 ≤ p → (1.84 : ℝ) ≤ Real.log (p : ℝ) := fun p hp7 =>
    le_trans (le_of_lt hlogs.2.2.1) (Real.log_le_log (by norm_num) (by exact_mod_cast hp7))
  have h23_le : ∀ p : ℕ, 23 ≤ p → (3.11 : ℝ) ≤ Real.log (p : ℝ) := fun p hp23 =>
    le_trans (le_of_lt hlogs.2.2.2.1) (Real.log_le_log (by norm_num) (by exact_mod_cast hp23))
  have h7 := hmid 7 (by decide) (by omega) 18 (by norm_num) (by norm_num [smallK]) 1.84 (by norm_num) (h7_le 7 (by omega))
  have h11 := hmid 11 (by decide) (by omega) 18 (by norm_num) (by norm_num [smallK]) 1.84 (by norm_num) (h7_le 11 (by omega))
  have h13 := hmid 13 (by decide) (by omega) 18 (by norm_num) (by norm_num [smallK]) 1.84 (by norm_num) (h7_le 13 (by omega))
  have h17 := hmid 17 (by decide) (by omega) 18 (by norm_num) (by norm_num [smallK]) 1.84 (by norm_num) (h7_le 17 (by omega))
  have h19 := hmid 19 (by decide) (by omega) 18 (by norm_num) (by norm_num [smallK]) 1.84 (by norm_num) (h7_le 19 (by omega))
  have h23 := hmid 23 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 23 (by omega))
  have h29 := hmid 29 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 29 (by omega))
  have h31 := hmid 31 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 31 (by omega))
  have h37 := hmid 37 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 37 (by omega))
  have h41 := hmid 41 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 41 (by omega))
  have h43 := hmid 43 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 43 (by omega))
  have h47 := hmid 47 (by decide) (by omega) 20 (by norm_num) (by norm_num [smallK]) 3.11 (by norm_num) (h23_le 47 (by omega))
  have hsum_14 : ∑ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ),
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
      ≤ 205 * Real.log (N : ℝ) / (N : ℝ) := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hfrac : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := by positivity
    have hcoeff : (2 * 3 / 1.03 + 2 * 8.5 / 1.55 + 5 * (2 * 18 / 1.84) + 7 * (2 * 20 / 3.11) : ℝ) ≤ 205 := by
      norm_num
    have hmul : (2 * 3 / 1.03 + 2 * 8.5 / 1.55 + 5 * (2 * 18 / 1.84) + 7 * (2 * 20 / 3.11)) *
        (Real.log (N : ℝ) / (N : ℝ)) ≤ 205 * Real.log (N : ℝ) / (N : ℝ) := by
      have : 205 * Real.log (N : ℝ) / (N : ℝ) = 205 * (Real.log (N : ℝ) / (N : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcoeff hfrac
    linarith
  exact le_trans hle_full hsum_14

/-- Elementary log upper bound `log N ≤ 2 * √(N^{1/4}) + 3.1` for `N ≥ 1`. -/
private lemma log_le_two_sqrt_qroot {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 4)) + 3.1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
  have hu4 : u ^ 4 = (N : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_step := Real.log_le_sub_one_of_pos (div_pos hsu_pos (by norm_num : (0 : ℝ) < 4))
  have hpow8 : (Real.sqrt u) ^ (8 : ℕ) = (N : ℝ) := by
    calc (Real.sqrt u) ^ (8 : ℕ) = ((Real.sqrt u) ^ 2) ^ 4 := by ring
      _ = u ^ 4 := by rw [Real.sq_sqrt (le_of_lt hu_pos)]
      _ = (N : ℝ) := hu4
  have hlog8 : Real.log (N : ℝ) = 8 * Real.log (Real.sqrt u) := by
    rw [← hpow8, Real.log_pow]; push_cast; ring
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [Real.log_div (ne_of_gt hsu_pos) (by norm_num), hlog4] at hlog_step
  linarith

/-- Pure-real algebraic helper for `(x + 2)√(x + 2) - 27 ≤ c * x√x`. -/
private lemma shift_pow32_le_mul {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hcube : (x + 2) ^ 3 ≤ c ^ 2 * x ^ 3) :
    (x + 2) * Real.sqrt (x + 2) - 27 ≤ c * (x * Real.sqrt x) := by
  have hx2 : 0 ≤ x + 2 := by linarith
  have hsq : ((x + 2) * Real.sqrt (x + 2)) ^ 2 ≤ (c * (x * Real.sqrt x)) ^ 2 := by
    have hL : ((x + 2) * Real.sqrt (x + 2)) ^ 2 =
        (x + 2) ^ 2 * (Real.sqrt (x + 2) * Real.sqrt (x + 2)) := by ring
    have hR : (c * (x * Real.sqrt x)) ^ 2 =
        c ^ 2 * x ^ 2 * (Real.sqrt x * Real.sqrt x) := by ring
    rw [hL, hR, Real.mul_self_sqrt hx, Real.mul_self_sqrt hx2]
    linarith
  have hle : (x + 2) * Real.sqrt (x + 2) ≤ c * (x * Real.sqrt x) :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  linarith

/-- Split the `p ≥ 53` reservoir sum into the `e = 1` and `e ≥ 2` parts. -/
private lemma sum_smallPrimeRes_big_split {N : ℕ} (hN : 70000 ≤ N) :
    ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime,
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
      ((6 : ℝ) / (N : ℝ) * ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime,
          Real.sqrt (p : ℝ)) +
      (∑ p ∈ ((Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime).filter (fun p => p ^ 3 ≤ N),
        ∑ _e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
          ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))) := by
  set P_big := (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime
  have hper_p : ∀ p ∈ P_big,
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
      ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ)) +
      (if p ^ 3 ≤ N then
        ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
          ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))
       else 0) := by
    intro p hpB
    have hp53 : 53 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpB).1).1
    have hpPrime := (Finset.mem_filter.mp hpB).2
    have hterm_pe : ∀ e, p ^ (e + 1) ≤ N →
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
          (6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ) := by
      intro e hpe
      calc ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
          ≤ (2 : ℝ) / (N : ℝ) *
              (((smallK p : ℝ) * ((p - 1 : ℕ) : ℝ)) / ((p - smallK p : ℕ) : ℝ)) :=
            smallRes_sum_le_coarse hpPrime (by omega) hpe
        _ ≤ (2 : ℝ) / (N : ℝ) * (3 * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (smallK_factor_le_three_sqrt hpPrime hp53) (by positivity)
        _ = (6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ) := by ring
    set E := (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)
    have hE_split := (Finset.sum_filter_add_sum_filter_not E (fun e => e = 1)
      (fun e => ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ))).symm
    rw [hE_split]
    have hE1 : ∑ e ∈ E.filter (fun e => e = 1),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
        (6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ) := by
      by_cases h1 : 1 ∈ E
      · have heq : E.filter (fun e => e = 1) = {1} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h1, rfl⟩⟩
        rw [heq, Finset.sum_singleton]
        exact hterm_pe 1 (Finset.mem_filter.mp h1).2
      · have heq : E.filter (fun e => e = 1) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro ⟨he, he1⟩; subst he1; exact h1 he
        rw [heq, Finset.sum_empty]; positivity
    have hE2 : ∑ e ∈ E.filter (fun e => ¬ e = 1),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) ≤
        (if p ^ 3 ≤ N then
          ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
            ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))
         else 0) := by
      have hEq2 : E.filter (fun e => ¬ e = 1) =
          (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N) := by
        ext e; simp only [E, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hEq2]
      split_ifs with hp3N
      · exact Finset.sum_le_sum (fun e he => hterm_pe e (Finset.mem_filter.mp he).2)
      · have hempty : (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          intro ⟨⟨he2, _⟩, hpe⟩
          have : p ^ 3 ≤ p ^ (e + 1) := Nat.pow_le_pow_right hpPrime.pos (by omega)
          omega
        rw [hempty, Finset.sum_empty]
    linarith
  calc ∑ p ∈ P_big, _
      ≤ ∑ p ∈ P_big, (((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ)) +
          (if p ^ 3 ≤ N then
            ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
              ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))
           else 0)) := Finset.sum_le_sum hper_p
    _ = (∑ p ∈ P_big, ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))) +
        (∑ p ∈ P_big, if p ^ 3 ≤ N then
          ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
            ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))
         else 0) := Finset.sum_add_distrib
    _ = ((6 : ℝ) / (N : ℝ) * ∑ p ∈ P_big, Real.sqrt (p : ℝ)) +
        (∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
          ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
            ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_filter _ _).symm

/-- Bound on the `e = 1`, `p ≥ 53` term given a bound `(u^2/6 + 2)^{3/2} - 27 ≤ c (u^2/6)^{3/2}`. -/
private lemma sum_smallPrimeRes_e1_bound {N : ℕ} (hN : 70000 ≤ N) {c : ℝ}
    (hbound : (((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / 6 + 2) *
        Real.sqrt (((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / 6 + 2) - 27 ≤
      c * ((((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / 6) *
        Real.sqrt (((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / 6))) :
    (6 : ℝ) / (N : ℝ) *
      ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime, Real.sqrt (p : ℝ) ≤
      (8 * c / 6) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
  have hu4 : u ^ 4 = (N : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hu2 : u ^ 2 = Real.sqrt (N : ℝ) := by
    dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hsqrtN_ge : 53 ≤ Nat.sqrt N := by rw [Nat.le_sqrt]; omega
  have h_e1_raw : (6 : ℝ) / (N : ℝ) *
      ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime, Real.sqrt (p : ℝ) ≤
      (8 : ℝ) * Real.sqrt 6 / (N : ℝ) *
        (((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) - 27) := by
    have h := sum_sqrt_primes_ge_53 (Nat.sqrt N) hsqrtN_ge
    calc (6 : ℝ) / (N : ℝ) *
          ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime, Real.sqrt (p : ℝ)
        ≤ (6 : ℝ) / (N : ℝ) * ((4 : ℝ) / 3 * Real.sqrt 6 *
            (((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) - 27)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (8 : ℝ) * Real.sqrt 6 / (N : ℝ) *
            (((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) - 27) := by
          ring
  have hM1_le : ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) ≤ u ^ 2 / 6 + 2 := by
    have h1 : ((Nat.sqrt N / 6 : ℕ) : ℝ) ≤ (Nat.sqrt N : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
      exact_mod_cast Nat.div_mul_le_self (Nat.sqrt N) 6
    have h2 : (Nat.sqrt N : ℝ) ≤ u ^ 2 := by
      rw [hu2]
      have : (Nat.sqrt N : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hN_pos), sq]; exact_mod_cast Nat.sqrt_le N
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _) this
    push_cast
    linarith
  have hmono : ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) ≤
      (u ^ 2 / 6 + 2) * Real.sqrt (u ^ 2 / 6 + 2) :=
    mul_le_mul hM1_le (Real.sqrt_le_sqrt hM1_le) (Real.sqrt_nonneg _) (by positivity)
  have hbase_id : (u ^ 2 / 6) * Real.sqrt (u ^ 2 / 6) = u ^ 3 / (6 * Real.sqrt 6) := by
    rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq (le_of_lt hu_pos)]
    field_simp
  have h_id : (8 : ℝ) * Real.sqrt 6 / u ^ 4 * (c * (u ^ 2 / 6 * Real.sqrt (u ^ 2 / 6))) =
      (8 * c / 6) / u := by
    rw [hbase_id]; field_simp
  calc (6 : ℝ) / (N : ℝ) *
        ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime, Real.sqrt (p : ℝ)
      ≤ (8 : ℝ) * Real.sqrt 6 / (N : ℝ) *
          (((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.sqrt N / 6 + 2 : ℕ) : ℝ) - 27) := h_e1_raw
    _ ≤ (8 : ℝ) * Real.sqrt 6 / u ^ 4 * ((u ^ 2 / 6 + 2) * Real.sqrt (u ^ 2 / 6 + 2) - 27) := by
        rw [hu4]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ (8 : ℝ) * Real.sqrt 6 / u ^ 4 * (c * (u ^ 2 / 6 * Real.sqrt (u ^ 2 / 6))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (8 * c / 6) / u := h_id

/-- Bound on the `e ≥ 2`, `p ≥ 53` sum for `N ≥ 148877 = 53^3`. -/
private lemma sum_smallPrimeRes_e2_bound {N : ℕ} (hN : 148877 ≤ N) :
    ∑ p ∈ ((Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime).filter (fun p => p ^ 3 ≤ N),
      ∑ _e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ)) ≤
      (0.27 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  set r3 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
  have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos hN_pos _
  have hu4 : u ^ 4 = (N : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hr3_cube : r3 ^ 3 = (N : ℝ) := by
    dsimp [r3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hu_ge2 : (19.64 : ℝ) ≤ u := by
    have h4 : (19.64 : ℝ) ^ 4 ≤ u ^ 4 := by
      have hN148 : (148788 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 148788 ≤ N)
      rw [hu4]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (le_of_lt hu_pos) h4
  set P_big := (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime
  have hPbig3_sub : P_big.filter (fun p => p ^ 3 ≤ N) ⊆ (Finset.Icc 53 ⌊r3⌋₊).filter Nat.Prime := by
    intro p hp
    have hpB := (Finset.mem_filter.mp hp).1
    have hp3N := (Finset.mem_filter.mp hp).2
    have hp53 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpB).1).1
    have hpPrime := (Finset.mem_filter.mp hpB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp53, Nat.le_floor ?_⟩, hpPrime⟩
    have h3R : (p : ℝ) ^ 3 ≤ r3 ^ 3 := by rw [hr3_cube]; exact_mod_cast hp3N
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (le_of_lt hr3_pos) h3R
  have hlog53_gt : (3.81 : ℝ) < Real.log 53 := log_prime_lower_bounds.2.2.2.2
  have hcard_e2 : ∀ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
      (((Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)).card : ℝ) ≤
        Real.log (N : ℝ) / 3.81 := by
    intro p hp
    have hp53 : 53 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    set E2 := (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)
    have hsubE2 : E2 ⊆ Finset.Icc 1 (Nat.log 53 N) := by
      intro e he
      have he2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hpe := (Finset.mem_filter.mp he).2
      have h53e : 53 ^ e ≤ N :=
        le_trans (Nat.pow_le_pow_left hp53 e)
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpe)
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le (by omega) h53e⟩
    have h1 : E2.card ≤ Nat.log 53 N := by
      calc E2.card ≤ (Finset.Icc 1 (Nat.log 53 N)).card := Finset.card_le_card hsubE2
        _ = Nat.log 53 N := by simp
    have hpow : (53 : ℝ) ^ (Nat.log 53 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 53 (by omega)
    have h2 : (Nat.log 53 N : ℝ) * Real.log 53 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at this; exact this
    calc (E2.card : ℝ) ≤ (Nat.log 53 N : ℝ) := by exact_mod_cast h1
      _ ≤ Real.log (N : ℝ) / Real.log 53 := (le_div_iff₀ (by linarith)).mpr h2
      _ ≤ Real.log (N : ℝ) / 3.81 := div_le_div_of_nonneg_left hlogN_nn (by norm_num) (le_of_lt hlog53_gt)
  have hfloor53 : 53 ≤ ⌊r3⌋₊ := by
    apply Nat.le_floor
    have : (53 : ℝ) ^ 3 ≤ r3 ^ 3 := by rw [hr3_cube]; exact_mod_cast hN
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (le_of_lt hr3_pos) this
  have hM2_le : ((⌊r3⌋₊ / 6 + 2 : ℕ) : ℝ) ≤ r3 / 6 + 2 := by
    have h1 : ((⌊r3⌋₊ / 6 : ℕ) : ℝ) ≤ (⌊r3⌋₊ : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
      exact_mod_cast Nat.div_mul_le_self ⌊r3⌋₊ 6
    have h2 : (⌊r3⌋₊ : ℝ) ≤ r3 := Nat.floor_le (le_of_lt hr3_pos)
    push_cast; linarith
  have hr3_sqrt : (r3 / 6) * Real.sqrt (r3 / 6) = u ^ 2 / (6 * Real.sqrt 6) := by
    have hr3_pow : r3 * Real.sqrt r3 = u ^ 2 := by
      dsimp [r3, u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hN_pos), ← Real.rpow_add hN_pos,
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
      norm_num
    rw [Real.sqrt_div (le_of_lt hr3_pos)]
    calc (r3 / 6) * (Real.sqrt r3 / Real.sqrt 6)
        = (r3 * Real.sqrt r3) / (6 * Real.sqrt 6) := by ring
      _ = u ^ 2 / (6 * Real.sqrt 6) := by rw [hr3_pow]
  have hstep1 : ∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
      ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ)) ≤
      (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ)) *
        ∑ p ∈ (Finset.Icc 53 ⌊r3⌋₊).filter Nat.Prime, Real.sqrt (p : ℝ) := by
    calc ∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
          ∑ e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
            ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))
        = ∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
            (((Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)).card : ℝ) *
              ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ)) := by simp
      _ ≤ ∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
            (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          exact mul_le_mul_of_nonneg_right (hcard_e2 p hp) (by positivity)
      _ = (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ)) *
            ∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N), Real.sqrt (p : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ)) *
            ∑ p ∈ (Finset.Icc 53 ⌊r3⌋₊).filter Nat.Prime, Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hPbig3_sub (fun _ _ _ => Real.sqrt_nonneg _))
            (by positivity)
  have hstep2 : ∑ p ∈ (Finset.Icc 53 ⌊r3⌋₊).filter Nat.Prime, Real.sqrt (p : ℝ) ≤
      (4 : ℝ) / 3 * Real.sqrt 6 * ((5 : ℝ) / 4 * (u ^ 2 / (6 * Real.sqrt 6))) := by
    have h1 := sum_sqrt_primes_ge_53 ⌊r3⌋₊ hfloor53
    have h2 : ((⌊r3⌋₊ / 6 + 2 : ℕ) : ℝ) * Real.sqrt ((⌊r3⌋₊ / 6 + 2 : ℕ) : ℝ) ≤
        (r3 / 6 + 2) * Real.sqrt (r3 / 6 + 2) :=
      mul_le_mul hM2_le (Real.sqrt_le_sqrt hM2_le) (Real.sqrt_nonneg _) (by positivity)
    have h3 := shift_pow32_sub_27_le (r3 / 6) (by positivity)
    rw [hr3_sqrt] at h3
    refine le_trans h1 ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hstep3 : (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ)) *
      ((4 : ℝ) / 3 * Real.sqrt 6 * ((5 : ℝ) / 4 * (u ^ 2 / (6 * Real.sqrt 6)))) =
      (5 : ℝ) / (3 * 3.81) * (Real.log (N : ℝ) / u ^ 2) := by
    rw [← hu4]; field_simp
  have hstep4 : (5 : ℝ) / (3 * 3.81) * (Real.log (N : ℝ) / u ^ 2) ≤ 0.27 / u := by
    have hlog := log_le_two_sqrt_qroot (by omega : 1 ≤ N)
    have h1 : (5 : ℝ) / (3 * 3.81) * (Real.log (N : ℝ) / u ^ 2) ≤
        (5 : ℝ) / (3 * 3.81) * ((2 * Real.sqrt u + 3.1) / u ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right hlog (by positivity)
    have h2 : (5 : ℝ) / (3 * 3.81) * ((2 * Real.sqrt u + 3.1) / u ^ 2) ≤ 0.27 / u := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hu_pos]
      have hsu_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
      have hsu_ge : (4.4 : ℝ) ≤ Real.sqrt u := by
        have : (4.4 : ℝ) ^ 2 ≤ Real.sqrt u ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hu_pos)]; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg u) this
      have hsu_le : Real.sqrt u ≤ u / 4.4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4.4)]
        nlinarith
      have hcoeff : (5 : ℝ) / (3 * 3.81) ≤ 0.4375 := by norm_num
      have hlin1 : (5 : ℝ) / (3 * 3.81) * (2 * Real.sqrt u + 3.1) ≤
          0.4375 * (2 * (u / 4.4) + 3.1) := by
        have hnn : 0 ≤ 2 * Real.sqrt u + 3.1 := by positivity
        nlinarith
      have hlin2 : (0.4375 : ℝ) * (2 * (u / 4.4) + 3.1) ≤ 0.27 * u := by
        ring_nf; linarith
      nlinarith
    exact le_trans h1 h2
  calc ∑ p ∈ P_big.filter (fun p => p ^ 3 ≤ N),
        ∑ _e ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
          ((6 : ℝ) / (N : ℝ) * Real.sqrt (p : ℝ))
      ≤ (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ)) *
          ∑ p ∈ (Finset.Icc 53 ⌊r3⌋₊).filter Nat.Prime, Real.sqrt (p : ℝ) := hstep1
    _ ≤ (Real.log (N : ℝ) / 3.81) * ((6 : ℝ) / (N : ℝ)) *
          ((4 : ℝ) / 3 * Real.sqrt 6 * ((5 : ℝ) / 4 * (u ^ 2 / (6 * Real.sqrt 6)))) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (5 : ℝ) / (3 * 3.81) * (Real.log (N : ℝ) / u ^ 2) := hstep3
    _ ≤ 0.27 / u := hstep4

/-- Pure-real helper bounding `205 * (2 * √u + 3.1) / u^4 ≤ c / u`. -/
private lemma small_log_term_le {u s c : ℝ} (hu_ge : s ^ 2 ≤ u) (hs_pos : 0 < s)
    (hlin : 205 * (2 * (u / s) + 3.1) ≤ c * u ^ 3) :
    205 * (2 * Real.sqrt u + 3.1) / u ^ 4 ≤ c / u := by
  have hu_pos : 0 < u := by nlinarith
  have hsu_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
  have hsu_ge : s ≤ Real.sqrt u := by
    have : s ^ 2 ≤ Real.sqrt u ^ 2 := by rw [Real.sq_sqrt (le_of_lt hu_pos)]; exact hu_ge
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg u) this
  have hsu_le : Real.sqrt u ≤ u / s := by
    rw [le_div_iff₀ hs_pos]
    nlinarith
  rw [div_le_div_iff₀ (by positivity) hu_pos]
  have h1 : 205 * (2 * Real.sqrt u + 3.1) ≤ c * u ^ 3 := by linarith
  nlinarith

/-- Analytic upper bound on the total small-prime clearing reservoir harmonic sum `R_small(N)`. -/
theorem sum_smallPrimeRes_le (N : ℕ) (hN : 70000 ≤ N) :
    ∑ p ∈ (Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime,
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)
    ≤ (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set P_all := (Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
  have hu4 : u ^ 4 = (N : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
  have hu_ge : (16.26 : ℝ) ≤ u := by
    have h4 : (16.26 : ℝ) ^ 4 ≤ u ^ 4 := by
      have hN69902 : (69902 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 69902 ≤ N)
      rw [hu4]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (le_of_lt hu_pos) h4
  have hlogN_ub := log_le_two_sqrt_qroot (by omega : 1 ≤ N)
  have hsplit_p : ∑ p ∈ P_all,
      ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
        ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) =
      (∑ p ∈ P_all.filter (fun p => p ≤ 52),
        ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
          ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)) +
      (∑ p ∈ P_all.filter (fun p => ¬ p ≤ 52),
        ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
          ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not P_all (fun p => p ≤ 52) _).symm
  have hPbig_eq : P_all.filter (fun p => ¬ p ≤ 52) = (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime := by
    ext p
    simp only [P_all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, h52⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h53, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2⟩, hp⟩, by omega⟩
  rw [hPbig_eq] at hsplit_p
  have h_small := sum_smallPrimeRes_le_small hN
  have hsplit_e := sum_smallPrimeRes_big_split hN
  by_cases h148 : N < 148877
  · have hPbig3_empty :
        ((Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime).filter (fun p => p ^ 3 ≤ N) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      intro ⟨⟨⟨hp53, _⟩, _⟩, hp3⟩
      have : 53 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp53 3
      omega
    rw [hPbig3_empty, Finset.sum_empty, add_zero] at hsplit_e
    have hx_bound : (u ^ 2 / 6 + 2) * Real.sqrt (u ^ 2 / 6 + 2) - 27 ≤
        1.07 * ((u ^ 2 / 6) * Real.sqrt (u ^ 2 / 6)) := by
      apply shift_pow32_le_mul (by positivity) (by norm_num)
      have hx_ge : (44 : ℝ) ≤ u ^ 2 / 6 := by nlinarith
      nlinarith
    have he1_final : (6 : ℝ) / (N : ℝ) *
        ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime, Real.sqrt (p : ℝ) ≤ 1.43 / u :=
      le_trans (sum_smallPrimeRes_e1_bound hN hx_bound)
        (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hu_pos))
    have hsm_final : 205 * Real.log (N : ℝ) / (N : ℝ) ≤ 0.54 / u := by
      calc 205 * Real.log (N : ℝ) / (N : ℝ)
          ≤ 205 * (2 * Real.sqrt u + 3.1) / u ^ 4 := by
            rw [hu4]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 0.54 / u :=
            small_log_term_le (s := 4) (by nlinarith) (by norm_num) (by nlinarith)
    have htot : (0.54 : ℝ) / u + 1.43 / u ≤ 2 / u := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hu_pos)
    linarith
  · push Not at h148
    have hu_ge2 : (19.64 : ℝ) ≤ u := by
      have h4 : (19.64 : ℝ) ^ 4 ≤ u ^ 4 := by
        have hN148 : (148788 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 148788 ≤ N)
        rw [hu4]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (le_of_lt hu_pos) h4
    have hx_bound : (u ^ 2 / 6 + 2) * Real.sqrt (u ^ 2 / 6 + 2) - 27 ≤
        1.05 * ((u ^ 2 / 6) * Real.sqrt (u ^ 2 / 6)) := by
      apply shift_pow32_le_mul (by positivity) (by norm_num)
      have hx_ge : (64.2 : ℝ) ≤ u ^ 2 / 6 := by nlinarith
      nlinarith
    have he1_final : (6 : ℝ) / (N : ℝ) *
        ∑ p ∈ (Finset.Icc 53 (Nat.sqrt N)).filter Nat.Prime, Real.sqrt (p : ℝ) ≤ 1.40 / u :=
      le_trans (sum_smallPrimeRes_e1_bound hN hx_bound)
        (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hu_pos))
    have he2_final := sum_smallPrimeRes_e2_bound h148
    have hsm_final : 205 * Real.log (N : ℝ) / (N : ℝ) ≤ 0.33 / u := by
      calc 205 * Real.log (N : ℝ) / (N : ℝ)
          ≤ 205 * (2 * Real.sqrt u + 3.1) / u ^ 4 := by
            rw [hu4]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 0.33 / u := by
            have hu2 : (19.64 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
            exact small_log_term_le (s := 4.4) (by nlinarith) (by norm_num) (by ring_nf; nlinarith)
    have htot : (0.33 : ℝ) / u + 1.40 / u + 0.27 / u = 2 / u := by ring
    linarith

end Erdos308Ws53SmallLoss
