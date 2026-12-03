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
public import Erdos911.Defs

/-!
# WS44 Finite Product Probability, LLL, and Concentration Bounds

Elementary finite product probability spaces, the conditional asymmetric
Lovász Local Lemma (Lemma 2.1), Product Hölder and read-`r` lower-tail
concentration (Lemma 2.2), and standard Chernoff/binomial tail bounds.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Erdos911

/- ### Analytic helper inequalities -/

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv : Real.exp (-2 * x) ≤ (1 - 2 * x) * Real.exp 0 + (2 * x) * Real.exp (-1) := by
    have h1 : 0 ≤ 1 - 2 * x := by linarith
    have h2 : 0 ≤ 2 * x := by linarith
    have hsum : (1 - 2 * x) + 2 * x = 1 := by ring
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) h1 h2 hsum
    simpa [smul_eq_mul, mul_zero, zero_add] using hc
  have hexp : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
    linarith
  rw [Real.exp_zero, mul_one] at hconv
  nlinarith

lemma inv_one_sub_le_exp_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
  have h := exp_neg_two_mul_le_one_sub hx0 hx1
  simpa [neg_mul] using h

lemma exp_mul_le_one_add_mul {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have h1 : 0 ≤ 1 - x := by linarith
  have hsum : (1 - x) + x = 1 := by ring
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) h1 hx0 hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have hmul : x * t = t * x := mul_comm x t
  rw [hmul] at hc
  linarith

lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  by_cases hkn : n < k
  · rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero]
    positivity
  · push Not at hkn
    have hfact : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : k.factorial * n.choose k = n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast (h1 ▸ Nat.descFactorial_le_pow n k)
    have hst : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have hsum : ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ Real.exp (k : ℝ) := by
        simpa [Real.exp_eq_exp_ℝ] using
          Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1) |>.trans'
            (Finset.single_le_sum
              (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
              (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      have hkpos : (0 : ℝ) < k.factorial := by positivity
      have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexpk, div_le_iff₀ hkpos] at hsum
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hfkpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hdiv : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [le_div_iff₀ hfkpos]; linarith
    calc (n.choose k : ℝ)
        ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := hdiv
      _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
          gcongr
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
          rw [div_pow, div_div_eq_mul_div, ← mul_pow, mul_comm (n : ℝ), ← div_pow]

lemma log_choose_le (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.log (n.choose k : ℝ) ≤ (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ)) := by
  have hcpos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hpos : 0 < Real.exp 1 * (n : ℝ) / (k : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hkn)
    positivity
  calc Real.log (n.choose k : ℝ)
      ≤ Real.log ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) :=
        Real.log_le_log hcpos (choose_le_exp_pow n k hk)
    _ = (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ)) := by
        rw [Real.log_pow]

lemma shannon_entropy_le_log_card {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw0 : ∀ a ∈ S, 0 ≤ w a) (hw1 : ∑ a ∈ S, w a = 1) (hS : S.Nonempty) :
    ∑ a ∈ S, -(w a * Real.log (w a)) ≤ Real.log (S.card : ℝ) := by
  have hScard : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast hS.card_pos
  have hterm : ∀ a ∈ S,
      -(w a * Real.log (w a)) - w a * Real.log (S.card : ℝ) ≤
        (1 / (S.card : ℝ)) - w a := by
    intro a ha
    by_cases hwa : w a = 0
    · rw [hwa]; simp
    · have hwpos : 0 < w a := lt_of_le_of_ne (hw0 a ha) (Ne.symm hwa)
      have hr : 0 < 1 / ((S.card : ℝ) * w a) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hr
      have hmul := mul_le_mul_of_nonneg_left hlog hwpos.le
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
        Real.log_mul hScard.ne' hwpos.ne'] at hmul
      have hsimp : w a * (1 / ((S.card : ℝ) * w a) - 1) = 1 / (S.card : ℝ) - w a := by
        field_simp
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hw1] at hsum
  have h1 : (S.card : ℝ) * (1 / (S.card : ℝ)) = 1 := by field_simp
  linarith

/- ### Finite Product Probability Spaces -/

/-- A finite product probability distribution over coordinates `i : ι`. -/
structure ProdDist (ι : Type*) [Fintype ι] (α : ι → Type*) [∀ i, Fintype (α i)] where
  pmf : ∀ i, α i → ℝ
  nonneg : ∀ i x, 0 ≤ pmf i x
  sum_one : ∀ i, ∑ x : α i, pmf i x = 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Probability weight of an outcome `ω` in a finite product space. -/
def prodWeight (P : ProdDist ι α) (ω : ∀ i, α i) : ℝ :=
  ∏ i : ι, P.pmf i (ω i)

/-- Probability of an event `E` under `P`. -/
def prob (P : ProdDist ι α) (E : (∀ i, α i) → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : ∀ i, α i, if E ω then prodWeight P ω else 0

/-- Expectation of a real-valued random variable `f` under `P`. -/
def expect (P : ProdDist ι α) (f : (∀ i, α i) → ℝ) : ℝ :=
  ∑ ω : ∀ i, α i, prodWeight P ω * f ω

/-- Function `f` depends only on coordinates in `S`. -/
def DependsOn (S : Finset ι) {β : Type*} (f : (∀ i, α i) → β) : Prop :=
  ∀ ω₁ ω₂ : ∀ i, α i, (∀ i ∈ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂

lemma prodWeight_nonneg (P : ProdDist ι α) (ω : ∀ i, α i) : 0 ≤ prodWeight P ω :=
  Finset.prod_nonneg fun i _ => P.nonneg i (ω i)

lemma sum_prodWeight_eq_one (P : ProdDist ι α) :
    ∑ ω : ∀ i, α i, prodWeight P ω = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => P.sum_one i

lemma prob_nonneg (P : ProdDist ι α) (E : (∀ i, α i) → Prop) [DecidablePred E] :
    0 ≤ prob P E :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact prodWeight_nonneg P ω; exact le_rfl]

lemma prob_le_one (P : ProdDist ι α) (E : (∀ i, α i) → Prop) [DecidablePred E] :
    prob P E ≤ 1 := by
  calc prob P E
      ≤ ∑ ω, prodWeight P ω := Finset.sum_le_sum fun ω _ => by
        split_ifs <;> [exact le_rfl; exact prodWeight_nonneg P ω]
    _ = 1 := sum_prodWeight_eq_one P

lemma prob_mono (P : ProdDist ι α) {E F : (∀ i, α i) → Prop}
    [DecidablePred E] [DecidablePred F] (h : ∀ ω, E ω → F ω) :
    prob P E ≤ prob P F := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · simp only [hE, ↓reduceIte]
    split_ifs <;> [exact prodWeight_nonneg P ω; exact le_rfl]

lemma prob_congr (P : ProdDist ι α) {E F : (∀ i, α i) → Prop}
    [DecidablePred E] [DecidablePred F] (h : ∀ ω, E ω ↔ F ω) :
    prob P E = prob P F :=
  Finset.sum_congr rfl fun ω _ => by simp [h ω]

lemma prob_compl (P : ProdDist ι α) (E : (∀ i, α i) → Prop) [DecidablePred E] :
    prob P (fun ω => ¬E ω) = 1 - prob P E := by
  have hsum : prob P E + prob P (fun ω => ¬E ω) = 1 := by
    unfold prob
    rw [← Finset.sum_add_distrib]
    calc ∑ ω, ((if E ω then prodWeight P ω else 0) +
            if ¬E ω then prodWeight P ω else 0)
        = ∑ ω, prodWeight P ω := Finset.sum_congr rfl fun ω _ => by
            by_cases h : E ω <;> simp [h]
      _ = 1 := sum_prodWeight_eq_one P
  linarith

lemma prob_or_le (P : ProdDist ι α) (E F : (∀ i, α i) → Prop)
    [DecidablePred E] [DecidablePred F] :
    prob P (fun ω => E ω ∨ F ω) ≤ prob P E + prob P F := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω <;> by_cases hF : F ω <;>
    simp [hE, hF, prodWeight_nonneg P ω]

lemma prob_finset_exists_le {κ : Type*} (P : ProdDist ι α) (I : Finset κ)
    (E : κ → (∀ i, α i) → Prop) [∀ k, DecidablePred (E k)] :
    prob P (fun ω => ∃ k ∈ I, E k ω) ≤ ∑ k ∈ I, prob P (E k) := by
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ k ∈ I, E k ω
  · rcases h with ⟨k, hkI, hkE⟩
    rw [ite_eq_left ⟨k, hkI, hkE⟩]
    have hle : (if E k ω then prodWeight P ω else 0) ≤
        ∑ j ∈ I, if E j ω then prodWeight P ω else 0 :=
      Finset.single_le_sum (f := fun j => if E j ω then prodWeight P ω else 0)
        (fun j _ => by by_cases hE : E j ω <;> simp [hE, prodWeight_nonneg P ω]) hkI
    simpa [hkE] using hle
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun j _ => by
      by_cases hE : E j ω <;> simp [hE, prodWeight_nonneg P ω]

lemma expect_nonneg (P : ProdDist ι α) {f : (∀ i, α i) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect P f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (prodWeight_nonneg P ω) (hf ω)

lemma expect_mono (P : ProdDist ι α) {f g : (∀ i, α i) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    expect P f ≤ expect P g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (prodWeight_nonneg P ω)

lemma expect_add (P : ProdDist ι α) (f g : (∀ i, α i) → ℝ) :
    expect P (fun ω => f ω + g ω) = expect P f + expect P g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sub (P : ProdDist ι α) (f g : (∀ i, α i) → ℝ) :
    expect P (fun ω => f ω - g ω) = expect P f - expect P g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expect_const (P : ProdDist ι α) (c : ℝ) :
    expect P (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, sum_prodWeight_eq_one, one_mul]

lemma expect_const_mul (P : ProdDist ι α) (c : ℝ) (f : (∀ i, α i) → ℝ) :
    expect P (fun ω => c * f ω) = c * expect P f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma expect_sum {κ : Type*} (P : ProdDist ι α) (I : Finset κ)
    (f : κ → (∀ i, α i) → ℝ) :
    expect P (fun ω => ∑ k ∈ I, f k ω) = ∑ k ∈ I, expect P (f k) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expect_indicator_eq_prob (P : ProdDist ι α) (E : (∀ i, α i) → Prop) [DecidablePred E] :
    expect P (fun ω => if E ω then (1 : ℝ) else 0) = prob P E := by
  unfold expect prob
  refine Finset.sum_congr rfl fun ω _ => by by_cases h : E ω <;> simp [h]

lemma markov_ineq (P : ProdDist ι α) {f : (∀ i, α i) → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {t : ℝ} (ht : 0 < t) :
    prob P (fun ω => t ≤ f ω) ≤ expect P f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← expect_indicator_eq_prob, ← expect_const_mul]
  refine expect_mono P fun ω => ?_
  by_cases h : t ≤ f ω
  · simp [h]
  · simpa [h] using hf ω

lemma exists_of_prob_pos (P : ProdDist ι α) {E : (∀ i, α i) → Prop} [DecidablePred E]
    (h : 0 < prob P E) : ∃ ω, E ω := by
  by_contra hnone
  push Not at hnone
  have hzero : prob P E = 0 := by
    unfold prob
    exact Finset.sum_eq_zero fun ω _ => by simp [hnone ω]
  linarith

lemma exists_le_expect (P : ProdDist ι α) (f : (∀ i, α i) → ℝ) :
    ∃ ω, f ω ≤ expect P f := by
  by_contra h
  push Not at h
  have hstrict : expect P (fun _ => expect P f) < expect P f := by
    unfold expect
    have hnonempty : ∃ ω, 0 < prodWeight P ω := by
      by_contra h0
      push Not at h0
      have hs : ∑ ω, prodWeight P ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (prodWeight_nonneg P ω)
      linarith [sum_prodWeight_eq_one P]
    rcases hnonempty with ⟨ω₀, hω₀⟩
    exact Finset.sum_lt_sum
      (fun ω _ => mul_le_mul_of_nonneg_left (h ω).le (prodWeight_nonneg P ω))
      ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩
  rw [expect_const] at hstrict
  exact lt_irrefl _ hstrict

lemma exists_ge_expect (P : ProdDist ι α) (f : (∀ i, α i) → ℝ) :
    ∃ ω, expect P f ≤ f ω := by
  obtain ⟨ω, hω⟩ := exists_le_expect P (fun ω => -f ω)
  refine ⟨ω, ?_⟩
  have hneg : expect P (fun ω => -f ω) = -expect P f := by
    have := expect_const_mul P (-1) f
    simpa using this
  linarith

/- ### Coordinate Splitting and Independence -/

section Split

/-- Combine partial assignments on `S` and `Sᶜ` into a full assignment. -/
def mergeAssign (S : Finset ι) (ω₁ : ∀ i : {i // i ∈ S}, α i)
    (ω₂ : ∀ i : {i // i ∉ S}, α i) : ∀ i, α i :=
  fun i => if h : i ∈ S then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩

/-- Bijection splitting `∀ i, α i` along `S : Finset ι`. -/
def splitEquiv (S : Finset ι) :
    ((∀ i : {i // i ∈ S}, α i) × (∀ i : {i // i ∉ S}, α i)) ≃ (∀ i, α i) where
  toFun p := mergeAssign S p.1 p.2
  invFun ω := (fun i => ω i.1, fun i => ω i.1)
  left_inv p := by
    ext i
    · simp [mergeAssign, i.2]
    · simp [mergeAssign, i.2]
  right_inv ω := by
    funext i
    by_cases h : i ∈ S <;> simp [mergeAssign, h]

lemma prodWeight_merge (P : ProdDist ι α) (S : Finset ι)
    (ω₁ : ∀ i : {i // i ∈ S}, α i) (ω₂ : ∀ i : {i // i ∉ S}, α i) :
    prodWeight P (mergeAssign S ω₁ ω₂) =
      (∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁ i)) *
      (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) := by
  unfold prodWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, by simpa using hi⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.1, by simp [j.2], rfl⟩
    · intro i hi
      have hi' : i ∈ S := by simpa using hi
      simp [mergeAssign, hi']
  · refine Finset.prod_bij (fun i hi => ⟨i, by simpa using hi⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.1, by simp [j.2], rfl⟩
    · intro i hi
      have hi' : i ∉ S := by simpa using hi
      simp [mergeAssign, hi']

lemma sum_prod_part_one (P : ProdDist ι α) (Q : ι → Prop) [DecidablePred Q] :
    ∑ ω : ∀ i : {i // Q i}, α i, ∏ i : {i // Q i}, P.pmf i.1 (ω i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => P.sum_one i.1

lemma expect_mul_of_disjoint_support (P : ProdDist ι α) {S T : Finset ι}
    {f g : (∀ i, α i) → ℝ} (hf : DependsOn S f) (hg : DependsOn T g)
    (hd : Disjoint S T) :
    expect P (fun ω => f ω * g ω) = expect P f * expect P g := by
  have hsplit : ∀ h : (∀ i, α i) → ℝ,
      expect P h = ∑ ω₁ : ∀ i : {i // i ∈ S}, α i,
        ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
          (∏ i : {i // i ∈ S}, P.pmf i.1 (ω₁ i)) *
          (∏ i : {i // i ∉ S}, P.pmf i.1 (ω₂ i)) *
          h (mergeAssign S ω₁ ω₂) := by
    intro h
    unfold expect
    rw [← Equiv.sum_comp (splitEquiv S), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
    simp [splitEquiv, prodWeight_merge]
  have h1 : ∃ f₀ : (∀ i : {i // i ∈ S}, α i) → ℝ,
      ∀ ω₁ ω₂, f (mergeAssign S ω₁ ω₂) = f₀ ω₁ := by
    by_cases hne : Nonempty (∀ i : {i // i ∉ S}, α i)
    · obtain ⟨ω₂₀⟩ := hne
      refine ⟨fun ω₁ => f (mergeAssign S ω₁ ω₂₀), fun ω₁ ω₂ => ?_⟩
      exact hf _ _ fun i hi => by simp [mergeAssign, hi]
    · refine ⟨fun _ => 0, fun _ ω₂ => (hne ⟨ω₂⟩).elim⟩
  have h2 : ∃ g₀ : (∀ i : {i // i ∉ S}, α i) → ℝ,
      ∀ ω₁ ω₂, g (mergeAssign S ω₁ ω₂) = g₀ ω₂ := by
    by_cases hne : Nonempty (∀ i : {i // i ∈ S}, α i)
    · obtain ⟨ω₁₀⟩ := hne
      refine ⟨fun ω₂ => g (mergeAssign S ω₁₀ ω₂), fun ω₁ ω₂ => ?_⟩
      exact hg _ _ fun i hi => by
        have hiS : i ∉ S := Finset.disjoint_right.mp hd hi
        simp [mergeAssign, hiS]
    · refine ⟨fun _ => 0, fun ω₁ _ => (hne ⟨ω₁⟩).elim⟩
  rcases h1 with ⟨f₀, hf₀⟩
  rcases h2 with ⟨g₀, hg₀⟩
  rw [hsplit (fun ω => f ω * g ω), hsplit f, hsplit g]
  simp_rw [hf₀, hg₀]
  have hA :
      (∑ ω₁, ∑ ω₂, (∏ i, P.pmf i.1 (ω₁ i)) * (∏ i, P.pmf i.1 (ω₂ i)) * (f₀ ω₁ * g₀ ω₂)) =
      (∑ ω₁, (∏ i, P.pmf i.1 (ω₁ i)) * f₀ ω₁) *
      (∑ ω₂, (∏ i, P.pmf i.1 (ω₂ i)) * g₀ ω₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => by ring
  have hB :
      (∑ ω₁ : ∀ i : {i // i ∈ S}, α i, ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
        (∏ i, P.pmf i.1 (ω₁ i)) * (∏ i, P.pmf i.1 (ω₂ i)) * f₀ ω₁) =
      (∑ ω₁ : ∀ i : {i // i ∈ S}, α i, (∏ i, P.pmf i.1 (ω₁ i)) * f₀ ω₁) := by
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have : ∀ ω₂ : ∀ i : {i // i ∉ S}, α i,
        (∏ i, P.pmf i.1 (ω₁ i)) * (∏ i, P.pmf i.1 (ω₂ i)) * f₀ ω₁ =
        ((∏ i, P.pmf i.1 (ω₁ i)) * f₀ ω₁) * (∏ i, P.pmf i.1 (ω₂ i)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, sum_prod_part_one, mul_one]
  have hC :
      (∑ ω₁ : ∀ i : {i // i ∈ S}, α i, ∑ ω₂ : ∀ i : {i // i ∉ S}, α i,
        (∏ i, P.pmf i.1 (ω₁ i)) * (∏ i, P.pmf i.1 (ω₂ i)) * g₀ ω₂) =
      (∑ ω₂ : ∀ i : {i // i ∉ S}, α i, (∏ i, P.pmf i.1 (ω₂ i)) * g₀ ω₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have : ∀ ω₁ : ∀ i : {i // i ∈ S}, α i,
        (∏ i, P.pmf i.1 (ω₁ i)) * (∏ i, P.pmf i.1 (ω₂ i)) * g₀ ω₂ =
        (∏ i, P.pmf i.1 (ω₁ i)) * ((∏ i, P.pmf i.1 (ω₂ i)) * g₀ ω₂) := fun _ => by ring
    simp_rw [this, ← Finset.sum_mul]
    have hsum1 : (∑ ω₁ : ∀ i : ↥S, α i, ∏ i, P.pmf i.1 (ω₁ i)) = 1 := by
      rw [← Fintype.prod_sum (fun (i : ↥S) (a : α i) => P.pmf i.1 a)]
      exact Finset.prod_eq_one fun i _ => P.sum_one i.1
    rw [hsum1, one_mul]
  rw [hA, hB, hC]

lemma prob_and_of_disjoint_support (P : ProdDist ι α) {S T : Finset ι}
    {E F : (∀ i, α i) → Prop} [DecidablePred E] [DecidablePred F]
    (hE : DependsOn S E) (hF : DependsOn T F) (hd : Disjoint S T) :
    prob P (fun ω => E ω ∧ F ω) = prob P E * prob P F := by
  rw [← expect_indicator_eq_prob, ← expect_indicator_eq_prob, ← expect_indicator_eq_prob]
  have hmul : (fun ω => if E ω ∧ F ω then (1 : ℝ) else 0) =
      (fun ω => (if E ω then (1 : ℝ) else 0) * (if F ω then (1 : ℝ) else 0)) := by
    funext ω; by_cases h1 : E ω <;> by_cases h2 : F ω <;> simp [h1, h2]
  rw [hmul]
  refine expect_mul_of_disjoint_support P ?_ ?_ hd
  · intro ω₁ ω₂ h; simp [hE ω₁ ω₂ h]
  · intro ω₁ ω₂ h; simp [hF ω₁ ω₂ h]

lemma dependsOn_mono {S T : Finset ι} (hST : S ⊆ T) {β : Type*}
    {f : (∀ i, α i) → β} (hf : DependsOn S f) : DependsOn T f :=
  fun ω₁ ω₂ h => hf ω₁ ω₂ fun i hi => h i (hST hi)

lemma expect_prod_of_pairwise_disjoint {κ : Type*} [DecidableEq κ] (P : ProdDist ι α)
    (I : Finset κ) (S : κ → Finset ι) (f : κ → (∀ i, α i) → ℝ)
    (hf : ∀ k ∈ I, DependsOn (S k) (f k))
    (hd : (I : Set κ).PairwiseDisjoint S) :
    expect P (fun ω => ∏ k ∈ I, f k ω) = ∏ k ∈ I, expect P (f k) := by
  induction I using Finset.induction_on with
  | empty => simp [expect_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj : Disjoint (S a) (s.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hdep_s : DependsOn (s.biUnion S) (fun ω => ∏ k ∈ s, f k ω) := by
      intro ω₁ ω₂ h
      refine Finset.prod_congr rfl fun k hk => hf k (Finset.mem_insert_of_mem hk) ω₁ ω₂ ?_
      intro i hi
      exact h i (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩)
    rw [expect_mul_of_disjoint_support P (hf a (Finset.mem_insert_self a s)) hdep_s hdisj]
    rw [ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (hd.subset (Finset.subset_insert a s))]

/- ### Standard Product Distributions: Bernoulli and Uniform -/

/-- Independent Bernoulli product distribution on `ι`. -/
def bernoulliDist (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    ProdDist ι (fun _ => Bool) where
  pmf i b := if b then q i else 1 - q i
  nonneg i b := by cases b <;> dsimp <;> linarith [h0 i, h1 i]
  sum_one i := by simp

lemma prob_bernoulli_single (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (i : ι) :
    prob (bernoulliDist q h0 h1) (fun ω => ω i = true) = q i := by
  rw [← expect_indicator_eq_prob]
  unfold expect
  rw [← Equiv.sum_comp (splitEquiv (α := fun _ => Bool) ({i} : Finset ι)), Fintype.sum_prod_type]
  have hpart : ∀ ω₁ : ∀ j : {j // j ∈ ({i} : Finset ι)}, Bool,
      ∑ ω₂ : ∀ j : {j // j ∉ ({i} : Finset ι)}, Bool,
        prodWeight (bernoulliDist q h0 h1) (mergeAssign (α := fun _ => Bool) {i} ω₁ ω₂) *
          (if mergeAssign (α := fun _ => Bool) {i} ω₁ ω₂ i = true then (1 : ℝ) else 0) =
      (if ω₁ ⟨i, Finset.mem_singleton_self i⟩ = true then q i else 0) := by
    intro ω₁
    simp_rw [prodWeight_merge]
    have heval : ∀ ω₂ : ∀ j : {j // j ∉ ({i} : Finset ι)}, Bool,
        mergeAssign (α := fun _ => Bool) {i} ω₁ ω₂ i =
          ω₁ ⟨i, Finset.mem_singleton_self i⟩ := by
      intro ω₂; simp [mergeAssign]
    simp_rw [heval]
    have hprod1 : (∏ j : {j // j ∈ ({i} : Finset ι)},
        (bernoulliDist q h0 h1).pmf j.1 (ω₁ j)) =
        (bernoulliDist q h0 h1).pmf i (ω₁ ⟨i, Finset.mem_singleton_self i⟩) := by
      refine Finset.prod_eq_single
        (⟨i, Finset.mem_singleton_self i⟩ : {j // j ∈ ({i} : Finset ι)}) ?_ ?_
      · intro b _ hb
        exfalso; apply hb; ext; exact Finset.mem_singleton.mp b.2
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hprod1]
    have hfact : ∀ ω₂ : ∀ j : {j // j ∉ ({i} : Finset ι)}, Bool,
        (bernoulliDist q h0 h1).pmf i (ω₁ ⟨i, Finset.mem_singleton_self i⟩) *
        (∏ j : {j // j ∉ ({i} : Finset ι)}, (bernoulliDist q h0 h1).pmf j.1 (ω₂ j)) *
        (if ω₁ ⟨i, Finset.mem_singleton_self i⟩ = true then (1 : ℝ) else 0) =
        ((bernoulliDist q h0 h1).pmf i (ω₁ ⟨i, Finset.mem_singleton_self i⟩) *
          if ω₁ ⟨i, Finset.mem_singleton_self i⟩ = true then (1 : ℝ) else 0) *
        (∏ j : {j // j ∉ ({i} : Finset ι)}, (bernoulliDist q h0 h1).pmf j.1 (ω₂ j)) :=
      fun _ => by ring
    simp_rw [hfact, ← Finset.mul_sum]
    rw [sum_prod_part_one (bernoulliDist q h0 h1) (fun j => j ∉ ({i} : Finset ι)), mul_one]
    cases ω₁ ⟨i, Finset.mem_singleton_self i⟩ <;> simp [bernoulliDist]
  dsimp only [splitEquiv, Equiv.coe_fn_mk]
  simp_rw [hpart]
  let e : (∀ j : {j // j ∈ ({i} : Finset ι)}, Bool) ≃ Bool :=
    { toFun := fun f => f ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun b _ => b
      left_inv := fun f => by
        funext j
        have hj : j = ⟨i, Finset.mem_singleton_self i⟩ := by
          ext; exact Finset.mem_singleton.mp j.2
        rw [hj]
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp [e]

lemma prob_bernoulli_all_true (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (S : Finset ι) :
    prob (bernoulliDist q h0 h1) (fun ω => ∀ i ∈ S, ω i = true) = ∏ i ∈ S, q i := by
  rw [← expect_indicator_eq_prob]
  have hprod : (fun ω : ι → Bool => if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) =
      fun ω => ∏ i ∈ S, if ω i = true then (1 : ℝ) else 0 := by
    funext ω
    by_cases h : ∀ i ∈ S, ω i = true
    · rw [ite_eq_left h, Finset.prod_eq_one fun i hi => by simp [h i hi]]
    · rw [ite_eq_right h]
      push Not at h
      rcases h with ⟨i, hi, hne⟩
      symm
      exact Finset.prod_eq_zero hi (by simp [hne])
  rw [hprod]
  rw [expect_prod_of_pairwise_disjoint (bernoulliDist q h0 h1) S (fun i => {i})]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [expect_indicator_eq_prob, prob_bernoulli_single]
  · intro i _ ω₁ ω₂ h; simp [h i (Finset.mem_singleton_self i)]
  · intro i _ j _ hij; simpa using hij

lemma prob_bernoulli_all_false (q : ι → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (S : Finset ι) :
    prob (bernoulliDist q h0 h1) (fun ω => ∀ i ∈ S, ω i = false) = ∏ i ∈ S, (1 - q i) := by
  rw [← expect_indicator_eq_prob]
  have hprod : (fun ω : ι → Bool => if ∀ i ∈ S, ω i = false then (1 : ℝ) else 0) =
      fun ω => ∏ i ∈ S, if ω i = false then (1 : ℝ) else 0 := by
    funext ω
    by_cases h : ∀ i ∈ S, ω i = false
    · rw [ite_eq_left h, Finset.prod_eq_one fun i hi => by simp [h i hi]]
    · rw [ite_eq_right h]
      push Not at h
      rcases h with ⟨i, hi, hne⟩
      symm
      exact Finset.prod_eq_zero hi (by simp [hne])
  rw [hprod]
  rw [expect_prod_of_pairwise_disjoint (bernoulliDist q h0 h1) S (fun i => {i})]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [expect_indicator_eq_prob]
    have hcompl : prob (bernoulliDist q h0 h1) (fun ω => ω i = false) =
        prob (bernoulliDist q h0 h1) (fun ω => ¬(ω i = true)) :=
      prob_congr _ fun ω => by cases ω i <;> simp
    rw [hcompl, prob_compl, prob_bernoulli_single]
  · intro i _ ω₁ ω₂ h; simp [h i (Finset.mem_singleton_self i)]
  · intro i _ j _ hij; simpa using hij

/-- Independent uniform product distribution on nonempty finite fibers `α i`. -/
noncomputable def uniformDist (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    ProdDist ι α where
  pmf i _ := 1 / (Fintype.card (α i) : ℝ)
  nonneg i _ := by positivity
  sum_one i := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (0 : ℝ) < (Fintype.card (α i) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α i)
    field_simp

/- ### Lemma 2.1: Conditional Asymmetric Lovász Local Lemma -/

private lemma lll_inductive_core {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProdDist ι α)
    (A : κ → (∀ i, α i) → Prop) [∀ k, DecidablePred (A k)]
    (S : κ → Finset ι) (hdep : ∀ k, DependsOn (S k) (A k))
    (x : κ → ℝ) (hx0 : ∀ k, 0 < x k) (hx1 : ∀ k, x k < 1)
    (hlll : ∀ k, prob P (A k) ≤
      x k * ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j)) :
    ∀ n : ℕ, ∀ J : Finset κ, J.card = n →
      (∏ j ∈ J, (1 - x j) ≤ prob P (fun ω => ∀ j ∈ J, ¬A j ω)) ∧
      (∀ k ∉ J, prob P (fun ω => A k ω ∧ ∀ j ∈ J, ¬A j ω) ≤
        x k * prob P (fun ω => ∀ j ∈ J, ¬A j ω)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro J hJ
    have hstep : ∀ I₁ I₂ : Finset κ, I₂ ⊆ I₁ → I₁.card ≤ n →
        (∀ I : Finset κ, I.card < n → ∀ k ∉ I,
          prob P (fun ω => A k ω ∧ ∀ j ∈ I, ¬A j ω) ≤
            x k * prob P (fun ω => ∀ j ∈ I, ¬A j ω)) →
        (∏ j ∈ I₁ \ I₂, (1 - x j)) * prob P (fun ω => ∀ j ∈ I₂, ¬A j ω) ≤
          prob P (fun ω => ∀ j ∈ I₁, ¬A j ω) := by
      intro I₁ I₂ hsub hcard hbound
      have haux : ∀ m : ℕ, ∀ K : Finset κ, K.card = m → Disjoint K I₂ →
          K.card + I₂.card ≤ n →
          (∏ j ∈ K, (1 - x j)) * prob P (fun ω => ∀ j ∈ I₂, ¬A j ω) ≤
            prob P (fun ω => ∀ j ∈ K ∪ I₂, ¬A j ω) := by
        intro m
        induction m with
        | zero =>
          intro K hK _ _
          have hKe : K = ∅ := Finset.card_eq_zero.mp hK
          subst hKe; simp
        | succ m ihm =>
          intro K hK hdisj hle
          obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
          let K' := K.erase a
          have hK'card : K'.card = m := by
            rw [Finset.card_erase_of_mem haK, hK]; omega
          have haK' : a ∉ K' := Finset.notMem_erase a K
          have hdisj' : Disjoint K' I₂ := hdisj.mono_left (Finset.erase_subset a K)
          have hle' : K'.card + I₂.card < n := by omega
          have hstep1 := ihm K' hK'card hdisj' hle'.le
          have ha_not : a ∉ K' ∪ I₂ := by
            rw [Finset.mem_union]; push Not
            exact ⟨haK', Finset.disjoint_left.mp hdisj haK⟩
          have hcardU : (K' ∪ I₂).card < n := by
            rw [Finset.card_union_of_disjoint hdisj']; exact hle'
          have hba := hbound (K' ∪ I₂) hcardU a ha_not
          have hdiff : prob P (fun ω => ∀ j ∈ K' ∪ I₂, ¬A j ω) -
              prob P (fun ω => A a ω ∧ ∀ j ∈ K' ∪ I₂, ¬A j ω) =
              prob P (fun ω => ∀ j ∈ K ∪ I₂, ¬A j ω) := by
            have hKeq : K = insert a K' := (Finset.insert_erase haK).symm
            rw [hKeq, Finset.insert_union]
            unfold prob
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [Finset.mem_insert, forall_eq_or_imp]
            by_cases hA : A a ω <;> by_cases hR : ∀ j ∈ K' ∪ I₂, ¬A j ω <;>
              simp only [hA, hR, true_and, false_and, not_true_eq_false, not_false_eq_true,
                ite_false, sub_self, sub_zero]
          have h1x : 0 ≤ 1 - x a := by linarith [hx1 a]
          have hprodK : ∏ j ∈ K, (1 - x j) = (1 - x a) * ∏ j ∈ K', (1 - x j) := by
            rw [← Finset.mul_prod_erase K (fun j => 1 - x j) haK]
          rw [hprodK, mul_assoc]
          calc (1 - x a) * ((∏ j ∈ K', (1 - x j)) * prob P (fun ω => ∀ j ∈ I₂, ¬A j ω))
              ≤ (1 - x a) * prob P (fun ω => ∀ j ∈ K' ∪ I₂, ¬A j ω) :=
                mul_le_mul_of_nonneg_left hstep1 h1x
            _ = prob P (fun ω => ∀ j ∈ K' ∪ I₂, ¬A j ω) -
                x a * prob P (fun ω => ∀ j ∈ K' ∪ I₂, ¬A j ω) := by ring
            _ ≤ prob P (fun ω => ∀ j ∈ K' ∪ I₂, ¬A j ω) -
                prob P (fun ω => A a ω ∧ ∀ j ∈ K' ∪ I₂, ¬A j ω) := by linarith
            _ = prob P (fun ω => ∀ j ∈ K ∪ I₂, ¬A j ω) := hdiff
      have hcard_sdiff : (I₁ \ I₂).card + I₂.card ≤ n := by
        rw [Finset.card_sdiff_add_card_eq_card hsub]; exact hcard
      simpa [Finset.sdiff_union_of_subset hsub] using
        haux (I₁ \ I₂).card (I₁ \ I₂) rfl Finset.sdiff_disjoint hcard_sdiff
    have hbound : ∀ I : Finset κ, I.card < n → ∀ k ∉ I,
        prob P (fun ω => A k ω ∧ ∀ j ∈ I, ¬A j ω) ≤
          x k * prob P (fun ω => ∀ j ∈ I, ¬A j ω) :=
      fun I hI => (ih I.card hI I rfl).2
    have hpart1 : ∏ j ∈ J, (1 - x j) ≤ prob P (fun ω => ∀ j ∈ J, ¬A j ω) := by
      have h0 := hstep J ∅ (Finset.empty_subset J) hJ.le hbound
      have hempty : prob P (fun _ : ∀ i, α i => True) = 1 := by
        unfold prob; simp [sum_prodWeight_eq_one]
      have h0' : (∏ j ∈ J, (1 - x j)) * prob P (fun _ : ∀ i, α i => True) ≤
          prob P (fun ω => ∀ j ∈ J, ¬A j ω) := by
        simpa using h0
      linarith [show (∏ j ∈ J, (1 - x j)) * prob P (fun _ : ∀ i, α i => True) =
          ∏ j ∈ J, (1 - x j) by rw [hempty, mul_one]]
    refine ⟨hpart1, fun k hkJ => ?_⟩
    let J₁ := J.filter (fun j => ¬Disjoint (S k) (S j))
    let J₂ := J.filter (fun j => Disjoint (S k) (S j))
    have hJ₂sub : J₂ ⊆ J := Finset.filter_subset _ J
    have hsdiff : J \ J₂ = J₁ := by
      ext j; by_cases h : j ∈ J <;> simp [J₁, J₂, h]
    have htel := hstep J J₂ hJ₂sub hJ.le hbound
    rw [hsdiff] at htel
    have hdepJ₂ : DependsOn (J₂.biUnion S) (fun ω => ∀ j ∈ J₂, ¬A j ω) := by
      intro ω₁ ω₂ h
      apply propext
      constructor <;> intro hall j hj
      · have heq := hdep j ω₁ ω₂ fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
        simpa [heq] using hall j hj
      · have heq := hdep j ω₁ ω₂ fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
        simpa [← heq] using hall j hj
    have hdisj : Disjoint (S k) (J₂.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    have hind := prob_and_of_disjoint_support P (hdep k) hdepJ₂ hdisj
    have hmono : prob P (fun ω => A k ω ∧ ∀ j ∈ J, ¬A j ω) ≤
        prob P (fun ω => A k ω ∧ ∀ j ∈ J₂, ¬A j ω) :=
      prob_mono P fun ω ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (hJ₂sub hj)⟩
    have hsub_dep : J₁ ⊆ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_, hj.2⟩
      intro heq; exact hkJ (heq ▸ hj.1)
    have hprod_le :
        (∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j)) ≤
          ∏ j ∈ J₁, (1 - x j) := by
      rw [← Finset.prod_sdiff hsub_dep]
      have h1 : ∏ j ∈ (Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j))) \ J₁,
          (1 - x j) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => by linarith [hx1 j]) (fun j _ => by linarith [hx0 j])
      have h2 : 0 ≤ ∏ j ∈ J₁, (1 - x j) := Finset.prod_nonneg fun j _ => by linarith [hx1 j]
      nlinarith
    have hAk : prob P (A k) ≤ x k * ∏ j ∈ J₁, (1 - x j) :=
      (hlll k).trans (mul_le_mul_of_nonneg_left hprod_le (hx0 k).le)
    calc prob P (fun ω => A k ω ∧ ∀ j ∈ J, ¬A j ω)
        ≤ prob P (fun ω => A k ω ∧ ∀ j ∈ J₂, ¬A j ω) := hmono
      _ = prob P (A k) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω) := hind
      _ ≤ (x k * ∏ j ∈ J₁, (1 - x j)) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω) :=
          mul_le_mul_of_nonneg_right hAk (prob_nonneg P _)
      _ = x k * ((∏ j ∈ J₁, (1 - x j)) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω)) := by ring
      _ ≤ x k * prob P (fun ω => ∀ j ∈ J, ¬A j ω) :=
          mul_le_mul_of_nonneg_left htel (hx0 k).le

/-- Lemma 2.1: Variable-form Conditional Asymmetric Lovász Local Lemma. -/
theorem cond_asymmetric_lll {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProdDist ι α)
    (A : κ → (∀ i, α i) → Prop) [∀ k, DecidablePred (A k)]
    (S : κ → Finset ι) (hdep : ∀ k, DependsOn (S k) (A k))
    (x : κ → ℝ) (hx0 : ∀ k, 0 < x k) (hx1 : ∀ k, x k < 1)
    (hlll : ∀ k, prob P (A k) ≤
      x k * ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j)) :
    (0 < prob P (fun ω => ∀ k, ¬A k ω)) ∧
    (∀ (B : (∀ i, α i) → Prop) [DecidablePred B] (T : Finset ι), DependsOn T B →
      prob P (fun ω => B ω ∧ ∀ k, ¬A k ω) ≤
        prob P B * prob P (fun ω => ∀ k, ¬A k ω) *
          ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), (1 - x j)⁻¹) := by
  have hcore := lll_inductive_core P A S hdep x hx0 hx1 hlll
  have hpos_avoid : 0 < prob P (fun ω => ∀ k, ¬A k ω) := by
    have h1 := (hcore (Fintype.card κ) Finset.univ rfl).1
    have hprod_pos : 0 < ∏ j : κ, (1 - x j) :=
      Finset.prod_pos fun j _ => by linarith [hx1 j]
    have heq : prob P (fun ω => ∀ k, ¬A k ω) = prob P (fun ω => ∀ j ∈ Finset.univ, ¬A j ω) :=
      prob_congr P fun ω => by simp
    linarith
  refine ⟨hpos_avoid, fun B _ T hB => ?_⟩
  let J₁ := Finset.univ.filter (fun j => ¬Disjoint T (S j))
  let J₂ := Finset.univ.filter (fun j => Disjoint T (S j))
  have htel : (∏ j ∈ J₁, (1 - x j)) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω) ≤
      prob P (fun ω => ∀ k, ¬A k ω) := by
    have haux : ∀ m : ℕ, ∀ K : Finset κ, K.card = m → Disjoint K J₂ →
        (∏ j ∈ K, (1 - x j)) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω) ≤
          prob P (fun ω => ∀ j ∈ K ∪ J₂, ¬A j ω) := by
      intro m
      induction m with
      | zero =>
        intro K hK _
        have hKe : K = ∅ := Finset.card_eq_zero.mp hK
        subst hKe; simp
      | succ m ihm =>
        intro K hK hdisj
        obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
        let K' := K.erase a
        have hK'card : K'.card = m := by rw [Finset.card_erase_of_mem haK, hK]; omega
        have hdisj' : Disjoint K' J₂ := hdisj.mono_left (Finset.erase_subset a K)
        have hstep1 := ihm K' hK'card hdisj'
        have ha_not : a ∉ K' ∪ J₂ := by
          rw [Finset.mem_union]; push Not
          exact ⟨Finset.notMem_erase a K, Finset.disjoint_left.mp hdisj haK⟩
        have hba := (hcore (K' ∪ J₂).card (K' ∪ J₂) rfl).2 a ha_not
        have hdiff : prob P (fun ω => ∀ j ∈ K' ∪ J₂, ¬A j ω) -
            prob P (fun ω => A a ω ∧ ∀ j ∈ K' ∪ J₂, ¬A j ω) =
            prob P (fun ω => ∀ j ∈ K ∪ J₂, ¬A j ω) := by
          have hKeq : K = insert a K' := (Finset.insert_erase haK).symm
          rw [hKeq, Finset.insert_union]
          unfold prob
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [Finset.mem_insert, forall_eq_or_imp]
          by_cases hA : A a ω <;> by_cases hR : ∀ j ∈ K' ∪ J₂, ¬A j ω <;>
            simp only [hA, hR, true_and, false_and, not_true_eq_false, not_false_eq_true,
              ite_false, sub_self, sub_zero]
        have hprodK : ∏ j ∈ K, (1 - x j) = (1 - x a) * ∏ j ∈ K', (1 - x j) := by
          rw [← Finset.mul_prod_erase K (fun j => 1 - x j) haK]
        rw [hprodK, mul_assoc]
        calc (1 - x a) * ((∏ j ∈ K', (1 - x j)) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω))
            ≤ (1 - x a) * prob P (fun ω => ∀ j ∈ K' ∪ J₂, ¬A j ω) :=
              mul_le_mul_of_nonneg_left hstep1 (by linarith [hx1 a])
          _ = prob P (fun ω => ∀ j ∈ K' ∪ J₂, ¬A j ω) -
              x a * prob P (fun ω => ∀ j ∈ K' ∪ J₂, ¬A j ω) := by ring
          _ ≤ prob P (fun ω => ∀ j ∈ K' ∪ J₂, ¬A j ω) -
              prob P (fun ω => A a ω ∧ ∀ j ∈ K' ∪ J₂, ¬A j ω) := by linarith
          _ = prob P (fun ω => ∀ j ∈ K ∪ J₂, ¬A j ω) := hdiff
    have hdisj12 : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
    have hunion : J₁ ∪ J₂ = Finset.univ := by
      ext j; simp [J₁, J₂, or_comm, em]
    have h0 := haux J₁.card J₁ rfl hdisj12
    rw [hunion] at h0
    have heq : prob P (fun ω => ∀ j ∈ Finset.univ, ¬A j ω) = prob P (fun ω => ∀ k, ¬A k ω) :=
      prob_congr P fun ω => by simp
    linarith
  have hdepJ₂ : DependsOn (J₂.biUnion S) (fun ω => ∀ j ∈ J₂, ¬A j ω) := by
    intro ω₁ ω₂ h
    apply propext
    constructor <;> intro hall j hj
    · have heq := hdep j ω₁ ω₂ fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
      simpa [heq] using hall j hj
    · have heq := hdep j ω₁ ω₂ fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
      simpa [← heq] using hall j hj
  have hdisjT : Disjoint T (J₂.biUnion S) := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hind := prob_and_of_disjoint_support P hB hdepJ₂ hdisjT
  have hmono : prob P (fun ω => B ω ∧ ∀ k, ¬A k ω) ≤
      prob P (fun ω => B ω ∧ ∀ j ∈ J₂, ¬A j ω) :=
    prob_mono P fun ω ⟨h1, h2⟩ => ⟨h1, fun j _ => h2 j⟩
  have hprod_pos : 0 < ∏ j ∈ J₁, (1 - x j) :=
    Finset.prod_pos fun j _ => by linarith [hx1 j]
  have hinv : ∏ j ∈ J₁, (1 - x j)⁻¹ = (∏ j ∈ J₁, (1 - x j))⁻¹ :=
    Finset.prod_inv_distrib (s := J₁) (f := fun j => 1 - x j)
  have hstep_mul :
      prob P (fun ω => B ω ∧ ∀ k, ¬A k ω) * (∏ j ∈ J₁, (1 - x j)) ≤
        prob P B * prob P (fun ω => ∀ k, ¬A k ω) := by
    calc prob P (fun ω => B ω ∧ ∀ k, ¬A k ω) * (∏ j ∈ J₁, (1 - x j))
        ≤ prob P (fun ω => B ω ∧ ∀ j ∈ J₂, ¬A j ω) * (∏ j ∈ J₁, (1 - x j)) :=
          mul_le_mul_of_nonneg_right hmono hprod_pos.le
      _ = prob P B * ((∏ j ∈ J₁, (1 - x j)) * prob P (fun ω => ∀ j ∈ J₂, ¬A j ω)) := by
          rw [hind]; ring
      _ ≤ prob P B * prob P (fun ω => ∀ k, ¬A k ω) :=
          mul_le_mul_of_nonneg_left htel (prob_nonneg P B)
  rw [hinv]
  have hdiv := (le_div_iff₀ hprod_pos).mpr hstep_mul
  simpa [div_eq_mul_inv] using hdiv

/-- Exponential bound for the LLL conditioning factor when per-variable weight sum is `≤ q`. -/
lemma cond_lll_exp_factor {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset ι) (x : κ → ℝ) (hx0 : ∀ k, 0 ≤ x k)
    (T : Finset ι) {q : ℝ} (hq : q ≤ 1 / 2)
    (hvar : ∀ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j), x j ≤ q) :
    ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), (1 - x j)⁻¹ ≤
      Real.exp (2 * q * (T.card : ℝ)) := by
  have hx_half : ∀ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), x j ≤ 1 / 2 := by
    intro j hj
    have hnd : ¬Disjoint T (S j) := (Finset.mem_filter.mp hj).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨i, hiT, hiS⟩
    have hle : x j ≤ ∑ k ∈ Finset.univ.filter (fun k => i ∈ S k), x k :=
      Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiS⟩)
    linarith [hvar i hiT]
  calc ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), (1 - x j)⁻¹
      ≤ ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), Real.exp (2 * x j) := by
        refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
        · have : 0 < 1 - x j := by linarith [hx_half j hj]
          positivity
        · exact inv_one_sub_le_exp_two (hx0 j) (hx_half j hj)
    _ = Real.exp (∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), 2 * x j) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (2 * q * (T.card : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hsum_le :
            ∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), x j ≤
              ∑ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j), x j := by
          calc ∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)), x j
              ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)),
                  ∑ i ∈ T, (if i ∈ S j then x j else 0) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hnd : ¬Disjoint T (S j) := (Finset.mem_filter.mp hj).2
                rw [Finset.not_disjoint_iff] at hnd
                rcases hnd with ⟨i, hiT, hiS⟩
                have hsingle := Finset.single_le_sum
                  (f := fun i => if i ∈ S j then x j else 0)
                  (fun i _ => by split_ifs <;> [exact hx0 j; exact le_rfl]) hiT
                simpa [hiS] using hsingle
            _ = ∑ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint T (S j)),
                  (if i ∈ S j then x j else 0) := Finset.sum_comm
            _ ≤ ∑ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j), x j := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hx0 j)
                intro j hj
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨Finset.mem_univ j, hj.2⟩
        have hTbound : ∑ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j), x j ≤
            (T.card : ℝ) * q := by
          calc ∑ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j), x j
              ≤ ∑ _i ∈ T, q := Finset.sum_le_sum hvar
            _ = (T.card : ℝ) * q := by simp [nsmul_eq_mul]
        nlinarith

/-- Existence of an avoiding outcome with linear cost bounded by its conditional LLL upper bound. -/
theorem cond_lll_exists_le {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProdDist ι α)
    (A : κ → (∀ i, α i) → Prop) [∀ k, DecidablePred (A k)]
    (S : κ → Finset ι) (hdep : ∀ k, DependsOn (S k) (A k))
    (x : κ → ℝ) (hx0 : ∀ k, 0 < x k) (hx1 : ∀ k, x k < 1)
    (hlll : ∀ k, prob P (A k) ≤
      x k * ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x j))
    (R : Finset ρ) (c : ρ → ℝ) (hc : ∀ r ∈ R, 0 ≤ c r)
    (B : ρ → (∀ i, α i) → Prop) [∀ r, DecidablePred (B r)]
    (T : ρ → Finset ι) (hB : ∀ r ∈ R, DependsOn (T r) (B r)) :
    ∃ ω, (∀ k, ¬A k ω) ∧
      (∑ r ∈ R, if B r ω then c r else 0) ≤
        ∑ r ∈ R, c r * prob P (B r) *
          ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint (T r) (S j)), (1 - x j)⁻¹ := by
  obtain ⟨hpos, hcond⟩ := cond_asymmetric_lll P A S hdep x hx0 hx1 hlll
  let bound := ∑ r ∈ R, c r * prob P (B r) *
      ∏ j ∈ Finset.univ.filter (fun j => ¬Disjoint (T r) (S j)), (1 - x j)⁻¹
  by_contra hnone
  push Not at hnone
  have hsum_gt :
      bound * prob P (fun ω => ∀ k, ¬A k ω) <
        ∑ ω, if ∀ k, ¬A k ω then
          prodWeight P ω * (∑ r ∈ R, if B r ω then c r else 0) else 0 := by
    have hlhs : bound * prob P (fun ω => ∀ k, ¬A k ω) =
        ∑ ω, if ∀ k, ¬A k ω then prodWeight P ω * bound else 0 := by
      unfold prob
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hlhs]
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, (∀ k, ¬A k ω₀) ∧ 0 < prodWeight P ω₀ := by
      by_contra h0
      push Not at h0
      have hz : prob P (fun ω => ∀ k, ¬A k ω) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact le_antisymm (h0 ω h) (prodWeight_nonneg P ω)
        · rfl
      linarith
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ _, ?_⟩
    · split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hnone ω h).le (prodWeight_nonneg P ω)
      · exact le_rfl
    · simp only [ite_eq_left hω₀.1]
      exact mul_lt_mul_of_pos_left (hnone ω₀ hω₀.1) hω₀.2
  have hrhs :
      (∑ ω, if ∀ k, ¬A k ω then
          prodWeight P ω * (∑ r ∈ R, if B r ω then c r else 0) else 0) =
      ∑ r ∈ R, c r * prob P (fun ω => B r ω ∧ ∀ k, ¬A k ω) := by
    have h1 : ∀ ω, (if ∀ k, ¬A k ω then
        prodWeight P ω * (∑ r ∈ R, if B r ω then c r else 0) else 0) =
        ∑ r ∈ R, c r * (if B r ω ∧ ∀ k, ¬A k ω then prodWeight P ω else 0) := by
      intro ω
      by_cases hA : ∀ k, ¬A k ω
      · simp only [ite_eq_left hA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hB : B r ω
        · simp [hA, hB, mul_comm]
        · simp [hB]
      · simp [hA]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; rfl
  have hle : ∑ r ∈ R, c r * prob P (fun ω => B r ω ∧ ∀ k, ¬A k ω) ≤
      bound * prob P (fun ω => ∀ k, ¬A k ω) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hcr := hcond (B r) (T r) (hB r hr)
    have := mul_le_mul_of_nonneg_left hcr (hc r hr)
    linarith
  linarith

/-- Symmetric Lovász Local Lemma: `e * p₀ * (D + 1) ≤ 1` guarantees avoidance. -/
theorem symmetric_lll {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProdDist ι α)
    (A : κ → (∀ i, α i) → Prop) [∀ k, DecidablePred (A k)]
    (S : κ → Finset ι) (hdep : ∀ k, DependsOn (S k) (A k))
    {p₀ : ℝ} {D : ℕ}
    (hp : ∀ k, prob P (A k) ≤ p₀)
    (hD : ∀ k, (Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j))).card ≤ D)
    (hcond : Real.exp 1 * p₀ * ((D : ℝ) + 1) ≤ 1) :
    ∃ ω, ∀ k, ¬A k ω := by
  by_cases hD0 : D = 0
  · subst hD0
    have hp_lt : p₀ < 1 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      simp only [Nat.cast_zero, zero_add, mul_one] at hcond
      by_cases hp0' : p₀ ≤ 0
      · linarith
      · push Not at hp0'; nlinarith
    have hx : ∀ k : κ, 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := fun _ => by constructor <;> norm_num
    by_cases hp0 : p₀ ≤ 0
    · refine exists_of_prob_pos P ?_
      have hpos := (cond_asymmetric_lll P A S hdep (fun _ => 1 / 2)
        (fun _ => by norm_num) (fun _ => by norm_num) fun k => ?_).1
      · exact hpos
      · have hempty : Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hD k))
        rw [hempty, Finset.prod_empty, mul_one]
        linarith [hp k]
    · push Not at hp0
      refine exists_of_prob_pos P (cond_asymmetric_lll P A S hdep (fun _ => p₀)
        (fun _ => hp0) (fun _ => hp_lt) fun k => ?_).1
      have hempty : Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hD k))
      rw [hempty, Finset.prod_empty, mul_one]
      exact hp k
  · have hDpos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
    let x₀ : ℝ := 1 / ((D : ℝ) + 1)
    have hx0 : 0 < x₀ := by positivity
    have hx1 : x₀ < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
      linarith
    have hpow : Real.exp (-1 : ℝ) ≤ (1 - x₀) ^ D := by
      have h1 : 1 - x₀ = (D : ℝ) / ((D : ℝ) + 1) := by
        dsimp [x₀]; field_simp; ring
      rw [h1]
      have hinv : ((D : ℝ) + 1) / (D : ℝ) = 1 + 1 / (D : ℝ) := by field_simp
      have hexp : (((D : ℝ) + 1) / (D : ℝ)) ^ D ≤ Real.exp 1 := by
        rw [hinv]
        calc (1 + 1 / (D : ℝ)) ^ D
            ≤ (Real.exp (1 / (D : ℝ))) ^ D := by
              gcongr; linarith [Real.add_one_le_exp (1 / (D : ℝ))]
          _ = Real.exp ((D : ℝ) * (1 / (D : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
              congr 1; field_simp
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
      rw [← inv_pow, inv_div]
      exact hexp
    refine exists_of_prob_pos P (cond_asymmetric_lll P A S hdep (fun _ => x₀)
      (fun _ => hx0) (fun _ => hx1) fun k => ?_).1
    have hcard := hD k
    have hprod_ge : (1 - x₀) ^ D ≤
        ∏ _j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x₀) := by
      rw [Finset.prod_const]
      exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard
    have hp_le : p₀ ≤ x₀ * Real.exp (-1) := by
      have hpos : 0 < ((D : ℝ) + 1) * Real.exp 1 := by positivity
      have hmul : p₀ * (((D : ℝ) + 1) * Real.exp 1) ≤ 1 := by linarith
      have hdiv : p₀ ≤ 1 / (((D : ℝ) + 1) * Real.exp 1) := (le_div_iff₀ hpos).mpr hmul
      have hrew : 1 / (((D : ℝ) + 1) * Real.exp 1) = x₀ * Real.exp (-1) := by
        dsimp [x₀]; rw [Real.exp_neg]; field_simp
      linarith
    calc prob P (A k)
        ≤ p₀ := hp k
      _ ≤ x₀ * Real.exp (-1) := hp_le
      _ ≤ x₀ * (1 - x₀) ^ D := mul_le_mul_of_nonneg_left hpow hx0.le
      _ ≤ x₀ * ∏ _j ∈ Finset.univ.filter (fun j => j ≠ k ∧ ¬Disjoint (S k) (S j)), (1 - x₀) :=
          mul_le_mul_of_nonneg_left hprod_ge hx0.le

/- ### Lemma 2.2: Product Hölder and Read-`r` Lower-Tail Concentration -/

/-- Single-variable multi-factor Hölder inequality with at most `r` factors of exponent `1/r`. -/
private lemma single_var_holder {β κ : Type*} [Fintype β] [DecidableEq κ]
    (w : β → ℝ) (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b = 1)
    (K : Finset κ) (r : ℕ) (hr : 1 ≤ r) (hKr : K.card ≤ r)
    (F : κ → β → ℝ) (hF : ∀ k ∈ K, ∀ b, 0 ≤ F k b) :
    ∑ b, w b * ∏ k ∈ K, (F k b) ^ ((1 : ℝ) / (r : ℝ)) ≤
      ∏ k ∈ K, (∑ b, w b * F k b) ^ ((1 : ℝ) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  by_cases hzero : ∃ k ∈ K, ∑ b, w b * F k b = 0
  · rcases hzero with ⟨k₀, hk₀, hsum0⟩
    have hRHS : ∏ k ∈ K, (∑ b, w b * F k b) ^ ((1 : ℝ) / (r : ℝ)) = 0 := by
      refine Finset.prod_eq_zero hk₀ ?_
      rw [hsum0, Real.zero_rpow (by positivity)]
    rw [hRHS]
    have hLHS : ∑ b, w b * ∏ k ∈ K, (F k b) ^ ((1 : ℝ) / (r : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hterm0 : w b * F k₀ b = 0 := by
        have hge : ∀ x ∈ (Finset.univ : Finset β), 0 ≤ w x * F k₀ x :=
          fun x _ => mul_nonneg (hw0 x) (hF k₀ hk₀ x)
        exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum0 b (Finset.mem_univ b)
      rcases mul_eq_zero.mp hterm0 with hwb | hFb
      · rw [hwb, zero_mul]
      · have hprod0 : ∏ k ∈ K, (F k b) ^ ((1 : ℝ) / (r : ℝ)) = 0 :=
          Finset.prod_eq_zero hk₀ (by rw [hFb, Real.zero_rpow (by positivity)])
        rw [hprod0, mul_zero]
    linarith
  · push Not at hzero
    let M : κ → ℝ := fun k => ∑ b, w b * F k b
    have hMpos : ∀ k ∈ K, 0 < M k := fun k hk =>
      lt_of_le_of_ne (Finset.sum_nonneg fun b _ => mul_nonneg (hw0 b) (hF k hk b))
        (Ne.symm (hzero k hk))
    let P_M : ℝ := ∏ k ∈ K, (M k) ^ ((1 : ℝ) / (r : ℝ))
    have hPMpos : 0 < P_M :=
      Finset.prod_pos fun k hk => Real.rpow_pos_of_pos (hMpos k hk) _
    have hpt : ∀ b,
        ∏ k ∈ K, (F k b / M k) ^ ((1 : ℝ) / (r : ℝ)) ≤
          (1 - (K.card : ℝ) / (r : ℝ)) + ∑ k ∈ K, ((1 : ℝ) / (r : ℝ)) * (F k b / M k) := by
      intro b
      by_cases hFb0 : ∃ k ∈ K, F k b = 0
      · rcases hFb0 with ⟨k₀, hk₀, hFk0⟩
        have hL : ∏ k ∈ K, (F k b / M k) ^ ((1 : ℝ) / (r : ℝ)) = 0 :=
          Finset.prod_eq_zero hk₀ (by rw [hFk0, zero_div, Real.zero_rpow (by positivity)])
        rw [hL]
        have h1 : 0 ≤ 1 - (K.card : ℝ) / (r : ℝ) := by
          rw [sub_nonneg, div_le_one hrpos]; exact_mod_cast hKr
        have h2 : 0 ≤ ∑ k ∈ K, ((1 : ℝ) / (r : ℝ)) * (F k b / M k) :=
          Finset.sum_nonneg fun k hk =>
            mul_nonneg (by positivity) (div_nonneg (hF k hk b) (hMpos k hk).le)
        linarith
      · push Not at hFb0
        have hypos : ∀ k ∈ K, 0 < F k b / M k := fun k hk =>
          div_pos (lt_of_le_of_ne (hF k hk b) (Ne.symm (hFb0 k hk))) (hMpos k hk)
        have hwsum : (1 - (K.card : ℝ) / (r : ℝ)) + ∑ _k ∈ K, ((1 : ℝ) / (r : ℝ)) = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        have h1_nonneg : 0 ≤ 1 - (K.card : ℝ) / (r : ℝ) := by
          rw [sub_nonneg, div_le_one hrpos]; exact_mod_cast hKr
        let w' : Option κ → ℝ := fun o =>
          match o with | none => 1 - (K.card : ℝ) / (r : ℝ) | some _ => 1 / (r : ℝ)
        let p' : Option κ → ℝ := fun o =>
          match o with | none => 0 | some k => Real.log (F k b / M k)
        have hjensen := convexOn_exp.map_sum_le (t := insert none (K.image some))
          (w := w') (p := p')
          (fun o _ => by cases o <;> [exact h1_nonneg; positivity])
          (by
            rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
            simpa [w'] using hwsum)
          (fun _ _ => Set.mem_univ _)
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
          Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
          at hjensen
        simp only [w', p', smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hjensen
        have hLHS_eq : Real.exp (∑ k ∈ K, (1 / (r : ℝ)) * Real.log (F k b / M k)) =
            ∏ k ∈ K, (F k b / M k) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Real.rpow_def_of_pos (hypos k hk), mul_comm]
        have hRHS_eq : ∑ k ∈ K, (1 / (r : ℝ)) * Real.exp (Real.log (F k b / M k)) =
            ∑ k ∈ K, ((1 : ℝ) / (r : ℝ)) * (F k b / M k) :=
          Finset.sum_congr rfl fun k hk => by rw [Real.exp_log (hypos k hk)]
        linarith
    have hdiv : (∑ b, w b * ∏ k ∈ K, (F k b) ^ ((1 : ℝ) / (r : ℝ))) / P_M ≤ 1 := by
      have hrew : (∑ b, w b * ∏ k ∈ K, (F k b) ^ ((1 : ℝ) / (r : ℝ))) / P_M =
          ∑ b, w b * ∏ k ∈ K, (F k b / M k) ^ ((1 : ℝ) / (r : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_div_assoc]
        congr 1
        dsimp [P_M]
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [Real.div_rpow (hF k hk b) (hMpos k hk).le]
      rw [hrew]
      calc ∑ b, w b * ∏ k ∈ K, (F k b / M k) ^ ((1 : ℝ) / (r : ℝ))
          ≤ ∑ b, w b * ((1 - (K.card : ℝ) / (r : ℝ)) +
              ∑ k ∈ K, ((1 : ℝ) / (r : ℝ)) * (F k b / M k)) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (hw0 b)
        _ = (1 - (K.card : ℝ) / (r : ℝ)) * (∑ b, w b) +
            ∑ k ∈ K, ((1 : ℝ) / (r : ℝ)) * ((∑ b, w b * F k b) / M k) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_mul, mul_comm]
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = (1 - (K.card : ℝ) / (r : ℝ)) * 1 + ∑ k ∈ K, ((1 : ℝ) / (r : ℝ)) * 1 := by
            rw [hw1]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : M k ≠ 0 := (hMpos k hk).ne'
            dsimp [M] at hne ⊢
            rw [div_self hne]
        _ = 1 := by
            rw [mul_one, Finset.sum_const, nsmul_eq_mul]; ring
    exact (div_le_one hPMpos).mp hdiv

/-- Partial expectation averaging over coordinates in `U` while fixing `Uᶜ` to `ω₀`. -/
private def expectOver (U : Finset ι) (P : ProdDist ι α) (f : (∀ i, α i) → ℝ)
    (ω₀ : ∀ i, α i) : ℝ :=
  ∑ ω₁ : ∀ i : {i // i ∈ U}, α i,
    (∏ i : {i // i ∈ U}, P.pmf i.1 (ω₁ i)) *
      f (fun i => if h : i ∈ U then ω₁ ⟨i, h⟩ else ω₀ i)

private lemma expectOver_univ (P : ProdDist ι α) (f : (∀ i, α i) → ℝ) (ω₀ : ∀ i, α i) :
    expectOver Finset.univ P f ω₀ = expect P f := by
  unfold expectOver expect prodWeight
  let e : (∀ i : {i // i ∈ (Finset.univ : Finset ι)}, α i) ≃ (∀ i, α i) :=
    { toFun := fun ω₁ i => ω₁ ⟨i, Finset.mem_univ i⟩
      invFun := fun ω i => ω i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  congr 1
  · refine Finset.prod_bij (fun i _ => i.1) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext h) (fun i _ => ⟨⟨i, Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · congr 1; funext i; simp [e]

private lemma expectOver_empty (P : ProdDist ι α) (f : (∀ i, α i) → ℝ) (ω₀ : ∀ i, α i) :
    expectOver ∅ P f ω₀ = f ω₀ := by
  unfold expectOver
  have huniq : Unique (∀ i : {i // i ∈ (∅ : Finset ι)}, α i) :=
    ⟨⟨fun i => (Finset.notMem_empty i.1 i.2).elim⟩,
     fun x => funext fun i => (Finset.notMem_empty i.1 i.2).elim⟩
  rw [Fintype.sum_unique]
  simp

private lemma expectOver_insert (P : ProdDist ι α) {U : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ U)
    (f : (∀ i, α i) → ℝ) (ω₀ : ∀ i, α i) :
    expectOver (insert i₀ U) P f ω₀ =
      ∑ a : α i₀, P.pmf i₀ a * expectOver U P f (Function.update ω₀ i₀ a) := by
  unfold expectOver
  let e : (α i₀ × (∀ i : {i // i ∈ U}, α i)) ≃ (∀ i : {i // i ∈ insert i₀ U}, α i) :=
    { toFun := fun p j =>
        if h : j.1 = i₀ then cast (by rw [h]) p.1
        else p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      invFun := fun ω =>
        (ω ⟨i₀, Finset.mem_insert_self i₀ U⟩,
         fun j => ω ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      left_inv := fun p => by
        rcases p with ⟨a, ω₁⟩
        apply Prod.ext
        · simp
        · funext j
          have hne : j.1 ≠ i₀ := fun heq => hi₀ (heq ▸ j.2)
          simp [hne]
      right_inv := fun ω => by
        funext j
        rcases j with ⟨jval, hj⟩
        by_cases h : jval = i₀
        · subst h; simp
        · simp [h] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  have hprod : (∏ j : {j // j ∈ insert i₀ U}, P.pmf j.1 (e (a, ω₁) j)) =
      P.pmf i₀ a * ∏ j : {j // j ∈ U}, P.pmf j.1 (ω₁ j) := by
    let s₀ : {j // j ∈ insert i₀ U} := ⟨i₀, Finset.mem_insert_self i₀ U⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
    congr 1
    · simp [e, s₀]
    · refine Finset.prod_bij (fun j hj => ⟨j.1, by
        rcases Finset.mem_insert.mp j.2 with heq | hU
        · exfalso; exact (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
        · exact hU⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _ y _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro j _
        refine ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, ?_, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨fun heq => hi₀ ((Subtype.mk.inj heq : j.1 = i₀) ▸ j.2), Finset.mem_univ _⟩
      · intro j hj
        have hne : j.1 ≠ i₀ := fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
        simp [e, hne]
  have harg : (fun i => if h : i ∈ insert i₀ U then e (a, ω₁) ⟨i, h⟩ else ω₀ i) =
      (fun i => if h : i ∈ U then ω₁ ⟨i, h⟩ else Function.update ω₀ i₀ a i) := by
    funext i
    by_cases h1 : i = i₀
    · subst h1; simp [e, hi₀]
    · by_cases h2 : i ∈ U
      · simp [e, h1, h2]
      · simp [h1, h2]
  rw [hprod, harg, mul_assoc]

private lemma expectOver_nonneg (U : Finset ι) (P : ProdDist ι α) {f : (∀ i, α i) → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (ω₀ : ∀ i, α i) :
    0 ≤ expectOver U P f ω₀ :=
  Finset.sum_nonneg fun ω₁ _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => P.nonneg i.1 (ω₁ i)) (hf _)

private lemma expectOver_indep_coord (U : Finset ι) (P : ProdDist ι α) {S : Finset ι}
    {f : (∀ i, α i) → ℝ} (hf : DependsOn S f) {i₀ : ι} (hi₀ : i₀ ∉ S)
    (ω₀ : ∀ i, α i) (a : α i₀) :
    expectOver U P f (Function.update ω₀ i₀ a) = expectOver U P f ω₀ := by
  unfold expectOver
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  congr 1
  refine hf _ _ fun j hj => ?_
  by_cases hU : j ∈ U
  · simp [hU]
  · have hne : j ≠ i₀ := fun heq => hi₀ (heq ▸ hj)
    simp [hU, hne]

/-- Product Hölder inequality for nonnegative read-`r` functions. -/
theorem product_holder {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProdDist ι α) (r : ℕ) (hr : 1 ≤ r)
    (g : κ → (∀ i, α i) → ℝ) (hg : ∀ k ω, 0 ≤ g k ω)
    (S : κ → Finset ι) (hdep : ∀ k, DependsOn (S k) (g k))
    (hread : ∀ i : ι, (Finset.univ.filter (fun k => i ∈ S k)).card ≤ r) :
    expect P (fun ω => ∏ k, g k ω) ≤
      ∏ k, (expect P (fun ω => (g k ω) ^ r)) ^ ((1 : ℝ) / (r : ℝ)) := by
  by_cases hne : Nonempty (∀ i, α i)
  · obtain ⟨ω₀⟩ := hne
    suffices hU : ∀ U : Finset ι, ∀ ω : ∀ i, α i,
        expectOver U P (fun ω' => ∏ k, g k ω') ω ≤
          ∏ k, (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ)) by
      have h := hU Finset.univ ω₀
      simpa [expectOver_univ] using h
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro ω
      simp only [expectOver_empty]
      refine le_of_eq (Finset.prod_congr rfl fun k _ => ?_)
      have hpos : (0 : ℝ) < (r : ℝ) := by positivity
      rw [← Real.rpow_natCast (g k ω) r, ← Real.rpow_mul (hg k ω),
        mul_one_div_cancel hpos.ne', Real.rpow_one]
    | insert i₀ U hi₀ ih =>
      intro ω
      rw [expectOver_insert P hi₀]
      let K₁ := Finset.univ.filter (fun k : κ => i₀ ∈ S k)
      let K₂ := Finset.univ.filter (fun k : κ => i₀ ∉ S k)
      have hsplit : ∀ f : κ → ℝ, (∏ k : κ, f k) = (∏ k ∈ K₁, f k) * (∏ k ∈ K₂, f k) := by
        intro f
        exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => i₀ ∈ S k) f).symm
      have hstep1 :
          ∑ a : α i₀, P.pmf i₀ a * expectOver U P (fun ω' => ∏ k, g k ω') (Function.update ω i₀ a) ≤
          ∑ a : α i₀, P.pmf i₀ a *
            ((∏ k ∈ K₁, (expectOver U P (fun ω' => (g k ω') ^ r)
                (Function.update ω i₀ a)) ^ ((1 : ℝ) / (r : ℝ))) *
             (∏ k ∈ K₂, (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ)))) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg i₀ a)
        calc expectOver U P (fun ω' => ∏ k, g k ω') (Function.update ω i₀ a)
            ≤ ∏ k, (expectOver U P (fun ω' => (g k ω') ^ r)
                (Function.update ω i₀ a)) ^ ((1 : ℝ) / (r : ℝ)) := ih (Function.update ω i₀ a)
          _ = (∏ k ∈ K₁, (expectOver U P (fun ω' => (g k ω') ^ r)
                (Function.update ω i₀ a)) ^ ((1 : ℝ) / (r : ℝ))) *
              (∏ k ∈ K₂, (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ))) := by
              rw [hsplit]
              congr 1
              refine Finset.prod_congr rfl fun k hk => ?_
              have hnot : i₀ ∉ S k := (Finset.mem_filter.mp hk).2
              have hdep_pow : DependsOn (S k) (fun ω' => (g k ω') ^ r) := fun ω₁ ω₂ h => by
                dsimp; rw [hdep k ω₁ ω₂ h]
              rw [expectOver_indep_coord U P hdep_pow hnot ω a]
      have hpull :
          (∑ a : α i₀, P.pmf i₀ a *
            ((∏ k ∈ K₁, (expectOver U P (fun ω' => (g k ω') ^ r)
                (Function.update ω i₀ a)) ^ ((1 : ℝ) / (r : ℝ))) *
             (∏ k ∈ K₂, (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ))))) =
          (∑ a : α i₀, P.pmf i₀ a *
            ∏ k ∈ K₁, (expectOver U P (fun ω' => (g k ω') ^ r)
                (Function.update ω i₀ a)) ^ ((1 : ℝ) / (r : ℝ))) *
          (∏ k ∈ K₂, (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hholder := single_var_holder (P.pmf i₀) (P.nonneg i₀) (P.sum_one i₀) K₁ r hr (hread i₀)
        (fun k a => expectOver U P (fun ω' => (g k ω') ^ r) (Function.update ω i₀ a))
        (fun k _ a => expectOver_nonneg U P (fun ω' => pow_nonneg (hg k ω') r) _)
      have hK₂nonneg : 0 ≤ ∏ k ∈ K₂,
          (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ)) :=
        Finset.prod_nonneg fun k _ => Real.rpow_nonneg
          (expectOver_nonneg U P (fun ω' => pow_nonneg (hg k ω') r) _) _
      have hK₁eq : ∀ k ∈ K₁,
          ∑ a : α i₀, P.pmf i₀ a *
            expectOver U P (fun ω' => (g k ω') ^ r) (Function.update ω i₀ a) =
          expectOver (insert i₀ U) P (fun ω' => (g k ω') ^ r) ω := fun k _ =>
        (expectOver_insert P hi₀ (fun ω' => (g k ω') ^ r) ω).symm
      have hK₂eq : ∀ k ∈ K₂,
          expectOver U P (fun ω' => (g k ω') ^ r) ω =
          expectOver (insert i₀ U) P (fun ω' => (g k ω') ^ r) ω := by
        intro k hk
        have hnot : i₀ ∉ S k := (Finset.mem_filter.mp hk).2
        have hdep_pow : DependsOn (S k) (fun ω' => (g k ω') ^ r) := fun ω₁ ω₂ h => by
          dsimp; rw [hdep k ω₁ ω₂ h]
        rw [expectOver_insert P hi₀]
        simp_rw [expectOver_indep_coord U P hdep_pow hnot ω, ← Finset.sum_mul, P.sum_one, one_mul]
      calc ∑ a : α i₀, P.pmf i₀ a *
              expectOver U P (fun ω' => ∏ k, g k ω') (Function.update ω i₀ a)
          ≤ _ := hstep1
        _ = _ := hpull
        _ ≤ (∏ k ∈ K₁, (∑ a : α i₀, P.pmf i₀ a *
                expectOver U P (fun ω' => (g k ω') ^ r) (Function.update ω i₀ a)) ^
                ((1 : ℝ) / (r : ℝ))) *
            (∏ k ∈ K₂, (expectOver U P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hholder hK₂nonneg
        _ = (∏ k ∈ K₁, (expectOver (insert i₀ U) P (fun ω' => (g k ω') ^ r) ω) ^
                ((1 : ℝ) / (r : ℝ))) *
            (∏ k ∈ K₂, (expectOver (insert i₀ U) P (fun ω' => (g k ω') ^ r) ω) ^
                ((1 : ℝ) / (r : ℝ))) := by
            congr 1
            · exact Finset.prod_congr rfl fun k hk => by rw [hK₁eq k hk]
            · exact Finset.prod_congr rfl fun k hk => by rw [hK₂eq k hk]
        _ = ∏ k, (expectOver (insert i₀ U) P (fun ω' => (g k ω') ^ r) ω) ^ ((1 : ℝ) / (r : ℝ)) :=
            (hsplit _).symm
  · have : IsEmpty (∀ i, α i) := not_nonempty_iff.mp hne
    have h0 : expect P (fun ω => ∏ k, g k ω) = 0 := by
      unfold expect; exact Finset.sum_eq_zero fun ω _ => (IsEmpty.false ω).elim
    rw [h0]
    exact Finset.prod_nonneg fun k _ => Real.rpow_nonneg
      (expect_nonneg P fun ω => pow_nonneg (hg k ω) r) _

/-- Lemma 2.2: Read-`r` lower-tail concentration bound. -/
theorem read_r_lower_tail {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProdDist ι α) (r : ℕ) (hr : 1 ≤ r)
    (X : κ → (∀ i, α i) → ℝ)
    (hX0 : ∀ k ω, 0 ≤ X k ω) (hX1 : ∀ k ω, X k ω ≤ 1)
    (S : κ → Finset ι) (hdep : ∀ k, DependsOn (S k) (X k))
    (hread : ∀ i : ι, (Finset.univ.filter (fun k => i ∈ S k)).card ≤ r) :
    prob P (fun ω => ∑ k, X k ω ≤ (∑ k, expect P (X k)) / 2) ≤
      Real.exp (-(∑ k, expect P (X k)) / (8 * (r : ℝ))) := by
  let μ := ∑ k, expect P (X k)
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun k _ => expect_nonneg P (hX0 k)
  let g : κ → (∀ i, α i) → ℝ := fun k ω => Real.exp (-(X k ω) / (r : ℝ))
  have hmarkov : prob P (fun ω => ∑ k, X k ω ≤ μ / 2) ≤
      expect P (fun ω => ∏ k, g k ω) / Real.exp (-μ / (2 * (r : ℝ))) := by
    have hev : ∀ ω, (∑ k, X k ω ≤ μ / 2) →
        Real.exp (-μ / (2 * (r : ℝ))) ≤ ∏ k, g k ω := by
      intro ω hle
      dsimp [g]
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have : ∑ k, -(X k ω) / (r : ℝ) = -(∑ k, X k ω) / (r : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [this]
      have h1 : -(μ / 2) ≤ -(∑ k, X k ω) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hrpos.le
      linarith [show -(μ / 2) / (r : ℝ) = -μ / (2 * (r : ℝ)) by ring]
    exact (prob_mono P hev).trans
      (markov_ineq P (fun ω => Finset.prod_nonneg fun k _ => (Real.exp_pos _).le)
        (Real.exp_pos _))
  have hholder := product_holder P r hr g (fun k ω => (Real.exp_pos _).le) S
    (fun k ω₁ ω₂ h => by dsimp [g]; rw [hdep k ω₁ ω₂ h]) hread
  have hfac : ∀ k, (expect P (fun ω => (g k ω) ^ r)) ^ ((1 : ℝ) / (r : ℝ)) ≤
      Real.exp (-(1 - Real.exp (-1)) * expect P (X k) / (r : ℝ)) := by
    intro k
    have hpow : ∀ ω, (g k ω) ^ r = Real.exp (-(X k ω)) := fun ω => by
      dsimp [g]
      rw [← Real.exp_nat_mul]
      congr 1; field_simp
    have hpt : ∀ ω, (g k ω) ^ r ≤ 1 - (1 - Real.exp (-1)) * X k ω := by
      intro ω
      rw [hpow ω]
      have h := exp_mul_le_one_add_mul (t := -1) (hX0 k ω) (hX1 k ω)
      have hm : (-1 : ℝ) * X k ω = -(X k ω) := by ring
      rw [hm] at h
      linarith
    have hexp_le : expect P (fun ω => (g k ω) ^ r) ≤
        Real.exp (-(1 - Real.exp (-1)) * expect P (X k)) := by
      calc expect P (fun ω => (g k ω) ^ r)
          ≤ expect P (fun ω => 1 - (1 - Real.exp (-1)) * X k ω) := expect_mono P hpt
        _ = 1 - (1 - Real.exp (-1)) * expect P (X k) := by
            rw [expect_sub, expect_const, expect_const_mul]
        _ ≤ Real.exp (-((1 - Real.exp (-1)) * expect P (X k))) := one_sub_le_exp_neg _
        _ = Real.exp (-(1 - Real.exp (-1)) * expect P (X k)) := by ring_nf
    calc (expect P (fun ω => (g k ω) ^ r)) ^ ((1 : ℝ) / (r : ℝ))
        ≤ (Real.exp (-(1 - Real.exp (-1)) * expect P (X k))) ^ ((1 : ℝ) / (r : ℝ)) :=
          Real.rpow_le_rpow (expect_nonneg P fun ω => pow_nonneg (Real.exp_pos _).le r)
            hexp_le (by positivity)
      _ = Real.exp (-(1 - Real.exp (-1)) * expect P (X k) / (r : ℝ)) := by
          rw [← Real.exp_mul]; ring_nf
  have hprod_le : ∏ k, (expect P (fun ω => (g k ω) ^ r)) ^ ((1 : ℝ) / (r : ℝ)) ≤
      Real.exp (-(1 - Real.exp (-1)) * μ / (r : ℝ)) := by
    calc ∏ k, (expect P (fun ω => (g k ω) ^ r)) ^ ((1 : ℝ) / (r : ℝ))
        ≤ ∏ k, Real.exp (-(1 - Real.exp (-1)) * expect P (X k) / (r : ℝ)) :=
          Finset.prod_le_prod₀
            (fun k _ => Real.rpow_nonneg
              (expect_nonneg P fun ω => pow_nonneg (Real.exp_pos _).le r) _)
            (fun k _ => hfac k)
      _ = Real.exp (∑ k, -(1 - Real.exp (-1)) * expect P (X k) / (r : ℝ)) := by
          rw [Real.exp_sum]
      _ = Real.exp (-(1 - Real.exp (-1)) * μ / (r : ℝ)) := by
          congr 1
          rw [← Finset.sum_div, ← Finset.mul_sum]
  have hconst : (1 : ℝ) / 8 ≤ 1 - Real.exp (-1) - 1 / 2 := by
    rw [Real.exp_neg]
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ < 3 / 8 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  calc prob P (fun ω => ∑ k, X k ω ≤ μ / 2)
      ≤ expect P (fun ω => ∏ k, g k ω) / Real.exp (-μ / (2 * (r : ℝ))) := hmarkov
    _ ≤ Real.exp (-(1 - Real.exp (-1)) * μ / (r : ℝ)) / Real.exp (-μ / (2 * (r : ℝ))) :=
        div_le_div_of_nonneg_right (hholder.trans hprod_le) (Real.exp_pos _).le
    _ = Real.exp (-(1 - Real.exp (-1) - 1 / 2) * μ / (r : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-μ / (8 * (r : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have h1 : -(1 - Real.exp (-1) - 1 / 2) * μ ≤ -(1 / 8 : ℝ) * μ := by nlinarith
        have h2 := div_le_div_of_nonneg_right h1 hrpos.le
        linarith [show -(1 / 8 : ℝ) * μ / (r : ℝ) = -μ / (8 * (r : ℝ)) by ring]

/- ### Chernoff / Binomial Tail Bounds for Independent `[0,1]` Variables -/

private lemma indep_exp_mgf_le {κ : Type*} [DecidableEq κ] (P : ProdDist ι α)
    (I : Finset κ) (S : κ → Finset ι) (X : κ → (∀ i, α i) → ℝ)
    (hX0 : ∀ k ∈ I, ∀ ω, 0 ≤ X k ω) (hX1 : ∀ k ∈ I, ∀ ω, X k ω ≤ 1)
    (hdep : ∀ k ∈ I, DependsOn (S k) (X k))
    (hd : (I : Set κ).PairwiseDisjoint S) (t : ℝ) :
    expect P (fun ω => Real.exp (t * ∑ k ∈ I, X k ω)) ≤
      Real.exp ((Real.exp t - 1) * ∑ k ∈ I, expect P (X k)) := by
  have hrew : (fun ω => Real.exp (t * ∑ k ∈ I, X k ω)) =
      fun ω => ∏ k ∈ I, Real.exp (t * X k ω) := by
    funext ω; rw [Finset.mul_sum, Real.exp_sum]
  rw [hrew, expect_prod_of_pairwise_disjoint P I S (fun k ω => Real.exp (t * X k ω))
    (fun k hk ω₁ ω₂ h => by dsimp; rw [hdep k hk ω₁ ω₂ h]) hd]
  calc ∏ k ∈ I, expect P (fun ω => Real.exp (t * X k ω))
      ≤ ∏ k ∈ I, Real.exp ((Real.exp t - 1) * expect P (X k)) := by
        refine Finset.prod_le_prod₀ (fun k _ => expect_nonneg P fun ω => (Real.exp_pos _).le) ?_
        intro k hk
        calc expect P (fun ω => Real.exp (t * X k ω))
            ≤ expect P (fun ω => 1 + (Real.exp t - 1) * X k ω) :=
              expect_mono P fun ω => exp_mul_le_one_add_mul (hX0 k hk ω) (hX1 k hk ω)
          _ = 1 + (Real.exp t - 1) * expect P (X k) := by
              rw [expect_add, expect_const, expect_const_mul]
          _ ≤ Real.exp ((Real.exp t - 1) * expect P (X k)) := by
              linarith [Real.add_one_le_exp ((Real.exp t - 1) * expect P (X k))]
    _ = Real.exp ((Real.exp t - 1) * ∑ k ∈ I, expect P (X k)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]

/-- Chernoff lower tail: `P(∑ X_k ≤ (1 - δ) μ) ≤ exp(-δ² μ / 2)`. -/
theorem chernoff_lower_tail {κ : Type*} [DecidableEq κ] (P : ProdDist ι α)
    (I : Finset κ) (S : κ → Finset ι) (X : κ → (∀ i, α i) → ℝ)
    (hX0 : ∀ k ∈ I, ∀ ω, 0 ≤ X k ω) (hX1 : ∀ k ∈ I, ∀ ω, X k ω ≤ 1)
    (hdep : ∀ k ∈ I, DependsOn (S k) (X k))
    (hd : (I : Set κ).PairwiseDisjoint S)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    prob P (fun ω => ∑ k ∈ I, X k ω ≤ (1 - δ) * ∑ k ∈ I, expect P (X k)) ≤
      Real.exp (-(δ ^ 2 * (∑ k ∈ I, expect P (X k)) / 2)) := by
  let μ := ∑ k ∈ I, expect P (X k)
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun k hk => expect_nonneg P (hX0 k hk)
  have hmarkov : prob P (fun ω => ∑ k ∈ I, X k ω ≤ (1 - δ) * μ) ≤
      expect P (fun ω => Real.exp (-δ * ∑ k ∈ I, X k ω)) / Real.exp (-δ * ((1 - δ) * μ)) := by
    have hev : ∀ ω, ∑ k ∈ I, X k ω ≤ (1 - δ) * μ →
        Real.exp (-δ * ((1 - δ) * μ)) ≤ Real.exp (-δ * ∑ k ∈ I, X k ω) := fun ω h =>
      Real.exp_le_exp.mpr (by nlinarith)
    exact (prob_mono P hev).trans
      (markov_ineq P (fun ω => (Real.exp_pos _).le) (Real.exp_pos _))
  have hmgf := indep_exp_mgf_le P I S X hX0 hX1 hdep hd (-δ)
  -- Elementary bound: exp(-δ) - 1 + δ(1 - δ) ≤ -δ²/2 for 0 ≤ δ ≤ 1
  have hexp_bound : Real.exp (-δ) - 1 + δ * (1 - δ) ≤ -(δ ^ 2 / 2) := by
    -- Real.exp (-δ) ≤ 1 - δ + δ²/2 for δ ≥ 0
    have hquad : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
      have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
        intro t ht
        let f : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
        have hf' : ∀ x, HasDerivAt f (x - 1 + Real.exp (-x)) x := by
          intro x
          have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (0 - 1 + 2 * x ^ (2 - 1) / 2) x :=
            ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
              ((hasDerivAt_pow 2 x).div_const 2)
          have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
            (hasDerivAt_id x).neg.exp
          have hsub : HasDerivAt f (0 - 1 + 2 * x ^ (2 - 1) / 2 - Real.exp (-x) * (-1)) x :=
            h1.sub h2
          rwa [show (0 - 1 + 2 * x ^ (2 - 1) / 2 - Real.exp (-x) * (-1) : ℝ) =
              x - 1 + Real.exp (-x) by ring] at hsub
        have hmono : MonotoneOn f (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun x _ => (hf' x).continuousAt.continuousWithinAt)
            (fun x _ => (hf' x).differentiableAt.differentiableWithinAt) ?_
          intro x _
          rw [(hf' x).deriv]
          linarith [one_sub_le_exp_neg x]
        have h0 : f 0 = 0 := by simp [f]
        have hge : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        dsimp [f] at hge h0
        linarith
      exact h1 δ hδ0
    linarith
  calc prob P (fun ω => ∑ k ∈ I, X k ω ≤ (1 - δ) * μ)
      ≤ expect P (fun ω => Real.exp (-δ * ∑ k ∈ I, X k ω)) /
          Real.exp (-δ * ((1 - δ) * μ)) := hmarkov
    _ ≤ Real.exp ((Real.exp (-δ) - 1) * μ) / Real.exp (-δ * ((1 - δ) * μ)) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp ((Real.exp (-δ) - 1 + δ * (1 - δ)) * μ) := by
        rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(δ ^ 2 * μ / 2)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hexp_bound hμ0
        linarith

/-- Chernoff upper tail: `P(∑ X_k ≥ (1 + δ) μ) ≤ exp(-δ² μ / (2 + δ))`. -/
theorem chernoff_upper_tail {κ : Type*} [DecidableEq κ] (P : ProdDist ι α)
    (I : Finset κ) (S : κ → Finset ι) (X : κ → (∀ i, α i) → ℝ)
    (hX0 : ∀ k ∈ I, ∀ ω, 0 ≤ X k ω) (hX1 : ∀ k ∈ I, ∀ ω, X k ω ≤ 1)
    (hdep : ∀ k ∈ I, DependsOn (S k) (X k))
    (hd : (I : Set κ).PairwiseDisjoint S)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    prob P (fun ω => (1 + δ) * ∑ k ∈ I, expect P (X k) ≤ ∑ k ∈ I, X k ω) ≤
      Real.exp (-(δ ^ 2 * (∑ k ∈ I, expect P (X k)) / (2 + δ))) := by
  let μ := ∑ k ∈ I, expect P (X k)
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun k hk => expect_nonneg P (hX0 k hk)
  let t : ℝ := Real.log (1 + δ)
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmarkov : prob P (fun ω => (1 + δ) * μ ≤ ∑ k ∈ I, X k ω) ≤
      expect P (fun ω => Real.exp (t * ∑ k ∈ I, X k ω)) / Real.exp (t * ((1 + δ) * μ)) := by
    have hev : ∀ ω, (1 + δ) * μ ≤ ∑ k ∈ I, X k ω →
        Real.exp (t * ((1 + δ) * μ)) ≤ Real.exp (t * ∑ k ∈ I, X k ω) := fun ω h =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht0)
    exact (prob_mono P hev).trans
      (markov_ineq P (fun ω => (Real.exp_pos _).le) (Real.exp_pos _))
  have hmgf := indep_exp_mgf_le P I S X hX0 hX1 hdep hd t
  -- Classic inequality: δ - (1 + δ) log(1 + δ) ≤ -δ² / (2 + δ) for δ ≥ 0
  have hlog_ineq : δ - (1 + δ) * Real.log (1 + δ) ≤ -(δ ^ 2 / (2 + δ)) := by
    let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 + x)
    have hg' : ∀ x > -1, HasDerivAt g (Real.log (1 + x) - x * (4 + x) / (2 + x) ^ 2) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith
      have hx2 : (2 + x) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
        have ha : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := ha.log hx1.ne'
        have hm := ha.mul hb
        rwa [show 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) = Real.log (1 + x) + 1 by
          field_simp [hx1.ne']] at hm
      have h2 : HasDerivAt (fun y => y ^ 2 / (2 + y)) (x * (4 + x) / (2 + x) ^ 2) x := by
        have ha : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
          have hp := hasDerivAt_pow 2 x
          rwa [show (2 : ℕ) * x ^ (2 - 1) = 2 * x by ring] at hp
        have hb : HasDerivAt (fun y => 2 + y) 1 x := (hasDerivAt_id x).const_add 2
        have hd := ha.div hb hx2
        rwa [show (2 * x * (2 + x) - x ^ 2 * 1) / (2 + x) ^ 2 = x * (4 + x) / (2 + x) ^ 2 by
          ring] at hd
      have hsub := (h1.sub (hasDerivAt_id x)).sub h2
      rwa [show Real.log (1 + x) + 1 - 1 - x * (4 + x) / (2 + x) ^ 2 =
          Real.log (1 + x) - x * (4 + x) / (2 + x) ^ 2 by ring] at hsub
    let g1 : ℝ → ℝ := fun x => Real.log (1 + x) - x * (4 + x) / (2 + x) ^ 2
    have hg1' : ∀ x > -1,
        HasDerivAt g1 ((4 * x + 6 * x ^ 2 + x ^ 3) / ((1 + x) * (2 + x) ^ 3)) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith
      have hx2 : (2 + x) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x :=
        ((hasDerivAt_id x).const_add 1).log hx1.ne'
      have h2 : HasDerivAt (fun y => y * (4 + y) / (2 + y) ^ 2)
          (8 / (2 + x) ^ 3) x := by
        have ha : HasDerivAt (fun y => y * (4 + y)) (4 + 2 * x) x := by
          have hb : HasDerivAt (fun y => 4 + y) 1 x := (hasDerivAt_id x).const_add 4
          have hm := (hasDerivAt_id' x).mul hb
          rwa [show 1 * (4 + x) + x * 1 = 4 + 2 * x by ring] at hm
        have hb : HasDerivAt (fun y => (2 + y) ^ 2) (2 * (2 + x)) x := by
          have hc : HasDerivAt (fun y => 2 + y) 1 x := (hasDerivAt_id x).const_add 2
          have hp := hc.pow 2
          rwa [show (2 : ℕ) * (2 + x) ^ (2 - 1) * 1 = 2 * (2 + x) by ring] at hp
        have hd := ha.div hb (pow_ne_zero 2 hx2)
        rwa [show ((4 + 2 * x) * (2 + x) ^ 2 - x * (4 + x) * (2 * (2 + x))) / ((2 + x) ^ 2) ^ 2 =
            8 / (2 + x) ^ 3 by field_simp [hx2]; ring] at hd
      have hsub := h1.sub h2
      rwa [show 1 / (1 + x) - 8 / (2 + x) ^ 3 =
          (4 * x + 6 * x ^ 2 + x ^ 3) / ((1 + x) * (2 + x) ^ 3) by
        field_simp [hx1.ne', hx2]; ring] at hsub
    have hg1_mono : MonotoneOn g1 (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hg1' x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
        (fun x hx => (hg1' x (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt
          |>.differentiableWithinAt) ?_
      intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hg1' x (by linarith)).deriv]
      positivity
    have hg1_nonneg : ∀ x ≥ (0 : ℝ), 0 ≤ g1 x := fun x hx => by
      have h0 : g1 0 = 0 := by simp [g1]
      linarith [hg1_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx]
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hg' x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
        (fun x hx => (hg' x (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt
          |>.differentiableWithinAt) ?_
      intro x hx
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hg' x (by linarith)).deriv]
      exact hg1_nonneg x hx0
    have hg0 : g 0 = 0 := by simp [g]
    have hgδ := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hδ0) hδ0
    dsimp [g] at hgδ hg0
    linarith
  have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  calc prob P (fun ω => (1 + δ) * μ ≤ ∑ k ∈ I, X k ω)
      ≤ expect P (fun ω => Real.exp (t * ∑ k ∈ I, X k ω)) / Real.exp (t * ((1 + δ) * μ)) :=
        hmarkov
    _ ≤ Real.exp ((Real.exp t - 1) * μ) / Real.exp (t * ((1 + δ) * μ)) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp ((δ - (1 + δ) * Real.log (1 + δ)) * μ) := by
        rw [← Real.exp_sub, hexpt]; congr 1; dsimp [t]; ring
    _ ≤ Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_right hlog_ineq hμ0
        have hrew : -(δ ^ 2 / (2 + δ)) * μ = -(δ ^ 2 * μ / (2 + δ)) := by ring
        linarith

/-- Large-deviation Chernoff upper tail: for `0 < μ ≤ s`, `P(∑ X_k ≥ s) ≤ (e μ / s)^s`. -/
theorem chernoff_upper_tail_ge {κ : Type*} [DecidableEq κ] (P : ProdDist ι α)
    (I : Finset κ) (S : κ → Finset ι) (X : κ → (∀ i, α i) → ℝ)
    (hX0 : ∀ k ∈ I, ∀ ω, 0 ≤ X k ω) (hX1 : ∀ k ∈ I, ∀ ω, X k ω ≤ 1)
    (hdep : ∀ k ∈ I, DependsOn (S k) (X k))
    (hd : (I : Set κ).PairwiseDisjoint S)
    {s : ℝ} (hμ : 0 < ∑ k ∈ I, expect P (X k)) (hs : ∑ k ∈ I, expect P (X k) ≤ s) :
    prob P (fun ω => s ≤ ∑ k ∈ I, X k ω) ≤
      (Real.exp 1 * (∑ k ∈ I, expect P (X k)) / s) ^ s := by
  let μ := ∑ k ∈ I, expect P (X k)
  have hspos : 0 < s := lt_of_lt_of_le hμ hs
  let t : ℝ := Real.log (s / μ)
  have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hμ).mpr hs)
  have hmarkov : prob P (fun ω => s ≤ ∑ k ∈ I, X k ω) ≤
      expect P (fun ω => Real.exp (t * ∑ k ∈ I, X k ω)) / Real.exp (t * s) := by
    have hev : ∀ ω, s ≤ ∑ k ∈ I, X k ω →
        Real.exp (t * s) ≤ Real.exp (t * ∑ k ∈ I, X k ω) := fun ω h =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht0)
    exact (prob_mono P hev).trans
      (markov_ineq P (fun ω => (Real.exp_pos _).le) (Real.exp_pos _))
  have hmgf := indep_exp_mgf_le P I S X hX0 hX1 hdep hd t
  have hexpt : Real.exp t = s / μ := Real.exp_log (div_pos hspos hμ)
  calc prob P (fun ω => s ≤ ∑ k ∈ I, X k ω)
      ≤ expect P (fun ω => Real.exp (t * ∑ k ∈ I, X k ω)) / Real.exp (t * s) := hmarkov
    _ ≤ Real.exp ((Real.exp t - 1) * μ) / Real.exp (t * s) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (s - μ - s * Real.log (s / μ)) := by
        rw [← Real.exp_sub, hexpt]; congr 1; dsimp [t]
        have hμne : μ ≠ 0 := hμ.ne'
        field_simp [hμne]
    _ ≤ Real.exp (s - s * Real.log (s / μ)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = (Real.exp 1 * μ / s) ^ s := by
        rw [Real.rpow_def_of_pos (by positivity)]
        congr 1
        rw [Real.log_div (by positivity) hspos.ne', Real.log_mul (Real.exp_pos 1).ne' hμ.ne',
          Real.log_exp, Real.log_div hspos.ne' hμ.ne']
        ring

/-- Two-sided Chernoff additive deviation bound for `0 ≤ ε ≤ 1`. -/
theorem chernoff_two_sided {κ : Type*} [DecidableEq κ] (P : ProdDist ι α)
    (I : Finset κ) (S : κ → Finset ι) (X : κ → (∀ i, α i) → ℝ)
    (hX0 : ∀ k ∈ I, ∀ ω, 0 ≤ X k ω) (hX1 : ∀ k ∈ I, ∀ ω, X k ω ≤ 1)
    (hdep : ∀ k ∈ I, DependsOn (S k) (X k))
    (hd : (I : Set κ).PairwiseDisjoint S)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    prob P (fun ω => ε * ∑ k ∈ I, expect P (X k) ≤ |∑ k ∈ I, X k ω - ∑ k ∈ I, expect P (X k)|) ≤
      2 * Real.exp (-(ε ^ 2 * (∑ k ∈ I, expect P (X k)) / 3)) := by
  let μ := ∑ k ∈ I, expect P (X k)
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun k hk => expect_nonneg P (hX0 k hk)
  have hor : ∀ ω, ε * μ ≤ |∑ k ∈ I, X k ω - μ| →
      (∑ k ∈ I, X k ω ≤ (1 - ε) * μ) ∨ ((1 + ε) * μ ≤ ∑ k ∈ I, X k ω) := by
    intro ω h
    rcases le_abs.mp h with h1 | h2
    · right; linarith
    · left; linarith
  have hlow := chernoff_lower_tail P I S X hX0 hX1 hdep hd hε0 hε1
  have hhigh := chernoff_upper_tail P I S X hX0 hX1 hdep hd hε0
  have hle1 : Real.exp (-(ε ^ 2 * μ / 2)) ≤ Real.exp (-(ε ^ 2 * μ / 3)) := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ ε ^ 2 * μ := by positivity
    linarith
  have hle2 : Real.exp (-(ε ^ 2 * μ / (2 + ε))) ≤ Real.exp (-(ε ^ 2 * μ / 3)) := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ ε ^ 2 * μ := by positivity
    have hdiv : ε ^ 2 * μ / 3 ≤ ε ^ 2 * μ / (2 + ε) :=
      div_le_div_of_nonneg_left hnn (by linarith) (by linarith)
    linarith
  calc prob P (fun ω => ε * μ ≤ |∑ k ∈ I, X k ω - μ|)
      ≤ prob P (fun ω => (∑ k ∈ I, X k ω ≤ (1 - ε) * μ) ∨ ((1 + ε) * μ ≤ ∑ k ∈ I, X k ω)) :=
        prob_mono P hor
    _ ≤ prob P (fun ω => ∑ k ∈ I, X k ω ≤ (1 - ε) * μ) +
        prob P (fun ω => (1 + ε) * μ ≤ ∑ k ∈ I, X k ω) := prob_or_le P _ _
    _ ≤ Real.exp (-(ε ^ 2 * μ / 2)) + Real.exp (-(ε ^ 2 * μ / (2 + ε))) :=
        add_le_add hlow hhigh
    _ ≤ Real.exp (-(ε ^ 2 * μ / 3)) + Real.exp (-(ε ^ 2 * μ / 3)) := add_le_add hle1 hle2
    _ = 2 * Real.exp (-(ε ^ 2 * μ / 3)) := by ring

end Split

end Erdos911
