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

public import Erdos620.Defs

/-!
# Finite Probability Infrastructure for Erdős Problem 620 (Upper Bound)

Elementary, measure-theory-free finite probability bounds used in the upper-bound construction
for Erdős Problem 620, including:

1. Combinatorial and real inequalities (`choose_le_mul_div_pow`, `one_sub_le_exp_neg`,
   `binom_upper_tail_le`, `exists_of_weighted_prob_lt_one`) and exact moment/variance
   identities for independent Bernoulli weights (`bernWeight`).
2. Product weights on i.i.d. `Option (Fin 3)` colorings (`optWeight`, `rowWeight`, `matWeight`),
   marginal subset probabilities, single-row triangle-miss bounds, and Lemma 4.1
   (`prob_QA_small_le`).
3. Uniform function counting bounds for max bucket size (Lemma 3.2b), projection coverage
   (Observation 3.2), and existence of good map pairs (`exists_good_maps`).
-/

@[expose] public section

namespace Erdos620.Upper

/-! ### 1. Elementary Combinatorial & Real Bounds -/

/-- Upper bound on binomial coefficients: $\binom{n}{k} \le (e n / k)^k$ for $k \ge 1$. -/
theorem choose_le_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hreal : ((k.factorial * n.choose k : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
      exact Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (le_of_lt hk_pos) i) (by positivity))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have h3 : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
    rwa [div_le_iff₀ hfact_pos] at h2
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h4 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤
      (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have h5 : (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) =
      (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
  have h6 : (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) ≤
      (Real.exp 1) ^ k * (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
  linarith

/-- Elementary exponential bound $1 - x \le e^{-x}$. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Elementary upper-tail bound for a binomial sum:
$\sum_{j=h}^m \binom{m}{j} q^j (1-q)^{m-j} \le 2^m q^h$ for $q \in [0, 1]$. -/
theorem binom_upper_tail_le (m h : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
      (2 : ℝ) ^ m * q ^ h := by
  have h1mq0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1mq1 : 1 - q ≤ 1 := by linarith
  calc
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)
      ≤ ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        have hle : h ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow1 : (1 - q) ^ (m - j) ≤ 1 := pow_le_one₀ h1mq0 h1mq1
        have hpow2 : q ^ j ≤ q ^ h := pow_le_pow_of_le_one hq0 hq1 hle
        have hmul : (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
            (m.choose j : ℝ) * q ^ j * 1 :=
          mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))
        have hmul2 : (m.choose j : ℝ) * q ^ j ≤ (m.choose j : ℝ) * q ^ h :=
          mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _)
        linarith
    _ = (∑ j ∈ Finset.Icc h m, (m.choose j : ℝ)) * q ^ h := by
        rw [Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * q ^ h := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 h)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
        · intro j _ _
          exact Nat.cast_nonneg _
    _ = (2 : ℝ) ^ m * q ^ h := by
        have hsum : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hsum]

/-- Probabilistic method extraction: if a normalized weight on a finite space puts mass $< 1$ on
`¬ P`, then some outcome satisfies `P`. -/
theorem exists_of_weighted_prob_lt_one {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : Ω → Prop) [DecidablePred P]
    (hlt : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω), w ω < 1) :
    ∃ ω, P ω := by
  by_contra h
  push Not at h
  have hfilt : Finset.univ.filter (fun ω => ¬ P ω) = Finset.univ := by
    ext ω
    simp [h ω]
  rw [hfilt, hsum] at hlt
  exact lt_irrefl 1 hlt

/-- Independent Bernoulli product weight of a subset `T : Finset ι` under marginal
probabilities `q : ι → ℝ`. -/
noncomputable def bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (T : Finset ι) : ℝ :=
  (∏ i ∈ T, q i) * (∏ i ∈ Finset.univ \ T, (1 - q i))

/-- `bernWeight q T` is nonnegative when every `q i ∈ [0, 1]`. -/
theorem bernWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset ι) :
    0 ≤ bernWeight q T := by
  unfold bernWeight
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => (hq i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)

/-- Marginal probability that an independent Bernoulli subset contains a given set `A`. -/
theorem sum_bernWeight_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (A : Finset ι) :
    ∑ T : Finset ι, (if A ⊆ T then bernWeight q T else 0) = ∏ i ∈ A, q i := by
  let S : Finset ι := Finset.univ \ A
  have hprod : ∏ i ∈ S, (q i + (1 - q i)) =
      ∑ U ∈ S.powerset, (∏ i ∈ U, q i) * (∏ i ∈ S \ U, (1 - q i)) :=
    Finset.prod_add q (fun i => 1 - q i) S
  have hS1 : ∏ i ∈ S, (q i + (1 - q i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => by ring
  rw [hS1] at hprod
  have hbij : ∑ T : Finset ι, (if A ⊆ T then bernWeight q T else 0) =
      ∑ U ∈ S.powerset, bernWeight q (A ∪ U) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun U => A ∪ U) ?_ ?_ ?_ ?_
    · intro U _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_left
    · intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      have hdisj₁ : Disjoint A U₁ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₁) Finset.disjoint_sdiff
      have hdisj₂ : Disjoint A U₂ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₂) Finset.disjoint_sdiff
      ext x
      constructor
      · intro hx
        have hx' : x ∈ A ∪ U₂ := heq ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₂
        · exact absurd hx (Finset.disjoint_left.mp hdisj₁ hxA)
        · exact hxU₂
      · intro hx
        have hx' : x ∈ A ∪ U₁ := heq.symm ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₁
        · exact absurd hx (Finset.disjoint_left.mp hdisj₂ hxA)
        · exact hxU₁
    · intro T hT
      have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
      refine ⟨T \ A, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · exact Finset.union_sdiff_of_subset hAT
    · intro _ _
      rfl
  rw [hbij]
  have hterm : ∀ U ∈ S.powerset,
      bernWeight q (A ∪ U) =
        (∏ i ∈ A, q i) * ((∏ i ∈ U, q i) * (∏ i ∈ S \ U, (1 - q i))) := by
    intro U hU
    have hdisj : Disjoint A U :=
      Disjoint.mono_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff
    have hsdiff : Finset.univ \ (A ∪ U) = S \ U := by
      ext x
      simp [S, Finset.mem_sdiff, Finset.mem_union, not_or]
    unfold bernWeight
    rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hprod, mul_one]

/-- The independent Bernoulli weights sum to `1`. -/
theorem sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T = 1 := by
  have h := sum_bernWeight_subset q (∅ : Finset ι)
  simpa using h

/-- Marginal probability that `i ∈ T` under `bernWeight q`. -/
theorem sum_bernWeight_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i : ι) :
    ∑ T : Finset ι, (if i ∈ T then bernWeight q T else 0) = q i := by
  have h := sum_bernWeight_subset q ({i} : Finset ι)
  simpa [Finset.singleton_subset_iff] using h

/-- Joint probability that `i ∈ T ∧ j ∈ T` for `i ≠ j` under `bernWeight q`. -/
theorem sum_bernWeight_mem_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i j : ι) (hij : i ≠ j) :
    ∑ T : Finset ι, (if i ∈ T ∧ j ∈ T then bernWeight q T else 0) = q i * q j := by
  have h := sum_bernWeight_subset q ({i, j} : Finset ι)
  have hsub : ∀ T : Finset ι, ({i, j} : Finset ι) ⊆ T ↔ i ∈ T ∧ j ∈ T := by
    intro T
    simp [Finset.insert_subset_iff]
  simpa [hsub, Finset.prod_pair hij] using h

/-- Expected cardinality of `T` under `bernWeight q`. -/
theorem sum_bernWeight_card {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T * (T.card : ℝ) = ∑ i : ι, q i := by
  have hcard : ∀ T : Finset ι,
      bernWeight q T * (T.card : ℝ) = ∑ i : ι, (if i ∈ T then bernWeight q T else 0) := by
    intro T
    have hc : (T.card : ℝ) = ∑ i : ι, (if i ∈ T then (1 : ℝ) else 0) := by
      simp
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => sum_bernWeight_mem q i

/-- Variance identity for `T.card` under `bernWeight q`. -/
theorem sum_bernWeight_card_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T * ((T.card : ℝ) - ∑ i : ι, q i) ^ 2 =
      ∑ i : ι, q i * (1 - q i) := by
  set μ : ℝ := ∑ i : ι, q i
  have hsq : ∑ T : Finset ι, bernWeight q T * (T.card : ℝ) ^ 2 =
      ∑ i : ι, ∑ j : ι, (if i = j then q i else q i * q j) := by
    have hterm : ∀ T : Finset ι,
        bernWeight q T * (T.card : ℝ) ^ 2 =
          ∑ i : ι, ∑ j : ι, (if i ∈ T ∧ j ∈ T then bernWeight q T else 0) := by
      intro T
      have hc : (T.card : ℝ) = ∑ i : ι, (if i ∈ T then (1 : ℝ) else 0) := by
        simp
      rw [sq, hc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simpa using sum_bernWeight_mem q i
    · simp only [hij, ↓reduceIte]
      exact sum_bernWeight_mem_pair q i j hij
  have hpair_sum :
      ∑ i : ι, ∑ j : ι, (if i = j then q i else q i * q j) =
        (∑ i : ι, q i * (1 - q i)) + μ ^ 2 := by
    have hμsq : μ ^ 2 = ∑ i : ι, ∑ j : ι, q i * q j := by
      rw [sq, Finset.sum_mul_sum]
    rw [hμsq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : ι, (if i = j then q i else q i * q j) =
        q i - q i * q i + ∑ j : ι, q i * q j := by
      have hterm : ∀ j : ι, (if i = j then q i else q i * q j) =
          q i * q j + (if i = j then q i - q i * q i else 0) := by
        intro j
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit]
    ring
  have hexpand : ∀ T : Finset ι,
      bernWeight q T * ((T.card : ℝ) - μ) ^ 2 =
        bernWeight q T * (T.card : ℝ) ^ 2 - 2 * μ * (bernWeight q T * (T.card : ℝ)) +
          μ ^ 2 * bernWeight q T := by
    intro T; ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsq, hpair_sum, sum_bernWeight_card, sum_bernWeight]
  ring

/-! ### 2. Product Weight on i.i.d. `Option (Fin 3)` Colorings -/

/-- Single-coordinate probability weight on `Option (Fin 3)`: `none` has weight `1 - p`,
and each of the 3 colors `some a` has weight `p / 3`. -/
noncomputable def optWeight (p : ℝ) : Option (Fin 3) → ℝ
  | none => 1 - p
  | some _ => p / 3

/-- Product weight on a single coloring row `Fin N → Option (Fin 3)`. -/
noncomputable def rowWeight (p : ℝ) {N : ℕ} (c : Fin N → Option (Fin 3)) : ℝ :=
  ∏ u : Fin N, optWeight p (c u)

/-- Product weight on an `m × N` coloring matrix `Fin m → Fin N → Option (Fin 3)`. -/
noncomputable def matWeight (p : ℝ) {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) : ℝ :=
  ∏ i : Fin m, rowWeight p (c i)

/-- `optWeight p x` is nonnegative for `p ∈ [0, 1]`. -/
theorem optWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Option (Fin 3)) :
    0 ≤ optWeight p x := by
  cases x with
  | none => exact sub_nonneg.mpr hp1
  | some _ => exact div_nonneg hp0 (by norm_num)

/-- `optWeight p` sums to `1`. -/
theorem sum_optWeight (p : ℝ) : ∑ x : Option (Fin 3), optWeight p x = 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  simp only [optWeight]
  ring

/-- `rowWeight p c` is nonnegative for `p ∈ [0, 1]`. -/
theorem rowWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ}
    (c : Fin N → Option (Fin 3)) : 0 ≤ rowWeight p c :=
  Finset.prod_nonneg fun u _ => optWeight_nonneg hp0 hp1 (c u)

/-- `rowWeight p` sums to `1`. -/
theorem sum_rowWeight (p : ℝ) (N : ℕ) :
    ∑ c : Fin N → Option (Fin 3), rowWeight p c = 1 := by
  unfold rowWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_optWeight p

/-- `matWeight p c` is nonnegative for `p ∈ [0, 1]`. -/
theorem matWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m N : ℕ}
    (c : Fin m → Fin N → Option (Fin 3)) : 0 ≤ matWeight p c :=
  Finset.prod_nonneg fun i _ => rowWeight_nonneg hp0 hp1 (c i)

/-- `matWeight p` sums to `1`. -/
theorem sum_matWeight (p : ℝ) (m N : ℕ) :
    ∑ c : Fin m → Fin N → Option (Fin 3), matWeight p c = 1 := by
  unfold matWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_rowWeight p N

/-- Marginal probability that all coordinates in `U` are active (`isSome`) in a random row. -/
theorem sum_rowWeight_subset (p : ℝ) {N : ℕ} (U : Finset (Fin N)) :
    ∑ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ U, (c u).isSome then rowWeight p c else 0) = p ^ U.card := by
  let f : Fin N → Option (Fin 3) → ℝ := fun u x =>
    if u ∈ U then (if x.isSome then optWeight p x else 0) else optWeight p x
  have hfactor : ∀ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ U, (c u).isSome then rowWeight p c else 0) = ∏ u : Fin N, f u (c u) := by
    intro c
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : u ∈ U
      · simp [f, hu, h u hu]
      · simp [f, hu]
    · push Not at h
      rcases h with ⟨u, hu, hnone⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [f, hu, hnone]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  have hcol : ∀ u : Fin N, ∑ x : Option (Fin 3), f u x = if u ∈ U then p else 1 := by
    intro u
    by_cases hu : u ∈ U
    · simp only [f, hu, ↓reduceIte, Fintype.sum_option, Fin.sum_univ_three, optWeight]
      norm_num
      ring
    · simp only [f, hu, ↓reduceIte]
      exact sum_optWeight p
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun u : Fin N => u ∈ U) = U := by
    ext u; simp
  rw [hfilt]

/-- Marginal probability that every row `i` is active on all coordinates in `S i`. -/
theorem sum_matWeight_subset (p : ℝ) {m N : ℕ} (S : Fin m → Finset (Fin N)) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if ∀ i, ∀ u ∈ S i, (c i u).isSome then matWeight p c else 0) =
        p ^ (∑ i : Fin m, (S i).card) := by
  let g : Fin m → (Fin N → Option (Fin 3)) → ℝ := fun i r =>
    if ∀ u ∈ S i, (r u).isSome then rowWeight p r else 0
  have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if ∀ i, ∀ u ∈ S i, (c i u).isSome then matWeight p c else 0) = ∏ i : Fin m, g i (c i) := by
    intro c
    split_ifs with h
    · unfold matWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (ite_eq_left (h i)).symm
    · push Not at h
      rcases h with ⟨i, u, hu, hnone⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hnot : ¬ ∀ v ∈ S i, (c i v).isSome := fun hall => hnone (hall u hu)
      simp only [g, hnot, ↓reduceIte]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  have hrow : ∀ i : Fin m, ∑ r : Fin N → Option (Fin 3), g i r = p ^ (S i).card :=
    fun i => sum_rowWeight_subset p (S i)
  simp_rw [hrow]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Predicate that coloring row `c` displays all three colors on `T`. -/
def hasTriOn {N : ℕ} (c : Fin N → Option (Fin 3)) (T : Finset (Fin N)) : Prop :=
  ∀ a : Fin 3, ∃ u ∈ T, c u = some a

instance instDecidableHasTriOn {N : ℕ} (c : Fin N → Option (Fin 3)) (T : Finset (Fin N)) :
    Decidable (hasTriOn c T) := by
  unfold hasTriOn
  infer_instance

/-- Exact probability that a random row omits a fixed color `a : Fin 3` on `T`. -/
theorem sum_rowWeight_avoid_color (p : ℝ) {N : ℕ} (T : Finset (Fin N)) (a : Fin 3) :
    ∑ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) = (1 - p / 3) ^ T.card := by
  let f : Fin N → Option (Fin 3) → ℝ := fun u x =>
    if u ∈ T then (if x ≠ some a then optWeight p x else 0) else optWeight p x
  have hfactor : ∀ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) = ∏ u : Fin N, f u (c u) := by
    intro c
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : u ∈ T
      · simp [f, hu, h u hu]
      · simp [f, hu]
    · push Not at h
      rcases h with ⟨u, hu, heq⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [f, hu, heq]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  have hcol : ∀ u : Fin N, ∑ x : Option (Fin 3), f u x = if u ∈ T then 1 - p / 3 else 1 := by
    intro u
    by_cases hu : u ∈ T
    · simp only [f, hu, ↓reduceIte]
      have hsplit : (∑ x : Option (Fin 3), (if x ≠ some a then optWeight p x else 0)) +
          optWeight p (some a) = ∑ x : Option (Fin 3), optWeight p x := by
        have hdecomp : ∀ x : Option (Fin 3),
            optWeight p x = (if x ≠ some a then optWeight p x else 0) +
              (if x = some a then optWeight p x else 0) := by
          intro x; split_ifs <;> simp_all
        conv_rhs => rw [Finset.sum_congr rfl fun x _ => hdecomp x, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      have hval : optWeight p (some a) = p / 3 := rfl
      rw [sum_optWeight, hval] at hsplit
      linarith
    · simp only [f, hu, ↓reduceIte]
      exact sum_optWeight p
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun u : Fin N => u ∈ T) = T := by
    ext u; simp
  rw [hfilt]

/-- Single-row triangle-miss probability bound:
$\mathbb{P}[\neg\mathrm{hasTriOn}(c, T)] \le 3 (1 - p/3)^{|T|}$. -/
theorem sum_rowWeight_no_triangle_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {N : ℕ} (T : Finset (Fin N)) :
    ∑ c : Fin N → Option (Fin 3),
      (if ¬ hasTriOn c T then rowWeight p c else 0) ≤ 3 * (1 - p / 3) ^ T.card := by
  calc
    ∑ c : Fin N → Option (Fin 3), (if ¬ hasTriOn c T then rowWeight p c else 0)
      ≤ ∑ c : Fin N → Option (Fin 3),
          ∑ a : Fin 3, (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) := by
        apply Finset.sum_le_sum
        intro c _
        have hnn : 0 ≤ rowWeight p c := rowWeight_nonneg hp0 hp1 c
        by_cases htri : hasTriOn c T
        · simp only [htri, not_true_eq_false, ↓reduceIte]
          exact Finset.sum_nonneg fun a _ => by split_ifs <;> linarith
        · simp only [htri, not_false_eq_true, ↓reduceIte]
          have hex : ∃ a : Fin 3, ∀ u ∈ T, c u ≠ some a := by
            unfold hasTriOn at htri
            push Not at htri
            exact htri
          rcases hex with ⟨a₀, ha₀⟩
          calc
            rowWeight p c
              = (if ∀ u ∈ T, c u ≠ some a₀ then rowWeight p c else 0) := (ite_eq_left ha₀).symm
            _ ≤ ∑ a : Fin 3, (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) :=
                Finset.single_le_sum
                  (f := fun a : Fin 3 => if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0)
                  (fun a _ => by split_ifs <;> linarith) (Finset.mem_univ a₀)
    _ = ∑ a : Fin 3, ∑ c : Fin N → Option (Fin 3),
          (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) := Finset.sum_comm
    _ = ∑ _a : Fin 3, (1 - p / 3) ^ T.card := by
        refine Finset.sum_congr rfl fun a _ => sum_rowWeight_avoid_color p T a
    _ = 3 * (1 - p / 3) ^ T.card := by
        simp

/-- Set of rows in coloring matrix `c` that display all three colors on `T`. -/
def QA {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => hasTriOn (c i) T)

/-- Lemma 4.1: if the single-row triangle-miss probability on `T` is bounded by `q` with
`4 * q ≤ exp(-2)`, then the probability that at most `m / 2` rows display all three colors on `T`
is at most `exp(-m)`. -/
theorem prob_QA_small_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m N : ℕ} (T : Finset (Fin N))
    (hmiss : 3 * (1 - p / 3) ^ T.card ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2)) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if (QA c T).card ≤ m / 2 then matWeight p c else 0) ≤ Real.exp (-(m : ℝ)) := by
  set r : ℝ := ∑ row : Fin N → Option (Fin 3),
    (if ¬ hasTriOn row T then rowWeight p row else 0)
  have hr0 : 0 ≤ r :=
    Finset.sum_nonneg fun row _ => by
      split_ifs
      · exact le_rfl
      · exact rowWeight_nonneg hp0 hp1 row
  have hr_le_q : r ≤ q := le_trans (sum_rowWeight_no_triangle_le hp0 hp1 T) hmiss
  have hr1 : r ≤ 1 := le_trans hr_le_q hq1
  have hhit_sum : ∑ row : Fin N → Option (Fin 3),
      (if hasTriOn row T then rowWeight p row else 0) = 1 - r := by
    have hadd :
        (∑ row : Fin N → Option (Fin 3), (if hasTriOn row T then rowWeight p row else 0)) + r =
          ∑ row : Fin N → Option (Fin 3), rowWeight p row := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun row _ => by split_ifs <;> ring
    rw [sum_rowWeight] at hadd
    linarith
  let miss : (Fin m → Fin N → Option (Fin 3)) → Finset (Fin m) :=
    fun c => Finset.univ.filter (fun i => ¬ hasTriOn (c i) T)
  have hfiber : ∀ I : Finset (Fin m),
      ∑ c : Fin m → Fin N → Option (Fin 3),
        (if miss c = I then matWeight p c else 0) = r ^ I.card * (1 - r) ^ (m - I.card) := by
    intro I
    let g : Fin m → (Fin N → Option (Fin 3)) → ℝ := fun i row =>
      if i ∈ I then (if ¬ hasTriOn row T then rowWeight p row else 0)
      else (if hasTriOn row T then rowWeight p row else 0)
    have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
        (if miss c = I then matWeight p c else 0) = ∏ i : Fin m, g i (c i) := by
      intro c
      split_ifs with h
      · unfold matWeight
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I
        · have hnot : ¬ hasTriOn (c i) T := by
            have : i ∈ miss c := h.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          simp [g, hi, hnot]
        · have hyes : hasTriOn (c i) T := by
            have : i ∉ miss c := by rwa [h]
            simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
          simp [g, hi, hyes]
      · have hex : ∃ i : Fin m, (i ∈ I ∧ hasTriOn (c i) T) ∨ (i ∉ I ∧ ¬ hasTriOn (c i) T) := by
          by_contra hall
          apply h
          ext i
          simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ I <;> by_cases ht : hasTriOn (c i) T
          · exact absurd ⟨i, Or.inl ⟨hi, ht⟩⟩ hall
          · simp [hi, ht]
          · simp [hi, ht]
          · exact absurd ⟨i, Or.inr ⟨hi, ht⟩⟩ hall
        rcases hex with ⟨i, ⟨hi, hyes⟩ | ⟨hi, hnot⟩⟩
        · symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hi, hyes]
        · symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hi, hnot]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum]
    have hrow : ∀ i : Fin m, ∑ row : Fin N → Option (Fin 3), g i row =
        if i ∈ I then r else 1 - r := by
      intro i
      by_cases hi : i ∈ I
      · simp only [g, hi, ↓reduceIte]; rfl
      · simp only [g, hi, ↓reduceIte]; exact hhit_sum
    simp_rw [hrow]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : (Finset.univ.filter (fun i : Fin m => i ∈ I)).card = I.card := by
      congr 1; ext i; simp
    have hf2 : (Finset.univ.filter (fun i : Fin m => i ∉ I)).card = m - I.card := by
      have hcompl : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by
        ext i; simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hf1, hf2]
  set h : ℕ := m - m / 2
  have hcond : ∀ c : Fin m → Fin N → Option (Fin 3),
      ((QA c T).card ≤ m / 2) ↔ h ≤ (miss c).card := by
    intro c
    have hsum_card : (QA c T).card + (miss c).card = m := by
      have hdisj : Disjoint (QA c T) (miss c) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hunion : QA c T ∪ miss c = Finset.univ := by
        ext i
        simp only [QA, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (hasTriOn (c i) T))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hgroup :
      ∑ c : Fin m → Fin N → Option (Fin 3),
        (if (QA c T).card ≤ m / 2 then matWeight p c else 0) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
        r ^ I.card * (1 - r) ^ (m - I.card) := by
    have hpart : ∀ c : Fin m → Fin N → Option (Fin 3),
        (if (QA c T).card ≤ m / 2 then matWeight p c else 0) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
            (if miss c = I then matWeight p c else 0) := by
      intro c
      by_cases hqa : (QA c T).card ≤ m / 2
      · have hc : h ≤ (miss c).card := (hcond c).mp hqa
        simp only [hqa, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single (miss c)]
        · simp
        · intro I _ hne
          simp [Ne.symm hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · have hc : ¬ h ≤ (miss c).card := mt (hcond c).mpr hqa
        simp only [hqa, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun I hI => ?_
        have hIcard : h ≤ I.card := (Finset.mem_filter.mp hI).2
        have hne : miss c ≠ I := fun heq => hc (heq ▸ hIcard)
        simp [hne]
    simp_rw [hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => hfiber I
  have hby_card :
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
        r ^ I.card * (1 - r) ^ (m - I.card) =
      ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * r ^ j * (1 - r) ^ (m - j) := by
    have hcard_le : ∀ I : Finset (Fin m), I.card ≤ m := fun I => by
      simpa using Finset.card_le_univ I
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.Icc h m)
      (fun I hI => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hI).2, hcard_le I⟩)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjh : h ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt_eq :
        (Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card)).filter
          (fun I => I.card = j) = (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · intro ⟨_, hcj⟩; exact hcj
      · intro hcj; exact ⟨hcj ▸ hjh, hcj⟩
    rw [hfilt_eq]
    have hconst : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
        r ^ I.card * (1 - r) ^ (m - I.card) = r ^ j * (1 - r) ^ (m - j) := by
      intro I hI
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hgroup, hby_card]
  have htail := binom_upper_tail_le m h r hr0 hr1
  have hrpow : r ^ h ≤ q ^ h := pow_le_pow_left₀ hr0 hr_le_q h
  have h2hm : m ≤ 2 * h := by omega
  set a : ℝ := Real.exp (-1) / 2
  have ha0 : 0 ≤ a := div_nonneg (le_of_lt (Real.exp_pos _)) (by norm_num)
  have ha1 : a ≤ 1 := by
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [a]
    linarith
  have hq_le_a2 : q ≤ a ^ 2 := by
    have ha2 : a ^ 2 = Real.exp (-2) / 4 := by
      dsimp only [a]
      rw [div_pow, ← Real.exp_nat_mul]
      norm_num
    rw [ha2]
    linarith
  have hqpow : q ^ h ≤ a ^ m := by
    calc
      q ^ h ≤ (a ^ 2) ^ h := pow_le_pow_left₀ hq0 hq_le_a2 h
      _ = a ^ (2 * h) := by rw [← pow_mul]
      _ ≤ a ^ m := pow_le_pow_of_le_one ha0 ha1 h2hm
  have ham : (2 : ℝ) ^ m * a ^ m = Real.exp (-(m : ℝ)) := by
    dsimp only [a]
    rw [← mul_pow]
    have h2a : (2 : ℝ) * (Real.exp (-1) / 2) = Real.exp (-1) := by ring
    rw [h2a, ← Real.exp_nat_mul]
    congr 1
    ring
  calc
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * r ^ j * (1 - r) ^ (m - j)
      ≤ (2 : ℝ) ^ m * r ^ h := htail
    _ ≤ (2 : ℝ) ^ m * q ^ h := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ (2 : ℝ) ^ m * a ^ m := mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = Real.exp (-(m : ℝ)) := ham

/-! ### 3. Deterministic Good Maps Existence (Obs 3.2 & Lemma 3.2b) -/

/-- For any fixed subset `S : Finset (Fin n)` and target `u : Fin N`, the number of functions
`φ : Fin n → Fin N` mapping all of `S` to `u` is `N ^ (n - S.card)`. -/
theorem card_maps_const_on {n N : ℕ} (S : Finset (Fin n)) (u : Fin N) :
    (Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)).card =
      N ^ (n - S.card) := by
  let A : Fin n → Finset (Fin N) := fun x => if x ∈ S then {u} else Finset.univ
  have heq : Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u) =
      Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact Finset.mem_singleton.mpr (h x hx)
      · exact Finset.mem_univ _
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte, Finset.mem_singleton] at hx'
      exact hx'
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ x : Fin n, (A x).card = if x ∈ S then 1 else N := by
    intro x
    by_cases hx : x ∈ S
    · simp [A, hx]
    · simp [A, hx]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun x : Fin n => x ∉ S)).card = n - S.card := by
    have : Finset.univ.filter (fun x : Fin n => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcompl]

/-- General max-bucket probability bound for uniform maps `φ : Fin n → Fin N`. -/
theorem prob_max_bucket_ge_le {n N t : ℕ} (hN : 1 ≤ N) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N : ℝ) * ((n.choose t : ℝ) / (N : ℝ) ^ t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_cases htn : t ≤ n
  · have hsub :
        Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card) ⊆
        Finset.univ.biUnion (fun u : Fin N =>
          ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
            Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u))) := by
      intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with ⟨u, hu⟩
      rcases Finset.exists_subset_card_eq hu with ⟨S, hSsub, hScard⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ φ, fun x hx => (Finset.mem_filter.mp (hSsub hx)).2⟩
    have hcard_le :
        (Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card ≤
        N * (n.choose t * N ^ (n - t)) := by
      calc
        (Finset.univ.filter (fun φ : Fin n → Fin N =>
            ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card
          ≤ (Finset.univ.biUnion (fun u : Fin N =>
              ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
                Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u : Fin N,
              (((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
                Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u : Fin N,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                (Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)).card :=
            Finset.sum_le_sum fun u _ => Finset.card_biUnion_le
        _ = ∑ _u : Fin N,
              ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, N ^ (n - t) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun S hS => ?_
            rw [card_maps_const_on, (Finset.mem_powersetCard.mp hS).2]
        _ = N * (n.choose t * N ^ (n - t)) := by
            simp [Finset.card_powersetCard]
    have hreal :
        ((Finset.univ.filter (fun φ : Fin n → Fin N =>
            ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) ≤
          (N : ℝ) * ((n.choose t : ℝ) * (N : ℝ) ^ (n - t)) := by
      exact_mod_cast hcard_le
    rw [div_le_iff₀ (pow_pos hNpos n)]
    calc
      ((Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ)
        ≤ (N : ℝ) * ((n.choose t : ℝ) * (N : ℝ) ^ (n - t)) := hreal
      _ = (N : ℝ) * ((n.choose t : ℝ) / (N : ℝ) ^ t) * (N : ℝ) ^ n := by
          have hpow : (N : ℝ) ^ (n - t) * (N : ℝ) ^ t = (N : ℝ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel htn]
          have hNt_ne : (N : ℝ) ^ t ≠ 0 := ne_of_gt (pow_pos hNpos t)
          field_simp [hNt_ne]
          rw [mul_assoc, hpow]
  · have hempty :
        Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _
      push Not
      intro u
      have hle : (Finset.univ.filter (fun x : Fin n => φ x = u)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun x : Fin n => φ x = u))
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- Lemma 3.2b (Max bucket size): under `e * n ≤ 3 * r * N`, the fraction of maps
`φ : Fin n → Fin N` with some fiber of size at least `6 * r` is at most `N * (1 / 2) ^ (6 * r)`. -/
theorem prob_max_bucket_ge_six_r_le {n N r : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hn : Real.exp 1 * n ≤ 3 * r * N) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) := by
  have h6r : 1 ≤ 6 * r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hchoose := choose_le_mul_div_pow n (6 * r) h6r
  have hratio : (n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r) ≤ (1 / 2 : ℝ) ^ (6 * r) := by
    have hdiv : Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      push_cast
      linarith
    calc
      (n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r)
        ≤ (Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ)) ^ (6 * r) / (N : ℝ) ^ (6 * r) :=
          div_le_div_of_nonneg_right hchoose (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ) / (N : ℝ)) ^ (6 * r) := by
          rw [← div_pow]
      _ ≤ (1 / 2 : ℝ) ^ (6 * r) :=
          pow_le_pow_left₀ (by positivity) hdiv (6 * r)
  calc
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n
      ≤ (N : ℝ) * ((n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r)) := prob_max_bucket_ge_le hN
    _ ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt hNpos)

/-- For fixed `I : Finset (Fin n)` and `T : Finset (Fin N)`, the number of maps
`φ : Fin n → Fin N` sending all of `I` into `T` is `T.card ^ I.card * N ^ (n - I.card)`. -/
theorem card_maps_into {n N : ℕ} (I : Finset (Fin n)) (T : Finset (Fin N)) :
    (Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)).card =
      T.card ^ I.card * N ^ (n - I.card) := by
  let A : Fin n → Finset (Fin N) := fun x => if x ∈ I then T else Finset.univ
  have heq : Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T) =
      Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.image_subset_iff, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact h x hx
      · exact Finset.mem_univ _
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte] at hx'
      exact hx'
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ x : Fin n, (A x).card = if x ∈ I then T.card else N := by
    intro x
    by_cases hx : x ∈ I
    · simp [A, hx]
    · simp [A, hx]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter (fun x : Fin n => x ∈ I)).card = I.card := by
    congr 1; ext x; simp
  have hf2 : (Finset.univ.filter (fun x : Fin n => x ∉ I)).card = n - I.card := by
    have : Finset.univ.filter (fun x : Fin n => x ∉ I) = Finset.univ \ I := by
      ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hf1, hf2]

/-- Observation 3.2 (single map): for fixed `I : Finset (Fin n)` of size `4 * k`, the fraction of
maps `φ : Fin n → Fin N` with `|(I.image φ)| < k` is at most
`N.choose k * (k / N) ^ (4 * k)`. -/
theorem prob_proj_bad_le {n N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N)
    (I : Finset (Fin n)) (hI : I.card = 4 * k) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hIn : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hsub :
      Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k) ⊆
      ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion (fun T =>
        Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)) := by
    intro φ hφ
    have hlt : (I.image φ).card < k := (Finset.mem_filter.mp hφ).2
    have hcompl_card : k - (I.image φ).card ≤ (Finset.univ \ I.image φ).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hcompl_card with ⟨U, hUsub, hUcard⟩
    have hdisj : Disjoint (I.image φ) U :=
      Disjoint.mono_right hUsub Finset.disjoint_sdiff
    let T : Finset (Fin N) := I.image φ ∪ U
    have hTcard : T.card = k := by
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ φ, Finset.subset_union_left⟩
  have hcard_le :
      (Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card ≤
        N.choose k * (k ^ (4 * k) * N ^ (n - 4 * k)) := by
    calc
      (Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card
        ≤ (((Finset.univ : Finset (Fin N)).powersetCard k).biUnion (fun T =>
            Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)).card :=
          Finset.card_biUnion_le
      _ = ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (k ^ (4 * k) * N ^ (n - 4 * k)) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [card_maps_into, (Finset.mem_powersetCard.mp hT).2, hI]
      _ = N.choose k * (k ^ (4 * k) * N ^ (n - 4 * k)) := by
          simp [Finset.card_powersetCard]
  have hreal :
      ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ) ≤
        (N.choose k : ℝ) * ((k : ℝ) ^ (4 * k) * (N : ℝ) ^ (n - 4 * k)) := by
    exact_mod_cast hcard_le
  have h4kn : 4 * k ≤ n := hI ▸ hIn
  rw [div_le_iff₀ (pow_pos hNpos n)]
  calc
    ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ)
      ≤ (N.choose k : ℝ) * ((k : ℝ) ^ (4 * k) * (N : ℝ) ^ (n - 4 * k)) := hreal
    _ = (N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k) * (N : ℝ) ^ n := by
        have hpow : (N : ℝ) ^ (n - 4 * k) * (N : ℝ) ^ (4 * k) = (N : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel h4kn]
        have hN4k_ne : (N : ℝ) ^ (4 * k) ≠ 0 := ne_of_gt (pow_pos hNpos (4 * k))
        rw [div_pow]
        field_simp [hN4k_ne]
        rw [mul_assoc, hpow]

/-- Observation 3.2 (pair of maps): the fraction of pairs `(φA, φB)` failing the projection
property `∀ I, 4 * k ≤ I.card → k ≤ (I.image φA).card ∨ k ≤ (I.image φB).card` is at most
`n.choose (4 * k) * (N.choose k * (k / N) ^ (4 * k)) ^ 2`. -/
theorem prob_proj_pair_bad_le {n N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N) :
    ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) /
      ((N : ℝ) ^ n) ^ 2 ≤
    (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let badSingle : Finset (Fin n) → Finset (Fin n → Fin N) :=
    fun J => Finset.univ.filter (fun φ : Fin n → Fin N => (J.image φ).card < k)
  have hsub :
      Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard (4 * k)).biUnion (fun J =>
        badSingle J ×ˢ badSingle J) := by
    intro p hp
    have hfail := (Finset.mem_filter.mp hp).2
    push Not at hfail
    rcases hfail with ⟨I, hIcard, hA, hB⟩
    rcases Finset.exists_subset_card_eq hIcard with ⟨J, hJI, hJcard⟩
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hJI)) hA
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, ?_⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hJI)) hB
  have hcard_le :
      ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) ≤
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
        ((badSingle J).card : ℝ) ^ 2 := by
    have hnat :
        (Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
          ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
            k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card ≤
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (badSingle J).card * (badSingle J).card := by
      calc
        _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard (4 * k)).biUnion (fun J =>
              badSingle J ×ˢ badSingle J)).card := Finset.card_le_card hsub
        _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
              (badSingle J ×ˢ badSingle J).card := Finset.card_biUnion_le
        _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
              (badSingle J).card * (badSingle J).card := by
            refine Finset.sum_congr rfl fun J _ => Finset.card_product _ _
    have hreal :
        ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
          ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
            k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) ≤
        ((∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (badSingle J).card * (badSingle J).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [sq] using hreal
  calc
    ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) / ((N : ℝ) ^ n) ^ 2
      ≤ (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          ((badSingle J).card : ℝ) ^ 2) / ((N : ℝ) ^ n) ^ 2 :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (((badSingle J).card : ℝ) / (N : ℝ) ^ n) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun J _ => (div_pow _ _ 2).symm
    _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hJcard : J.card = 4 * k := (Finset.mem_powersetCard.mp hJ).2
        have hsingle := prob_proj_bad_le hN hkN J hJcard
        exact pow_le_pow_left₀ (by positivity) hsingle 2
    _ = (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Existence of a pair of good maps `φA φB : Fin n → Fin N` satisfying both the max-bucket-size
bound (`≤ 6 * r`) and the projection property (`4 * k ≤ I.card → k ≤ |φA(I)| ∨ k ≤ |φB(I)|`). -/
theorem exists_good_maps {n N r k : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (hkN : k ≤ N)
    (hn : Real.exp 1 * n ≤ 3 * r * N)
    (hbucket : (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) < 1 / 4)
    (hproj : (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 < 1 / 2) :
    ∃ φA φB : Fin n → Fin N,
      (∀ u : Fin N, (Finset.univ.filter (fun x => φA x = u)).card ≤ 6 * r) ∧
      (∀ u : Fin N, (Finset.univ.filter (fun x => φB x = u)).card ≤ 6 * r) ∧
      (∀ I : Finset (Fin n), 4 * k ≤ I.card →
        k ≤ (I.image φA).card ∨ k ≤ (I.image φB).card) := by
  classical
  let Ω := (Fin n → Fin N) × (Fin n → Fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hden_pos : (0 : ℝ) < ((N : ℝ) ^ n) ^ 2 := by positivity
  let w : Ω → ℝ := fun _ => 1 / ((N : ℝ) ^ n) ^ 2
  have hw : ∀ p : Ω, 0 ≤ w p := fun _ => by positivity
  have hcardΩ : (Fintype.card Ω : ℝ) = ((N : ℝ) ^ n) ^ 2 := by
    have : Fintype.card Ω = N ^ n * N ^ n := by
      simp [Ω, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    ring
  have hsum : ∑ p : Ω, w p = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardΩ]
    field_simp [ne_of_gt hden_pos]
  let badB : Finset (Fin n → Fin N) :=
    Finset.univ.filter (fun φ : Fin n → Fin N =>
      ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)
  let bad1 : Finset Ω := badB ×ˢ Finset.univ
  let bad2 : Finset Ω := Finset.univ ×ˢ badB
  let bad3 : Finset Ω :=
    Finset.univ.filter (fun p : Ω =>
      ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
        k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)
  let P : Ω → Prop := fun p =>
    (∀ u : Fin N, (Finset.univ.filter (fun x => p.1 x = u)).card < 6 * r) ∧
    (∀ u : Fin N, (Finset.univ.filter (fun x => p.2 x = u)).card < 6 * r) ∧
    (∀ I : Finset (Fin n), 4 * k ≤ I.card →
      k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)
  have hsub : Finset.univ.filter (fun p : Ω => ¬ P p) ⊆ bad1 ∪ bad2 ∪ bad3 := by
    intro p hp
    have hnot := (Finset.mem_filter.mp hp).2
    by_cases h1 : ∀ u : Fin N, (Finset.univ.filter (fun x => p.1 x = u)).card < 6 * r
    · by_cases h2 : ∀ u : Fin N, (Finset.univ.filter (fun x => p.2 x = u)).card < 6 * r
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun h3 => hnot ⟨h1, h2, h3⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_product.mpr ⟨Finset.mem_univ p.1, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, ?_⟩
        push Not at h2
        exact h2
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ p.2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
      push Not at h1
      exact h1
  have hwt : ∀ S : Finset Ω, ∑ p ∈ S, w p = (S.card : ℝ) / ((N : ℝ) ^ n) ^ 2 := by
    intro S
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hw1 : ∑ p ∈ bad1, w p < 1 / 4 := by
    rw [hwt]
    have hc : (bad1.card : ℝ) = (badB.card : ℝ) * (N : ℝ) ^ n := by
      have : bad1.card = badB.card * N ^ n := by
        dsimp only [bad1]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [this]
      push_cast
      rfl
    rw [hc]
    have hdiv : (badB.card : ℝ) * (N : ℝ) ^ n / ((N : ℝ) ^ n) ^ 2 =
        (badB.card : ℝ) / (N : ℝ) ^ n := by
      have hne : (N : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hNpos n)
      field_simp [hne]
    rw [hdiv]
    exact lt_of_le_of_lt (prob_max_bucket_ge_six_r_le hr hN hn) hbucket
  have hw2 : ∑ p ∈ bad2, w p < 1 / 4 := by
    rw [hwt]
    have hc : (bad2.card : ℝ) = (N : ℝ) ^ n * (badB.card : ℝ) := by
      have : bad2.card = N ^ n * badB.card := by
        dsimp only [bad2]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [this]
      push_cast
      rfl
    rw [hc]
    have hdiv : (N : ℝ) ^ n * (badB.card : ℝ) / ((N : ℝ) ^ n) ^ 2 =
        (badB.card : ℝ) / (N : ℝ) ^ n := by
      have hne : (N : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hNpos n)
      field_simp [hne]
    rw [hdiv]
    exact lt_of_le_of_lt (prob_max_bucket_ge_six_r_le hr hN hn) hbucket
  have hw3 : ∑ p ∈ bad3, w p < 1 / 2 := by
    rw [hwt]
    exact lt_of_le_of_lt (prob_proj_pair_bad_le hN hkN) hproj
  have hsum_union_le : ∀ s₁ s₂ : Finset Ω,
      ∑ p ∈ s₁ ∪ s₂, w p ≤ (∑ p ∈ s₁, w p) + ∑ p ∈ s₂, w p := by
    intro s₁ s₂
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
    have hnn : 0 ≤ ∑ p ∈ s₁ ∩ s₂, w p := Finset.sum_nonneg fun p _ => hw p
    linarith
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : Ω => ¬ P p), w p < 1 := by
    calc
      ∑ p ∈ Finset.univ.filter (fun p : Ω => ¬ P p), w p
        ≤ ∑ p ∈ bad1 ∪ bad2 ∪ bad3, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ (∑ p ∈ bad1 ∪ bad2, w p) + ∑ p ∈ bad3, w p :=
          hsum_union_le (bad1 ∪ bad2) bad3
      _ ≤ (∑ p ∈ bad1, w p) + (∑ p ∈ bad2, w p) + ∑ p ∈ bad3, w p := by
          linarith [hsum_union_le bad1 bad2]
      _ < 1 / 4 + 1 / 4 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  rcases exists_of_weighted_prob_lt_one w hw hsum P hlt with ⟨⟨φA, φB⟩, hA, hB, hP⟩
  exact ⟨φA, φB, fun u => le_of_lt (hA u), fun u => le_of_lt (hB u), hP⟩

end Erdos620.Upper
