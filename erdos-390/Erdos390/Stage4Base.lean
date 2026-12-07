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
public import Erdos390.Absorber
public import Erdos390.GadgetTail

/-!
# Stage 4 Smooth-Packing Foundations and `P_9` Peeling

This file provides the verified elementary machinery for Stage 4 of the Erdős Problem 390
upper bound:

1. **Pure-`ℕ` Log-Shells (`logShell`, `targetShell`):** `logShell L x = Nat.log 2 (x ^ L)`.
   Any `r < L` positive integers whose shells sum to `targetShell L n = Nat.log 2 (n ^ L) + 1`
   have product strictly inside `(n, 2n)`, with specializations for `L = 3, r = 2` and `L = 4, r = 3`.
2. **Quantile / CDF Matching (`quantile_le_of_countLe`, `sorted_pair_mem_Ioc_of_cdf`,
   `sorted_pair_mem_Ioc_of_logShell_cdf`):** 4-line pure-`ℕ` bracket lemmas converting cumulative
   count comparisons into pointwise `(n, 2n]` product guarantees.
3. **Pure-`ℕ` Stride-Multiplicity Induction (`strideStep`, `stridePack`):** Placing primes
   `q₁ < q₂ < ...` (`e q * q ≤ M`) into `M` bins by uniform stride `S = M / e q` preserves
   `fiberCard x ≤ M / x + 2` for every bin value `x`, with zero `log n` loss and exact
   unique-largest-prime-factor tracking.
4. **1-Round Median-Split Bit-Reversal Pairing (`bitRev`, `median_split_bitRev_pairing`):**
   Exact involution on `Fin (2 ^ k)` with dyadic intersection bound `≤ max 1 (2 ^ (r + s - k))`,
   general contiguous-interval intersection bound `≤ 16 * mA * mB / 2 ^ k + 4`, and unique
   factorization for sorted-prime median splits.
5. **Stage 4.1 `P_9` Peeling (`peel_P9_single_shell`, `peel_P9_multi`,
   `stage41_P9_peeling_eventually`):** Peels all `q ∈ P9 = {2, 3, 5, 7, 11, 13, 17, 19, 23}`
   into pairwise distinct `Y`-smooth triples `q * p₁ * p₂ ∈ (n, 2n]` with `¬ 4 ∣ b` via
   `Erdos390Absorber.column_stride_pairing`, leaving at most `1 / 4` drawn from each prime in
   `(n ^ (301 / 1000), n ^ (699 / 1000)]`, automatically disjoint from `Erdos390GadgetTail` (`4 ∣ b`),
   Stage 4.2 (`29`-rough), and Stages 1–3 (`> Y`).
-/

@[expose] public section

open Finset Filter Asymptotics Topology Erdos390Absorber

namespace Erdos390Stage4Base

/-! ### Section 1: Pure-`ℕ` Log-Shells -/

/-- Pure-`ℕ` discrete log-shell index of `x` at resolution `L`: `⌊L * log₂ x⌋`. -/
def logShell (L x : ℕ) : ℕ := Nat.log 2 (x ^ L)

/-- Target shell sum `⌊L * log₂ n⌋ + 1` guaranteeing products of `r < L` factors lie in `(n, 2n)`. -/
def targetShell (L n : ℕ) : ℕ := Nat.log 2 (n ^ L) + 1

lemma pow_logShell_le {L x : ℕ} (hx : 1 ≤ x) : 2 ^ logShell L x ≤ x ^ L := by
  unfold logShell
  have hpos : x ^ L ≠ 0 := by positivity
  exact Nat.pow_log_le_self 2 hpos

lemma lt_pow_succ_logShell (L x : ℕ) : x ^ L < 2 ^ (logShell L x + 1) := by
  unfold logShell
  exact Nat.lt_pow_succ_log_self (by decide) (x ^ L)

/-- General pure-`ℕ` log-shell product bound: if `1 ≤ r < L` and `r` positive integers have
`logShell L` summing to `targetShell L n`, their product lies strictly inside `(n, 2n)`. -/
theorem prod_mem_Ioo_of_logShell_sum {L n r : ℕ} (hr1 : 1 ≤ r) (hrL : r < L)
    (x : ℕ → ℕ) (hx : ∀ i ∈ Finset.range r, 1 ≤ x i)
    (hsum : ∑ i ∈ Finset.range r, logShell L (x i) = targetShell L n) :
    n < ∏ i ∈ Finset.range r, x i ∧ ∏ i ∈ Finset.range r, x i < 2 * n := by
  set P := ∏ i ∈ Finset.range r, x i with hP_def
  have hLpos : 0 < L := by omega
  have hPL : P ^ L = ∏ i ∈ Finset.range r, (x i) ^ L := by
    rw [hP_def, Finset.prod_pow]
  have hlo_pow : 2 ^ targetShell L n ≤ P ^ L := by
    rw [hPL, ← hsum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i hi => pow_logShell_le (hx i hi)
  have hhi_pow : P ^ L < 2 ^ (targetShell L n + r) := by
    rw [hPL]
    have hlt_prod : ∏ i ∈ Finset.range r, (x i) ^ L <
        ∏ i ∈ Finset.range r, 2 ^ (logShell L (x i) + 1) := by
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
      have h1 : (x 0) ^ L < 2 ^ (logShell L (x 0) + 1) := lt_pow_succ_logShell L (x 0)
      have h2 : ∏ i ∈ (Finset.range r).erase 0, (x i) ^ L ≤
          ∏ i ∈ (Finset.range r).erase 0, 2 ^ (logShell L (x i) + 1) :=
        Finset.prod_le_prod fun i _ => le_of_lt (lt_pow_succ_logShell L (x i))
      have hpos : 0 < ∏ i ∈ (Finset.range r).erase 0, 2 ^ (logShell L (x i) + 1) :=
        Finset.prod_pos fun _ _ => by positivity
      calc (x 0) ^ L * ∏ i ∈ (Finset.range r).erase 0, (x i) ^ L
          ≤ (x 0) ^ L * ∏ i ∈ (Finset.range r).erase 0, 2 ^ (logShell L (x i) + 1) :=
            Nat.mul_le_mul_left _ h2
        _ < 2 ^ (logShell L (x 0) + 1) * ∏ i ∈ (Finset.range r).erase 0, 2 ^ (logShell L (x i) + 1) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos
    have hsum_succ : ∑ i ∈ Finset.range r, (logShell L (x i) + 1) = targetShell L n + r := by
      rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.prod_pow_eq_pow_sum, hsum_succ] at hlt_prod
    exact hlt_prod
  have hn_lt : n ^ L < 2 ^ targetShell L n := by
    unfold targetShell
    exact Nat.lt_pow_succ_log_self (by decide) (n ^ L)
  have hn_le : 2 ^ (targetShell L n + r) ≤ (2 * n) ^ L := by
    have hle_exp : targetShell L n + r ≤ L + Nat.log 2 (n ^ L) := by
      unfold targetShell; omega
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have h0pow : (0 : ℕ) ^ L = 0 := zero_pow hLpos.ne'
      have hts : targetShell L 0 = 1 := by simp [targetShell, h0pow]
      rw [hts] at hsum
      by_cases hall : ∀ i ∈ Finset.range r, x i = 1
      · have hzero : ∑ i ∈ Finset.range r, logShell L (x i) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [logShell, hall i hi]
        omega
      · push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        have hxi2 : 2 ≤ x i := by have := hx i hi; omega
        have hge : L ≤ logShell L (x i) := by
          unfold logShell
          calc L = Nat.log 2 (2 ^ L) := (Nat.log_pow (by decide) L).symm
            _ ≤ Nat.log 2 ((x i) ^ L) := Nat.log_mono_right (Nat.pow_le_pow_left hxi2 L)
        have hle_sum : logShell L (x i) ≤ ∑ j ∈ Finset.range r, logShell L (x j) :=
          Finset.single_le_sum (f := fun j => logShell L (x j)) (fun _ _ => Nat.zero_le _) hi
        omega
    have hlog_le : 2 ^ Nat.log 2 (n ^ L) ≤ n ^ L := Nat.pow_log_le_self 2 (by positivity)
    calc 2 ^ (targetShell L n + r)
        ≤ 2 ^ (L + Nat.log 2 (n ^ L)) := Nat.pow_le_pow_right (by decide) hle_exp
      _ = 2 ^ L * 2 ^ Nat.log 2 (n ^ L) := pow_add 2 L _
      _ ≤ 2 ^ L * n ^ L := Nat.mul_le_mul_left _ hlog_le
      _ = (2 * n) ^ L := (mul_pow 2 n L).symm
  constructor
  · have hlt : n ^ L < P ^ L := lt_of_lt_of_le hn_lt hlo_pow
    exact (Nat.pow_lt_pow_iff_left hLpos.ne').mp hlt
  · have hlt : P ^ L < (2 * n) ^ L := lt_of_lt_of_le hhi_pow hn_le
    exact (Nat.pow_lt_pow_iff_left hLpos.ne').mp hlt

theorem prod_mem_Ioc_of_logShell_sum {L n r : ℕ} (hr1 : 1 ≤ r) (hrL : r < L)
    (x : ℕ → ℕ) (hx : ∀ i ∈ Finset.range r, 1 ≤ x i)
    (hsum : ∑ i ∈ Finset.range r, logShell L (x i) = targetShell L n) :
    ∏ i ∈ Finset.range r, x i ∈ Finset.Ioc n (2 * n) := by
  have h := prod_mem_Ioo_of_logShell_sum hr1 hrL x hx hsum
  exact Finset.mem_Ioc.mpr ⟨h.1, le_of_lt h.2⟩

/-- Specialization of `prod_mem_Ioc_of_logShell_sum` to 2-factor products at resolution `L = 3`. -/
theorem prod_mem_Ioc_of_logShell_add {n a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p)
    (hsum : logShell 3 a + logShell 3 p = targetShell 3 n) :
    a * p ∈ Finset.Ioc n (2 * n) := by
  let x : ℕ → ℕ := fun i => if i = 0 then a else p
  have h := prod_mem_Ioc_of_logShell_sum (L := 3) (n := n) (r := 2) (by decide) (by decide) x
    (by intro i hi; simp only [Finset.mem_range] at hi; interval_cases i <;> simp [x, ha, hp])
    (by simp [Finset.sum_range_succ, x, hsum])
  simpa [Finset.prod_range_succ, x] using h

/-- Specialization of `prod_mem_Ioc_of_logShell_sum` to 3-factor products at resolution `L = 4`. -/
theorem prod_three_mem_Ioc_of_logShell {n a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hsum : logShell 4 a + logShell 4 b + logShell 4 c = targetShell 4 n) :
    a * b * c ∈ Finset.Ioc n (2 * n) := by
  let x : ℕ → ℕ := fun i => match i with | 0 => a | 1 => b | _ => c
  have h := prod_mem_Ioc_of_logShell_sum (L := 4) (n := n) (r := 3) (by decide) (by decide) x
    (by intro i hi; simp only [Finset.mem_range] at hi; interval_cases i <;> simp [x, ha, hb, hc])
    (by simp [Finset.sum_range_succ, x, hsum])
  simpa [Finset.prod_range_succ, x, mul_assoc] using h

/-! ### Section 2: 4-Line Quantile / CDF Matching Lemmas -/

/-- Cumulative count `F_f(x) = |{i : Fin M | f i ≤ x}|`. -/
def countLe {M : ℕ} (f : Fin M → ℕ) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin M => f i ≤ x).card

/-- 4-line quantile comparison: for monotone `f, g : Fin M → ℕ`, if `F_g(x) ≤ F_f(x)` for all `x`,
then `f i ≤ g i` for every `i`. -/
theorem quantile_le_of_countLe {M : ℕ} {f g : Fin M → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (hcdf : ∀ x, countLe g x ≤ countLe f x) :
    ∀ i : Fin M, f i ≤ g i := by
  intro i
  by_contra hlt
  push Not at hlt
  have h1 : i.val + 1 ≤ countLe g (g i) := by
    have hsub : (Finset.univ.filter fun j : Fin M => j ≤ i) ⊆
        (Finset.univ.filter fun j : Fin M => g j ≤ g i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hg hj
    have hcard : (Finset.univ.filter fun j : Fin M => j ≤ i).card = i.val + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin M => j ≤ i).card = (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]
          have : j.val ≤ i.val := hj
          omega
        · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
        · intro m hm
          simp only [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ i.val by omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    calc i.val + 1 = (Finset.univ.filter fun j : Fin M => j ≤ i).card := hcard.symm
      _ ≤ countLe g (g i) := Finset.card_le_card hsub
  have h2 : countLe f (g i) ≤ i.val := by
    have hsub : (Finset.univ.filter fun j : Fin M => f j ≤ g i) ⊆
        (Finset.univ.filter fun j : Fin M => j < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      have := hf hge
      omega
    have hcard : (Finset.univ.filter fun j : Fin M => j < i).card = i.val := by
      have hbij : (Finset.univ.filter fun j : Fin M => j < i).card = (Finset.range i.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
        · intro m hm
          simp only [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    calc countLe f (g i) ≤ (Finset.univ.filter fun j : Fin M => j < i).card := Finset.card_le_card hsub
      _ = i.val := hcard
  have h3 := hcdf (g i)
  omega

/-- Two-sided CDF bracket: for monotone `a` and antitone `p > 0`, matching `countLe a` between
the lower target `n / p i + 1` and upper target `2 * n / p i` forces `a i * p i ∈ (n, 2n]`
for every `i`. -/
theorem sorted_pair_mem_Ioc_of_cdf {M n : ℕ} {a p : Fin M → ℕ}
    (ha : Monotone a) (hp : Antitone p) (hp_pos : ∀ i, 0 < p i)
    (hlo : ∀ x, countLe a x ≤ countLe (fun i => n / p i + 1) x)
    (hhi : ∀ x, countLe (fun i => 2 * n / p i) x ≤ countLe a x) :
    ∀ i : Fin M, a i * p i ∈ Finset.Ioc n (2 * n) := by
  have hmono_lo : Monotone (fun i => n / p i + 1) := fun i j hij =>
    Nat.add_le_add_right (Nat.div_le_div_left (hp hij) (hp_pos j)) 1
  have hmono_hi : Monotone (fun i => 2 * n / p i) := fun i j hij =>
    Nat.div_le_div_left (hp hij) (hp_pos j)
  have hge := quantile_le_of_countLe hmono_lo ha hlo
  have hle := quantile_le_of_countLe ha hmono_hi hhi
  intro i
  rw [Finset.mem_Ioc]
  have h1 := hge i
  have h2 := hle i
  have hdiv1 : n < (n / p i + 1) * p i := by
    have hlt := Nat.lt_div_mul_add (a := n) (b := p i) (hp_pos i)
    linarith
  have hdiv2 : (2 * n / p i) * p i ≤ 2 * n := Nat.div_mul_le_self (2 * n) (p i)
  constructor
  · calc n < (n / p i + 1) * p i := hdiv1
      _ ≤ a i * p i := Nat.mul_le_mul_right (p i) h1
  · calc a i * p i ≤ (2 * n / p i) * p i := Nat.mul_le_mul_right (p i) h2
      _ ≤ 2 * n := hdiv2

/-- Pure-`ℕ` `logShell 3` CDF matching lemma: if `a` is monotone, `p` is antitone, and the
shell-index CDF of `a` equals the complementary shell-index CDF `targetShell 3 n - logShell 3 p`,
then `a i * p i ∈ (n, 2n]` for every `i`. -/
theorem sorted_pair_mem_Ioc_of_logShell_cdf {M n : ℕ} {a p : Fin M → ℕ}
    (ha : Monotone a) (hp : Antitone p)
    (ha_pos : ∀ i, 1 ≤ a i) (hp_pos : ∀ i, 1 ≤ p i)
    (hp_le : ∀ i, logShell 3 (p i) ≤ targetShell 3 n)
    (hcdf : ∀ k, countLe (fun i => logShell 3 (a i)) k =
      countLe (fun i => targetShell 3 n - logShell 3 (p i)) k) :
    ∀ i : Fin M, a i * p i ∈ Finset.Ioc n (2 * n) := by
  have hmono_a : Monotone (fun i => logShell 3 (a i)) := fun i j hij =>
    Nat.log_mono_right (Nat.pow_le_pow_left (ha hij) 3)
  have hmono_p : Monotone (fun i => targetShell 3 n - logShell 3 (p i)) := fun i j hij =>
    Nat.sub_le_sub_left (Nat.log_mono_right (Nat.pow_le_pow_left (hp hij) 3)) _
  have hle1 := quantile_le_of_countLe hmono_a hmono_p (fun k => (hcdf k).ge)
  have hle2 := quantile_le_of_countLe hmono_p hmono_a (fun k => (hcdf k).le)
  intro i
  have heq : logShell 3 (a i) = targetShell 3 n - logShell 3 (p i) :=
    le_antisymm (hle1 i) (hle2 i)
  have hsum : logShell 3 (a i) + logShell 3 (p i) = targetShell 3 n := by
    have := hp_le i
    omega
  exact prod_mem_Ioc_of_logShell_add (ha_pos i) (hp_pos i) hsum

/-! ### Section 3: 5-Line Pure-`ℕ` Stride-Multiplicity Induction -/

/-- Multiplicity (fiber cardinality) of value `x` in a bin array `bins : Fin M → ℕ`. -/
def fiberCard {M : ℕ} (bins : Fin M → ℕ) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin M => bins i = x).card

/-- Auxiliary lemma: in any contiguous block of length `m`, the number of indices of the form
`j * S` (`j < e`, `S ≥ 1`) is at most `(m + S - 1) / S`. -/
private lemma card_stride_in_interval {L R S e : ℕ} (hS : 0 < S) :
    ((Finset.range e).filter fun j => L ≤ j * S ∧ j * S < R).card ≤ (R - L + S - 1) / S := by
  by_cases hLR : R ≤ L
  · have hemp : ((Finset.range e).filter fun j => L ≤ j * S ∧ j * S < R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _; omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · push Not at hLR
    set lo := (L + S - 1) / S with hlo_def
    set hi := (R + S - 1) / S with hhi_def
    have hsub : ((Finset.range e).filter fun j => L ≤ j * S ∧ j * S < R) ⊆ Finset.Ico lo hi := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      constructor
      · rw [hlo_def]
        refine (Nat.div_le_iff_le_mul_add_pred hS).mpr ?_
        have h1 : L ≤ j * S := hj.2.1
        have h2 : S * j + (S - 1) = j * S + S - 1 := by rw [mul_comm, Nat.add_sub_assoc hS]
        omega
      · rw [hhi_def]
        have hlt : j * S < R := hj.2.2
        have hmul : (j + 1) * S = j * S + S := by ring
        have hle : (j + 1) * S ≤ R + S - 1 := by omega
        have h1 : j + 1 ≤ (R + S - 1) / S := (Nat.le_div_iff_mul_le hS).mpr hle
        omega
    have hcard : (Finset.Ico lo hi).card = hi - lo := Nat.card_Ico lo hi
    have hdiff : hi - lo ≤ (R - L + S - 1) / S := by
      have h1 : L ≤ lo * S := by
        rw [hlo_def]
        have hmod := Nat.div_add_mod (L + S - 1) S
        have hmlt := Nat.mod_lt (L + S - 1) hS
        have hcomm : (L + S - 1) / S * S = S * ((L + S - 1) / S) := mul_comm _ _
        omega
      have h2 : hi * S ≤ R + S - 1 := by
        rw [hhi_def]
        exact Nat.div_mul_le_self (R + S - 1) S
      by_cases hhi_le : hi ≤ lo
      · rw [Nat.sub_eq_zero_of_le hhi_le]; exact Nat.zero_le _
      · have hmul : (hi - lo) * S ≤ R - L + S - 1 := by
          have : (hi - lo) * S = hi * S - lo * S := Nat.sub_mul hi lo S
          omega
        exact (Nat.le_div_iff_mul_le hS).mpr hmul
    exact (Finset.card_le_card hsub).trans (by rw [hcard]; exact hdiff)

/-- One step of uniform-stride placement of `e` copies of prime `q` into `M` bins: sort the bins
monotonely (making equal values contiguous) and multiply indices `j * (M / e)` (`j < e`) by `q`. -/
def strideStep {M : ℕ} (q e : ℕ) (bins : Fin M → ℕ) : Fin M → ℕ :=
  let σ := Tuple.sort bins
  let S := M / e
  fun i => if i.val % S = 0 ∧ i.val / S < e then bins (σ i) * q else bins (σ i)

/-- Every prime factor of a product `a * q` with `a` having all prime factors `< q` is `≤ q`. -/
private lemma prime_dvd_mul_le {a q p : ℕ} (hq : q.Prime) (ha : ∀ r, r.Prime → r ∣ a → r < q)
    (hp : p.Prime) (hpd : p ∣ a * q) : p ≤ q := by
  rcases hp.dvd_mul.mp hpd with hpa | hpq
  · exact le_of_lt (ha p hp hpa)
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)

/-- Exact specification of a single `strideStep`: product, prime-factor bound, and multiplicity
recurrence `fiberCard (strideStep q e bins) (a * q) ≤ (fiberCard bins a + S - 1) / S`. -/
theorem strideStep_spec {M q e : ℕ} (hq : q.Prime) (he_pos : 0 < e) (heM : e ≤ M)
    (bins : Fin M → ℕ)
    (hpos : ∀ i, 0 < bins i)
    (hlt : ∀ i, ∀ r, r.Prime → r ∣ bins i → r < q) :
    let bins' := strideStep q e bins
    let S := M / e
    (∀ i, 0 < bins' i) ∧
    (∀ i, ∀ r, r.Prime → r ∣ bins' i → r ≤ q) ∧
    (∏ i : Fin M, bins' i = (∏ i : Fin M, bins i) * q ^ e) ∧
    (∀ x, ¬ q ∣ x → fiberCard bins' x ≤ fiberCard bins x) ∧
    (∀ a, (∀ r, r.Prime → r ∣ a → r < q) →
      fiberCard bins' (a * q) ≤ (fiberCard bins a + S - 1) / S) := by
  intro bins' S
  set σ := Tuple.sort bins with hσ_def
  have hS_pos : 0 < S := Nat.div_pos heM he_pos
  have hsorted : Monotone (bins ∘ σ) := Tuple.monotone_sort bins
  have hq_ndvd : ∀ i, ¬ q ∣ bins i := fun i hd => lt_irrefl q (hlt i q hq hd)
  -- Helper: the set of indices multiplied by `q` has cardinality `e`.
  let hitSet : Finset (Fin M) := Finset.univ.filter fun i : Fin M => i.val % S = 0 ∧ i.val / S < e
  have hhit_card : hitSet.card = e := by
    have hbij : hitSet.card = (Finset.range e).card := by
      refine Finset.card_bij (fun i _ => i.val / S) ?_ ?_ ?_
      · intro i hi
        simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi.2
      · intro i₁ hi₁ i₂ hi₂ hEq
        simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        apply Fin.ext
        have h1 := Nat.div_add_mod i₁.val S
        have h2 := Nat.div_add_mod i₂.val S
        rw [hi₁.1, add_zero] at h1
        rw [hi₂.1, add_zero] at h2
        rw [← h1, ← h2, hEq]
      · intro j hj
        simp only [Finset.mem_range] at hj
        have hjS : j * S < M := by
          have h1 : (j + 1) * S ≤ e * S := Nat.mul_le_mul_right S (by omega)
          have h2 : e * S ≤ M := Nat.mul_div_le M e
          nlinarith
        refine ⟨⟨j * S, hjS⟩, ?_, Nat.mul_div_cancel j hS_pos⟩
        simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.mul_mod_left j S, by rw [Nat.mul_div_cancel j hS_pos]; exact hj⟩
    rw [hbij, Finset.card_range]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [bins', strideStep]
    split_ifs
    · exact Nat.mul_pos (hpos _) hq.pos
    · exact hpos _
  · intro i r hr hrd
    dsimp only [bins', strideStep] at hrd
    split_ifs at hrd
    · exact prime_dvd_mul_le hq (hlt _) hr hrd
    · exact le_of_lt (hlt _ r hr hrd)
  · have hprod_split : ∏ i : Fin M, bins' i =
        (∏ i : Fin M, bins (σ i)) * ∏ i : Fin M, if i.val % S = 0 ∧ i.val / S < e then q else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [bins', strideStep]
      rw [← hσ_def]
      split_ifs <;> simp
    rw [hprod_split, Equiv.prod_comp σ bins, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    exact congrArg ((∏ i, bins i) * q ^ ·) hhit_card
  · intro x hqx
    have hsub : (Finset.univ.filter fun i : Fin M => bins' i = x) ⊆
        (Finset.univ.filter fun i : Fin M => bins (σ i) = x) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      dsimp only [bins', strideStep, ← hσ_def] at hi
      split_ifs at hi with hhit
      · exfalso
        exact hqx ⟨bins (σ i), by linarith⟩
      · exact hi
    have hcard_eq : (Finset.univ.filter fun i : Fin M => bins (σ i) = x).card = fiberCard bins x := by
      unfold fiberCard
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨σ.symm j, by simp [hj], σ.apply_symm_apply j⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_eq)
  · intro a ha
    let block : Finset (Fin M) := Finset.univ.filter fun i : Fin M => bins (σ i) = a
    have hblock_card : block.card = fiberCard bins a := by
      unfold fiberCard
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi; simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨σ.symm j, by simp [block, hj], σ.apply_symm_apply j⟩
    by_cases hemp : block = ∅
    · have hzero : (Finset.univ.filter fun i : Fin M => bins' i = a * q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hEq
        dsimp only [bins', strideStep, ← hσ_def] at hEq
        split_ifs at hEq with hhit
        · have hba : bins (σ i) = a := Nat.eq_of_mul_eq_mul_right hq.pos hEq
          have hmem : i ∈ block := by simp [block, hba]
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        · exact hq_ndvd (σ i) ⟨a, by linarith⟩
      unfold fiberCard
      rw [hzero, Finset.card_empty]
      exact Nat.zero_le _
    · have hne : block.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let imin := block.min' hne
      let imax := block.max' hne
      have himin_mem : imin ∈ block := Finset.min'_mem block hne
      have himax_mem : imax ∈ block := Finset.max'_mem block hne
      have himin_eq : bins (σ imin) = a := (Finset.mem_filter.mp himin_mem).2
      have himax_eq : bins (σ imax) = a := (Finset.mem_filter.mp himax_mem).2
      -- Contiguity: `block` is exactly `[imin, imax]`, so `imax.val + 1 - imin.val = block.card`.
      have hcontig : ∀ i : Fin M, i ∈ block ↔ imin.val ≤ i.val ∧ i.val ≤ imax.val := by
        intro i
        constructor
        · intro hi
          exact ⟨Finset.min'_le block i hi, Finset.le_max' block i hi⟩
        · rintro ⟨h1, h2⟩
          simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
          have hle1 : a ≤ bins (σ i) := himin_eq ▸ hsorted h1
          have hle2 : bins (σ i) ≤ a := himax_eq ▸ hsorted h2
          omega
      have hlen : imax.val + 1 - imin.val = fiberCard bins a := by
        rw [← hblock_card]
        have hbij : block.card = (Finset.Ico imin.val (imax.val + 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            have ⟨h1, h2⟩ := (hcontig i).mp hi
            rw [Finset.mem_Ico]; omega
          · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hk2 : k < imax.val + 1 := hk.2
            have hkM : k < M := lt_of_lt_of_le hk2 (Nat.succ_le_of_lt imax.isLt)
            exact ⟨⟨k, hkM⟩, (hcontig ⟨k, hkM⟩).mpr ⟨hk.1, Nat.le_of_lt_succ hk2⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      -- Inject fiber of `a * q` into `{j ∈ range e | imin.val ≤ j * S < imax.val + 1}`.
      have hinj : fiberCard bins' (a * q) ≤
          ((Finset.range e).filter fun j => imin.val ≤ j * S ∧ j * S < imax.val + 1).card := by
        unfold fiberCard
        refine Finset.card_le_card_of_injOn (fun i => i.val / S) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          dsimp only [bins', strideStep] at hi
          rw [← hσ_def] at hi
          split_ifs at hi with hhit
          · have hba : bins (σ i) = a := Nat.eq_of_mul_eq_mul_right hq.pos hi
            have hmem : i ∈ block := by simp [block, hba]
            have ⟨h1, h2⟩ := (hcontig i).mp hmem
            have hmul : (i.val / S) * S = i.val := by
              have := Nat.div_add_mod i.val S
              rw [hhit.1, add_zero] at this
              linarith
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            exact ⟨hhit.2, by omega, by omega⟩
          · exfalso
            exact hq_ndvd (σ i) ⟨a, by linarith⟩
        · intro i₁ hi₁ i₂ hi₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          dsimp only at hEq
          dsimp only [bins', strideStep] at hi₁ hi₂
          rw [← hσ_def] at hi₁ hi₂
          split_ifs at hi₁ with hhit₁
          · split_ifs at hi₂ with hhit₂
            · apply Fin.ext
              have h1 := Nat.div_add_mod i₁.val S
              have h2 := Nat.div_add_mod i₂.val S
              rw [hhit₁.1, add_zero] at h1
              rw [hhit₂.1, add_zero] at h2
              rw [← h1, ← h2, hEq]
            · exfalso; exact hq_ndvd (σ i₂) ⟨a, by linarith⟩
          · exfalso; exact hq_ndvd (σ i₁) ⟨a, by linarith⟩
      calc fiberCard bins' (a * q)
          ≤ ((Finset.range e).filter fun j => imin.val ≤ j * S ∧ j * S < imax.val + 1).card := hinj
        _ ≤ (imax.val + 1 - imin.val + S - 1) / S := card_stride_in_interval hS_pos
        _ = (fiberCard bins a + S - 1) / S := by rw [hlen]

/-- Key 4-line pure-`ℕ` division inequality powering the stride-multiplicity induction:
if `m ≤ M / a + 2` and `1 ≤ q ≤ S`, then `(m + S - 1) / S ≤ M / (a * q) + 2`. -/
lemma stride_bound_step {M a q S m : ℕ} (hq : 1 ≤ q) (hqS : q ≤ S)
    (hm : m ≤ M / a + 2) :
    (m + S - 1) / S ≤ M / (a * q) + 2 := by
  have hS : 0 < S := by omega
  set u := M / a
  have h1 : m + S - 1 ≤ S * (u / S + 2) + (S - 1) := by
    have hmod := Nat.div_add_mod u S
    have hmlt := Nat.mod_lt u hS
    have hexp : S * (u / S + 2) = S * (u / S) + 2 * S := by ring
    omega
  have h2 : (m + S - 1) / S ≤ u / S + 2 := (Nat.div_le_iff_le_mul_add_pred hS).mpr h1
  have h3 : u / S ≤ u / q := Nat.div_le_div_left hqS hq
  have h4 : u / q = M / (a * q) := Nat.div_div_eq_div_mul M a q
  omega

/-- Iterated uniform-stride packing of a list of primes `qs` with multiplicities `e` into `M` bins. -/
def stridePack (M : ℕ) (qs : List ℕ) (e : ℕ → ℕ) : Fin M → ℕ :=
  qs.foldl (fun bins q => strideStep q (e q) bins) (fun _ => 1)

/-- 5-line pure-`ℕ` stride-multiplicity induction: placing strictly increasing primes `qs`
satisfying `e q * q ≤ M` into `M` bins by uniform stride preserves `fiberCard x ≤ M / x + 2`
for every bin value `x`, with zero `log n` loss and exact product `∏ q ∈ qs, q ^ (e q)`. -/
theorem stridePack_invariant {M : ℕ} (_hM : 0 < M) (qs : List ℕ) (e : ℕ → ℕ)
    (hsorted : qs.Pairwise (· < ·))
    (hprime : ∀ q ∈ qs, q.Prime)
    (he_pos : ∀ q ∈ qs, 0 < e q)
    (he_le : ∀ q ∈ qs, e q * q ≤ M) :
    let bins := stridePack M qs e
    (∀ i, 0 < bins i) ∧
    (∀ i, ∀ r, r.Prime → r ∣ bins i → ∀ q, (∀ p ∈ qs, p < q) → r < q) ∧
    (∏ i : Fin M, bins i = (qs.map fun q => q ^ e q).prod) ∧
    (∀ x, 1 ≤ x → fiberCard bins x ≤ M / x + 2) := by
  -- Prove by induction on `qs` reversed (matching `List.foldl`).
  suffices h : ∀ l : List ℕ, l.Pairwise (· < ·) →
      (∀ q ∈ l, q.Prime) → (∀ q ∈ l, 0 < e q) → (∀ q ∈ l, e q * q ≤ M) →
      let bins := stridePack M l e
      (∀ i, 0 < bins i) ∧
      (∀ i, ∀ r, r.Prime → r ∣ bins i → ∃ q ∈ l, r ≤ q) ∧
      (∏ i : Fin M, bins i = (l.map fun q => q ^ e q).prod) ∧
      (∀ x, 1 ≤ x → fiberCard bins x ≤ M / x + 2) by
    obtain ⟨h1, h2, h3, h4⟩ := h qs hsorted hprime he_pos he_le
    refine ⟨h1, ?_, h3, h4⟩
    intro i r hr hrd q hq
    obtain ⟨p, hpl, hrp⟩ := h2 i r hr hrd
    exact lt_of_le_of_lt hrp (hq p hpl)
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ _ _
    refine ⟨fun _ => by simp [stridePack], ?_, by simp [stridePack], ?_⟩
    · intro i r hr hrd
      simp only [stridePack, List.foldl_nil] at hrd
      exact absurd (Nat.le_of_dvd (by decide) hrd) (not_le.mpr hr.one_lt)
    · intro x hx
      unfold fiberCard stridePack
      simp only [List.foldl_nil]
      by_cases hx1 : x = 1
      · subst hx1; simp
      · have hemp : (Finset.univ.filter fun _ : Fin M => (1 : ℕ) = x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro _ _; omega
        change (Finset.univ.filter fun _ : Fin M => (1 : ℕ) = x).card ≤ M / x + 2
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  | append_singleton l q ih =>
    intro hpw hpr hep hel
    have hpw_l : l.Pairwise (· < ·) := (List.pairwise_append.mp hpw).1
    have hlt_q : ∀ p ∈ l, p < q := fun p hp => (List.pairwise_append.mp hpw).2.2 p hp q (by simp)
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_ep : 0 < e q := hep q (by simp)
    have hq_el : e q * q ≤ M := hel q (by simp)
    have hq_leM : e q ≤ M := le_trans (Nat.le_mul_of_pos_right _ hq_pr.pos) hq_el
    obtain ⟨hpos_l, hdvd_l, hprod_l, hfib_l⟩ :=
      ih hpw_l (fun p hp => hpr p (by simp [hp])) (fun p hp => hep p (by simp [hp]))
        (fun p hp => hel p (by simp [hp]))
    have hlt_bins : ∀ i, ∀ r, r.Prime → r ∣ stridePack M l e i → r < q := by
      intro i r hr hrd
      obtain ⟨p, hpl, hrp⟩ := hdvd_l i r hr hrd
      exact lt_of_le_of_lt hrp (hlt_q p hpl)
    have hfold : stridePack M (l ++ [q]) e = strideStep q (e q) (stridePack M l e) := by
      simp [stridePack, List.foldl_append]
    obtain ⟨hpos', hdvd', hprod', hndvd', hdvd_fib'⟩ :=
      strideStep_spec hq_pr hq_ep hq_leM (stridePack M l e) hpos_l hlt_bins
    rw [hfold]
    refine ⟨hpos', ?_, ?_, ?_⟩
    · intro i r hr hrd
      exact ⟨q, by simp, hdvd' i r hr hrd⟩
    · rw [hprod', hprod_l, List.map_append, List.prod_append]
      simp
    · intro x hx
      by_cases hqx : q ∣ x
      · rcases hqx with ⟨a, rfl⟩
        -- Note `x = q * a = a * q`.
        by_cases ha_lt : ∀ r, r.Prime → r ∣ a → r < q
        · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
          have hS : q ≤ M / e q := (Nat.le_div_iff_mul_le hq_ep).mpr (by linarith)
          rw [mul_comm q a]
          exact (hdvd_fib' a ha_lt).trans (stride_bound_step hq_pr.one_lt.le hS (hfib_l a ha_pos))
        · -- No bin can equal `q * a` if `a` has a prime factor `≥ q`, since `strideStep` multiplies
          -- a `< q`-smooth number by a single copy of `q`.
          have hzero : fiberCard (strideStep q (e q) (stridePack M l e)) (q * a) = 0 := by
            unfold fiberCard
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hEq
            push Not at ha_lt
            obtain ⟨r, hr, hra, hrge⟩ := ha_lt
            dsimp only [strideStep] at hEq
            split_ifs at hEq with hhit
            · have ha_eq : stridePack M l e (Tuple.sort (stridePack M l e) i) = a := by
                have : stridePack M l e (Tuple.sort (stridePack M l e) i) * q = a * q := by linarith
                exact Nat.eq_of_mul_eq_mul_right hq_pr.pos this
              have := hlt_bins (Tuple.sort (stridePack M l e) i) r hr (ha_eq ▸ hra)
              omega
            · have hq_dvd_old : q ∣ stridePack M l e (Tuple.sort (stridePack M l e) i) :=
                ⟨a, hEq⟩
              exact lt_irrefl q (hlt_bins _ q hq_pr hq_dvd_old)
          rw [hzero]
          exact Nat.zero_le _
      · exact (hndvd' x hqx).trans (hfib_l x hx)

/-! ### Section 4: 1-Round Median-Split Bit-Reversal Pairing -/

/-- Reverse the lowest `k` binary bits of `x` (returning a natural number `< 2 ^ k`). -/
def bitRevNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRevNat k (x / 2)

private lemma bitRevNat_succ (k x : ℕ) :
    bitRevNat (k + 1) x = (x % 2) * 2 ^ k + bitRevNat k (x / 2) := rfl

lemma bitRevNat_lt (k x : ℕ) : bitRevNat k x < 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bitRevNat]
  | succ k ih =>
    unfold bitRevNat
    have hmod : x % 2 ≤ 1 := by omega
    have hlt := ih (x / 2)
    rw [pow_succ']
    nlinarith

lemma bitRevNat_mod_two_pow (k x : ℕ) : bitRevNat k (x % 2 ^ k) = bitRevNat k x := by
  induction k generalizing x with
  | zero => simp [bitRevNat]
  | succ k ih =>
    unfold bitRevNat
    have h1 : (x % 2 ^ (k + 1)) % 2 = x % 2 := by
      have hd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
      exact Nat.mod_mod_of_dvd x hd
    have h2 : (x % 2 ^ (k + 1)) / 2 = (x / 2) % 2 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

lemma bitRevNat_eq_add_low_high (k r x : ℕ) (hr : r ≤ k) :
    bitRevNat k x = bitRevNat r x * 2 ^ (k - r) + bitRevNat (k - r) (x / 2 ^ r) := by
  induction r generalizing k x with
  | zero => simp [bitRevNat]
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hrk : r ≤ k := by omega
      have hsub : k + 1 - (r + 1) = k - r := by omega
      rw [hsub, bitRevNat_succ, bitRevNat_succ, ih k (x / 2) hrk, Nat.div_div_eq_div_mul, ← pow_succ']
      have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrk]
      rw [hpow]
      ring

lemma bitRevNat_involutive (k x : ℕ) (hx : x < 2 ^ k) : bitRevNat k (bitRevNat k x) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [bitRevNat]; omega
  | succ k ih =>
    have hdecomp := bitRevNat_eq_add_low_high (k + 1) k (bitRevNat (k + 1) x) (by omega)
    have hsub : k + 1 - k = 1 := by omega
    rw [hsub, pow_one] at hdecomp
    have hdiv : bitRevNat (k + 1) x / 2 ^ k = x % 2 := by
      rw [bitRevNat_succ]
      have hlt := bitRevNat_lt k (x / 2)
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    have hmod : bitRevNat (k + 1) x % 2 ^ k = bitRevNat k (x / 2) := by
      rw [bitRevNat_succ]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (bitRevNat_lt k (x / 2))]
    rw [hdecomp, ← bitRevNat_mod_two_pow k (bitRevNat (k + 1) x), hmod, hdiv]
    have hx2 : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
    rw [ih (x / 2) hx2]
    have hb1 : bitRevNat 1 (x % 2) = x % 2 := by
      simp [bitRevNat]
    rw [hb1]
    have hdm := Nat.div_add_mod x 2
    linarith

/-- Bit-reversal bijection on `Fin (2 ^ k)`. -/
def bitRevEquiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) where
  toFun x := ⟨bitRevNat k x.val, bitRevNat_lt k x.val⟩
  invFun x := ⟨bitRevNat k x.val, bitRevNat_lt k x.val⟩
  left_inv x := Fin.ext (bitRevNat_involutive k x.val x.isLt)
  right_inv x := Fin.ext (bitRevNat_involutive k x.val x.isLt)

/-- Exact dyadic-block intersection bound under bit-reversal: an aligned block of size `2 ^ r`
and an aligned block of size `2 ^ s` inside `Fin (2 ^ k)` meet in at most `2 ^ (r + s - k)`
points (so at most `1` point whenever `r + s ≤ k`). -/
theorem bitRev_dyadic_card (k r s a b : ℕ) (hr : r ≤ k) (_hs : s ≤ k) :
    (Finset.univ.filter fun x : Fin (2 ^ k) =>
      x.val / 2 ^ r = a ∧ (bitRevEquiv k x).val / 2 ^ s = b).card ≤ 2 ^ (r + s - k) := by
  let S := Finset.univ.filter fun x : Fin (2 ^ k) =>
    x.val / 2 ^ r = a ∧ (bitRevEquiv k x).val / 2 ^ s = b
  -- For `x ∈ S`, `y := bitRevNat k x` has `y / 2^s = b` AND `y % 2^(k - r)` is determined by `a`!
  -- Indeed, `bitRevNat k x = bitRevNat r x * 2^(k-r) + bitRevNat (k-r) (x / 2^r)`.
  have hmod_fixed : ∀ x ∈ S, (bitRevEquiv k x).val % 2 ^ (k - r) = bitRevNat (k - r) a := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    change bitRevNat k x.val % 2 ^ (k - r) = bitRevNat (k - r) a
    rw [bitRevNat_eq_add_low_high k r x.val hr, hx.1, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (bitRevNat_lt (k - r) a)]
  -- So `y := (bitRevEquiv k x).val` is uniquely determined by `(y % 2^s) / 2^(k - r)` when `k - r ≤ s`,
  -- and uniquely determined outright when `s ≤ k - r`!
  by_cases hle : r + s ≤ k
  · have hsub : r + s - k = 0 := by omega
    rw [hsub, pow_zero]
    refine Finset.card_le_one.mpr ?_
    intro x₁ hx₁ x₂ hx₂
    have hm1 := hmod_fixed x₁ hx₁
    have hm2 := hmod_fixed x₂ hx₂
    have hd1 := (Finset.mem_filter.mp hx₁).2.2
    have hd2 := (Finset.mem_filter.mp hx₂).2.2
    have hkr : s ≤ k - r := by omega
    have hdvd : 2 ^ s ∣ 2 ^ (k - r) := Nat.pow_dvd_pow 2 hkr
    have hms1 : (bitRevEquiv k x₁).val % 2 ^ s = (bitRevEquiv k x₂).val % 2 ^ s := by
      rw [← Nat.mod_mod_of_dvd (bitRevEquiv k x₁).val hdvd, hm1, ← hm2,
        Nat.mod_mod_of_dvd (bitRevEquiv k x₂).val hdvd]
    have hy_eq : bitRevEquiv k x₁ = bitRevEquiv k x₂ := by
      apply Fin.ext
      rw [← Nat.div_add_mod (bitRevEquiv k x₁).val (2 ^ s),
        ← Nat.div_add_mod (bitRevEquiv k x₂).val (2 ^ s), hd1, hd2, hms1]
    exact (bitRevEquiv k).injective hy_eq
  · push Not at hle
    have hkr : k - r ≤ s := by omega
    have hdiff : s - (k - r) = r + s - k := by omega
    -- Inject `S` into `Finset.range (2 ^ (r + s - k))` via `x ↦ ((bitRevEquiv k x).val % 2^s) / 2^(k-r)`.
    rw [← Finset.card_range (2 ^ (r + s - k))]
    refine Finset.card_le_card_of_injOn (fun x => ((bitRevEquiv k x).val % 2 ^ s) / 2 ^ (k - r)) ?_ ?_
    · intro x _
      simp only [Finset.mem_coe, Finset.mem_range]
      have h1 : (bitRevEquiv k x).val % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      rw [← hdiff]
      have hpow : 2 ^ s = 2 ^ (k - r) * 2 ^ (s - (k - r)) := by
        rw [← pow_add, Nat.add_sub_of_le hkr]
      have h1' : (bitRevEquiv k x).val % 2 ^ s < 2 ^ (s - (k - r)) * 2 ^ (k - r) := by
        rw [mul_comm, ← hpow]; exact h1
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1'
    · intro x₁ hx₁ x₂ hx₂ hEq
      dsimp only at hEq
      have hm1 := hmod_fixed x₁ hx₁
      have hm2 := hmod_fixed x₂ hx₂
      have hd1 := (Finset.mem_filter.mp hx₁).2.2
      have hd2 := (Finset.mem_filter.mp hx₂).2.2
      have hdvd : 2 ^ (k - r) ∣ 2 ^ s := Nat.pow_dvd_pow 2 hkr
      have hmod_sub1 : ((bitRevEquiv k x₁).val % 2 ^ s) % 2 ^ (k - r) = bitRevNat (k - r) a := by
        rw [Nat.mod_mod_of_dvd _ hdvd, hm1]
      have hmod_sub2 : ((bitRevEquiv k x₂).val % 2 ^ s) % 2 ^ (k - r) = bitRevNat (k - r) a := by
        rw [Nat.mod_mod_of_dvd _ hdvd, hm2]
      have hms_eq : (bitRevEquiv k x₁).val % 2 ^ s = (bitRevEquiv k x₂).val % 2 ^ s := by
        rw [← Nat.div_add_mod ((bitRevEquiv k x₁).val % 2 ^ s) (2 ^ (k - r)),
          ← Nat.div_add_mod ((bitRevEquiv k x₂).val % 2 ^ s) (2 ^ (k - r)),
          hEq, hmod_sub1, hmod_sub2]
      have hy_eq : bitRevEquiv k x₁ = bitRevEquiv k x₂ := by
        apply Fin.ext
        rw [← Nat.div_add_mod (bitRevEquiv k x₁).val (2 ^ s),
          ← Nat.div_add_mod (bitRevEquiv k x₂).val (2 ^ s), hd1, hd2, hms_eq]
      exact (bitRevEquiv k).injective hy_eq

/-- Any interval `[L, L + m)` is covered by at most two aligned blocks of size `2 ^ r`
when `m ≤ 2 ^ r`. -/
private lemma interval_covered_by_two_blocks {L m r x : ℕ} (hm : m ≤ 2 ^ r)
    (hx1 : L ≤ x) (hx2 : x < L + m) :
    x / 2 ^ r = L / 2 ^ r ∨ x / 2 ^ r = L / 2 ^ r + 1 := by
  have h1 : L / 2 ^ r ≤ x / 2 ^ r := Nat.div_le_div_right hx1
  have h2 : x / 2 ^ r ≤ (L + 2 ^ r - 1) / 2 ^ r := Nat.div_le_div_right (by omega)
  have h3 : (L + 2 ^ r - 1) / 2 ^ r ≤ L / 2 ^ r + 1 := by
    have hpos : 0 < 2 ^ r := by positivity
    have : L + 2 ^ r - 1 ≤ 2 ^ r * (L / 2 ^ r + 1) + (2 ^ r - 1) := by
      have hdm := Nat.div_add_mod L (2 ^ r)
      have hmlt := Nat.mod_lt L hpos
      have hexp : 2 ^ r * (L / 2 ^ r + 1) = 2 ^ r * (L / 2 ^ r) + 2 ^ r := by ring
      omega
    exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr this
  omega

/-- General contiguous-interval intersection bound under bit-reversal: any two contiguous
intervals of lengths `mA, mB` inside `Fin (2 ^ k)` intersect under `bitRevEquiv k` in at most
`16 * mA * mB / 2 ^ k + 4` points. -/
theorem bitRev_interval_card (k LA mA LB mB : ℕ) (hmA : mA ≤ 2 ^ k) (hmB : mB ≤ 2 ^ k) :
    (Finset.univ.filter fun x : Fin (2 ^ k) =>
      LA ≤ x.val ∧ x.val < LA + mA ∧
      LB ≤ (bitRevEquiv k x).val ∧ (bitRevEquiv k x).val < LB + mB).card ≤
      16 * mA * mB / 2 ^ k + 4 := by
  by_cases h0 : mA = 0 ∨ mB = 0
  · rcases h0 with rfl | rfl <;>
    · rw [Finset.filter_eq_empty_iff.mpr (by intro _ _; omega), Finset.card_empty]
      exact Nat.zero_le _
  · push Not at h0
    set r := Nat.clog 2 mA with hr_def
    set s := Nat.clog 2 mB with hs_def
    have hr_le : r ≤ k := Nat.clog_le_iff_le_pow (by decide) |>.mpr hmA
    have hs_le : s ≤ k := Nat.clog_le_iff_le_pow (by decide) |>.mpr hmB
    have hmA_le : mA ≤ 2 ^ r := Nat.le_pow_clog (by decide) mA
    have hmB_le : mB ≤ 2 ^ s := Nat.le_pow_clog (by decide) mB
    have h2r : 2 ^ r ≤ 2 * mA := by
      by_cases h1 : mA = 1
      · subst h1; simp [r]
      · have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by
          intro hr0; have := hmA_le; rw [hr0, pow_zero] at this; omega)
        have hlt : 2 ^ (r - 1) < mA := by
          have := Nat.lt_clog_iff_pow_lt (by decide) |>.mp (show r - 1 < r by omega)
          exact this
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        omega
    have h2s : 2 ^ s ≤ 2 * mB := by
      by_cases h1 : mB = 1
      · subst h1; simp [s]
      · have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by
          intro hs0; have := hmB_le; rw [hs0, pow_zero] at this; omega)
        have hlt : 2 ^ (s - 1) < mB := by
          have := Nat.lt_clog_iff_pow_lt (by decide) |>.mp (show s - 1 < s by omega)
          exact this
        have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        omega
    let a0 := LA / 2 ^ r
    let b0 := LB / 2 ^ s
    let B (a b : ℕ) : Finset (Fin (2 ^ k)) :=
      Finset.univ.filter fun x : Fin (2 ^ k) =>
        x.val / 2 ^ r = a ∧ (bitRevEquiv k x).val / 2 ^ s = b
    have hsub : (Finset.univ.filter fun x : Fin (2 ^ k) =>
        LA ≤ x.val ∧ x.val < LA + mA ∧
        LB ≤ (bitRevEquiv k x).val ∧ (bitRevEquiv k x).val < LB + mB) ⊆
        (B a0 b0 ∪ B a0 (b0 + 1)) ∪ (B (a0 + 1) b0 ∪ B (a0 + 1) (b0 + 1)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have ha := interval_covered_by_two_blocks hmA_le hx.1 hx.2.1
      have hb := interval_covered_by_two_blocks hmB_le hx.2.2.1 hx.2.2.2
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [B, a0, b0, ha, hb]
    have hcard_le : (Finset.univ.filter fun x : Fin (2 ^ k) =>
        LA ≤ x.val ∧ x.val < LA + mA ∧
        LB ≤ (bitRevEquiv k x).val ∧ (bitRevEquiv k x).val < LB + mB).card ≤
        4 * 2 ^ (r + s - k) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (B a0 b0 ∪ B a0 (b0 + 1)) (B (a0 + 1) b0 ∪ B (a0 + 1) (b0 + 1))
      have h3 := Finset.card_union_le (B a0 b0) (B a0 (b0 + 1))
      have h4 := Finset.card_union_le (B (a0 + 1) b0) (B (a0 + 1) (b0 + 1))
      have hb1 : (B a0 b0).card ≤ 2 ^ (r + s - k) := bitRev_dyadic_card k r s a0 b0 hr_le hs_le
      have hb2 : (B a0 (b0 + 1)).card ≤ 2 ^ (r + s - k) := bitRev_dyadic_card k r s a0 (b0 + 1) hr_le hs_le
      have hb3 : (B (a0 + 1) b0).card ≤ 2 ^ (r + s - k) := bitRev_dyadic_card k r s (a0 + 1) b0 hr_le hs_le
      have hb4 : (B (a0 + 1) (b0 + 1)).card ≤ 2 ^ (r + s - k) :=
        bitRev_dyadic_card k r s (a0 + 1) (b0 + 1) hr_le hs_le
      omega
    by_cases hrs : r + s ≤ k
    · have : r + s - k = 0 := by omega
      rw [this, pow_zero, mul_one] at hcard_le
      exact hcard_le.trans (Nat.le_add_left 4 _)
    · push Not at hrs
      have hmul_pow : 4 * 2 ^ (r + s - k) * 2 ^ k = 4 * (2 ^ r * 2 ^ s) := by
        calc 4 * 2 ^ (r + s - k) * 2 ^ k
            = 4 * (2 ^ (r + s - k) * 2 ^ k) := by ring
          _ = 4 * 2 ^ (r + s - k + k) := by rw [← pow_add]
          _ = 4 * 2 ^ (r + s) := by rw [Nat.sub_add_cancel (le_of_lt hrs)]
          _ = 4 * (2 ^ r * 2 ^ s) := by rw [pow_add]
      have hbound : 4 * (2 ^ r * 2 ^ s) ≤ 16 * mA * mB := by nlinarith
      have hdiv : 4 * 2 ^ (r + s - k) ≤ 16 * mA * mB / 2 ^ k := by
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
      omega

/-- Unique factorization of ordered semiprimes: if `p₁ ≤ q₁`, `p₂ ≤ q₂` are primes and
`p₁ * q₁ = p₂ * q₂`, then `p₁ = p₂` and `q₁ = q₂`. -/
lemma ordered_semiprime_inj {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : p₁.Prime) (_hq₁ : q₁.Prime) (hp₂ : p₂.Prime) (hq₂ : q₂.Prime)
    (h1 : p₁ ≤ q₁) (h2 : p₂ ≤ q₂) (hEq : p₁ * q₁ = p₂ * q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hdvd : p₁ ∣ p₂ * q₂ := ⟨q₁, by linarith⟩
  rcases hp₁.dvd_mul.mp hdvd with h12 | h1q
  · have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h12
    subst hp_eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp₁.pos hEq⟩
  · have hp_eq : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp h1q
    have hq_eq : q₁ = p₂ := by
      rw [hp_eq, mul_comm] at hEq
      exact Nat.eq_of_mul_eq_mul_right hq₂.pos hEq
    omega

/-- Helper: contiguous fiber of a monotone function `g : Fin M → ℕ` is an interval `[L, L + m)`. -/
private lemma exists_interval_of_monotone_fiber {M : ℕ} {g : Fin M → ℕ} (hg : Monotone g) (v : ℕ) :
    ∃ L, (∀ i : Fin M, g i = v ↔ L ≤ i.val ∧ i.val < L + fiberCard g v) := by
  let S := Finset.univ.filter fun i : Fin M => g i = v
  by_cases hemp : S = ∅
  · refine ⟨0, fun i => ?_⟩
    have hcard : fiberCard g v = 0 := by
      unfold fiberCard; change S.card = 0; rw [hemp, Finset.card_empty]
    rw [hcard, add_zero]
    constructor
    · intro hi
      have : i ∈ S := by simp [S, hi]
      rw [hemp] at this; exact absurd this (Finset.notMem_empty i)
    · omega
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let imin := S.min' hne
    let imax := S.max' hne
    have himin_eq : g imin = v := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have himax_eq : g imax = v := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hcontig : ∀ i : Fin M, g i = v ↔ imin.val ≤ i.val ∧ i.val ≤ imax.val := by
      intro i
      constructor
      · intro hi
        have hmem : i ∈ S := by simp [S, hi]
        exact ⟨Finset.min'_le S i hmem, Finset.le_max' S i hmem⟩
      · rintro ⟨h1, h2⟩
        have hle1 : v ≤ g i := himin_eq ▸ hg h1
        have hle2 : g i ≤ v := himax_eq ▸ hg h2
        omega
    have hcard : fiberCard g v = imax.val + 1 - imin.val := by
      unfold fiberCard
      have hbij : S.card = (Finset.Ico imin.val (imax.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          have ⟨h1, h2⟩ := (hcontig i).mp (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ico]; omega
        · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hk2 : k < imax.val + 1 := hk.2
          have hkM : k < M := lt_of_lt_of_le hk2 (Nat.succ_le_of_lt imax.isLt)
          exact ⟨⟨k, hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcontig ⟨k, hkM⟩).mpr ⟨hk.1, Nat.le_of_lt_succ hk2⟩⟩, rfl⟩
      rw [show (Finset.univ.filter fun i : Fin M => g i = v) = S from rfl, hbij, Nat.card_Ico]
    refine ⟨imin.val, fun i => ?_⟩
    rw [hcontig i, hcard]
    have : imin.val ≤ imax.val := Finset.min'_le S imax (Finset.max'_mem S hne)
    omega

/-- **1-Round Median-Split Bit-Reversal Pairing:** Given a sorted list of `2 * 2 ^ k` primes,
split at the median into `lo` and `hi` (`lo i ≤ hi j`) and pair `lo i * hi (bitRevEquiv k i)`.
Every product `x = p * q` (`p ≤ q`) uniquely determines `(p, q)` and has multiplicity at most
`16 * fiberCard lo p * fiberCard hi q / 2 ^ k + 4`, with exact product conservation. -/
theorem median_split_bitRev_pairing {k : ℕ} (f : Fin (2 * 2 ^ k) → ℕ)
    (hf_mono : Monotone f) (hf_prime : ∀ i, (f i).Prime) :
    let lo : Fin (2 ^ k) → ℕ := fun i => f ⟨i.val, by omega⟩
    let hi : Fin (2 ^ k) → ℕ := fun i => f ⟨2 ^ k + i.val, by omega⟩
    let paired : Fin (2 ^ k) → ℕ := fun i => lo i * hi (bitRevEquiv k i)
    (∏ i : Fin (2 ^ k), paired i = ∏ i : Fin (2 * 2 ^ k), f i) ∧
    (∀ p q, p.Prime → q.Prime → p ≤ q →
      fiberCard paired (p * q) ≤ 16 * fiberCard lo p * fiberCard hi q / 2 ^ k + 4) := by
  intro lo hi paired
  have hlo_mono : Monotone lo := fun i j hij => hf_mono (show (⟨i.val, _⟩ : Fin _) ≤ ⟨j.val, _⟩ from hij)
  have hhi_mono : Monotone hi := fun i j hij =>
    hf_mono (show (⟨2 ^ k + i.val, _⟩ : Fin _) ≤ ⟨2 ^ k + j.val, _⟩ by
      change 2 ^ k + i.val ≤ 2 ^ k + j.val; exact Nat.add_le_add_left hij _)
  have hlo_le_hi : ∀ i j : Fin (2 ^ k), lo i ≤ hi j := fun i j =>
    hf_mono (show (⟨i.val, _⟩ : Fin _) ≤ ⟨2 ^ k + j.val, _⟩ by
      change i.val ≤ 2 ^ k + j.val; omega)
  constructor
  · have hmul : ∏ i : Fin (2 ^ k), paired i =
        (∏ i : Fin (2 ^ k), lo i) * (∏ i : Fin (2 ^ k), hi i) := by
      dsimp only [paired]
      rw [Finset.prod_mul_distrib, Equiv.prod_comp (bitRevEquiv k) hi]
    rw [hmul]
    -- Split `∏ i : Fin (2 * 2^k), f i` into lower half `lo` and upper half `hi`.
    let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 * 2 ^ k) :=
      finSumFinEquiv.trans (finCongr (by ring))
    rw [← Equiv.prod_comp e f, Fintype.prod_sum_type]
    rfl
  · intro p q hp hq hpq
    obtain ⟨LA, hLA⟩ := exists_interval_of_monotone_fiber hlo_mono p
    obtain ⟨LB, hLB⟩ := exists_interval_of_monotone_fiber hhi_mono q
    have hcardA : fiberCard lo p ≤ 2 ^ k := by
      unfold fiberCard
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hcardB : fiberCard hi q ≤ 2 ^ k := by
      unfold fiberCard
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hfib_eq : (Finset.univ.filter fun i : Fin (2 ^ k) => paired i = p * q) =
        Finset.univ.filter fun i : Fin (2 ^ k) =>
          LA ≤ i.val ∧ i.val < LA + fiberCard lo p ∧
          LB ≤ (bitRevEquiv k i).val ∧ (bitRevEquiv k i).val < LB + fiberCard hi q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hEq
        have ⟨h1, h2⟩ := ordered_semiprime_inj (hf_prime _) (hf_prime _) hp hq
          (hlo_le_hi i (bitRevEquiv k i)) hpq hEq
        have hA := (hLA i).mp h1
        have hB := (hLB (bitRevEquiv k i)).mp h2
        exact ⟨hA.1, hA.2, hB.1, hB.2⟩
      · rintro ⟨hA1, hA2, hB1, hB2⟩
        have h1 := (hLA i).mpr ⟨hA1, hA2⟩
        have h2 := (hLB (bitRevEquiv k i)).mpr ⟨hB1, hB2⟩
        dsimp only [paired]
        rw [h1, h2]
    unfold fiberCard
    rw [hfib_eq]
    exact bitRev_interval_card k LA (fiberCard lo p) LB (fiberCard hi q) hcardA hcardB

/-! ### Section 5: Stage 4.1 `P_9` Peeling via `Erdos390Absorber.column_stride_pairing` -/

/-- The 9 small primes `{2, 3, 5, 7, 11, 13, 17, 19, 23}`. -/
def P9 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

lemma P9_prime {q : ℕ} (hq : q ∈ P9) : q.Prime ∧ 2 ≤ q ∧ q ≤ 23 := by
  simp only [P9, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma mem_P9_of_prime_le_23 {p : ℕ} (hp : p.Prime) (hle : p ≤ 23) : p ∈ P9 := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> first | exact absurd hp (by decide) | simp [P9]

lemma not_mem_P9_of_ge_29 {p : ℕ} (h : 29 ≤ p) : p ∉ P9 := by
  intro hp
  have := (P9_prime hp).2.2
  omega

/-- Unique factorization of `q * p₁ * p₂` when `q ∈ P9`, `29 ≤ p₁ < p₂`, and `p₁, p₂` are prime. -/
lemma triple_P9_inj {q₁ p₁ r₁ q₂ p₂ r₂ : ℕ}
    (hq₁ : q₁ ∈ P9) (hq₂ : q₂ ∈ P9)
    (hp₁ : p₁.Prime) (hr₁ : r₁.Prime) (hp₂ : p₂.Prime) (hr₂ : r₂.Prime)
    (_h29_1 : 29 ≤ p₁) (h29_2 : 29 ≤ p₂)
    (hlt₁ : p₁ < r₁) (hlt₂ : p₂ < r₂)
    (hEq : q₁ * p₁ * r₁ = q₂ * p₂ * r₂) :
    q₁ = q₂ ∧ p₁ = p₂ ∧ r₁ = r₂ := by
  have hqp₁ := (P9_prime hq₁).1
  have hqp₂ := (P9_prime hq₂).1
  have hqle₁ := (P9_prime hq₁).2.2
  have hqle₂ := (P9_prime hq₂).2.2
  have hdvd_q : q₁ ∣ q₂ * p₂ * r₂ := ⟨p₁ * r₁, by linarith⟩
  have hq_eq : q₁ = q₂ := by
    rcases hqp₁.dvd_mul.mp hdvd_q with hqp | hqr
    · rcases hqp₁.dvd_mul.mp hqp with h12 | h1p
      · exact (Nat.prime_dvd_prime_iff_eq hqp₁ hqp₂).mp h12
      · have := (Nat.prime_dvd_prime_iff_eq hqp₁ hp₂).mp h1p; omega
    · have := (Nat.prime_dvd_prime_iff_eq hqp₁ hr₂).mp hqr; omega
  subst hq_eq
  have hmul : p₁ * r₁ = p₂ * r₂ := by
    have : q₁ * (p₁ * r₁) = q₁ * (p₂ * r₂) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hqp₁.pos this
  obtain ⟨hp_eq, hr_eq⟩ := ordered_semiprime_inj hp₁ hr₁ hp₂ hr₂ (le_of_lt hlt₁) (le_of_lt hlt₂) hmul
  exact ⟨rfl, hp_eq, hr_eq⟩

/-- Properties of a single triple `b = q * p₁ * p₂` with `q ∈ P9`, `29 ≤ p₁ < p₂ ≤ Y`. -/
lemma triple_P9_props {q p₁ p₂ Y : ℕ} (hq : q ∈ P9) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h29 : 29 ≤ p₁) (hlt : p₁ < p₂) (hY : p₂ ≤ Y) :
    let b := q * p₁ * p₂
    ¬ 4 ∣ b ∧
    (∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
    (∀ r ∈ P9, r ∣ b ↔ r = q) ∧
    b.factorization q = 1 ∧
    b.factorization p₁ = 1 ∧
    b.factorization p₂ = 1 ∧
    (∀ p, p.Prime → p ∉ ({q, p₁, p₂} : Finset ℕ) → b.factorization p = 0) := by
  intro b
  have hqp := (P9_prime hq).1
  have hqle := (P9_prime hq).2.2
  have hq_ne_p₁ : q ≠ p₁ := by omega
  have hq_ne_p₂ : q ≠ p₂ := by omega
  have hp₁_ne_p₂ : p₁ ≠ p₂ := by omega
  have hfac : b.factorization =
      Finsupp.single q 1 + Finsupp.single p₁ 1 + Finsupp.single p₂ 1 := by
    dsimp only [b]
    rw [Nat.factorization_mul (mul_ne_zero hqp.ne_zero hp₁.ne_zero) hp₂.ne_zero,
      Nat.factorization_mul hqp.ne_zero hp₁.ne_zero,
      hqp.factorization, hp₁.factorization, hp₂.factorization]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h4
    have h2pow : 2 ^ 2 ∣ b := h4
    have h2le : 2 ≤ b.factorization 2 := by
      have hb0 : b ≠ 0 := mul_ne_zero (mul_ne_zero hqp.ne_zero hp₁.ne_zero) hp₂.ne_zero
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hb0).mp h2pow
    rw [hfac, Finsupp.add_apply, Finsupp.add_apply] at h2le
    have h2p₁ : (Finsupp.single p₁ 1 : ℕ →₀ ℕ) 2 = 0 := Finsupp.single_eq_of_ne (by omega)
    have h2p₂ : (Finsupp.single p₂ 1 : ℕ →₀ ℕ) 2 = 0 := Finsupp.single_eq_of_ne (by omega)
    have h2q : (Finsupp.single q 1 : ℕ →₀ ℕ) 2 ≤ 1 := by
      by_cases hq2 : q = 2
      · subst hq2; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hq2)]
    omega
  · intro p hp hpb
    rcases hp.dvd_mul.mp hpb with hqp₁ | hp₂d
    · rcases hp.dvd_mul.mp hqp₁ with hqd | hp₁d
      · rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hqd]; omega
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp₁).mp hp₁d]; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp₂).mp hp₂d]; exact hY
  · intro r hr
    have hrp := (P9_prime hr).1
    have hrle := (P9_prime hr).2.2
    constructor
    · intro hrb
      rcases hrp.dvd_mul.mp hrb with hqp₁ | hp₂d
      · rcases hrp.dvd_mul.mp hqp₁ with hqd | hp₁d
        · exact (Nat.prime_dvd_prime_iff_eq hrp hqp).mp hqd
        · have := (Nat.prime_dvd_prime_iff_eq hrp hp₁).mp hp₁d; omega
      · have := (Nat.prime_dvd_prime_iff_eq hrp hp₂).mp hp₂d; omega
    · rintro rfl
      exact ⟨p₁ * p₂, by dsimp only [b]; ring⟩
  · simp [hfac, hq_ne_p₁, hq_ne_p₂]
  · simp [hfac, hq_ne_p₁.symm, hp₁_ne_p₂]
  · simp [hfac, hq_ne_p₂.symm, hp₁_ne_p₂.symm]
  · intro p _ hpnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
    have h1 : q ≠ p := Ne.symm hpnot.1
    have h2 : p₁ ≠ p := Ne.symm hpnot.2.1
    have h3 : p₂ ≠ p := Ne.symm hpnot.2.2
    simp [hfac, h1, h2, h3]

/-- Single-shell `P_9` peeling via `Erdos390Absorber.column_stride_pairing`: pairs `M` primes from
shell `A` and `M` primes from shell `B` (with `29 ≤ p₁ < p₂ ≤ Y`, `q * p₁ * p₂ ∈ (n, 2n]`)
into `M` pairwise distinct integers in `(n, 2n]`. -/
theorem peel_P9_single_shell {n Y q M ΔA ΔB : ℕ}
    (hq : q ∈ P9)
    (a b : Fin M → ℕ)
    (ha_prime : ∀ i, (a i).Prime) (hb_prime : ∀ i, (b i).Prime)
    (ha_ge29 : ∀ i, 29 ≤ a i) (hab_lt : ∀ i j, a i < b j) (hb_leY : ∀ i, b i ≤ Y)
    (hmem : ∀ i j, q * a i * b j ∈ Finset.Ioc n (2 * n))
    (hA : ∀ x, (Finset.univ.filter fun i => a i = x).card ≤ ΔA)
    (hB : ∀ x, (Finset.univ.filter fun i => b i = x).card ≤ ΔB)
    (hcap : ΔA ≤ 1 ∨ ΔB ≤ 1 ∨ ΔA * (ΔB + 1) ≤ M) :
    ∃ T : Finset ℕ,
      T.card = M ∧
      T ⊆ Finset.Ioc n (2 * n) ∧
      (∀ x ∈ T, ¬ 4 ∣ x) ∧
      (∀ x ∈ T, ∀ p, p.Prime → p ∣ x → p ≤ Y) ∧
      (∀ x ∈ T, ∀ r ∈ P9, r ∣ x ↔ r = q) ∧
      (∀ x ∈ T, ∃ i j, x = q * a i * b j) ∧
      ∏ x ∈ T, x = q ^ M * (∏ i : Fin M, a i) * (∏ i : Fin M, b i) := by
  have hpair : ∃ π : Fin M ≃ Fin M, Function.Injective (fun i => (a i, b (π i))) := by
    rcases hcap with hA1 | hB1 | hmul
    · refine ⟨Equiv.refl _, fun i₁ i₂ hEq => ?_⟩
      have ha_eq : a i₁ = a i₂ := congrArg Prod.fst hEq
      have hcard : (Finset.univ.filter fun i => a i = a i₁).card ≤ 1 := (hA (a i₁)).trans hA1
      have hm₁ : i₁ ∈ Finset.univ.filter (fun i => a i = a i₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hm₂ : i₂ ∈ Finset.univ.filter (fun i => a i = a i₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq.symm⟩
      exact Finset.card_le_one.mp hcard i₁ hm₁ i₂ hm₂
    · refine ⟨Equiv.refl _, fun i₁ i₂ hEq => ?_⟩
      have hb_eq : b i₁ = b i₂ := congrArg Prod.snd hEq
      have hcard : (Finset.univ.filter fun i => b i = b i₁).card ≤ 1 := (hB (b i₁)).trans hB1
      have hm₁ : i₁ ∈ Finset.univ.filter (fun i => b i = b i₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hm₂ : i₂ ∈ Finset.univ.filter (fun i => b i = b i₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_eq.symm⟩
      exact Finset.card_le_one.mp hcard i₁ hm₁ i₂ hm₂
    · exact column_stride_pairing a b hA hB hmul
  obtain ⟨π, hπ⟩ := hpair
  let f : Fin M → ℕ := fun i => q * a i * b (π i)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    have ⟨_, ha_eq, hb_eq⟩ := triple_P9_inj hq hq (ha_prime i₁) (hb_prime (π i₁))
      (ha_prime i₂) (hb_prime (π i₂)) (ha_ge29 i₁) (ha_ge29 i₂)
      (hab_lt i₁ (π i₁)) (hab_lt i₂ (π i₂)) hEq
    exact hπ (Prod.ext ha_eq hb_eq)
  let T : Finset ℕ := Finset.univ.image f
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hmem i (π i)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (triple_P9_props hq (ha_prime i) (hb_prime (π i)) (ha_ge29 i) (hab_lt i (π i)) (hb_leY (π i))).1
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (triple_P9_props hq (ha_prime i) (hb_prime (π i)) (ha_ge29 i) (hab_lt i (π i)) (hb_leY (π i))).2.1
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (triple_P9_props hq (ha_prime i) (hb_prime (π i)) (ha_ge29 i) (hab_lt i (π i)) (hb_leY (π i))).2.2.1
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact ⟨i, π i, rfl⟩
  · rw [Finset.prod_image (fun i _ j _ h => hf_inj h)]
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Equiv.prod_comp π b]

/-- A finite shell-pair peeling datum for a single prime `q ∈ P9` and shell index `k`. -/
structure ShellPairDatum (n Y q : ℕ) where
  M : ℕ
  ΔA : ℕ
  ΔB : ℕ
  a : Fin M → ℕ
  b : Fin M → ℕ
  ha_prime : ∀ i, (a i).Prime
  hb_prime : ∀ i, (b i).Prime
  ha_ge29 : ∀ i, 29 ≤ a i
  hab_lt : ∀ i j, a i < b j
  hb_leY : ∀ i, b i ≤ Y
  hmem : ∀ i j, q * a i * b j ∈ Finset.Ioc n (2 * n)
  hA : ∀ x, (Finset.univ.filter fun i => a i = x).card ≤ ΔA
  hB : ∀ x, (Finset.univ.filter fun i => b i = x).card ≤ ΔB
  hcap : ΔA ≤ 1 ∨ ΔB ≤ 1 ∨ ΔA * (ΔB + 1) ≤ M

/-- Multi-shell `P_9` peeling: given for each `q ∈ P9` a finite family of shell-pairs whose
first-factor ranges `a` are pairwise disjoint across shells `k` (for each fixed `q`), produces
a single Finset `T_P9 ⊆ (n, 2n]` of pairwise distinct `Y`-smooth triples `q * p₁ * p₂` with
`¬ 4 ∣ b`, unique prime factor in `P_9`, and exact prime multiplicities. -/
theorem peel_P9_multi {n Y : ℕ}
    (K : ℕ → ℕ)
    (D : ∀ q ∈ P9, ∀ k ∈ Finset.range (K q), ShellPairDatum n Y q)
    (hdisj_a : ∀ q (hq : q ∈ P9), ∀ k₁ (hk₁ : k₁ ∈ Finset.range (K q)),
      ∀ k₂ (hk₂ : k₂ ∈ Finset.range (K q)), k₁ ≠ k₂ →
      ∀ i₁ i₂, (D q hq k₁ hk₁).a i₁ ≠ (D q hq k₂ hk₂).a i₂) :
    ∃ T_P9 : Finset ℕ,
      T_P9 ⊆ Finset.Ioc n (2 * n) ∧
      (∀ x ∈ T_P9, ¬ 4 ∣ x) ∧
      (∀ x ∈ T_P9, ∀ p, p.Prime → p ∣ x → p ≤ Y) ∧
      (∀ x ∈ T_P9, ∃ q ∈ P9, ∀ r ∈ P9, r ∣ x ↔ r = q) ∧
      (∀ q (hq : q ∈ P9),
        (∏ x ∈ T_P9, x).factorization q = ∑ k ∈ (Finset.range (K q)).attach, (D q hq k.1 k.2).M) ∧
      (∀ p, p.Prime → 29 ≤ p →
        (∏ x ∈ T_P9, x).factorization p =
          ∑ q ∈ P9.attach, ∑ k ∈ (Finset.range (K q.1)).attach,
            (fiberCard (D q.1 q.2 k.1 k.2).a p + fiberCard (D q.1 q.2 k.1 k.2).b p)) := by
  classical
  -- Construct each shell's Finset via `peel_P9_single_shell`.
  have hshell : ∀ q (hq : q ∈ P9), ∀ k (hk : k ∈ Finset.range (K q)),
      ∃ T : Finset ℕ,
        T.card = (D q hq k hk).M ∧
        T ⊆ Finset.Ioc n (2 * n) ∧
        (∀ x ∈ T, ¬ 4 ∣ x) ∧
        (∀ x ∈ T, ∀ p, p.Prime → p ∣ x → p ≤ Y) ∧
        (∀ x ∈ T, ∀ r ∈ P9, r ∣ x ↔ r = q) ∧
        (∀ x ∈ T, ∃ i j, x = q * (D q hq k hk).a i * (D q hq k hk).b j) ∧
        ∏ x ∈ T, x = q ^ (D q hq k hk).M *
          (∏ i, (D q hq k hk).a i) * (∏ i, (D q hq k hk).b i) := by
    intro q hq k hk
    let d := D q hq k hk
    exact peel_P9_single_shell hq d.a d.b d.ha_prime d.hb_prime d.ha_ge29 d.hab_lt d.hb_leY
      d.hmem d.hA d.hB d.hcap
  choose T_qk hT_card hT_sub hT_n4 hT_sm hT_P9 hT_form hT_prod using hshell
  let T_q : ∀ q ∈ P9, Finset ℕ := fun q hq =>
    (Finset.range (K q)).attach.biUnion fun k => T_qk q hq k.1 k.2
  let T_P9 : Finset ℕ := P9.attach.biUnion fun q => T_q q.1 q.2
  -- Pairwise disjointness across `k` for fixed `q`.
  have hdisj_k : ∀ q (hq : q ∈ P9),
      Set.Pairwise ((Finset.range (K q)).attach : Set {k // k ∈ Finset.range (K q)}) fun k₁ k₂ =>
        Disjoint (T_qk q hq k₁.1 k₁.2) (T_qk q hq k₂.1 k₂.2) := by
    intro q hq k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i₁, j₁, hx_eq₁⟩ := hT_form q hq k₁.1 k₁.2 x hx₁
    obtain ⟨i₂, j₂, hx_eq₂⟩ := hT_form q hq k₂.1 k₂.2 x hx₂
    have hEq : q * (D q hq k₁.1 k₁.2).a i₁ * (D q hq k₁.1 k₁.2).b j₁ =
        q * (D q hq k₂.1 k₂.2).a i₂ * (D q hq k₂.1 k₂.2).b j₂ := hx_eq₁.symm.trans hx_eq₂
    have ⟨_, ha_eq, _⟩ := triple_P9_inj hq hq
      ((D q hq k₁.1 k₁.2).ha_prime i₁) ((D q hq k₁.1 k₁.2).hb_prime j₁)
      ((D q hq k₂.1 k₂.2).ha_prime i₂) ((D q hq k₂.1 k₂.2).hb_prime j₂)
      ((D q hq k₁.1 k₁.2).ha_ge29 i₁) ((D q hq k₂.1 k₂.2).ha_ge29 i₂)
      ((D q hq k₁.1 k₁.2).hab_lt i₁ j₁) ((D q hq k₂.1 k₂.2).hab_lt i₂ j₂) hEq
    exact hdisj_a q hq k₁.1 k₁.2 k₂.1 k₂.2 (fun h => hne (Subtype.ext h)) i₁ i₂ ha_eq
  -- Pairwise disjointness across distinct `q₁ ≠ q₂ ∈ P9`.
  have hdisj_q : Set.Pairwise (P9.attach : Set {q // q ∈ P9}) fun q₁ q₂ =>
      Disjoint (T_q q₁.1 q₁.2) (T_q q₂.1 q₂.2) := by
    intro q₁ _ q₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hx₁ with ⟨k₁, _, hx₁⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨k₂, _, hx₂⟩
    have h1 := (hT_P9 q₁.1 q₁.2 k₁.1 k₁.2 x hx₁ q₁.1 q₁.2).mpr rfl
    have h2 := (hT_P9 q₂.1 q₂.2 k₂.1 k₂.2 x hx₂ q₁.1 q₁.2).mp h1
    exact hne (Subtype.ext h2)
  -- Product formula for `T_P9`.
  have hprod_TP9 : ∏ x ∈ T_P9, x =
      ∏ q ∈ P9.attach, ∏ k ∈ (Finset.range (K q.1)).attach,
        (q.1 ^ (D q.1 q.2 k.1 k.2).M *
          (∏ i, (D q.1 q.2 k.1 k.2).a i) * (∏ i, (D q.1 q.2 k.1 k.2).b i)) := by
    dsimp only [T_P9]
    rw [Finset.prod_biUnion hdisj_q]
    refine Finset.prod_congr rfl fun q _ => ?_
    dsimp only [T_q]
    rw [Finset.prod_biUnion (hdisj_k q.1 q.2)]
    exact Finset.prod_congr rfl fun k _ => hT_prod q.1 q.2 k.1 k.2
  -- Helper: factorization of a finite product of primes equals `fiberCard`.
  have hfac_prod_primes : ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i, (f i).Prime) → ∀ p,
      (∏ i : Fin m, f i).factorization p = fiberCard f p := by
    intro m f hf p
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin m)), f i ≠ 0 := fun i _ => (hf i).ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    unfold fiberCard
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).factorization]
    by_cases hfp : f i = p
    · subst hfp; simp
    · simp [hfp]
  -- Nonzero helper for each shell product.
  have hshell_ne0 : ∀ q ∈ P9.attach, ∀ k ∈ (Finset.range (K q.1)).attach,
      q.1 ^ (D q.1 q.2 k.1 k.2).M *
        (∏ i, (D q.1 q.2 k.1 k.2).a i) * (∏ i, (D q.1 q.2 k.1 k.2).b i) ≠ 0 := by
    intro q _ k _
    have hqp := (P9_prime q.2).1.ne_zero
    have ha0 : ∏ i, (D q.1 q.2 k.1 k.2).a i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ((D q.1 q.2 k.1 k.2).ha_prime i).ne_zero
    have hb0 : ∏ i, (D q.1 q.2 k.1 k.2).b i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ((D q.1 q.2 k.1 k.2).hb_prime i).ne_zero
    positivity
  have hq_ne0 : ∀ q ∈ P9.attach,
      (∏ k ∈ (Finset.range (K q.1)).attach,
        (q.1 ^ (D q.1 q.2 k.1 k.2).M *
          (∏ i, (D q.1 q.2 k.1 k.2).a i) * (∏ i, (D q.1 q.2 k.1 k.2).b i))) ≠ 0 :=
    fun q hq => Finset.prod_ne_zero_iff.mpr fun k hk => hshell_ne0 q hq k hk
  refine ⟨T_P9, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hx⟩
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx⟩
    exact hT_sub q.1 q.2 k.1 k.2 hx
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hx⟩
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx⟩
    exact hT_n4 q.1 q.2 k.1 k.2 x hx
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hx⟩
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx⟩
    exact hT_sm q.1 q.2 k.1 k.2 x hx
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hx⟩
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hx⟩
    exact ⟨q.1, q.2, hT_P9 q.1 q.2 k.1 k.2 x hx⟩
  · intro q hq
    rw [hprod_TP9, Nat.factorization_prod hq_ne0, Finsupp.finsetSum_apply]
    have hinner : ∀ q' ∈ P9.attach,
        (∏ k ∈ (Finset.range (K q'.1)).attach,
          (q'.1 ^ (D q'.1 q'.2 k.1 k.2).M *
            (∏ i, (D q'.1 q'.2 k.1 k.2).a i) * (∏ i, (D q'.1 q'.2 k.1 k.2).b i))).factorization q =
        if q' = ⟨q, hq⟩ then ∑ k ∈ (Finset.range (K q)).attach, (D q hq k.1 k.2).M else 0 := by
      intro q' hq'
      rw [Nat.factorization_prod (hshell_ne0 q' hq'), Finsupp.finsetSum_apply]
      have hterm : ∀ k ∈ (Finset.range (K q'.1)).attach,
          (q'.1 ^ (D q'.1 q'.2 k.1 k.2).M *
            (∏ i, (D q'.1 q'.2 k.1 k.2).a i) * (∏ i, (D q'.1 q'.2 k.1 k.2).b i)).factorization q =
          if q'.1 = q then (D q'.1 q'.2 k.1 k.2).M else 0 := by
        intro k _
        have ha0 : ∏ i, (D q'.1 q'.2 k.1 k.2).a i ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => ((D q'.1 q'.2 k.1 k.2).ha_prime i).ne_zero
        have hb0 : ∏ i, (D q'.1 q'.2 k.1 k.2).b i ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => ((D q'.1 q'.2 k.1 k.2).hb_prime i).ne_zero
        have hqp' := (P9_prime q'.2).1
        have hqp0 : q'.1 ^ (D q'.1 q'.2 k.1 k.2).M ≠ 0 := pow_ne_zero _ hqp'.ne_zero
        rw [Nat.factorization_mul (mul_ne_zero hqp0 ha0) hb0, Finsupp.add_apply,
          Nat.factorization_mul hqp0 ha0, Finsupp.add_apply,
          hqp'.factorization_pow,
          hfac_prod_primes _ (D q'.1 q'.2 k.1 k.2).ha_prime,
          hfac_prod_primes _ (D q'.1 q'.2 k.1 k.2).hb_prime]
        have hqle := (P9_prime hq).2.2
        have hfa : fiberCard (D q'.1 q'.2 k.1 k.2).a q = 0 := by
          unfold fiberCard
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; have := (D q'.1 q'.2 k.1 k.2).ha_ge29 i; omega
        have hfb : fiberCard (D q'.1 q'.2 k.1 k.2).b q = 0 := by
          unfold fiberCard
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          have h1 := (D q'.1 q'.2 k.1 k.2).ha_ge29 i
          have h2 := (D q'.1 q'.2 k.1 k.2).hab_lt i i
          omega
        rw [hfa, hfb, add_zero, add_zero]
        by_cases heq : q'.1 = q
        · simp [heq]
        · simp [heq]
      rw [Finset.sum_congr rfl hterm]
      by_cases heq : q' = ⟨q, hq⟩
      · subst heq; simp
      · have hne1 : q'.1 ≠ q := fun h => heq (Subtype.ext h)
        simp [heq, hne1]
    rw [Finset.sum_congr rfl hinner]
    simp
  · intro p hp hp29
    rw [hprod_TP9, Nat.factorization_prod hq_ne0, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Nat.factorization_prod (hshell_ne0 q hq), Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha0 : ∏ i, (D q.1 q.2 k.1 k.2).a i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ((D q.1 q.2 k.1 k.2).ha_prime i).ne_zero
    have hb0 : ∏ i, (D q.1 q.2 k.1 k.2).b i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ((D q.1 q.2 k.1 k.2).hb_prime i).ne_zero
    have hqp := (P9_prime q.2).1
    have hqp0 : q.1 ^ (D q.1 q.2 k.1 k.2).M ≠ 0 := pow_ne_zero _ hqp.ne_zero
    have hqne : q.1 ≠ p := by have := (P9_prime q.2).2.2; omega
    rw [Nat.factorization_mul (mul_ne_zero hqp0 ha0) hb0, Finsupp.add_apply,
      Nat.factorization_mul hqp0 ha0, Finsupp.add_apply,
      hqp.factorization_pow, Finsupp.single_eq_of_ne hqne.symm, zero_add,
      hfac_prod_primes _ (D q.1 q.2 k.1 k.2).ha_prime,
      hfac_prod_primes _ (D q.1 q.2 k.1 k.2).hb_prime]

/-! ### Section 6: Asymptotic PNT Corollary for Stage 4.1 (`P_9` Peeling) -/

/-- Construct a `Fin M → ℕ` multiset drawing `c p` copies of each `p ∈ S` with `∑ p ∈ S, c p = M`. -/
private lemma exists_multiset_fn {S : Finset ℕ} {c : ℕ → ℕ} :
    ∃ f : Fin (∑ p ∈ S, c p) → ℕ,
      (∀ i, f i ∈ S ∧ 0 < c (f i)) ∧
      (∀ x, fiberCard f x = if x ∈ S then c x else 0) := by
  classical
  let σ := S.sigma (fun p => Finset.range (c p))
  have hcard : σ.card = ∑ p ∈ S, c p := by
    simp [σ, Finset.card_sigma]
  let e : Fin (∑ p ∈ S, c p) ≃ σ := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let f : Fin (∑ p ∈ S, c p) → ℕ := fun i => (e i).1.1
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hmem := Finset.mem_sigma.mp (e i).2
    exact ⟨hmem.1, Nat.pos_of_ne_zero (by
      intro h0; rw [h0] at hmem; exact Finset.notMem_empty _ hmem.2)⟩
  · intro x
    unfold fiberCard
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      have hbij : (Finset.univ.filter fun i : Fin (∑ p ∈ S, c p) => f i = x).card =
          (Finset.range (c x)).card := by
        refine Finset.card_bij (fun i _ => (e i).1.2) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hmem := Finset.mem_sigma.mp (e i).2
          have hx_eq : (e i).1.1 = x := hi
          rw [hx_eq] at hmem
          exact hmem.2
        · intro i₁ hi₁ i₂ hi₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          apply e.injective
          apply Subtype.ext
          exact Sigma.ext (hi₁.trans hi₂.symm) (heq_of_eq hEq)
        · intro j hj
          have hmem : (⟨x, j⟩ : Σ _ : ℕ, ℕ) ∈ σ := Finset.mem_sigma.mpr ⟨hx, hj⟩
          refine ⟨e.symm ⟨⟨x, j⟩, hmem⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.apply_symm_apply]
          · simp only [Equiv.apply_symm_apply]
      rw [hbij, Finset.card_range]
    · rw [ite_eq_right hx]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hEq
      have hmem := Finset.mem_sigma.mp (e i).2
      exact hx (hEq ▸ hmem.1)

/-- Truncate a weight function `w : ℕ → ℕ` on `S` down to an exact target sum `M ≤ ∑ p ∈ S, w p`. -/
private lemma exists_sub_weights {S : Finset ℕ} {w : ℕ → ℕ} {M : ℕ} (hM : M ≤ ∑ p ∈ S, w p) :
    ∃ c : ℕ → ℕ, (∀ p ∈ S, c p ≤ w p) ∧ ∑ p ∈ S, c p = M := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hM
    exact ⟨fun _ => 0, by simp, by simp [hM]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hM
    let ca := min M (w a)
    have hrem : M - ca ≤ ∑ p ∈ s, w p := by omega
    obtain ⟨c', hc'_le, hc'_sum⟩ := ih hrem
    refine ⟨fun p => if p = a then ca else c' p, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · simp [ca]
      · have hne : p ≠ a := fun h => ha (h ▸ hps)
        simp [hne, hc'_le p hps]
    · rw [Finset.sum_insert ha, ite_eq_left rfl]
      have hcongr : ∑ x ∈ s, (if x = a then ca else c' x) = ∑ x ∈ s, c' x :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (show x ≠ a from fun h => ha (h ▸ hx))
      rw [hcongr, hc'_sum]
      omega

/-- Helper: counting primes in `(A, B]` equals `Nat.primeCounting B - Nat.primeCounting A`. -/
private lemma card_primes_Ioc (A B : ℕ) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter Nat.Prime).card = Nat.primeCounting B - Nat.primeCounting A := by
  have h1 : ∀ N, ((Finset.Icc 1 N).filter Nat.Prime).card = Nat.primeCounting N := by
    intro N
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.one_le, by omega⟩, hp.2⟩, rfl⟩
  have hdisj : Disjoint ((Finset.Icc 1 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : ((Finset.Icc 1 A).filter Nat.Prime) ∪ ((Finset.Ioc A B).filter Nat.Prime) =
      (Finset.Icc 1 B).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hAB⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hpA : p ≤ A
      · left; exact ⟨⟨h1, hpA⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, h1 A, h1 B] at hadd
  omega

/-- Helper wrapper: build `f : Fin m → ℕ` with exact fiber cardinalities `c` on `S` when
`∑ p ∈ S, c p = m`. -/
private lemma exists_multiset_fn_of_sum {S : Finset ℕ} {c : ℕ → ℕ} {m : ℕ}
    (hm : ∑ p ∈ S, c p = m) :
    ∃ f : Fin m → ℕ,
      (∀ i, f i ∈ S ∧ 0 < c (f i)) ∧
      (∀ x, fiberCard f x = if x ∈ S then c x else 0) := by
  subst hm
  exact exists_multiset_fn

/-- PNT shell lower bound: for all sufficiently large real `X`, the number of primes in
`(⌊X⌋₊, ⌊(21/20) * X⌋₊]` is at least `(49/1000) * X / Real.log X`. -/
private lemma primeCounting_21_20_eventually :
    ∀ᶠ X : ℝ in atTop,
      (49 / 1000 : ℝ) * X / Real.log X ≤
        ((Nat.primeCounting ⌊(21 / 20 : ℝ) * X⌋₊ : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ)) := by
  have h1 := Erdos390PNT.primeCounting_real_isEquivalent
  have hcomp : (fun X : ℝ => (Nat.primeCounting ⌊(21 / 20 : ℝ) * X⌋₊ : ℝ)) ~[atTop]
      (fun X : ℝ => ((21 / 20 : ℝ) * X) / Real.log ((21 / 20 : ℝ) * X)) :=
    h1.comp_tendsto (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id)
  have hlo : ∀ᶠ X : ℝ in atTop,
      (1 - 1 / 5000 : ℝ) * (((21 / 20 : ℝ) * X) / Real.log ((21 / 20 : ℝ) * X)) ≤
        (Nat.primeCounting ⌊(21 / 20 : ℝ) * X⌋₊ : ℝ) := by
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one
      (by
        filter_upwards [eventually_gt_atTop (4 : ℝ)] with X hX
        have hpos : 0 < Real.log ((21 / 20 : ℝ) * X) := Real.log_pos (by linarith)
        exact (div_pos (by linarith) hpos).ne')).mp hcomp
    have hgt := ht.eventually (eventually_gt_nhds (by norm_num : (1 - 1 / 5000 : ℝ) < 1))
    filter_upwards [hgt, eventually_gt_atTop (4 : ℝ)] with X hX hX4
    have hpos : 0 < ((21 / 20 : ℝ) * X) / Real.log ((21 / 20 : ℝ) * X) :=
      div_pos (by linarith) (Real.log_pos (by linarith))
    exact (le_div_iff₀ hpos).mp (le_of_lt hX)
  have hhi : ∀ᶠ X : ℝ in atTop,
      (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ (1 + 1 / 5000 : ℝ) * (X / Real.log X) := by
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one
      (by
        filter_upwards [eventually_gt_atTop (4 : ℝ)] with X hX
        exact (div_pos (by linarith) (Real.log_pos (by linarith))).ne')).mp h1
    have hlt := ht.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 1 + 1 / 5000))
    filter_upwards [hlt, eventually_gt_atTop (4 : ℝ)] with X hX hX4
    have hpos : 0 < X / Real.log X := div_pos (by linarith) (Real.log_pos (by linarith))
    exact (div_le_iff₀ hpos).mp (le_of_lt hX)
  have hlog : ∀ᶠ X : ℝ in atTop,
      Real.log ((21 / 20 : ℝ) * X) ≤ (1 + 1 / 5000 : ℝ) * Real.log X := by
    have hbig := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (5000 * Real.log (21 / 20)))
    filter_upwards [hbig, eventually_gt_atTop (4 : ℝ)] with X hX hX4
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  filter_upwards [hlo, hhi, hlog, eventually_gt_atTop (4 : ℝ)] with X h1 h2 h3 hX4
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog21 : 0 < Real.log ((21 / 20 : ℝ) * X) := Real.log_pos (by linarith)
  have hdiv : ((21 / 20 : ℝ) * X) / ((1 + 1 / 5000 : ℝ) * Real.log X) ≤
      ((21 / 20 : ℝ) * X) / Real.log ((21 / 20 : ℝ) * X) :=
    div_le_div_of_nonneg_left (by linarith) hlog21 h3
  have hcomb :
      (1 - 1 / 5000 : ℝ) * (((21 / 20 : ℝ) * X) / ((1 + 1 / 5000 : ℝ) * Real.log X)) -
      (1 + 1 / 5000 : ℝ) * (X / Real.log X) ≥ (49 / 1000 : ℝ) * X / Real.log X := by
    have hXlog : 0 < X / Real.log X := div_pos (by linarith) hlogX
    have hA : ((21 / 20 : ℝ) * X) / ((1 + 1 / 5000 : ℝ) * Real.log X) =
        ((21 / 20 : ℝ) / (1 + 1 / 5000 : ℝ)) * (X / Real.log X) := by ring
    have hB : (49 / 1000 : ℝ) * X / Real.log X = (49 / 1000 : ℝ) * (X / Real.log X) := by ring
    rw [hA, hB]
    nlinarith
  nlinarith

/-- Elementary rational sandwich `484 / 10000 < Real.log (21 / 20) < 491 / 10000`. -/
private lemma log_21_20_bounds :
    (484 / 10000 : ℝ) < Real.log (21 / 20 : ℝ) ∧ Real.log (21 / 20 : ℝ) < (491 / 10000 : ℝ) := by
  have hprod : Real.log (21 / 20 : ℝ) =
      Real.log (81 / 80 : ℝ) + Real.log (82 / 81 : ℝ) +
      Real.log (83 / 82 : ℝ) + Real.log (84 / 83 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlo : ∀ a b : ℝ, 0 < a → a < b → 1 - a / b < Real.log (b / a) := by
    intro a b ha hab
    have hinv := Real.log_lt_sub_one_of_pos (div_pos ha (by linarith)) (by
      rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith)
    have hneg : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hhi : ∀ a b : ℝ, 0 < a → a < b → Real.log (b / a) < b / a - 1 := by
    intro a b ha hab
    exact Real.log_lt_sub_one_of_pos (div_pos (by linarith) ha) (by
      rw [ne_eq, div_eq_one_iff_eq ha.ne']; linarith)
  constructor
  · have h1 := hlo 80 81 (by norm_num) (by norm_num)
    have h2 := hlo 81 82 (by norm_num) (by norm_num)
    have h3 := hlo 82 83 (by norm_num) (by norm_num)
    have h4 := hlo 83 84 (by norm_num) (by norm_num)
    linarith
  · have h1 := hhi 80 81 (by norm_num) (by norm_num)
    have h2 := hhi 81 82 (by norm_num) (by norm_num)
    have h3 := hhi 82 83 (by norm_num) (by norm_num)
    have h4 := hhi 83 84 (by norm_num) (by norm_num)
    linarith

/-- Sum of an indicator bounded by `w` over pairwise-disjoint sets is at most `w` (or `0` if outside). -/
private lemma sum_ite_le_of_pairwise_disjoint {K : ℕ} {S : ℕ → Finset ℕ}
    (hdisj : ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) (p w : ℕ) :
    (∑ k ∈ (Finset.range K).attach, if p ∈ S k.1 then w else 0) ≤
      if (∃ k < K, p ∈ S k) then w else 0 := by
  by_cases hex : ∃ k < K, p ∈ S k
  · rw [ite_eq_left hex]
    rcases hex with ⟨k₀, hk₀, hp₀⟩
    have hk₀_mem : (⟨k₀, Finset.mem_range.mpr hk₀⟩ : {k // k ∈ Finset.range K}) ∈
        (Finset.range K).attach := Finset.mem_attach _ _
    rw [Finset.sum_eq_single ⟨k₀, Finset.mem_range.mpr hk₀⟩]
    · simp [hp₀]
    · intro k _ hne
      have hk_ne : k.1 ≠ k₀ := fun h => hne (Subtype.ext h)
      have hnot : p ∉ S k.1 :=
        Finset.disjoint_right.mp (hdisj k.1 (Finset.mem_range.mp k.2) k₀ hk₀ hk_ne) hp₀
      simp [hnot]
    · intro hnot; exact absurd hk₀_mem hnot
  · rw [ite_eq_right hex]
    have hzero : ∀ k ∈ (Finset.range K).attach, (if p ∈ S k.1 then w else 0) = 0 := by
      intro k _
      have hnot : p ∉ S k.1 := fun hp => hex ⟨k.1, Finset.mem_range.mp k.2, hp⟩
      simp [hnot]
    rw [Finset.sum_eq_zero hzero]

/-- Helper: `21/20`-shell prime count lower bound as a Finset cardinality. -/
private lemma primeCounting_21_20_card {X₀ X : ℝ}
    (hX₀ : ∀ x, X₀ ≤ x → (49 / 1000 : ℝ) * x / Real.log x ≤
      (Nat.primeCounting ⌊(21 / 20 : ℝ) * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ))
    (hX : X₀ ≤ X) (hXpos : 0 < X) :
    (49 / 1000 : ℝ) * X / Real.log X ≤
      (((Finset.Ioc ⌊X⌋₊ ⌊(21 / 20 : ℝ) * X⌋₊).filter Nat.Prime).card : ℝ) := by
  have hle : ⌊X⌋₊ ≤ ⌊(21 / 20 : ℝ) * X⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_left (le_of_lt hXpos) (by norm_num))
  rw [card_primes_Ioc _ _ hle, Nat.cast_sub (Nat.monotone_primeCounting hle)]
  exact hX₀ X hX

/-- Helper: construct a balanced `ShellPairDatum n Y q` of size `m ≤ M_cap` drawing from
prime shells `SA` and `SB` with per-prime weights bounded by `w`. -/
private lemma stage41_build_shell_datum {n Y q m M_cap : ℕ}
    {SA SB : Finset ℕ} {w : ℕ → ℕ}
    (hm_cap : m ≤ M_cap)
    (hSA_prime : ∀ p ∈ SA, p.Prime) (hSB_prime : ∀ p ∈ SB, p.Prime)
    (hSA_ge29 : ∀ p ∈ SA, 29 ≤ p)
    (hSA_lt_SB : ∀ p₁ ∈ SA, ∀ p₂ ∈ SB, p₁ < p₂)
    (hSB_leY : ∀ p ∈ SB, p ≤ Y)
    (htriple : ∀ p₁ ∈ SA, ∀ p₂ ∈ SB, q * p₁ * p₂ ∈ Finset.Ioc n (2 * n))
    (hSA_big : 10000 ≤ SA.card) (hSB_big : 10000 ≤ SB.card)
    (hcapA_le : ∀ p ∈ SA, M_cap / SA.card + 1 ≤ w p)
    (hcapB_le : ∀ p ∈ SB, M_cap / SB.card + 1 ≤ w p)
    (hratio : (m : ℝ) / ((SA.card : ℝ) * (SB.card : ℝ)) ≤ 1 / 2) :
    ∃ d : ShellPairDatum n Y q,
      d.M = m ∧
      (∀ i, d.a i ∈ SA) ∧
      (∀ i, d.b i ∈ SB) ∧
      (∀ p, fiberCard d.a p ≤ if p ∈ SA then w p else 0) ∧
      (∀ p, fiberCard d.b p ≤ if p ∈ SB then w p else 0) := by
  by_cases hm0 : m = 0
  · subst hm0
    let d0 : ShellPairDatum n Y q := {
      M := 0
      ΔA := 0
      ΔB := 0
      a := Fin.elim0
      b := Fin.elim0
      ha_prime := fun i => Fin.elim0 i
      hb_prime := fun i => Fin.elim0 i
      ha_ge29 := fun i => Fin.elim0 i
      hab_lt := fun i => Fin.elim0 i
      hb_leY := fun i => Fin.elim0 i
      hmem := fun i => Fin.elim0 i
      hA := fun _ => by simp
      hB := fun _ => by simp
      hcap := Or.inl (by omega)
    }
    exact ⟨d0, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ => by simp [d0, fiberCard], fun _ => by simp [d0, fiberCard]⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hSA_pos : 0 < SA.card := by omega
    have hSB_pos : 0 < SB.card := by omega
    let capA : ℕ := (m - 1) / SA.card + 1
    let capB : ℕ := (m - 1) / SB.card + 1
    have hsumA_ge : m ≤ ∑ _p ∈ SA, capA := by
      rw [Finset.sum_const, smul_eq_mul]
      have hdm := Nat.div_add_mod (m - 1) SA.card
      have hmlt := Nat.mod_lt (m - 1) hSA_pos
      have hexp : SA.card * capA = SA.card * ((m - 1) / SA.card) + SA.card := by
        dsimp only [capA]; ring
      omega
    have hsumB_ge : m ≤ ∑ _p ∈ SB, capB := by
      rw [Finset.sum_const, smul_eq_mul]
      have hdm := Nat.div_add_mod (m - 1) SB.card
      have hmlt := Nat.mod_lt (m - 1) hSB_pos
      have hexp : SB.card * capB = SB.card * ((m - 1) / SB.card) + SB.card := by
        dsimp only [capB]; ring
      omega
    obtain ⟨cA, hcA_le, hcA_sum⟩ := exists_sub_weights hsumA_ge
    obtain ⟨cB, hcB_le, hcB_sum⟩ := exists_sub_weights hsumB_ge
    obtain ⟨a, ha_mem, ha_fib⟩ := exists_multiset_fn_of_sum hcA_sum
    obtain ⟨b, hb_mem, hb_fib⟩ := exists_multiset_fn_of_sum hcB_sum
    have hcap_ok : capA ≤ 1 ∨ capB ≤ 1 ∨ capA * (capB + 1) ≤ m := by
      by_cases hA1 : m ≤ SA.card
      · left; dsimp only [capA]; rw [Nat.div_eq_of_lt (by omega : m - 1 < SA.card)]
      · by_cases hB1 : m ≤ SB.card
        · right; left; dsimp only [capB]; rw [Nat.div_eq_of_lt (by omega : m - 1 < SB.card)]
        · right; right
          have hSA_r : (10000 : ℝ) ≤ (SA.card : ℝ) := by exact_mod_cast hSA_big
          have hSB_r : (10000 : ℝ) ≤ (SB.card : ℝ) := by exact_mod_cast hSB_big
          have hm_r : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10000 ≤ m)
          have hcapA_r : (capA : ℝ) ≤ (m : ℝ) / (SA.card : ℝ) + 1 := by
            dsimp only [capA]; push_cast
            have h1 : (((m - 1) / SA.card : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (SA.card : ℝ) :=
              Nat.cast_div_le
            have h2 : ((m - 1 : ℕ) : ℝ) / (SA.card : ℝ) ≤ (m : ℝ) / (SA.card : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (by positivity)
            linarith
          have hcapB_r : (capB : ℝ) + 1 ≤ (m : ℝ) / (SB.card : ℝ) + 2 := by
            dsimp only [capB]; push_cast
            have h1 : (((m - 1) / SB.card : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (SB.card : ℝ) :=
              Nat.cast_div_le
            have h2 : ((m - 1 : ℕ) : ℝ) / (SB.card : ℝ) ≤ (m : ℝ) / (SB.card : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (by positivity)
            linarith
          have hinvA : (2 : ℝ) / (SA.card : ℝ) ≤ 1 / 100 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hinvB : (1 : ℝ) / (SB.card : ℝ) ≤ 1 / 100 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hinvm : (2 : ℝ) / (m : ℝ) ≤ 1 / 100 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hreal : ((capA * (capB + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by
            push_cast
            have hprod_le : (capA : ℝ) * ((capB : ℝ) + 1) ≤
                ((m : ℝ) / (SA.card : ℝ) + 1) * ((m : ℝ) / (SB.card : ℝ) + 2) :=
              mul_le_mul hcapA_r hcapB_r (by positivity) (by positivity)
            have hexpand : ((m : ℝ) / (SA.card : ℝ) + 1) * ((m : ℝ) / (SB.card : ℝ) + 2) =
                (m : ℝ) * ((m : ℝ) / ((SA.card : ℝ) * (SB.card : ℝ)) +
                  (2 : ℝ) / (SA.card : ℝ) + (1 : ℝ) / (SB.card : ℝ) + (2 : ℝ) / (m : ℝ)) := by
              field_simp [(by linarith : (SA.card : ℝ) ≠ 0),
                (by linarith : (SB.card : ℝ) ≠ 0), (by linarith : (m : ℝ) ≠ 0)]
              ring
            nlinarith
          exact_mod_cast hreal
    refine ⟨{
      M := m
      ΔA := capA
      ΔB := capB
      a := a
      b := b
      ha_prime := fun i => hSA_prime (a i) (ha_mem i).1
      hb_prime := fun i => hSB_prime (b i) (hb_mem i).1
      ha_ge29 := fun i => hSA_ge29 (a i) (ha_mem i).1
      hab_lt := fun i j => hSA_lt_SB (a i) (ha_mem i).1 (b j) (hb_mem j).1
      hb_leY := fun i => hSB_leY (b i) (hb_mem i).1
      hmem := fun i j => htriple (a i) (ha_mem i).1 (b j) (hb_mem j).1
      hA := fun x => by
        change fiberCard a x ≤ capA
        rw [ha_fib x]
        split_ifs with hx
        · exact hcA_le x hx
        · exact Nat.zero_le _
      hB := fun x => by
        change fiberCard b x ≤ capB
        rw [hb_fib x]
        split_ifs with hx
        · exact hcB_le x hx
        · exact Nat.zero_le _
      hcap := hcap_ok
    }, rfl, fun i => (ha_mem i).1, fun i => (hb_mem i).1, ?_, ?_⟩
    · intro p
      rw [ha_fib p]
      split_ifs with hp
      · have hcap_le : capA ≤ M_cap / SA.card + 1 :=
          Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
        exact (hcA_le p hp).trans (hcap_le.trans (hcapA_le p hp))
      · exact le_rfl
    · intro p
      rw [hb_fib p]
      split_ifs with hp
      · have hcap_le : capB ≤ M_cap / SB.card + 1 :=
          Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
        exact (hcB_le p hp).trans (hcap_le.trans (hcapB_le p hp))
      · exact le_rfl

/-- Helper: convert `(49/1000) * X / log X ≤ card` into `(49/c) * (X / log n) ≤ card`
when `1 < X ≤ n^(c/1000)`. -/
private lemma card_log_of_prime_bound {n : ℕ} {X c card : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hc_pos : 0 < c) (hX_gt1 : 1 < X) (hX_le : X ≤ (n : ℝ) ^ (c / 1000))
    (hcard : (49 / 1000 : ℝ) * X / Real.log X ≤ card) :
    (49 / c : ℝ) * (X / Real.log (n : ℝ)) ≤ card := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogX_le : Real.log X ≤ (c / 1000 : ℝ) * Real.log (n : ℝ) := by
    calc Real.log X ≤ Real.log ((n : ℝ) ^ (c / 1000)) := Real.log_le_log hX_pos hX_le
      _ = (c / 1000 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hdiv : (49 / 1000 : ℝ) * X / ((c / 1000 : ℝ) * Real.log (n : ℝ)) ≤
      (49 / 1000 : ℝ) * X / Real.log X :=
    div_le_div_of_nonneg_left (by positivity) hlogX_pos hlogX_le
  have heq : (49 / 1000 : ℝ) * X / ((c / 1000 : ℝ) * Real.log (n : ℝ)) =
      (49 / c : ℝ) * (X / Real.log (n : ℝ)) := by
    field_simp [hc_pos.ne', hlog_pos.ne']
  linarith

/-- Configuration bundle for the two-half `(21 / 20)`-ratio geometric-shell `P_9` peeling
construction, supporting both `Y = ⌊n^(7/10)⌋₊` and `Y = ⌊n^(13/20)⌋₊` without duplication. -/
private structure Stage41Params where
  yExp : ℝ
  loExp : ℝ
  hiExp : ℝ
  halfW : ℝ
  halfWLo : ℝ
  midAExp : ℝ
  midBExp : ℝ
  khRate : ℝ
  c1 : ℝ
  c2 : ℝ
  c1Lo : ℝ
  c2Lo : ℝ
  targetRate : ℝ
  wRate : ℝ
  divFactor : ℕ
  hlo_gt : (1 / 10 : ℝ) < loExp
  hhi_eq : loExp + hiExp = 1
  hhi_le_y : hiExp ≤ yExp
  hlo_le_495 : loExp ≤ 495 / 1000
  h495_le_hi : (495 / 1000 : ℝ) ≤ hiExp
  h2w : loExp + 2 * halfW = 495 / 1000
  hw_pos : 0 < halfWLo
  hw_diff : halfWLo + 1 / 1000 = halfW
  hmidA : loExp + halfWLo = midAExp
  hmidB : midAExp + midBExp = 1
  hmidB_pos : 0 < midBExp
  hhi_pos : 0 < hiExp
  hkh : khRate * (491 / 10000 : ℝ) + 1 / 10000 ≤ halfW
  hkh_pos : 0 < khRate
  hc1_pos : 0 < c1
  hc1_le_c2 : c1 ≤ c2
  hc1Lo_pos : 0 < c1Lo
  hc2Lo_pos : 0 < c2Lo
  hc1_lo : c1Lo + 5 / 10000 = c1
  hc2_lo : c2Lo + 5 / 10000 = c2
  hcA_ratio : c2 / (49 / 495 : ℝ) ≤ 93 / 100
  hcB1_ratio : c1 / (49 / (1000 * hiExp)) ≤ 93 / 100
  hcB2_ratio : c2 / (49 / (1000 * midBExp)) ≤ 93 / 100
  hwRate_pos : 0 < wRate
  hdivFactor_pos : 0 < divFactor
  hw_budget : (divFactor : ℝ) * ((227 / 100 : ℝ) * wRate) ≤ 139 / 1000
  hw_div_hi : (10000 : ℝ) ≤ (wRate / 22) * (10 ^ 9 : ℝ)
  htarget_cap : targetRate ≤ khRate * (c1Lo + c2Lo) * wRate
  hratio_cap : 2 * (c2 * wRate) ≤ (1 / 2 : ℝ) * ((49 / 495 : ℝ) * (49 / (1000 * hiExp)))

private noncomputable def s41KHalf (cfg : Stage41Params) (n : ℕ) : ℕ :=
  ⌊cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ)⌋₊

private noncomputable def s41P (cfg : Stage41Params) (n k : ℕ) : ℝ :=
  (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ k

private noncomputable def s41QLo (cfg : Stage41Params) (n q k : ℕ) : ℝ :=
  (n : ℝ) / ((q : ℝ) * s41P cfg n k)

private noncomputable def s41SA (cfg : Stage41Params) (n k : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊s41P cfg n k⌋₊ ⌊(21 / 20 : ℝ) * s41P cfg n k⌋₊).filter Nat.Prime

private noncomputable def s41SB (cfg : Stage41Params) (n q k : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊s41QLo cfg n q k⌋₊ ⌊(21 / 20 : ℝ) * s41QLo cfg n q k⌋₊).filter Nat.Prime

private noncomputable def s41W (cfg : Stage41Params) (n q : ℕ) : ℝ :=
  cfg.wRate / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))

private noncomputable def s41w (cfg : Stage41Params) (n q p : ℕ) : ℕ := ⌊s41W cfg n q / (p : ℝ)⌋₊

private noncomputable def s41Coeff (cfg : Stage41Params) (n k : ℕ) : ℝ :=
  if k < s41KHalf cfg n then cfg.c1 else cfg.c2

private noncomputable def s41MCap (cfg : Stage41Params) (n q k : ℕ) : ℕ :=
  ⌊s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ)⌋₊

private lemma s41_khalf_bounds (cfg : Stage41Params) {n : ℕ}
    (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ)) :
    ((s41KHalf cfg n : ℝ) ≤ cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ)) ∧
    (cfg.halfWLo * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) ≤ (s41KHalf cfg n : ℝ)) ∧
    (cfg.khRate * Real.log (n : ℝ) ≤ (s41KHalf cfg n : ℝ)) := by
  obtain ⟨hlog21_gt, hlog21_lt⟩ := log_21_20_bounds
  have hlog21_pos : (0 : ℝ) < Real.log (21 / 20 : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hw_nonneg : 0 ≤ cfg.halfW := by linarith [cfg.hw_pos, cfg.hw_diff]
  have hKh_le : (s41KHalf cfg n : ℝ) ≤ cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) :=
    Nat.floor_le (by positivity)
  have hKh_raw : cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) - 1 ≤
      (s41KHalf cfg n : ℝ) := by
    have := Nat.lt_floor_add_one (cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ))
    dsimp only [s41KHalf]; linarith
  have hKh_lo : cfg.halfWLo * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) ≤ (s41KHalf cfg n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) := by
      rw [le_div_iff₀ hlog21_pos]; nlinarith
    have hsub : cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) -
        cfg.halfWLo * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) =
        (1 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) := by
      rw [← cfg.hw_diff]; ring
    linarith
  have hKh_rate : cfg.khRate * Real.log (n : ℝ) ≤ (s41KHalf cfg n : ℝ) := by
    have h1 : cfg.khRate * Real.log (n : ℝ) + 1 ≤
        cfg.halfW * Real.log (n : ℝ) / Real.log (21 / 20 : ℝ) := by
      rw [le_div_iff₀ hlog21_pos]
      have hmul1 : (1 : ℝ) * Real.log (21 / 20 : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) := by
        nlinarith
      have hmul2 : cfg.khRate * Real.log (n : ℝ) * Real.log (21 / 20 : ℝ) ≤
          cfg.khRate * (491 / 10000 : ℝ) * Real.log (n : ℝ) := by
        have hpos : 0 < cfg.khRate * Real.log (n : ℝ) := mul_pos cfg.hkh_pos hlog_pos
        nlinarith
      have hmul3 : (cfg.khRate * (491 / 10000 : ℝ) + 1 / 10000) * Real.log (n : ℝ) ≤
          cfg.halfW * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right cfg.hkh (le_of_lt hlog_pos)
      linarith
    linarith
  exact ⟨hKh_le, hKh_lo, hKh_rate⟩

private lemma s41_P_bounds (cfg : Stage41Params) {n : ℕ}
    (hn1000 : 1000 < n) (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ)) :
    (∀ k, 0 < s41P cfg n k) ∧
    (∀ k, (n : ℝ) ^ cfg.loExp ≤ s41P cfg n k) ∧
    (∀ k < 2 * s41KHalf cfg n, (21 / 20 : ℝ) * s41P cfg n k ≤ (n : ℝ) ^ ((495 : ℝ) / 1000)) ∧
    (∀ k < 2 * s41KHalf cfg n, s41P cfg n k ≤ (n : ℝ) ^ ((495 : ℝ) / 1000)) ∧
    (∀ k, s41KHalf cfg n ≤ k → (n : ℝ) ^ cfg.midAExp ≤ s41P cfg n k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hlog21_gt, _⟩ := log_21_20_bounds
  have hlog21_pos : (0 : ℝ) < Real.log (21 / 20 : ℝ) := by linarith
  obtain ⟨hKh_le, hKh_lo, _⟩ := s41_khalf_bounds cfg hlog10000
  have hP_pos : ∀ k, 0 < s41P cfg n k := fun k => by dsimp only [s41P]; positivity
  have hP_ge : ∀ k, (n : ℝ) ^ cfg.loExp ≤ s41P cfg n k := fun k => by
    dsimp only [s41P]
    have h1 : (1 : ℝ) ≤ (21 / 20 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [Real.rpow_pos_of_pos hn_pos cfg.loExp]
  have hP_succ : ∀ k < 2 * s41KHalf cfg n,
      (21 / 20 : ℝ) * s41P cfg n k ≤ (n : ℝ) ^ ((495 : ℝ) / 1000) := by
    intro k hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (s41KHalf cfg n : ℝ) := by exact_mod_cast hk
    have hlog_pow : ((k + 1 : ℕ) : ℝ) * Real.log (21 / 20 : ℝ) ≤
        (2 * cfg.halfW) * Real.log (n : ℝ) := by
      have h1 : (s41KHalf cfg n : ℝ) * Real.log (21 / 20 : ℝ) ≤ cfg.halfW * Real.log (n : ℝ) :=
        (le_div_iff₀ hlog21_pos).mp hKh_le
      nlinarith
    have hpow_le : (21 / 20 : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ (2 * cfg.halfW) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 21 / 20) (k + 1)),
        Real.log_pow, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (21 / 20 : ℝ) * s41P cfg n k
        = (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ (k + 1) := by dsimp only [s41P]; rw [pow_succ']; ring
      _ ≤ (n : ℝ) ^ cfg.loExp * (n : ℝ) ^ (2 * cfg.halfW) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (n : ℝ) ^ ((495 : ℝ) / 1000) := by rw [← Real.rpow_add hn_pos, cfg.h2w]
  have hP_le : ∀ k < 2 * s41KHalf cfg n, s41P cfg n k ≤ (n : ℝ) ^ ((495 : ℝ) / 1000) :=
    fun k hk => by have := hP_succ k hk; linarith [hP_pos k]
  have hP_mid : ∀ k, s41KHalf cfg n ≤ k → (n : ℝ) ^ cfg.midAExp ≤ s41P cfg n k := by
    intro k hk
    have hk_real : (s41KHalf cfg n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_pow : cfg.halfWLo * Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (21 / 20 : ℝ) := by
      have h1 : cfg.halfWLo * Real.log (n : ℝ) ≤ (s41KHalf cfg n : ℝ) * Real.log (21 / 20 : ℝ) :=
        (div_le_iff₀ hlog21_pos).mp hKh_lo
      nlinarith
    have hpow_ge : (n : ℝ) ^ cfg.halfWLo ≤ (21 / 20 : ℝ) ^ k := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 21 / 20) k),
        Real.log_pow, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (n : ℝ) ^ cfg.midAExp
        = (n : ℝ) ^ cfg.loExp * (n : ℝ) ^ cfg.halfWLo := by rw [← Real.rpow_add hn_pos, cfg.hmidA]
      _ ≤ (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  exact ⟨hP_pos, hP_ge, hP_succ, hP_le, hP_mid⟩

private lemma s41_Q_bounds (cfg : Stage41Params) {n : ℕ}
    (hn1000 : 1000 < n) (h004 : (100 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000))
    (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ)) :
    (∀ q ∈ P9, ∀ k, 0 < s41QLo cfg n q k) ∧
    (∀ q ∈ P9, ∀ k < 2 * s41KHalf cfg n, (n : ℝ) ^ ((501 : ℝ) / 1000) ≤ s41QLo cfg n q k) ∧
    (∀ q ∈ P9, ∀ k, (21 / 20 : ℝ) * s41QLo cfg n q k ≤ (n : ℝ) ^ cfg.hiExp) ∧
    (∀ q ∈ P9, ∀ k, s41QLo cfg n q k ≤ (n : ℝ) ^ cfg.hiExp) ∧
    (∀ q ∈ P9, ∀ k, s41KHalf cfg n ≤ k → s41QLo cfg n q k ≤ (n : ℝ) ^ cfg.midBExp) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hP_pos, hP_ge, _, hP_le, hP_mid⟩ := s41_P_bounds cfg hn1000 hlog10000
  have hQ_pos : ∀ q ∈ P9, ∀ k, 0 < s41QLo cfg n q k := fun q hq k => by
    dsimp only [s41QLo]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (P9_prime hq).1.pos
    exact div_pos hn_pos (mul_pos hq_pos (hP_pos k))
  have hQ_ge : ∀ q ∈ P9, ∀ k < 2 * s41KHalf cfg n,
      (n : ℝ) ^ ((501 : ℝ) / 1000) ≤ s41QLo cfg n q k := by
    intro q hq k hk
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (P9_prime hq).1.pos
    have hq_le23 : (q : ℝ) ≤ 23 := by exact_mod_cast (P9_prime hq).2.2
    dsimp only [s41QLo]
    rw [le_div_iff₀ (mul_pos hq_pos (hP_pos k))]
    have hmul : (q : ℝ) * s41P cfg n k ≤
        (n : ℝ) ^ ((4 : ℝ) / 1000) * (n : ℝ) ^ ((495 : ℝ) / 1000) :=
      mul_le_mul (by linarith) (hP_le k hk) (le_of_lt (hP_pos k)) (by positivity)
    calc (n : ℝ) ^ ((501 : ℝ) / 1000) * ((q : ℝ) * s41P cfg n k)
        ≤ (n : ℝ) ^ ((501 : ℝ) / 1000) *
            ((n : ℝ) ^ ((4 : ℝ) / 1000) * (n : ℝ) ^ ((495 : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (n : ℝ) ^ ((501 : ℝ) / 1000 + (4 : ℝ) / 1000 + (495 : ℝ) / 1000) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
      _ = (n : ℝ) := by norm_num
  have hQ_hi : ∀ q ∈ P9, ∀ k, (21 / 20 : ℝ) * s41QLo cfg n q k ≤ (n : ℝ) ^ cfg.hiExp := by
    intro q hq k
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (P9_prime hq).2.1
    have hPk_ge := hP_ge k
    dsimp only [s41QLo]
    have h1 : (21 / 20 : ℝ) * ((n : ℝ) / ((q : ℝ) * s41P cfg n k)) ≤
        (n : ℝ) / (n : ℝ) ^ cfg.loExp := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by linarith only [hq_ge2]) (hP_pos k)) (by positivity)]
      have : (21 / 20 : ℝ) * (n : ℝ) ^ cfg.loExp ≤ (q : ℝ) * s41P cfg n k := by
        nlinarith [Real.rpow_pos_of_pos hn_pos cfg.loExp]
      nlinarith
    have h2 : (n : ℝ) / (n : ℝ) ^ cfg.loExp = (n : ℝ) ^ cfg.hiExp := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos,
        add_comm, cfg.hhi_eq, Real.rpow_one]
    linarith
  have hQ_le : ∀ q ∈ P9, ∀ k, s41QLo cfg n q k ≤ (n : ℝ) ^ cfg.hiExp :=
    fun q hq k => by have := hQ_hi q hq k; linarith [hQ_pos q hq k]
  have hQ_mid : ∀ q ∈ P9, ∀ k, s41KHalf cfg n ≤ k → s41QLo cfg n q k ≤ (n : ℝ) ^ cfg.midBExp := by
    intro q hq k hk
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (P9_prime hq).2.1
    have hPk_ge := hP_mid k hk
    dsimp only [s41QLo]
    have h1 : (n : ℝ) / ((q : ℝ) * s41P cfg n k) ≤ (n : ℝ) / (n : ℝ) ^ cfg.midAExp := by
      apply div_le_div_of_nonneg_left (le_of_lt hn_pos) (by positivity)
      nlinarith [Real.rpow_pos_of_pos hn_pos cfg.midAExp]
    have h2 : (n : ℝ) / (n : ℝ) ^ cfg.midAExp = (n : ℝ) ^ cfg.midBExp := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos,
        add_comm, cfg.hmidB, Real.rpow_one]
    linarith
  exact ⟨hQ_pos, hQ_ge, hQ_hi, hQ_le, hQ_mid⟩

private lemma s41_shell_props (cfg : Stage41Params) {n : ℕ}
    (hn1000 : 1000 < n) (h004 : (100 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000))
    (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ)) :
    let loA_all := ⌊(n : ℝ) ^ cfg.loExp⌋₊
    let hiB_all := ⌊(n : ℝ) ^ cfg.hiExp⌋₊
    let K_tot := 2 * s41KHalf cfg n
    (∀ k < K_tot, ∀ p ∈ s41SA cfg n k, loA_all < p ∧ p ≤ hiB_all) ∧
    (∀ q ∈ P9, ∀ k < K_tot, ∀ p ∈ s41SB cfg n q k, loA_all < p ∧ p ≤ hiB_all) ∧
    (∀ q ∈ P9, ∀ k₁ < K_tot, ∀ k₂ < K_tot,
      ∀ p₁ ∈ s41SA cfg n k₁, ∀ p₂ ∈ s41SB cfg n q k₂, p₁ < p₂) ∧
    (∀ k₁ < K_tot, ∀ k₂ < K_tot, k₁ ≠ k₂ → Disjoint (s41SA cfg n k₁) (s41SA cfg n k₂)) ∧
    (∀ q ∈ P9, ∀ k₁ < K_tot, ∀ k₂ < K_tot, k₁ ≠ k₂ →
      Disjoint (s41SB cfg n q k₁) (s41SB cfg n q k₂)) ∧
    (∀ q ∈ P9, ∀ k < K_tot, ∀ p₁ ∈ s41SA cfg n k, ∀ p₂ ∈ s41SB cfg n q k,
      q * p₁ * p₂ ∈ Finset.Ioc n (2 * n)) := by
  intro loA_all hiB_all K_tot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hP_pos, hP_ge, hP_succ, _, _⟩ := s41_P_bounds cfg hn1000 hlog10000
  obtain ⟨hQ_pos, hQ_ge, hQ_hi, _, _⟩ := s41_Q_bounds cfg hn1000 h004 hlog10000
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk p hp
    simp only [s41SA, Finset.mem_filter, Finset.mem_Ioc] at hp
    have h1 : loA_all ≤ ⌊s41P cfg n k⌋₊ := Nat.floor_mono (hP_ge k)
    have h2 : ⌊(21 / 20 : ℝ) * s41P cfg n k⌋₊ ≤ hiB_all := Nat.floor_mono (le_trans (hP_succ k hk)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 cfg.h495_le_hi))
    omega
  · intro q hq k hk p hp
    simp only [s41SB, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hlo_le_501 : cfg.loExp ≤ 501 / 1000 := by linarith [cfg.hlo_le_495]
    have h1 : loA_all ≤ ⌊s41QLo cfg n q k⌋₊ := Nat.floor_mono (le_trans
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hlo_le_501) (hQ_ge q hq k hk))
    have h2 : ⌊(21 / 20 : ℝ) * s41QLo cfg n q k⌋₊ ≤ hiB_all := Nat.floor_mono (hQ_hi q hq k)
    omega
  · intro q hq k₁ hk₁ k₂ hk₂ p₁ hp₁ p₂ hp₂
    simp only [s41SA, s41SB, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    have h495_501 : (n : ℝ) ^ ((495 : ℝ) / 1000) ≤ (n : ℝ) ^ ((501 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hfl : ⌊(21 / 20 : ℝ) * s41P cfg n k₁⌋₊ ≤ ⌊s41QLo cfg n q k₂⌋₊ :=
      Nat.floor_mono (le_trans (hP_succ k₁ hk₁) (le_trans h495_501 (hQ_ge q hq k₂ hk₂)))
    omega
  · intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [s41SA, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    have hstep : ∀ a b, a < b → (21 / 20 : ℝ) * s41P cfg n a ≤ s41P cfg n b := fun a b hab => by
      dsimp only [s41P]
      have hpow : (21 / 20 : ℝ) ^ (a + 1) ≤ (21 / 20 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) hab
      calc (21 / 20 : ℝ) * ((n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ a)
          = (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ (a + 1) := by rw [pow_succ']; ring
        _ ≤ (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ b :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.floor_mono (hstep k₁ k₂ hlt); omega
    · have := Nat.floor_mono (hstep k₂ k₁ hgt); omega
  · intro q hq k₁ _ k₂ _ hne
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (P9_prime hq).1.pos
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [s41SB, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    have hstep_Q : ∀ a b, a < b → (21 / 20 : ℝ) * s41QLo cfg n q b ≤ s41QLo cfg n q a := by
      intro a b hab
      dsimp only [s41QLo, s41P]
      have hpow : (21 / 20 : ℝ) ^ (a + 1) ≤ (21 / 20 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) hab
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul2 : (21 / 20 : ℝ) * ((q : ℝ) * ((n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ a)) ≤
          (q : ℝ) * ((n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ b) := by
        calc (21 / 20 : ℝ) * ((q : ℝ) * ((n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ a))
            = (q : ℝ) * (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ (a + 1) := by rw [pow_succ']; ring
          _ ≤ (q : ℝ) * (n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ b :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (q : ℝ) * ((n : ℝ) ^ cfg.loExp * (21 / 20 : ℝ) ^ b) := by ring
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.floor_mono (hstep_Q k₁ k₂ hlt); omega
    · have := Nat.floor_mono (hstep_Q k₂ k₁ hgt); omega
  · intro q hq k _ p₁ hp₁ p₂ hp₂
    simp only [s41SA, s41SB, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (P9_prime hq).1.pos
    have hPk_pos := hP_pos k
    have hp₁_lo : s41P cfg n k < (p₁ : ℝ) := (Nat.floor_lt (le_of_lt hPk_pos)).mp hp₁.1.1
    have hp₁_hi : (p₁ : ℝ) ≤ (21 / 20 : ℝ) * s41P cfg n k :=
      le_trans (Nat.cast_le.mpr hp₁.1.2) (Nat.floor_le (by positivity))
    have hp₂_lo : s41QLo cfg n q k < (p₂ : ℝ) :=
      (Nat.floor_lt (le_of_lt (hQ_pos q hq k))).mp hp₂.1.1
    have hp₂_hi : (p₂ : ℝ) ≤ (21 / 20 : ℝ) * s41QLo cfg n q k :=
      le_trans (Nat.cast_le.mpr hp₂.1.2) (Nat.floor_le (by have := hQ_pos q hq k; positivity))
    rw [Finset.mem_Ioc]
    constructor
    · have hreal : (n : ℝ) < (q : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) := by
        have h1 : (q : ℝ) * s41P cfg n k < (q : ℝ) * (p₁ : ℝ) :=
          mul_lt_mul_of_pos_left hp₁_lo hq_pos
        have h2 : (q : ℝ) * s41P cfg n k * s41QLo cfg n q k = (n : ℝ) := by
          dsimp only [s41QLo]; field_simp [hq_pos.ne', hPk_pos.ne']
        calc (n : ℝ) = (q : ℝ) * s41P cfg n k * s41QLo cfg n q k := h2.symm
          _ < (q : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) :=
              mul_lt_mul'' h1 hp₂_lo (by positivity) (by have := hQ_pos q hq k; positivity)
      exact_mod_cast hreal
    · have hreal : (q : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (q : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) ≤
            (q : ℝ) * ((21 / 20 : ℝ) * s41P cfg n k) * ((21 / 20 : ℝ) * s41QLo cfg n q k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp₁_hi (le_of_lt hq_pos)) hp₂_hi
            (by positivity) (by positivity)
        have h2 : (q : ℝ) * ((21 / 20 : ℝ) * s41P cfg n k) * ((21 / 20 : ℝ) * s41QLo cfg n q k) =
            (441 / 400 : ℝ) * (n : ℝ) := by
          dsimp only [s41QLo]; field_simp [hq_pos.ne', hPk_pos.ne']; ring
        linarith
      exact_mod_cast hreal

private lemma s41_card_bounds (cfg : Stage41Params) {X₀ : ℝ}
    (hX₀ : ∀ X : ℝ, X₀ ≤ X →
      (49 / 1000 : ℝ) * X / Real.log X ≤
        ((Nat.primeCounting ⌊(21 / 20 : ℝ) * X⌋₊ : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ)))
    {n : ℕ} (hn1000 : 1000 < n) (hlo : max X₀ 10000 ≤ (n : ℝ) ^ cfg.loExp)
    (h004 : (100 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000))
    (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ))
    (hlo_log : (10 ^ 8 : ℝ) ≤ (n : ℝ) ^ cfg.loExp / Real.log (n : ℝ)) :
    let K_tot := 2 * s41KHalf cfg n
    (∀ k < K_tot, (49 / 495 : ℝ) * (s41P cfg n k / Real.log (n : ℝ)) ≤ ((s41SA cfg n k).card : ℝ)) ∧
    (∀ q ∈ P9, ∀ k < K_tot,
      (49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) ≤
        ((s41SB cfg n q k).card : ℝ)) ∧
    (∀ q ∈ P9, ∀ k < K_tot, s41KHalf cfg n ≤ k →
      (49 / (1000 * cfg.midBExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) ≤
        ((s41SB cfg n q k).card : ℝ)) ∧
    (∀ k < K_tot, (10000 : ℝ) ≤ ((s41SA cfg n k).card : ℝ)) ∧
    (∀ q ∈ P9, ∀ k < K_tot, (10000 : ℝ) ≤ ((s41SB cfg n q k).card : ℝ)) := by
  intro K_tot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  obtain ⟨hP_pos, hP_ge, _, hP_le, _⟩ := s41_P_bounds cfg hn1000 hlog10000
  obtain ⟨hQ_pos, hQ_ge, _, hQ_le, hQ_mid⟩ := s41_Q_bounds cfg hn1000 h004 hlog10000
  have hlo_le_501 : cfg.loExp ≤ 501 / 1000 := by linarith [cfg.hlo_le_495]
  have hSA_card_log : ∀ k < K_tot,
      (49 / 495 : ℝ) * (s41P cfg n k / Real.log (n : ℝ)) ≤ ((s41SA cfg n k).card : ℝ) := by
    intro k hk
    have hcard := primeCounting_21_20_card hX₀
      (le_trans (le_max_left X₀ 10000) (le_trans hlo (hP_ge k))) (hP_pos k)
    have h1 : (1 : ℝ) < s41P cfg n k := by
      have := le_trans (le_max_right X₀ 10000) (le_trans hlo (hP_ge k)); linarith
    exact card_log_of_prime_bound hn_pos hlog_pos (by norm_num) h1 (hP_le k hk) hcard
  have hSB_raw : ∀ q ∈ P9, ∀ k < K_tot,
      (49 / 1000 : ℝ) * s41QLo cfg n q k / Real.log (s41QLo cfg n q k) ≤
        ((s41SB cfg n q k).card : ℝ) := by
    intro q hq k hk
    have hQ_geX : X₀ ≤ s41QLo cfg n q k := le_trans (le_max_left X₀ 10000) (le_trans hlo
      (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hlo_le_501) (hQ_ge q hq k hk)))
    exact primeCounting_21_20_card hX₀ hQ_geX (hQ_pos q hq k)
  have hQ_gt1 : ∀ q ∈ P9, ∀ k < K_tot, (1 : ℝ) < s41QLo cfg n q k := fun q hq k hk => by
    have h1 := le_trans (le_max_right X₀ 10000) (le_trans hlo
      (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hlo_le_501) (hQ_ge q hq k hk)))
    linarith
  have hSB_hi : ∀ q ∈ P9, ∀ k < K_tot,
      (49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) ≤
        ((s41SB cfg n q k).card : ℝ) := fun q hq k hk => by
    have h := card_log_of_prime_bound hn_pos hlog_pos (by linarith [cfg.hhi_pos] : 0 < 1000 * cfg.hiExp)
      (hQ_gt1 q hq k hk)
      (by
        have hrew : (1000 * cfg.hiExp) / 1000 = cfg.hiExp := by ring
        rw [hrew]; exact hQ_le q hq k)
      (hSB_raw q hq k hk)
    exact h
  have hSB_mid : ∀ q ∈ P9, ∀ k < K_tot, s41KHalf cfg n ≤ k →
      (49 / (1000 * cfg.midBExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) ≤
        ((s41SB cfg n q k).card : ℝ) := fun q hq k hk hge => by
    have h := card_log_of_prime_bound hn_pos hlog_pos (by linarith [cfg.hmidB_pos] : 0 < 1000 * cfg.midBExp)
      (hQ_gt1 q hq k hk)
      (by
        have hrew : (1000 * cfg.midBExp) / 1000 = cfg.midBExp := by ring
        rw [hrew]; exact hQ_mid q hq k hge)
      (hSB_raw q hq k hk)
    exact h
  refine ⟨hSA_card_log, hSB_hi, hSB_mid, ?_, ?_⟩
  · intro k hk
    have h1 := hSA_card_log k hk
    have h2 : (n : ℝ) ^ cfg.loExp / Real.log (n : ℝ) ≤ s41P cfg n k / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (hP_ge k) (le_of_lt hlog_pos)
    linarith
  · intro q hq k hk
    have h1 := hSB_hi q hq k hk
    have hQ_gelo : (n : ℝ) ^ cfg.loExp ≤ s41QLo cfg n q k :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hlo_le_501) (hQ_ge q hq k hk)
    have h2 : (n : ℝ) ^ cfg.loExp / Real.log (n : ℝ) ≤ s41QLo cfg n q k / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hQ_gelo (le_of_lt hlog_pos)
    have hhi_lt1 : cfg.hiExp < 1 := by linarith [cfg.hhi_eq, cfg.hlo_gt]
    have hcoef : (49 / 1000 : ℝ) ≤ 49 / (1000 * cfg.hiExp) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith [cfg.hhi_pos])
      linarith
    have h3 : (49 / 1000 : ℝ) * (10 ^ 8 : ℝ) ≤
        (49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) := by
      have hpos : (10 ^ 8 : ℝ) ≤ s41QLo cfg n q k / Real.log (n : ℝ) := by linarith
      nlinarith
    linarith

private lemma s41_budget_and_cap (cfg : Stage41Params) {n : ℕ}
    (hn1000 : 1000 < n) (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ))
    (hlo_log : (10 ^ 9 : ℝ) ≤ (n : ℝ) ^ cfg.loExp / Real.log (n : ℝ))
    {target e : ℕ → ℕ}
    (htarget : ∀ q ∈ P9,
      (target q : ℝ) ≤ cfg.targetRate / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)))
    (he_lo : ∀ p, p.Prime → ⌊(n : ℝ) ^ cfg.loExp⌋₊ < p → p ≤ ⌊(n : ℝ) ^ cfg.hiExp⌋₊ →
      (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (e p : ℝ)) :
    (∀ q ∈ P9, 0 < s41W cfg n q) ∧
    (∀ p, p.Prime → ⌊(n : ℝ) ^ cfg.loExp⌋₊ < p → p ≤ ⌊(n : ℝ) ^ cfg.hiExp⌋₊ →
      ∑ q ∈ P9, s41w cfg n q p ≤ e p / cfg.divFactor) ∧
    (∀ q ∈ P9, (10000 : ℝ) ≤ s41W cfg n q / (n : ℝ) ^ cfg.hiExp) ∧
    (∀ q ∈ P9, target q ≤ ∑ k ∈ Finset.range (2 * s41KHalf cfg n), s41MCap cfg n q k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hwRate_pos := cfg.hwRate_pos
  obtain ⟨_, _, hKh_rate⟩ := s41_khalf_bounds cfg hlog10000
  have hW_pos : ∀ q ∈ P9, 0 < s41W cfg n q := fun q hq => by
    dsimp only [s41W]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (P9_prime hq).2.1
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq2]
    positivity
  have hw_sum : ∀ p, p.Prime → ⌊(n : ℝ) ^ cfg.loExp⌋₊ < p → p ≤ ⌊(n : ℝ) ^ cfg.hiExp⌋₊ →
      ∑ q ∈ P9, s41w cfg n q p ≤ e p / cfg.divFactor := by
    intro p hp hp1 hp2
    have hep := he_lo p hp hp1 hp2
    have hsum_inv : ∑ q ∈ P9, (1 : ℝ) / ((q : ℝ) - 1) < 227 / 100 := by
      simp only [P9]; norm_num
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hdiv_nn : (0 : ℝ) ≤ (cfg.divFactor : ℝ) := Nat.cast_nonneg _
    have h4cast : (cfg.divFactor : ℝ) * ((∑ q ∈ P9, s41w cfg n q p : ℕ) : ℝ) ≤ (e p : ℝ) := by
      push_cast
      have hsum_le : ∑ q ∈ P9, (s41w cfg n q p : ℝ) ≤
          (227 / 100 : ℝ) * (cfg.wRate * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) := by
        calc ∑ q ∈ P9, (s41w cfg n q p : ℝ)
            ≤ ∑ q ∈ P9, (s41W cfg n q / (p : ℝ)) :=
              Finset.sum_le_sum fun q hq =>
                Nat.floor_le (div_nonneg (le_of_lt (hW_pos q hq)) (le_of_lt hp_pos))
          _ = (∑ q ∈ P9, (1 : ℝ) / ((q : ℝ) - 1)) *
                (cfg.wRate * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun q _ => by dsimp only [s41W]; ring
          _ ≤ (227 / 100 : ℝ) * (cfg.wRate * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_of_lt hsum_inv) (by positivity)
      have hmul_pos : 0 < ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) := by positivity
      have hconst : (cfg.divFactor : ℝ) * ((227 / 100 : ℝ) * cfg.wRate) ≤ (139 / 1000 : ℝ) :=
        cfg.hw_budget
      have hstep : (cfg.divFactor : ℝ) * ∑ q ∈ P9, (s41w cfg n q p : ℝ) ≤
          (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) := by
        have h1 : (cfg.divFactor : ℝ) * ((227 / 100 : ℝ) * (cfg.wRate *
            ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ))) =
            ((cfg.divFactor : ℝ) * ((227 / 100 : ℝ) * cfg.wRate)) *
              (((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) := by ring
        have h2 : (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) =
            (139 / 1000 : ℝ) * (((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) := by ring
        nlinarith
      linarith
    have h4nat : cfg.divFactor * ∑ q ∈ P9, s41w cfg n q p ≤ e p := by exact_mod_cast h4cast
    exact (Nat.le_div_iff_mul_le cfg.hdivFactor_pos).mpr (by linarith)
  have hW_div_hi : ∀ q ∈ P9, (10000 : ℝ) ≤ s41W cfg n q / (n : ℝ) ^ cfg.hiExp := by
    intro q hq
    have hq_le23 : (q : ℝ) - 1 ≤ 22 := by
      have hq23 : (q : ℝ) ≤ 23 := by exact_mod_cast (P9_prime hq).2.2
      linarith only [hq23]
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (P9_prime hq).2.1
      linarith only [hq2]
    have hpow : (n : ℝ) / (n : ℝ) ^ cfg.hiExp = (n : ℝ) ^ cfg.loExp := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos,
        cfg.hhi_eq, Real.rpow_one]
    have h1 : cfg.wRate / 22 ≤ cfg.wRate / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_left hwRate_pos.le (by linarith) hq_le23
    have hrew : s41W cfg n q / (n : ℝ) ^ cfg.hiExp =
        (cfg.wRate / ((q : ℝ) - 1)) * ((n : ℝ) ^ cfg.loExp / Real.log (n : ℝ)) := by
      dsimp only [s41W]; rw [← hpow]; ring
    have hmul : (cfg.wRate / 22) * (10 ^ 9 : ℝ) ≤
        (cfg.wRate / ((q : ℝ) - 1)) * ((n : ℝ) ^ cfg.loExp / Real.log (n : ℝ)) :=
      mul_le_mul h1 hlo_log (by positivity) (by positivity)
    rw [hrew]; linarith [cfg.hw_div_hi]
  have hW_div_log : ∀ q ∈ P9, (10000 : ℝ) ≤ s41W cfg n q / Real.log (n : ℝ) := by
    intro q hq
    have hlog_le_hi : Real.log (n : ℝ) ≤ (n : ℝ) ^ cfg.hiExp := by
      have hle : (n : ℝ) ^ cfg.loExp ≤ (n : ℝ) ^ cfg.hiExp :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_trans cfg.hlo_le_495 cfg.h495_le_hi)
      have hlog_le_lo : Real.log (n : ℝ) ≤ (n : ℝ) ^ cfg.loExp := by
        have := (le_div_iff₀ hlog_pos).mp hlo_log; nlinarith
      linarith
    have hdiv : s41W cfg n q / (n : ℝ) ^ cfg.hiExp ≤ s41W cfg n q / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt (hW_pos q hq)) hlog_pos hlog_le_hi
    linarith [hW_div_hi q hq]
  have htotal : ∀ q ∈ P9, target q ≤ ∑ k ∈ Finset.range (2 * s41KHalf cfg n), s41MCap cfg n q k := by
    intro q hq
    set Kh := s41KHalf cfg n
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (P9_prime hq).2.1
    have hWlog := hW_div_log q hq
    have hsplit : ∑ k ∈ Finset.range (2 * Kh), s41MCap cfg n q k =
        (∑ k ∈ Finset.range Kh, s41MCap cfg n q k) +
        (∑ k ∈ Finset.Ico Kh (2 * Kh), s41MCap cfg n q k) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : Kh ≤ 2 * Kh)]
    have hlow1 : ∀ k ∈ Finset.range Kh,
        cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ)) ≤ (s41MCap cfg n q k : ℝ) := by
      intro k hk
      have h1 : s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ) - 1 ≤ (s41MCap cfg n q k : ℝ) := by
        dsimp only [s41MCap]; have := Nat.lt_floor_add_one (s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ)); linarith
      have hc : s41Coeff cfg n k = cfg.c1 := ite_eq_left (Finset.mem_range.mp hk)
      rw [hc, ← cfg.hc1_lo] at h1
      have hrew : (cfg.c1Lo + 5 / 10000) * s41W cfg n q / Real.log (n : ℝ) =
          cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ)) + (5 / 10000) * (s41W cfg n q / Real.log (n : ℝ)) := by ring
      linarith
    have hlow2 : ∀ k ∈ Finset.Ico Kh (2 * Kh),
        cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ)) ≤ (s41MCap cfg n q k : ℝ) := by
      intro k hk
      have hk_ge : Kh ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 : s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ) - 1 ≤ (s41MCap cfg n q k : ℝ) := by
        dsimp only [s41MCap]; have := Nat.lt_floor_add_one (s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ)); linarith
      have hc : s41Coeff cfg n k = cfg.c2 := ite_eq_right (by omega)
      rw [hc, ← cfg.hc2_lo] at h1
      have hrew : (cfg.c2Lo + 5 / 10000) * s41W cfg n q / Real.log (n : ℝ) =
          cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ)) + (5 / 10000) * (s41W cfg n q / Real.log (n : ℝ)) := by ring
      linarith
    have hsum_real : (target q : ℝ) ≤ ((∑ k ∈ Finset.range (2 * Kh), s41MCap cfg n q k : ℕ) : ℝ) := by
      rw [hsplit]; push_cast
      have hs1 : (Kh : ℝ) * (cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ))) ≤
          ∑ k ∈ Finset.range Kh, (s41MCap cfg n q k : ℝ) := by
        calc (Kh : ℝ) * (cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ)))
            = ∑ _k ∈ Finset.range Kh, (cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range Kh, (s41MCap cfg n q k : ℝ) := Finset.sum_le_sum hlow1
      have hs2 : (Kh : ℝ) * (cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ))) ≤
          ∑ k ∈ Finset.Ico Kh (2 * Kh), (s41MCap cfg n q k : ℝ) := by
        have hcard : (Finset.Ico Kh (2 * Kh)).card = Kh := by rw [Nat.card_Ico]; omega
        calc (Kh : ℝ) * (cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ)))
            = ∑ _k ∈ Finset.Ico Kh (2 * Kh), (cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ))) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Ico Kh (2 * Kh), (s41MCap cfg n q k : ℝ) := Finset.sum_le_sum hlow2
      have hc12_nn : 0 ≤ cfg.c1Lo + cfg.c2Lo := by
        linarith [cfg.hc1Lo_pos, cfg.hc2Lo_pos]
      have hcomb : cfg.khRate * (cfg.c1Lo + cfg.c2Lo) * s41W cfg n q ≤
          (Kh : ℝ) * (cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ))) +
          (Kh : ℝ) * (cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ))) := by
        have h1 : (Kh : ℝ) * (cfg.c1Lo * (s41W cfg n q / Real.log (n : ℝ))) +
            (Kh : ℝ) * (cfg.c2Lo * (s41W cfg n q / Real.log (n : ℝ))) =
            (Kh : ℝ) * ((cfg.c1Lo + cfg.c2Lo) * (s41W cfg n q / Real.log (n : ℝ))) := by ring
        have h2 : cfg.khRate * (cfg.c1Lo + cfg.c2Lo) * s41W cfg n q =
            (cfg.khRate * Real.log (n : ℝ)) * ((cfg.c1Lo + cfg.c2Lo) * (s41W cfg n q / Real.log (n : ℝ))) := by
          field_simp [hlog_pos.ne']
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right hKh_rate (by have := hW_pos q hq; positivity)
      have ht_le : (target q : ℝ) ≤ cfg.khRate * (cfg.c1Lo + cfg.c2Lo) * s41W cfg n q := by
        have htq := htarget q hq
        have hbase_pos : 0 < (1 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)) := by
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq2]
          positivity
        have hrew1 : cfg.khRate * (cfg.c1Lo + cfg.c2Lo) * s41W cfg n q =
            (cfg.khRate * (cfg.c1Lo + cfg.c2Lo) * cfg.wRate) *
              ((1 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) := by
          dsimp only [s41W]; ring
        have hrew2 : cfg.targetRate / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)) =
            cfg.targetRate * ((1 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) := by ring
        nlinarith [cfg.htarget_cap]
      linarith
    exact_mod_cast hsum_real
  exact ⟨hW_pos, hw_sum, hW_div_hi, htotal⟩

private lemma s41_cap_le_w_and_ratio (cfg : Stage41Params) {n : ℕ}
    (hn1000 : 1000 < n) (h004 : (100 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000))
    (hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ))
    (hW_pos : ∀ q ∈ P9, 0 < s41W cfg n q)
    (hW_div_hi : ∀ q ∈ P9, (10000 : ℝ) ≤ s41W cfg n q / (n : ℝ) ^ cfg.hiExp)
    (hSA_card_log : ∀ k < 2 * s41KHalf cfg n,
      (49 / 495 : ℝ) * (s41P cfg n k / Real.log (n : ℝ)) ≤ ((s41SA cfg n k).card : ℝ))
    (hSB_hi : ∀ q ∈ P9, ∀ k < 2 * s41KHalf cfg n,
      (49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) ≤
        ((s41SB cfg n q k).card : ℝ))
    (hSB_mid : ∀ q ∈ P9, ∀ k < 2 * s41KHalf cfg n, s41KHalf cfg n ≤ k →
      (49 / (1000 * cfg.midBExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) ≤
        ((s41SB cfg n q k).card : ℝ))
    (hSA_10000 : ∀ k < 2 * s41KHalf cfg n, (10000 : ℝ) ≤ ((s41SA cfg n k).card : ℝ))
    (hSB_10000 : ∀ q ∈ P9, ∀ k < 2 * s41KHalf cfg n, (10000 : ℝ) ≤ ((s41SB cfg n q k).card : ℝ)) :
    let K_tot := 2 * s41KHalf cfg n
    (∀ q ∈ P9, ∀ k < K_tot, ∀ p ∈ s41SA cfg n k,
      s41MCap cfg n q k / (s41SA cfg n k).card + 1 ≤ s41w cfg n q p) ∧
    (∀ q ∈ P9, ∀ k < K_tot, ∀ p ∈ s41SB cfg n q k,
      s41MCap cfg n q k / (s41SB cfg n q k).card + 1 ≤ s41w cfg n q p) ∧
    (∀ q ∈ P9, ∀ k < K_tot, ∀ m ≤ s41MCap cfg n q k,
      (m : ℝ) / (((s41SA cfg n k).card : ℝ) * ((s41SB cfg n q k).card : ℝ)) ≤ 1 / 2) := by
  intro K_tot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hc2_pos : 0 < cfg.c2 := lt_of_lt_of_le cfg.hc1_pos cfg.hc1_le_c2
  have hc2w_pos : 0 < cfg.c2 * cfg.wRate := mul_pos hc2_pos cfg.hwRate_pos
  obtain ⟨hP_pos, _, _, hP_le, _⟩ := s41_P_bounds cfg hn1000 hlog10000
  obtain ⟨hQ_pos, _, _, hQ_le, _⟩ := s41_Q_bounds cfg hn1000 h004 hlog10000
  have hM_le_c2 : ∀ q ∈ P9, ∀ k,
      (s41MCap cfg n q k : ℝ) ≤ cfg.c2 * s41W cfg n q / Real.log (n : ℝ) := by
    intro q hq k
    have h1 : (s41MCap cfg n q k : ℝ) ≤ s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ) :=
      Nat.floor_le (by
        dsimp only [s41Coeff]; split_ifs
        · have := hW_pos q hq; have := cfg.hc1_pos; positivity
        · have := hW_pos q hq; positivity)
    have hc : s41Coeff cfg n k ≤ cfg.c2 := by
      dsimp only [s41Coeff]; split_ifs; exact cfg.hc1_le_c2; exact le_rfl
    have h2 : s41Coeff cfg n k * s41W cfg n q / Real.log (n : ℝ) ≤
        cfg.c2 * s41W cfg n q / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (le_of_lt (hW_pos q hq)))
        (le_of_lt hlog_pos)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro q hq k hk p hp
    have hp_hi : (p : ℝ) ≤ (21 / 20 : ℝ) * s41P cfg n k := by
      simp only [s41SA, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact le_trans (Nat.cast_le.mpr hp.1.2) (Nat.floor_le (by have := hP_pos k; positivity))
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      simp only [s41SA, Finset.mem_filter] at hp; exact_mod_cast hp.2.pos
    have hW_Pk : (10000 : ℝ) ≤ s41W cfg n q / s41P cfg n k := by
      have hPk_hi : s41P cfg n k ≤ (n : ℝ) ^ cfg.hiExp :=
        le_trans (hP_le k hk) (Real.rpow_le_rpow_of_exponent_le hn_ge1 cfg.h495_le_hi)
      have := div_le_div_of_nonneg_left (le_of_lt (hW_pos q hq)) (hP_pos k) hPk_hi
      linarith [hW_div_hi q hq]
    have hw_lo : (95 / 100 : ℝ) * (s41W cfg n q / s41P cfg n k) ≤ (s41w cfg n q p : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (le_of_lt (hW_pos q hq)) hp_pos hp_hi
      have h2 : s41W cfg n q / (p : ℝ) - 1 ≤ (s41w cfg n q p : ℝ) := by
        dsimp only [s41w]; have := Nat.lt_floor_add_one (s41W cfg n q / (p : ℝ)); linarith
      have hrew : s41W cfg n q / ((21 / 20 : ℝ) * s41P cfg n k) = (20 / 21 : ℝ) * (s41W cfg n q / s41P cfg n k) := by ring
      linarith
    have hdiv_le : ((s41MCap cfg n q k / (s41SA cfg n k).card : ℕ) : ℝ) ≤
        (93 / 100 : ℝ) * (s41W cfg n q / s41P cfg n k) := by
      have hnat : ((s41MCap cfg n q k / (s41SA cfg n k).card : ℕ) : ℝ) ≤
          (s41MCap cfg n q k : ℝ) / ((s41SA cfg n k).card : ℝ) := Nat.cast_div_le
      have hlo := hSA_card_log k hk
      have hlo_pos : 0 < (49 / 495 : ℝ) * (s41P cfg n k / Real.log (n : ℝ)) := by
        have := hP_pos k; positivity
      have h2 := div_le_div₀ (by have := hW_pos q hq; positivity) (hM_le_c2 q hq k) hlo_pos hlo
      have hrew : (cfg.c2 * s41W cfg n q / Real.log (n : ℝ)) /
            ((49 / 495 : ℝ) * (s41P cfg n k / Real.log (n : ℝ))) =
          (cfg.c2 / (49 / 495 : ℝ)) * (s41W cfg n q / s41P cfg n k) := by
        field_simp [hlog_pos.ne', (hP_pos k).ne']
      nlinarith [cfg.hcA_ratio]
    have hreal : ((s41MCap cfg n q k / (s41SA cfg n k).card + 1 : ℕ) : ℝ) ≤ (s41w cfg n q p : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  · intro q hq k hk p hp
    have hp_hi : (p : ℝ) ≤ (21 / 20 : ℝ) * s41QLo cfg n q k := by
      simp only [s41SB, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact le_trans (Nat.cast_le.mpr hp.1.2) (Nat.floor_le (by have := hQ_pos q hq k; positivity))
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      simp only [s41SB, Finset.mem_filter] at hp; exact_mod_cast hp.2.pos
    have hW_Qk : (10000 : ℝ) ≤ s41W cfg n q / s41QLo cfg n q k := by
      have := div_le_div_of_nonneg_left (le_of_lt (hW_pos q hq)) (hQ_pos q hq k) (hQ_le q hq k)
      linarith [hW_div_hi q hq]
    have hw_lo : (95 / 100 : ℝ) * (s41W cfg n q / s41QLo cfg n q k) ≤ (s41w cfg n q p : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (le_of_lt (hW_pos q hq)) hp_pos hp_hi
      have h2 : s41W cfg n q / (p : ℝ) - 1 ≤ (s41w cfg n q p : ℝ) := by
        dsimp only [s41w]; have := Nat.lt_floor_add_one (s41W cfg n q / (p : ℝ)); linarith
      have hrew : s41W cfg n q / ((21 / 20 : ℝ) * s41QLo cfg n q k) =
          (20 / 21 : ℝ) * (s41W cfg n q / s41QLo cfg n q k) := by ring
      linarith
    have hdiv_le : ((s41MCap cfg n q k / (s41SB cfg n q k).card : ℕ) : ℝ) ≤
        (93 / 100 : ℝ) * (s41W cfg n q / s41QLo cfg n q k) := by
      have hnat : ((s41MCap cfg n q k / (s41SB cfg n q k).card : ℕ) : ℝ) ≤
          (s41MCap cfg n q k : ℝ) / ((s41SB cfg n q k).card : ℝ) := Nat.cast_div_le
      by_cases hkh : k < s41KHalf cfg n
      · have hM_le : (s41MCap cfg n q k : ℝ) ≤ cfg.c1 * s41W cfg n q / Real.log (n : ℝ) := by
          dsimp only [s41MCap, s41Coeff]; rw [ite_eq_left hkh]
          exact Nat.floor_le (by have := hW_pos q hq; have := cfg.hc1_pos; positivity)
        have hlo := hSB_hi q hq k hk
        have hhi_pos := cfg.hhi_pos
        have hlo_pos : 0 < (49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) := by
          have := hQ_pos q hq k; positivity
        have h2 := div_le_div₀ (by have := hW_pos q hq; have := cfg.hc1_pos; positivity) hM_le hlo_pos hlo
        have hrew : (cfg.c1 * s41W cfg n q / Real.log (n : ℝ)) /
              ((49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ))) =
            (cfg.c1 / (49 / (1000 * cfg.hiExp))) * (s41W cfg n q / s41QLo cfg n q k) := by
          field_simp [hlog_pos.ne', (hQ_pos q hq k).ne', hhi_pos.ne']
        nlinarith [cfg.hcB1_ratio]
      · have hM_le : (s41MCap cfg n q k : ℝ) ≤ cfg.c2 * s41W cfg n q / Real.log (n : ℝ) := by
          dsimp only [s41MCap, s41Coeff]; rw [ite_eq_right hkh]
          exact Nat.floor_le (by have := hW_pos q hq; positivity)
        have hlo := hSB_mid q hq k hk (by omega)
        have hmid_pos := cfg.hmidB_pos
        have hlo_pos : 0 < (49 / (1000 * cfg.midBExp)) * (s41QLo cfg n q k / Real.log (n : ℝ)) := by
          have := hQ_pos q hq k; positivity
        have h2 := div_le_div₀ (by have := hW_pos q hq; positivity) hM_le hlo_pos hlo
        have hrew : (cfg.c2 * s41W cfg n q / Real.log (n : ℝ)) /
              ((49 / (1000 * cfg.midBExp)) * (s41QLo cfg n q k / Real.log (n : ℝ))) =
            (cfg.c2 / (49 / (1000 * cfg.midBExp))) * (s41W cfg n q / s41QLo cfg n q k) := by
          field_simp [hlog_pos.ne', (hQ_pos q hq k).ne', hmid_pos.ne']
        nlinarith [cfg.hcB2_ratio]
    have hreal : ((s41MCap cfg n q k / (s41SB cfg n q k).card + 1 : ℕ) : ℝ) ≤ (s41w cfg n q p : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  · intro q hq k hk m hm
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (P9_prime hq).1.pos
    have hhi_pos := cfg.hhi_pos
    have hprod_S : ((49 / 495 : ℝ) * (49 / (1000 * cfg.hiExp))) *
        (((n : ℝ) / (q : ℝ)) / (Real.log (n : ℝ)) ^ 2) ≤
        ((s41SA cfg n k).card : ℝ) * ((s41SB cfg n q k).card : ℝ) := by
      have hmul := mul_le_mul (hSA_card_log k hk) (hSB_hi q hq k hk)
        (by have := hQ_pos q hq k; positivity) (by positivity)
      have hPQ : s41P cfg n k * s41QLo cfg n q k = (n : ℝ) / (q : ℝ) := by
        dsimp only [s41QLo]; field_simp [hq_pos.ne', (hP_pos k).ne']
      have hrew : (49 / 495 : ℝ) * (s41P cfg n k / Real.log (n : ℝ)) *
          ((49 / (1000 * cfg.hiExp)) * (s41QLo cfg n q k / Real.log (n : ℝ))) =
          ((49 / 495 : ℝ) * (49 / (1000 * cfg.hiExp))) *
            (((n : ℝ) / (q : ℝ)) / (Real.log (n : ℝ)) ^ 2) := by
        rw [← hPQ]; ring
      linarith only [hmul, hrew]
    have hm_ub : (m : ℝ) ≤
        (cfg.c2 * cfg.wRate) *
          ((1 / ((q : ℝ) - 1)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) := by
      have h1 : (m : ℝ) ≤ (s41MCap cfg n q k : ℝ) := by exact_mod_cast hm
      have h2 := hM_le_c2 q hq k
      have hrew : cfg.c2 * s41W cfg n q / Real.log (n : ℝ) =
          (cfg.c2 * cfg.wRate) *
            ((1 / ((q : ℝ) - 1)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) := by
        dsimp only [s41W]; ring
      linarith only [h1, h2, hrew]
    have hq_ratio : (1 : ℝ) / ((q : ℝ) - 1) ≤ 2 * (1 / (q : ℝ)) := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (P9_prime hq).2.1
      rw [mul_one_div, div_le_div_iff₀ (by linarith only [hq2]) (by linarith only [hq2])]
      linarith only [hq2]
    have hS_pos : (0 : ℝ) < ((s41SA cfg n k).card : ℝ) * ((s41SB cfg n q k).card : ℝ) := by
      have h1 := hSA_10000 k hk
      have h2 := hSB_10000 q hq k hk
      positivity
    rw [div_le_iff₀ hS_pos]
    have hbase : 0 < ((n : ℝ) / (q : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by positivity
    have hm_ub2 : (m : ℝ) ≤
        (2 * (cfg.c2 * cfg.wRate)) *
          (((n : ℝ) / (q : ℝ)) / (Real.log (n : ℝ)) ^ 2) := by
      have hstep : (1 / ((q : ℝ) - 1)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
          (2 * (1 / (q : ℝ))) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hq_ratio (by positivity)
      have hrew : (2 * (1 / (q : ℝ))) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
          2 * (((n : ℝ) / (q : ℝ)) / (Real.log (n : ℝ)) ^ 2) := by ring
      nlinarith only [hm_ub, hstep, hrew, hc2w_pos]
    nlinarith only [hm_ub2, hprod_S, cfg.hratio_cap, hbase]

private lemma stage41_P9_peeling_core (cfg : Stage41Params) :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ cfg.yExp⌋₊
      let loA_all := ⌊(n : ℝ) ^ cfg.loExp⌋₊
      let hiB_all := ⌊(n : ℝ) ^ cfg.hiExp⌋₊
      ∀ (target e : ℕ → ℕ),
        (∀ q ∈ P9, (target q : ℝ) ≤ cfg.targetRate / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) →
        (∀ p, p.Prime → loA_all < p → p ≤ hiB_all →
          (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (e p : ℝ)) →
        ∃ T_P9 : Finset ℕ,
          T_P9 ⊆ Finset.Ioc n (2 * n) ∧
          (∀ b ∈ T_P9, ¬ 4 ∣ b) ∧
          (∀ b ∈ T_P9, ∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
          (∀ b ∈ T_P9, ∃ q ∈ P9, ∀ r ∈ P9, r ∣ b ↔ r = q) ∧
          (∀ q ∈ P9, (∏ b ∈ T_P9, b).factorization q = target q) ∧
          (∀ p, p.Prime → 29 ≤ p →
            (∏ b ∈ T_P9, b).factorization p ≤ if loA_all < p ∧ p ≤ hiB_all then e p / cfg.divFactor else 0) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp primeCounting_21_20_eventually
  have hlo_pos : 0 < cfg.loExp := by linarith [cfg.hlo_gt]
  have hlo_sub_pos : 0 < cfg.loExp - (1 / 10 : ℝ) := by linarith [cfg.hlo_gt]
  have hn_rpow_lo : Tendsto (fun n : ℕ => (n : ℝ) ^ cfg.loExp) atTop atTop :=
    (tendsto_rpow_atTop hlo_pos).comp tendsto_natCast_atTop_atTop
  have hn_rpow_sub : Tendsto (fun n : ℕ => (n : ℝ) ^ (cfg.loExp - (1 / 10 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hlo_sub_pos).comp tendsto_natCast_atTop_atTop
  have hn_rpow004 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hn_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn_lo_div_log :
      ∀ᶠ n : ℕ in atTop, (10 ^ 9 : ℝ) ≤ (n : ℝ) ^ cfg.loExp / Real.log (n : ℝ) := by
    filter_upwards
      [eventually_gt_atTop 1000,
       hn_rpow_sub.eventually (eventually_ge_atTop (10 ^ 10 : ℝ))] with n hn1000 hsub
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_le : Real.log (n : ℝ) ≤ 10 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 10)) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
      rw [Real.log_rpow hn_pos] at h1
      linarith
    rw [le_div_iff₀ hlog_pos]
    calc (10 ^ 9 : ℝ) * Real.log (n : ℝ)
        ≤ (10 ^ 9 : ℝ) * (10 * (n : ℝ) ^ ((1 : ℝ) / 10)) := by nlinarith
      _ = (10 ^ 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by ring
      _ ≤ (n : ℝ) ^ (cfg.loExp - (1 / 10 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = (n : ℝ) ^ cfg.loExp := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  filter_upwards
    [eventually_gt_atTop 1000,
     hn_rpow_lo.eventually (eventually_ge_atTop (max X₀ 10000)),
     hn_rpow004.eventually (eventually_ge_atTop (100 : ℝ)),
     hn_log.eventually (eventually_ge_atTop (10000 : ℝ)),
     hn_lo_div_log]
    with n hn1000 hlo h004 hlog10000 hlo_log
  intro Y loA_all hiB_all target e htarget he_lo
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hhiB_le_Y : hiB_all ≤ Y :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn_ge1 cfg.hhi_le_y)
  set K_tot : ℕ := 2 * s41KHalf cfg n
  obtain ⟨hSA_band, hSB_band, hSA_lt_SB, hSA_disj, hSB_disj, htriple_mem⟩ :=
    s41_shell_props cfg hn1000 h004 hlog10000
  obtain ⟨hSA_card_log, hSB_hi, hSB_mid, hSA_10000, hSB_10000⟩ :=
    s41_card_bounds cfg hX₀ hn1000 hlo h004 hlog10000 (by linarith)
  obtain ⟨hW_pos, hw_sum, hW_div_hi, htotal_cap⟩ :=
    s41_budget_and_cap cfg hn1000 hlog10000 hlo_log htarget he_lo
  obtain ⟨hcapA_le_w, hcapB_le_w, hratio_all⟩ :=
    s41_cap_le_w_and_ratio cfg hn1000 h004 hlog10000 hW_pos hW_div_hi
      hSA_card_log hSB_hi hSB_mid hSA_10000 hSB_10000
  have hm_exists : ∀ q ∈ P9, ∃ m : ℕ → ℕ,
      (∀ k ∈ Finset.range K_tot, m k ≤ s41MCap cfg n q k) ∧
      ∑ k ∈ Finset.range K_tot, m k = target q :=
    fun q hq => exists_sub_weights (htotal_cap q hq)
  choose m_q hm_le hm_sum using hm_exists
  have hlo_ge : 10000 ≤ loA_all :=
    Nat.le_floor (le_trans (le_max_right X₀ 10000) hlo)
  have hD_exists : ∀ q (hq : q ∈ P9), ∀ k (hk : k ∈ Finset.range K_tot),
      ∃ d : ShellPairDatum n Y q,
        d.M = m_q q hq k ∧
        (∀ i, d.a i ∈ s41SA cfg n k) ∧
        (∀ i, d.b i ∈ s41SB cfg n q k) ∧
        (∀ p, fiberCard d.a p ≤ if p ∈ s41SA cfg n k then s41w cfg n q p else 0) ∧
        (∀ p, fiberCard d.b p ≤ if p ∈ s41SB cfg n q k then s41w cfg n q p else 0) := by
    intro q hq k hk
    have hk_lt : k < K_tot := Finset.mem_range.mp hk
    exact stage41_build_shell_datum (hm_le q hq k hk)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by have := (hSA_band k hk_lt p hp).1; omega)
      (fun p₁ hp₁ p₂ hp₂ => hSA_lt_SB q hq k hk_lt k hk_lt p₁ hp₁ p₂ hp₂)
      (fun p hp => le_trans (hSB_band q hq k hk_lt p hp).2 hhiB_le_Y)
      (fun p₁ hp₁ p₂ hp₂ => htriple_mem q hq k hk_lt p₁ hp₁ p₂ hp₂)
      (by exact_mod_cast hSA_10000 k hk_lt)
      (by exact_mod_cast hSB_10000 q hq k hk_lt)
      (hcapA_le_w q hq k hk_lt) (hcapB_le_w q hq k hk_lt)
      (hratio_all q hq k hk_lt (m_q q hq k) (hm_le q hq k hk))
  choose D hD_M hD_a_mem hD_b_mem hD_a_fib hD_b_fib using hD_exists
  have hdisj_a : ∀ q (hq : q ∈ P9), ∀ k₁ (hk₁ : k₁ ∈ Finset.range K_tot),
      ∀ k₂ (hk₂ : k₂ ∈ Finset.range K_tot), k₁ ≠ k₂ →
      ∀ i₁ i₂, (D q hq k₁ hk₁).a i₁ ≠ (D q hq k₂ hk₂).a i₂ := by
    intro q hq k₁ hk₁ k₂ hk₂ hne i₁ i₂ hEq
    have h1 := hD_a_mem q hq k₁ hk₁ i₁
    have h2 := hD_a_mem q hq k₂ hk₂ i₂
    rw [hEq] at h1
    exact Finset.disjoint_left.mp
      (hSA_disj k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) hne) h1 h2
  obtain ⟨T_P9, hsub, hn4, hsm, huniq, hfac_q, hfac_p⟩ :=
    peel_P9_multi (fun _ => K_tot) D hdisj_a
  refine ⟨T_P9, hsub, hn4, hsm, huniq, ?_, ?_⟩
  · intro q hq
    rw [hfac_q q hq]
    have hcongr : ∑ k ∈ (Finset.range K_tot).attach, (D q hq k.1 k.2).M =
        ∑ k ∈ Finset.range K_tot, m_q q hq k := by
      rw [← Finset.sum_attach (Finset.range K_tot) (m_q q hq)]
      exact Finset.sum_congr rfl fun k _ => hD_M q hq k.1 k.2
    rw [hcongr, hm_sum q hq]
  · intro p hp hp29
    rw [hfac_p p hp hp29]
    have hq_contrib : ∀ q ∈ P9.attach,
        (∑ k ∈ (Finset.range K_tot).attach,
          (fiberCard (D q.1 q.2 k.1 k.2).a p + fiberCard (D q.1 q.2 k.1 k.2).b p)) ≤
        if loA_all < p ∧ p ≤ hiB_all then s41w cfg n q.1 p else 0 := by
      intro q _
      rw [Finset.sum_add_distrib]
      have hA_le : (∑ k ∈ (Finset.range K_tot).attach, fiberCard (D q.1 q.2 k.1 k.2).a p) ≤
          if (∃ k < K_tot, p ∈ s41SA cfg n k) then s41w cfg n q.1 p else 0 :=
        (Finset.sum_le_sum fun k _ => hD_a_fib q.1 q.2 k.1 k.2 p).trans
          (sum_ite_le_of_pairwise_disjoint hSA_disj p (s41w cfg n q.1 p))
      have hB_le : (∑ k ∈ (Finset.range K_tot).attach, fiberCard (D q.1 q.2 k.1 k.2).b p) ≤
          if (∃ k < K_tot, p ∈ s41SB cfg n q.1 k) then s41w cfg n q.1 p else 0 :=
        (Finset.sum_le_sum fun k _ => hD_b_fib q.1 q.2 k.1 k.2 p).trans
          (sum_ite_le_of_pairwise_disjoint (hSB_disj q.1 q.2) p (s41w cfg n q.1 p))
      by_cases hband : loA_all < p ∧ p ≤ hiB_all
      · rw [ite_eq_left hband]
        by_cases hexA : ∃ k < K_tot, p ∈ s41SA cfg n k
        · have hnotB : ¬ ∃ k < K_tot, p ∈ s41SB cfg n q.1 k := by
            rintro ⟨k₂, hk₂, hpB⟩; rcases hexA with ⟨k₁, hk₁, hpA⟩
            exact lt_irrefl p (hSA_lt_SB q.1 q.2 k₁ hk₁ k₂ hk₂ p hpA p hpB)
          rw [ite_eq_left hexA] at hA_le; rw [ite_eq_right hnotB] at hB_le; omega
        · rw [ite_eq_right hexA] at hA_le
          by_cases hexB : ∃ k < K_tot, p ∈ s41SB cfg n q.1 k
          · rw [ite_eq_left hexB] at hB_le; omega
          · rw [ite_eq_right hexB] at hB_le; omega
      · rw [ite_eq_right hband]
        have hnotA : ¬ ∃ k < K_tot, p ∈ s41SA cfg n k := by
          rintro ⟨k, hk, hpA⟩; exact hband (hSA_band k hk p hpA)
        have hnotB : ¬ ∃ k < K_tot, p ∈ s41SB cfg n q.1 k := by
          rintro ⟨k, hk, hpB⟩; exact hband (hSB_band q.1 q.2 k hk p hpB)
        rw [ite_eq_right hnotA] at hA_le; rw [ite_eq_right hnotB] at hB_le; omega
    have hsum_le := Finset.sum_le_sum hq_contrib
    by_cases hband : loA_all < p ∧ p ≤ hiB_all
    · rw [ite_eq_left hband]
      have hrew : ∑ q ∈ P9.attach, (if loA_all < p ∧ p ≤ hiB_all then s41w cfg n q.1 p else 0) =
          ∑ q ∈ P9, s41w cfg n q p := by
        simp only [ite_eq_left hband]; exact Finset.sum_attach P9 (fun q => s41w cfg n q p)
      rw [hrew] at hsum_le
      exact hsum_le.trans (hw_sum p hp hband.1 hband.2)
    · rw [ite_eq_right hband]
      simp only [ite_eq_right hband, Finset.sum_const_zero] at hsum_le
      exact hsum_le

private noncomputable def stage41Params70 : Stage41Params where
  yExp := (7 : ℝ) / 10
  loExp := (301 : ℝ) / 1000
  hiExp := (699 : ℝ) / 1000
  halfW := (97 : ℝ) / 1000
  halfWLo := (96 : ℝ) / 1000
  midAExp := (397 : ℝ) / 1000
  midBExp := (603 : ℝ) / 1000
  khRate := (197 : ℝ) / 100
  c1 := (65 : ℝ) / 1000
  c2 := (75 : ℝ) / 1000
  c1Lo := (645 : ℝ) / 10000
  c2Lo := (745 : ℝ) / 10000
  targetRate := (1 : ℝ) / 245
  wRate := (152 : ℝ) / 10000
  divFactor := 4
  hlo_gt := by norm_num
  hhi_eq := by norm_num
  hhi_le_y := by norm_num
  hlo_le_495 := by norm_num
  h495_le_hi := by norm_num
  h2w := by norm_num
  hw_pos := by norm_num
  hw_diff := by norm_num
  hmidA := by norm_num
  hmidB := by norm_num
  hmidB_pos := by norm_num
  hhi_pos := by norm_num
  hkh := by norm_num
  hkh_pos := by norm_num
  hc1_pos := by norm_num
  hc1_le_c2 := by norm_num
  hc1Lo_pos := by norm_num
  hc2Lo_pos := by norm_num
  hc1_lo := by norm_num
  hc2_lo := by norm_num
  hcA_ratio := by norm_num
  hcB1_ratio := by norm_num
  hcB2_ratio := by norm_num
  hwRate_pos := by norm_num
  hdivFactor_pos := by decide
  hw_budget := by norm_num
  hw_div_hi := by norm_num
  htarget_cap := by norm_num
  hratio_cap := by norm_num

private noncomputable def stage41Params65 : Stage41Params where
  yExp := (13 : ℝ) / 20
  loExp := (351 : ℝ) / 1000
  hiExp := (649 : ℝ) / 1000
  halfW := (72 : ℝ) / 1000
  halfWLo := (71 : ℝ) / 1000
  midAExp := (422 : ℝ) / 1000
  midBExp := (578 : ℝ) / 1000
  khRate := (146 : ℝ) / 100
  c1 := (70 : ℝ) / 1000
  c2 := (78 : ℝ) / 1000
  c1Lo := (695 : ℝ) / 10000
  c2Lo := (775 : ℝ) / 10000
  targetRate := (1 : ℝ) / 310
  wRate := (152 : ℝ) / 10000
  divFactor := 4
  hlo_gt := by norm_num
  hhi_eq := by norm_num
  hhi_le_y := by norm_num
  hlo_le_495 := by norm_num
  h495_le_hi := by norm_num
  h2w := by norm_num
  hw_pos := by norm_num
  hw_diff := by norm_num
  hmidA := by norm_num
  hmidB := by norm_num
  hmidB_pos := by norm_num
  hhi_pos := by norm_num
  hkh := by norm_num
  hkh_pos := by norm_num
  hc1_pos := by norm_num
  hc1_le_c2 := by norm_num
  hc1Lo_pos := by norm_num
  hc2Lo_pos := by norm_num
  hc1_lo := by norm_num
  hc2_lo := by norm_num
  hcA_ratio := by norm_num
  hcB1_ratio := by norm_num
  hcB2_ratio := by norm_num
  hwRate_pos := by norm_num
  hdivFactor_pos := by decide
  hw_budget := by norm_num
  hw_div_hi := by norm_num
  htarget_cap := by norm_num
  hratio_cap := by norm_num

private noncomputable def stage41Params65Tight : Stage41Params where
  yExp := (13 : ℝ) / 20
  loExp := (351 : ℝ) / 1000
  hiExp := (649 : ℝ) / 1000
  halfW := (72 : ℝ) / 1000
  halfWLo := (71 : ℝ) / 1000
  midAExp := (422 : ℝ) / 1000
  midBExp := (578 : ℝ) / 1000
  khRate := (146 : ℝ) / 100
  c1 := (70 : ℝ) / 1000
  c2 := (78 : ℝ) / 1000
  c1Lo := (695 : ℝ) / 10000
  c2Lo := (775 : ℝ) / 10000
  targetRate := (1 : ℝ) / 3100
  wRate := (152 : ℝ) / 100000
  divFactor := 40
  hlo_gt := by norm_num
  hhi_eq := by norm_num
  hhi_le_y := by norm_num
  hlo_le_495 := by norm_num
  h495_le_hi := by norm_num
  h2w := by norm_num
  hw_pos := by norm_num
  hw_diff := by norm_num
  hmidA := by norm_num
  hmidB := by norm_num
  hmidB_pos := by norm_num
  hhi_pos := by norm_num
  hkh := by norm_num
  hkh_pos := by norm_num
  hc1_pos := by norm_num
  hc1_le_c2 := by norm_num
  hc1Lo_pos := by norm_num
  hc2Lo_pos := by norm_num
  hc1_lo := by norm_num
  hc2_lo := by norm_num
  hcA_ratio := by norm_num
  hcB1_ratio := by norm_num
  hcB2_ratio := by norm_num
  hwRate_pos := by norm_num
  hdivFactor_pos := by decide
  hw_budget := by norm_num
  hw_div_hi := by norm_num
  htarget_cap := by norm_num
  hratio_cap := by norm_num

/-- **Stage 4.1 Asymptotic `P_9` Peeling Theorem (`Y = ⌊n^(7/10)⌋₊`):**
For all sufficiently large `n`, setting `Y = ⌊(n : ℝ) ^ (7 / 10 : ℝ)⌋₊`,
`loA_all = ⌊(n : ℝ) ^ (301 / 1000 : ℝ)⌋₊`, and `hiB_all = ⌊(n : ℝ) ^ (699 / 1000 : ℝ)⌋₊`,
for any `target : ℕ → ℕ` on `P_9` with
`target q ≤ (1 / 245 : ℝ) / (q - 1) * (n / Real.log n)` and any prime-multiplicity budget
`e : ℕ → ℕ` with `e p ≥ (139 / 1000 : ℝ) * (n / Real.log n) / p` on `(loA_all, hiB_all]`,
there exists `T_P9 ⊆ Finset.Ioc n (2 * n)` such that:
1. Every `b ∈ T_P9` is `Y`-smooth, satisfies `¬ 4 ∣ b`, and has a unique prime factor in `P_9`;
2. `(∏ b ∈ T_P9, b).factorization q = target q` **EXACTLY** for every `q ∈ P_9`;
3. For every prime `p ≥ 29`, `(∏ b ∈ T_P9, b).factorization p ≤ e p / 4` if
   `p ∈ (loA_all, hiB_all]`, and `= 0` otherwise. -/
theorem stage41_P9_peeling_eventually :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((7 : ℝ) / 10)⌋₊
      let loA_all := ⌊(n : ℝ) ^ ((301 : ℝ) / 1000)⌋₊
      let hiB_all := ⌊(n : ℝ) ^ ((699 : ℝ) / 1000)⌋₊
      ∀ (target e : ℕ → ℕ),
        (∀ q ∈ P9, (target q : ℝ) ≤ (1 / 245 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) →
        (∀ p, p.Prime → loA_all < p → p ≤ hiB_all →
          (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (e p : ℝ)) →
        ∃ T_P9 : Finset ℕ,
          T_P9 ⊆ Finset.Ioc n (2 * n) ∧
          (∀ b ∈ T_P9, ¬ 4 ∣ b) ∧
          (∀ b ∈ T_P9, ∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
          (∀ b ∈ T_P9, ∃ q ∈ P9, ∀ r ∈ P9, r ∣ b ↔ r = q) ∧
          (∀ q ∈ P9, (∏ b ∈ T_P9, b).factorization q = target q) ∧
          (∀ p, p.Prime → 29 ≤ p →
            (∏ b ∈ T_P9, b).factorization p ≤ if loA_all < p ∧ p ≤ hiB_all then e p / 4 else 0) :=
  stage41_P9_peeling_core stage41Params70

/-- **Stage 4.1 Asymptotic `P_9` Peeling Theorem (`Y = ⌊n^(13/20)⌋₊`):**
Matching `Erdos390UpperMid.Y n = ⌊(n : ℝ) ^ (13 / 20 : ℝ)⌋₊`, with
`loA_all = ⌊(n : ℝ) ^ (351 / 1000 : ℝ)⌋₊` and `hiB_all = ⌊(n : ℝ) ^ (649 / 1000 : ℝ)⌋₊`,
peels any `target q ≤ (1 / 310 : ℝ) / (q - 1) * (n / Real.log n)` on `q ∈ P_9` using at most
`e p / 4` of each prime `p ∈ (loA_all, hiB_all]` (and zero primes outside that band). -/
theorem stage41_P9_peeling_eventually_65 :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let loA_all := ⌊(n : ℝ) ^ ((351 : ℝ) / 1000)⌋₊
      let hiB_all := ⌊(n : ℝ) ^ ((649 : ℝ) / 1000)⌋₊
      ∀ (target e : ℕ → ℕ),
        (∀ q ∈ P9, (target q : ℝ) ≤ (1 / 310 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) →
        (∀ p, p.Prime → loA_all < p → p ≤ hiB_all →
          (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (e p : ℝ)) →
        ∃ T_P9 : Finset ℕ,
          T_P9 ⊆ Finset.Ioc n (2 * n) ∧
          (∀ b ∈ T_P9, ¬ 4 ∣ b) ∧
          (∀ b ∈ T_P9, ∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
          (∀ b ∈ T_P9, ∃ q ∈ P9, ∀ r ∈ P9, r ∣ b ↔ r = q) ∧
          (∀ q ∈ P9, (∏ b ∈ T_P9, b).factorization q = target q) ∧
          (∀ p, p.Prime → 29 ≤ p →
            (∏ b ∈ T_P9, b).factorization p ≤ if loA_all < p ∧ p ≤ hiB_all then e p / 4 else 0) :=
  stage41_P9_peeling_core stage41Params65

/-- **Tight Stage 4.1 Asymptotic `P_9` Peeling Theorem (`Y = ⌊n^(13/20)⌋₊`):**
Matching `Erdos390UpperMid.Y n = ⌊(n : ℝ) ^ (13 / 20 : ℝ)⌋₊`, peels any
`target q ≤ (1 / 3100 : ℝ) / (q - 1) * (n / Real.log n)` on `q ∈ P_9` using at most
`e p / 40` of each prime `p ∈ (loA_all, hiB_all]` (and zero primes outside that band). -/
theorem stage41_P9_peeling_eventually_65_tight :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let loA_all := ⌊(n : ℝ) ^ ((351 : ℝ) / 1000)⌋₊
      let hiB_all := ⌊(n : ℝ) ^ ((649 : ℝ) / 1000)⌋₊
      ∀ (target e : ℕ → ℕ),
        (∀ q ∈ P9, (target q : ℝ) ≤ (1 / 3100 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) →
        (∀ p, p.Prime → loA_all < p → p ≤ hiB_all →
          (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (e p : ℝ)) →
        ∃ T_P9 : Finset ℕ,
          T_P9 ⊆ Finset.Ioc n (2 * n) ∧
          (∀ b ∈ T_P9, ¬ 4 ∣ b) ∧
          (∀ b ∈ T_P9, ∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
          (∀ b ∈ T_P9, ∃ q ∈ P9, ∀ r ∈ P9, r ∣ b ↔ r = q) ∧
          (∀ q ∈ P9, (∏ b ∈ T_P9, b).factorization q = target q) ∧
          (∀ p, p.Prime → 29 ≤ p →
            (∏ b ∈ T_P9, b).factorization p ≤ if loA_all < p ∧ p ≤ hiB_all then e p / 40 else 0) :=
  stage41_P9_peeling_core stage41Params65Tight

end Erdos390Stage4Base
