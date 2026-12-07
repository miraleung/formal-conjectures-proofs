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
# Stage 5 Master Wrapper and Complete-Bipartite Shell Pairing

This file provides two self-contained building blocks for `Erdos390Upper`:

1. **Part A (`stage5_absorb_tail_and_23`, `exists_stage5_pools`, `stage5_reserves_eventually_le`):**
   A deterministic Stage 5 master wrapper combining `Erdos390GadgetTail.odd_tail_pack` and
   `Erdos390GadgetTail.exact_two_three_absorb`, together with PNT-backed existence of the disjoint
   prime pools `R, R3 ⊆ (n^{0.40}, n^{0.50}]` and `o(n / log n)` bounds on the `{2, 3}` reserves.
2. **Part B (`complete_bipartite_simple_flow`, `pair_chunks_with_primes_in_shell`):**
   Clean deterministic wrappers around `Erdos390Absorber.column_stride_pairing` for distinct
   chunk-prime products `A i * P (σ i)` inside `(n, 2n]`.
-/

@[expose] public section

open Finset Filter Asymptotics Real Erdos390Absorber Erdos390GadgetTail

namespace Erdos390Stage5

/-! ### Part A: Deterministic Stage 5 Master Wrapper -/

/-- Target `2`-exponent reserved for Stage 5 (`T_tail ∪ T_gad`). -/
def e2_reserve (n : ℕ) (R R3 S_primes : Finset ℕ) : ℕ :=
  (∑ r ∈ R, Erdos390GadgetTail.gadget3M_a0 n r) +
    (∑ r' ∈ R3, Erdos390Absorber.lift2_exp n r') +
    10 * S_primes.card * (Nat.log 2 (2 * n) + 1)

/-- Target `3`-exponent reserved for Stage 5 (`T_tail ∪ T_gad`). -/
def e3_reserve (n : ℕ) (R S_primes : Finset ℕ) : ℕ :=
  Erdos390GadgetTail.absorbBBase n R + 45 * S_primes.card

/-- Multiplying by `3 ^ 7 = 2187 < 2 ^ 12` decreases `lift2_exp n` by at most `12`. -/
lemma lift2_exp_sub_mul_pow_le {n r' : ℕ} (hr' : 0 < r') (hbound : 3 ^ 7 * r' ≤ 2 * n) :
    Erdos390Absorber.lift2_exp n r' - Erdos390Absorber.lift2_exp n (3 ^ 7 * r') ≤ 12 := by
  set a := Erdos390Absorber.lift2_exp n r'
  set b := Erdos390Absorber.lift2_exp n (3 ^ 7 * r')
  have h1 : 0 < 3 ^ 7 * r' := by positivity
  have hr'_le : r' ≤ 2 * n := by
    have : 1 ≤ 3 ^ 7 := by decide
    nlinarith
  have ha := Erdos390Absorber.lift2_bounds hr' hr'_le
  have hb := Erdos390Absorber.lift2_bounds h1 hbound
  have hlt1 : 2 ^ a * r' < 2 * (2 ^ b * (3 ^ 7 * r')) := by
    change n < 2 ^ a * r' ∧ 2 ^ a * r' ≤ 2 * n at ha
    change n < 2 ^ b * (3 ^ 7 * r') ∧ 2 ^ b * (3 ^ 7 * r') ≤ 2 * n at hb
    omega
  have hlt2 : 2 ^ a * r' < 2 ^ (b + 13) * r' := by
    have hpow : 2 ^ (b + 13) * r' = 8192 * (2 ^ b * r') := by
      rw [pow_add]
      norm_num
      ring
    have hconst : 2 * (2 ^ b * (3 ^ 7 * r')) = 4374 * (2 ^ b * r') := by
      norm_num
      ring
    have hpos : 0 < 2 ^ b * r' := by positivity
    nlinarith
  have hlt3 : 2 ^ a < 2 ^ (b + 13) := Nat.lt_of_mul_lt_mul_right hlt2
  have hlt4 : a < b + 13 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt3
  omega

private lemma prod_oddTailSet_eq {n Y : ℕ} (hY : 4 * 3 ^ 10 * Y ≤ n)
    (S_primes : Finset ℕ)
    (hS_prime : ∀ q ∈ S_primes, q.Prime)
    (hS_ge5 : ∀ q ∈ S_primes, 5 ≤ q)
    (hS_leY : ∀ q ∈ S_primes, q ≤ Y)
    (c : ℕ → ℕ) (hc : ∀ q ∈ S_primes, c q ≤ 10) :
    let T_tail := Erdos390GadgetTail.oddTailSet n S_primes c
    ∏ b ∈ T_tail, b =
      2 ^ (∏ b ∈ T_tail, b).factorization 2 *
      3 ^ (∏ b ∈ T_tail, b).factorization 3 *
      ∏ q ∈ S_primes, q ^ c q := by
  intro T_tail
  have hpack := Erdos390GadgetTail.odd_tail_pack hY S_primes hS_prime hS_ge5 hS_leY c hc
  have hT_sub : T_tail ⊆ Finset.Ioc n (2 * n) := hpack.1
  have hval_ge5 : ∀ p, p.Prime → 5 ≤ p →
      (∏ b ∈ T_tail, b).factorization p = if p ∈ S_primes then c p else 0 := hpack.2.2.2.2.1
  have hLHS_ne : (∏ b ∈ T_tail, b) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hbI := Finset.mem_Ioc.mp (hT_sub hb)
    omega
  have hSprod_ne : (∏ q ∈ S_primes, q ^ c q) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact pow_ne_zero _ (hS_prime q hq).ne_zero
  have hRHS_ne :
      2 ^ (∏ b ∈ T_tail, b).factorization 2 *
        3 ^ (∏ b ∈ T_tail, b).factorization 3 *
        (∏ q ∈ S_primes, q ^ c q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hSprod_ne
  apply Nat.eq_of_factorization_eq hLHS_ne hRHS_ne
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity)) hSprod_ne,
      Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hS_prime q hq).ne_zero)]
    have hsum_S : ∑ q ∈ S_primes, (q ^ c q).factorization p =
        if p ∈ S_primes then c p else 0 := by
      have hterm : ∀ q ∈ S_primes, (q ^ c q).factorization p = if q = p then c q else 0 := by
        intro q hq
        rw [Nat.Prime.factorization_pow (hS_prime q hq), Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hpS
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro h; exact absurd hpS h
      · refine Finset.sum_eq_zero fun q hq => ?_
        have : q ≠ p := fun h => hpS (h ▸ hq)
        simp [this]
    rw [hsum_S]
    by_cases hp2 : p = 2
    · subst hp2
      have hnotS : 2 ∉ S_primes := fun h => by have := hS_ge5 2 h; omega
      simp [hnotS]
    · by_cases hp3 : p = 3
      · subst hp3
        have hnotS : 3 ∉ S_primes := fun h => by have := hS_ge5 3 h; omega
        simp [hnotS]
      · have hp5 : 5 ≤ p := by
          have hp2' := hp.two_le
          have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
        rw [Finsupp.single_eq_of_ne hp2, Finsupp.single_eq_of_ne hp3,
          zero_add, zero_add]
        exact hval_ge5 p hp hp5
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Deterministic Stage 5 master wrapper: absorbs all odd-tail primes `q ∈ S_primes` with
multiplicities `c q ≤ 10` together with the exact `{2, 3}` reserves and pool primes `R, R3`. -/
theorem stage5_absorb_tail_and_23 {n Y : ℕ} (hY : 4 * 3 ^ 10 * Y ≤ n)
    (R R3 S_primes : Finset ℕ)
    (hR_prime : ∀ r ∈ R, r.Prime) (hR_ge5 : ∀ r ∈ R, 5 ≤ r) (hR_leY : ∀ r ∈ R, r ≤ Y)
    (hR3_prime : ∀ r' ∈ R3, r'.Prime) (hR3_ge5 : ∀ r' ∈ R3, 5 ≤ r') (hR3_leY : ∀ r' ∈ R3, r' ≤ Y)
    (hS_prime : ∀ q ∈ S_primes, q.Prime) (hS_ge5 : ∀ q ∈ S_primes, 5 ≤ q)
    (hS_leY : ∀ q ∈ S_primes, q ≤ Y)
    (hdisj_RR3 : Disjoint R R3)
    (hdisj_S : Disjoint S_primes (R ∪ R3))
    (hcap3 : 45 * S_primes.card ≤ 7 * R3.card)
    (hcap2 : 12 * R3.card + 10 * S_primes.card * (Nat.log 2 (2 * n) + 1) ≤ R.card)
    (c : ℕ → ℕ) (hc : ∀ q ∈ S_primes, c q ≤ 10) :
    ∃ T_tail T_gad : Finset ℕ,
      T_tail ⊆ Finset.Ioc n (2 * n) ∧
      T_gad ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_tail, 4 ∣ b) ∧
      (∀ b ∈ T_gad, 4 ∣ b) ∧
      (∀ b ∈ T_tail, (∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
        ∃ q ∈ S_primes, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = q)) ∧
      (∀ b ∈ T_gad, (∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
        ∃ r ∈ R ∪ R3, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = r)) ∧
      Disjoint T_tail T_gad ∧
      (∏ b ∈ T_tail, b) * (∏ b ∈ T_gad, b) =
        2 ^ (e2_reserve n R R3 S_primes) *
        3 ^ (e3_reserve n R S_primes) *
        (∏ q ∈ S_primes, q ^ c q) *
        (∏ r ∈ R, r ^ 2) *
        (∏ r' ∈ R3, r') := by
  set T_tail := Erdos390GadgetTail.oddTailSet n S_primes c
  have hpack := Erdos390GadgetTail.odd_tail_pack hY S_primes hS_prime hS_ge5 hS_leY c hc
  rcases hpack with
    ⟨hT_sub, hT_4, hT_smooth, hT_struct, _, _, _, hT_v3_le, hT_v2_le⟩
  set a_tail := (∏ b ∈ T_tail, b).factorization 2
  set b_tail := (∏ b ∈ T_tail, b).factorization 3
  have hsum_c_le : ∑ q ∈ S_primes, c q ≤ 10 * S_primes.card := by
    calc
      ∑ q ∈ S_primes, c q ≤ ∑ _q ∈ S_primes, 10 := Finset.sum_le_sum fun q hq => hc q hq
      _ = 10 * S_primes.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have ha_tail_le : a_tail ≤ 10 * S_primes.card * (Nat.log 2 (2 * n) + 1) :=
    hT_v2_le.trans (Nat.mul_le_mul_right _ hsum_c_le)
  have hR_le : ∀ r ∈ R, 4 * 3 ^ 7 * r ≤ n := by
    intro r hr
    have hrY := hR_leY r hr
    have hpow : 4 * 3 ^ 7 ≤ 4 * 3 ^ 10 := by decide
    nlinarith
  have hR3_le : ∀ r' ∈ R3, 4 * 3 ^ 7 * r' ≤ n := by
    intro r' hr'
    have hr'Y := hR3_leY r' hr'
    have hpow : 4 * 3 ^ 7 ≤ 4 * 3 ^ 10 := by decide
    nlinarith
  set e2_gad := e2_reserve n R R3 S_primes - a_tail
  set e3_gad := e3_reserve n R S_primes - b_tail
  have he3_lo : Erdos390GadgetTail.absorbBBase n R ≤ e3_gad := by
    dsimp only [e3_gad, e3_reserve]
    omega
  have he3_hi : e3_gad ≤ Erdos390GadgetTail.absorbBBase n R + 7 * R3.card := by
    dsimp only [e3_gad, e3_reserve]
    omega
  have he2_lo : (∑ r ∈ R, Erdos390GadgetTail.gadget3M_a0 n r) +
      (∑ r' ∈ R3, Erdos390Absorber.lift2_exp n r') ≤ e2_gad := by
    dsimp only [e2_gad, e2_reserve]
    omega
  have hR3_diff : ∑ r' ∈ R3, Erdos390Absorber.lift2_exp n r' ≤
      (∑ r' ∈ R3, Erdos390Absorber.lift2_exp n (3 ^ 7 * r')) + 12 * R3.card := by
    calc
      ∑ r' ∈ R3, Erdos390Absorber.lift2_exp n r'
        ≤ ∑ r' ∈ R3, (Erdos390Absorber.lift2_exp n (3 ^ 7 * r') + 12) := by
          refine Finset.sum_le_sum fun r' hr' => ?_
          have hpos := (hR3_prime r' hr').pos
          have h37 : 3 ^ 7 * r' ≤ 2 * n := by have := hR3_le r' hr'; omega
          have hsub := lift2_exp_sub_mul_pow_le hpos h37
          omega
      _ = (∑ r' ∈ R3, Erdos390Absorber.lift2_exp n (3 ^ 7 * r')) + 12 * R3.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have he2_hi : e2_gad ≤ (∑ r ∈ R, Erdos390GadgetTail.gadget3M_a0 n r) +
      (∑ r' ∈ R3, Erdos390Absorber.lift2_exp n (3 ^ 7 * r')) + R.card := by
    dsimp only [e2_gad, e2_reserve]
    omega
  obtain ⟨T_gad, hG_sub, hG_4, hG_odd, hG_prime5, hG_prod⟩ :=
    Erdos390GadgetTail.exact_two_three_absorb_of_bounds R R3
      hR_prime hR_ge5 hR_le hR3_prime hR3_ge5 hR3_le hdisj_RR3
      he3_lo he3_hi he2_lo he2_hi
  have hG_smooth : ∀ b ∈ T_gad, ∀ p, p.Prime → p ∣ b → p ≤ Y := by
    intro b hb p hp hpb
    obtain ⟨r, hr, hiff⟩ := hG_prime5 b hb
    have hr5 : 5 ≤ r := by
      rcases Finset.mem_union.mp hr with hrR | hrR3
      · exact hR_ge5 r hrR
      · exact hR3_ge5 r hrR3
    have hrY : r ≤ Y := by
      rcases Finset.mem_union.mp hr with hrR | hrR3
      · exact hR_leY r hrR
      · exact hR3_leY r hrR3
    by_cases hp5 : 5 ≤ p
    · rw [(hiff p hp hp5).mp hpb]
      exact hrY
    · omega
  have hdisj_TG : Disjoint T_tail T_gad := by
    refine Erdos390GadgetTail.disjoint_of_oddPart_prime_disjoint
      (fun q hq => ⟨hS_prime q hq, hS_ge5 q hq⟩)
      (fun r hr => by
        rcases Finset.mem_union.mp hr with hrR | hrR3
        · exact ⟨hR_prime r hrR, hR_ge5 r hrR⟩
        · exact ⟨hR3_prime r hrR3, hR3_ge5 r hrR3⟩)
      hdisj_S ?_ ?_
    · intro b hb
      obtain ⟨q, hq, j, _, hodd, _, _, _⟩ := hT_struct b hb
      exact ⟨q, hq, j, hodd⟩
    · intro b hb
      obtain ⟨r, hr, β, _, hodd⟩ := hG_odd b hb
      exact ⟨r, hr, β, hodd⟩
  have hT_prod : ∏ b ∈ T_tail, b =
      2 ^ a_tail * 3 ^ b_tail * ∏ q ∈ S_primes, q ^ c q :=
    prod_oddTailSet_eq hY S_primes hS_prime hS_ge5 hS_leY c hc
  have he2_add : a_tail + e2_gad = e2_reserve n R R3 S_primes := by
    dsimp only [e2_gad, e2_reserve]
    omega
  have he3_add : b_tail + e3_gad = e3_reserve n R S_primes := by
    dsimp only [e3_gad, e3_reserve]
    omega
  refine ⟨T_tail, T_gad, hT_sub, hG_sub, hT_4, hG_4, ?_, ?_, hdisj_TG, ?_⟩
  · intro b hb
    refine ⟨hT_smooth b hb, ?_⟩
    obtain ⟨q, hq, _, _, _, _, _, hiff⟩ := hT_struct b hb
    exact ⟨q, hq, hiff⟩
  · intro b hb
    exact ⟨hG_smooth b hb, hG_prime5 b hb⟩
  · rw [hT_prod, hG_prod]
    calc
      (2 ^ a_tail * 3 ^ b_tail * ∏ q ∈ S_primes, q ^ c q) *
          (2 ^ e2_gad * 3 ^ e3_gad * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r'))
        = (2 ^ a_tail * 2 ^ e2_gad) * (3 ^ b_tail * 3 ^ e3_gad) *
          (∏ q ∈ S_primes, q ^ c q) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r') := by ring
      _ = 2 ^ (a_tail + e2_gad) * 3 ^ (b_tail + e3_gad) *
          (∏ q ∈ S_primes, q ^ c q) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r') := by
          rw [← pow_add, ← pow_add]
      _ = 2 ^ (e2_reserve n R R3 S_primes) * 3 ^ (e3_reserve n R S_primes) *
          (∏ q ∈ S_primes, q ^ c q) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r') := by
          rw [he2_add, he3_add]

/-! ### Deterministic Upper Bounds & Asymptotic Pool Existence -/

lemma e2_reserve_le_bound (n : ℕ) (R R3 S_primes : Finset ℕ) :
    e2_reserve n R R3 S_primes ≤
      (2 * R.card + R3.card + 10 * S_primes.card) * (Nat.log 2 (2 * n) + 1) := by
  unfold e2_reserve
  have h1 : ∑ r ∈ R, Erdos390GadgetTail.gadget3M_a0 n r ≤ 2 * R.card * (Nat.log 2 (2 * n) + 1) := by
    calc
      ∑ r ∈ R, Erdos390GadgetTail.gadget3M_a0 n r
        ≤ ∑ _r ∈ R, (2 * (Nat.log 2 (2 * n) + 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          unfold Erdos390GadgetTail.gadget3M_a0 Erdos390GadgetTail.alpha3
          have ha := Erdos390GadgetTail.lift2_exp_le_log (n := n)
            (u := 3 ^ Erdos390GadgetTail.gadget3M_beta1 n r * r)
          have hb := Erdos390GadgetTail.lift2_exp_le_log (n := n)
            (u := 3 ^ (Erdos390GadgetTail.gadget3M_beta2 n r + 1) * r)
          omega
      _ = 2 * R.card * (Nat.log 2 (2 * n) + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          ring
  have h2 : ∑ r' ∈ R3, Erdos390Absorber.lift2_exp n r' ≤ R3.card * (Nat.log 2 (2 * n) + 1) := by
    calc
      ∑ r' ∈ R3, Erdos390Absorber.lift2_exp n r'
        ≤ ∑ _r' ∈ R3, (Nat.log 2 (2 * n) + 1) :=
          Finset.sum_le_sum fun r' _ =>
            (Erdos390GadgetTail.lift2_exp_le_log (n := n) (u := r')).trans (Nat.le_succ _)
      _ = R3.card * (Nat.log 2 (2 * n) + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  have h3 : 2 * R.card * (Nat.log 2 (2 * n) + 1) + R3.card * (Nat.log 2 (2 * n) + 1) +
      10 * S_primes.card * (Nat.log 2 (2 * n) + 1) =
      (2 * R.card + R3.card + 10 * S_primes.card) * (Nat.log 2 (2 * n) + 1) := by ring
  omega

lemma e3_reserve_le_bound (n : ℕ) (R S_primes : Finset ℕ) :
    e3_reserve n R S_primes ≤ 9 * R.card + 45 * S_primes.card := by
  unfold e3_reserve
  have h := (Erdos390GadgetTail.absorbBBase_bounds n R).2
  omega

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
  have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆
      (Finset.range (b + 1)).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma tendsto_log_pow_div_rpow_nat (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ s) atTop (nhds 0) := by
    cases k with
    | zero =>
      simpa [pow_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rpow_atTop hs)
    | succ k' =>
      have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (s / ((k' + 1 : ℕ) : ℝ))) :=
        isLittleO_log_rpow_atTop (by positivity)
      have hpow := hlo.pow (Nat.succ_pos k')
      have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ (k' + 1) /
          (x ^ (s / ((k' + 1 : ℕ) : ℝ))) ^ (k' + 1)) atTop (nhds 0) :=
        hpow.tendsto_div_nhds_zero
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 : (x ^ (s / ((k' + 1 : ℕ) : ℝ))) ^ (k' + 1) = x ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        have hne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_mul_cancel₀ s hne]
      rw [h1]
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma nat_log2_two_mul_le {n : ℕ} (hn : 4 ≤ n) :
    (Nat.log 2 (2 * n) : ℝ) + 1 ≤ (4 / Real.log 2) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 (2 * n) ≤ (2 * n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * n ≠ 0)
  have hlog_pow : (Nat.log 2 (2 * n) : ℝ) * Real.log 2 ≤ Real.log (2 * n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by norm_num) _) hpow
  have hlog2n : Real.log (2 * n : ℝ) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) hn_pos.ne'
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  have hmul : ((Nat.log 2 (2 * n) : ℝ) + 1) * Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  linarith

private lemma primeCounting_rpow_bounds {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (2 * α)) * (n : ℝ) ^ α / Real.log (n : ℝ) ≤
        (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤
        (2 / α) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
  have hrpow_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hPNT := Erdos390PNT.primeCounting_real_isEquivalent.comp_tendsto hrpow_atTop
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α / Real.log ((n : ℝ) ^ α) ≠ 0 := by
    filter_upwards [hrpow_atTop.eventually (eventually_gt_atTop 1)] with n hn
    exact div_ne_zero (by linarith) (Real.log_pos hn).ne'
  have hlim : Tendsto
      (fun n : ℕ => (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) /
        ((n : ℝ) ^ α / Real.log ((n : ℝ) ^ α)))
      atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hPNT
  have hlo : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) /
        ((n : ℝ) ^ α / Real.log ((n : ℝ) ^ α)) :=
    hlim.eventually (Ici_mem_nhds (by norm_num))
  have hhi : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) /
        ((n : ℝ) ^ α / Real.log ((n : ℝ) ^ α)) ≤ 2 :=
    hlim.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 2, hrpow_atTop.eventually (eventually_gt_atTop 1),
    hlo, hhi] with n hn hgt1 h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_eq : Real.log ((n : ℝ) ^ α) = α * Real.log (n : ℝ) := Real.log_rpow hn_pos α
  have hden_pos : 0 < (n : ℝ) ^ α / Real.log ((n : ℝ) ^ α) :=
    div_pos (by linarith) (Real.log_pos hgt1)
  have h1' := (le_div_iff₀ hden_pos).mp h1
  have h2' := (div_le_iff₀ hden_pos).mp h2
  rw [hlog_eq] at h1' h2'
  have hrew1 : (1 / 2 : ℝ) * ((n : ℝ) ^ α / (α * Real.log (n : ℝ))) =
      (1 / (2 * α)) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    field_simp [hα.ne', hlogn_pos.ne']
  have hrew2 : 2 * ((n : ℝ) ^ α / (α * Real.log (n : ℝ))) =
      (2 / α) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    field_simp [hα.ne', hlogn_pos.ne']
  rw [hrew1] at h1'
  rw [hrew2] at h2'
  exact ⟨h1', h2'⟩

/-- Existence of disjoint Stage 5 prime pools `R, R3 ⊆ (n^{0.40}, n^{0.50}]` with the required
cardinalities, capacity inequalities, and `o(n / log n)` reserve bounds. -/
theorem exists_stage5_pools :
    ∀ᶠ n : ℕ in atTop,
      ∃ R R3 : Finset ℕ,
        R ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter
              Nat.Prime ∧
        R3 ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter
              Nat.Prime ∧
        Disjoint R R3 ∧
        R.card = ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ ∧
        R3.card = ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ ∧
        (∀ S_primes : Finset ℕ, S_primes.card ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊ →
          45 * S_primes.card ≤ 7 * R3.card ∧
          12 * R3.card + 10 * S_primes.card * (Nat.log 2 (2 * n) + 1) ≤ R.card) := by
  have h50 := primeCounting_rpow_bounds (α := (50 / 100 : ℝ)) (by norm_num)
  have h40 := primeCounting_rpow_bounds (α := (40 / 100 : ℝ)) (by norm_num)
  have hsmall1 := (tendsto_log_pow_div_rpow_nat 1 (s := (5 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num))
  have hsmall2 := (tendsto_log_pow_div_rpow_nat 0 (s := (10 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 15 by norm_num))
  have hsmall3 := (tendsto_log_pow_div_rpow_nat 0 (s := (7 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  have hsmall4 := (tendsto_log_pow_div_rpow_nat 0 (s := (2 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 36 by norm_num))
  have hsmall5 := (tendsto_log_pow_div_rpow_nat 1 (s := (9 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < Real.log 2 / 120 by positivity))
  have hsmall6 := (tendsto_log_pow_div_rpow_nat 0 (s := (43 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  filter_upwards [eventually_ge_atTop 4, h50, h40, hsmall1, hsmall2, hsmall3, hsmall4,
    hsmall5, hsmall6] with n hn hpi50 hpi40 hs1 hs2 hs3 hs4 hs5 hs6
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr40_le_50 : (n : ℝ) ^ (40 / 100 : ℝ) ≤ (n : ℝ) ^ (50 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hfl40_le_50 : ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ :=
    Nat.floor_mono hr40_le_50
  set P := (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime
  have hP_card : P.card =
      Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ -
        Nat.primeCounting ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ :=
    card_Ioc_filter_prime hfl40_le_50
  -- Compare `P.card` against `⌊n^{0.45}⌋ + ⌊n^{0.43}⌋`.
  have hcard_ge : ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ ≤ P.card := by
    have h45_vs_50 : (n : ℝ) ^ (45 / 100 : ℝ) ≤ (1 / 6) * (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) := by
      have hs1' : Real.log (n : ℝ) < (1 / 6) * (n : ℝ) ^ (5 / 100 : ℝ) := by
        simpa [pow_one] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs1
      have hmul_eq : (n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (5 / 100 : ℝ) = (n : ℝ) ^ (50 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [le_div_iff₀ hlogn_pos]
      calc
        (n : ℝ) ^ (45 / 100 : ℝ) * Real.log (n : ℝ)
          ≤ (n : ℝ) ^ (45 / 100 : ℝ) * ((1 / 6) * (n : ℝ) ^ (5 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hs1'.le (Real.rpow_nonneg hn_pos.le _)
        _ = (1 / 6) * ((n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (5 / 100 : ℝ)) := by ring
        _ = (1 / 6) * (n : ℝ) ^ (50 / 100 : ℝ) := by rw [hmul_eq]
    have h43_le_45 : (n : ℝ) ^ (43 / 100 : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h40_vs_50 : (2 / (40 / 100 : ℝ)) * (n : ℝ) ^ (40 / 100 : ℝ) / Real.log (n : ℝ) ≤
        (1 / 3) * (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) := by
      have hs2' : 1 < (1 / 15 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ) := by
        simpa [pow_zero] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs2
      have hmul_eq : (n : ℝ) ^ (40 / 100 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ) = (n : ℝ) ^ (50 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hnum : (2 / (40 / 100 : ℝ)) * (n : ℝ) ^ (40 / 100 : ℝ) ≤ (1 / 3) * (n : ℝ) ^ (50 / 100 : ℝ) := by
        calc
          (2 / (40 / 100 : ℝ)) * (n : ℝ) ^ (40 / 100 : ℝ)
            = 5 * (n : ℝ) ^ (40 / 100 : ℝ) * 1 := by ring
          _ ≤ 5 * (n : ℝ) ^ (40 / 100 : ℝ) * ((1 / 15) * (n : ℝ) ^ (10 / 100 : ℝ)) := by
              gcongr
          _ = (1 / 3) * ((n : ℝ) ^ (40 / 100 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ)) := by ring
          _ = (1 / 3) * (n : ℝ) ^ (50 / 100 : ℝ) := by rw [hmul_eq]
      exact div_le_div_of_nonneg_right hnum hlogn_pos.le
    have h50_rew : (1 / (2 * (50 / 100 : ℝ))) * (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) =
        (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) := by norm_num
    have hpi50' : (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) ≤
        (Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ : ℝ) := by
      rw [← h50_rew]; exact hpi50.1
    have hfl45 : (⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hfl43 : (⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (43 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h45_vs_50' : (n : ℝ) ^ (45 / 100 : ℝ) ≤
        (1 / 6) * ((n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ)) := by
      rw [← mul_div_assoc]
      exact h45_vs_50
    have h40_vs_50' : (2 / (40 / 100 : ℝ)) * (n : ℝ) ^ (40 / 100 : ℝ) / Real.log (n : ℝ) ≤
        (1 / 3) * ((n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ)) := by
      rw [← mul_div_assoc]
      exact h40_vs_50
    have hreal_ineq :
        ((⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ +
          Nat.primeCounting ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ : ℝ) := by
      push_cast
      linarith [hpi40.2, h45_vs_50', h40_vs_50']
    have hnat_ineq :
        ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ +
          Nat.primeCounting ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ≤
        Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ := by
      exact_mod_cast hreal_ineq
    omega
  obtain ⟨R, hRP, hRcard⟩ :=
    Finset.exists_subset_card_eq (show ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ ≤ P.card by omega)
  have hdiff_card : ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ ≤ (P \ R).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRP, hRcard]
    omega
  obtain ⟨R3, hR3_sub, hR3card⟩ := Finset.exists_subset_card_eq hdiff_card
  have hR3P : R3 ⊆ P := hR3_sub.trans Finset.sdiff_subset
  have hdisj : Disjoint R R3 :=
    (Finset.disjoint_sdiff).mono_right hR3_sub
  refine ⟨R, R3, hRP, hR3P, hdisj, hRcard, hR3card, ?_⟩
  intro S_primes hScard
  have hS_le : (S_primes.card : ℝ) ≤ (n : ℝ) ^ (36 / 100 : ℝ) :=
    (Nat.cast_le.mpr hScard).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
  have hR3_ge : (n : ℝ) ^ (43 / 100 : ℝ) - 1 ≤ (R3.card : ℝ) := by
    rw [hR3card]
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (43 / 100 : ℝ))]
  have hR3_le : (R3.card : ℝ) ≤ (n : ℝ) ^ (43 / 100 : ℝ) := by
    rw [hR3card]
    exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hR_ge : (n : ℝ) ^ (45 / 100 : ℝ) - 1 ≤ (R.card : ℝ) := by
    rw [hRcard]
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (45 / 100 : ℝ))]
  have h1_le_43 : (1 : ℝ) ≤ (1 / 10) * (n : ℝ) ^ (43 / 100 : ℝ) := by
    have hs6' : 1 < (1 / 10 : ℝ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
      simpa [pow_zero] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs6
    exact hs6'.le
  have h1_le_45 : (1 : ℝ) ≤ (1 / 10) * (n : ℝ) ^ (45 / 100 : ℝ) := by
    have h43_le_45 : (n : ℝ) ^ (43 / 100 : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  constructor
  · have hs3' : 1 < (1 / 10 : ℝ) * (n : ℝ) ^ (7 / 100 : ℝ) := by
      simpa [pow_zero] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs3
    have h36_43 : (n : ℝ) ^ (36 / 100 : ℝ) ≤ (1 / 10) * (n : ℝ) ^ (43 / 100 : ℝ) := by
      have hmul_eq : (n : ℝ) ^ (36 / 100 : ℝ) * (n : ℝ) ^ (7 / 100 : ℝ) = (n : ℝ) ^ (43 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc
        (n : ℝ) ^ (36 / 100 : ℝ) = (n : ℝ) ^ (36 / 100 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (36 / 100 : ℝ) * ((1 / 10) * (n : ℝ) ^ (7 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hs3'.le (Real.rpow_nonneg hn_pos.le _)
        _ = (1 / 10) * ((n : ℝ) ^ (36 / 100 : ℝ) * (n : ℝ) ^ (7 / 100 : ℝ)) := by ring
        _ = (1 / 10) * (n : ℝ) ^ (43 / 100 : ℝ) := by rw [hmul_eq]
    have hreal : ((45 * S_primes.card : ℕ) : ℝ) ≤ ((7 * R3.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  · have hs4' : 1 < (1 / 36 : ℝ) * (n : ℝ) ^ (2 / 100 : ℝ) := by
      simpa [pow_zero] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs4
    have h43_45 : 12 * (n : ℝ) ^ (43 / 100 : ℝ) ≤ (1 / 3) * (n : ℝ) ^ (45 / 100 : ℝ) := by
      have hmul_eq : (n : ℝ) ^ (43 / 100 : ℝ) * (n : ℝ) ^ (2 / 100 : ℝ) = (n : ℝ) ^ (45 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc
        12 * (n : ℝ) ^ (43 / 100 : ℝ) = 12 * (n : ℝ) ^ (43 / 100 : ℝ) * 1 := (mul_one _).symm
        _ ≤ 12 * (n : ℝ) ^ (43 / 100 : ℝ) * ((1 / 36) * (n : ℝ) ^ (2 / 100 : ℝ)) := by gcongr
        _ = (1 / 3) * ((n : ℝ) ^ (43 / 100 : ℝ) * (n : ℝ) ^ (2 / 100 : ℝ)) := by ring
        _ = (1 / 3) * (n : ℝ) ^ (45 / 100 : ℝ) := by rw [hmul_eq]
    have hs5' : Real.log (n : ℝ) < (Real.log 2 / 120) * (n : ℝ) ^ (9 / 100 : ℝ) := by
      simpa [pow_one] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs5
    have hlog_bound : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ (4 / Real.log 2) * Real.log (n : ℝ) :=
      nat_log2_two_mul_le hn
    have h36_log : 10 * (n : ℝ) ^ (36 / 100 : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1) ≤
        (1 / 3) * (n : ℝ) ^ (45 / 100 : ℝ) := by
      have hmul_eq : (n : ℝ) ^ (36 / 100 : ℝ) * (n : ℝ) ^ (9 / 100 : ℝ) = (n : ℝ) ^ (45 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hstep : (4 / Real.log 2) * Real.log (n : ℝ) ≤ (1 / 30) * (n : ℝ) ^ (9 / 100 : ℝ) := by
        calc
          (4 / Real.log 2) * Real.log (n : ℝ)
            ≤ (4 / Real.log 2) * ((Real.log 2 / 120) * (n : ℝ) ^ (9 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hs5'.le (by positivity)
          _ = (1 / 30) * (n : ℝ) ^ (9 / 100 : ℝ) := by
              field_simp [hlog2_pos.ne']
              ring
      calc
        10 * (n : ℝ) ^ (36 / 100 : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1)
          ≤ 10 * (n : ℝ) ^ (36 / 100 : ℝ) * ((1 / 30) * (n : ℝ) ^ (9 / 100 : ℝ)) := by
            have : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ (1 / 30) * (n : ℝ) ^ (9 / 100 : ℝ) :=
              hlog_bound.trans hstep
            gcongr
        _ = (1 / 3) * ((n : ℝ) ^ (36 / 100 : ℝ) * (n : ℝ) ^ (9 / 100 : ℝ)) := by ring
        _ = (1 / 3) * (n : ℝ) ^ (45 / 100 : ℝ) := by rw [hmul_eq]
    have hSlog : 10 * (S_primes.card : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1) ≤
        10 * (n : ℝ) ^ (36 / 100 : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1) := by
      have hpos : 0 ≤ (Nat.log 2 (2 * n) : ℝ) + 1 := by positivity
      nlinarith
    have hreal :
        ((12 * R3.card + 10 * S_primes.card * (Nat.log 2 (2 * n) + 1) : ℕ) : ℝ) ≤
        (R.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal

/-- Asymptotic `o(n / log n)` bounds on `e2_reserve` and `e3_reserve` for Stage 5 pools. -/
theorem stage5_reserves_eventually_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ R R3 S_primes : Finset ℕ,
        R.card ≤ ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ →
        R3.card ≤ ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ →
        S_primes.card ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊ →
        (e2_reserve n R R3 S_primes : ℝ) ≤ δ * (n : ℝ) / Real.log (n : ℝ) ∧
        (e3_reserve n R S_primes : ℝ) ≤ δ * (n : ℝ) / Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (55 / 100 : ℝ))
      atTop (nhds 0) :=
    tendsto_log_pow_div_rpow_nat 2 (s := (55 / 100 : ℝ)) (by norm_num)
  have hlim1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (55 / 100 : ℝ))
      atTop (nhds 0) :=
    tendsto_log_pow_div_rpow_nat 1 (s := (55 / 100 : ℝ)) (by norm_num)
  have hev2 := hlim2.eventually (Iio_mem_nhds (show (0 : ℝ) < δ * Real.log 2 / 52 by positivity))
  have hev1 := hlim1.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 54 by positivity))
  filter_upwards [eventually_ge_atTop 4, hev2, hev1] with n hn h2 h1
  intro R R3 S_primes hR hR3 hS
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hR_le : (R.card : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
    (Nat.cast_le.mpr hR).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
  have hR3_le : (R3.card : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
    ((Nat.cast_le.mpr hR3).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hS_le : (S_primes.card : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
    ((Nat.cast_le.mpr hS).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hmul_eq : (n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  constructor
  · have hdet : (e2_reserve n R R3 S_primes : ℝ) ≤
        ((2 * R.card + R3.card + 10 * S_primes.card : ℕ) : ℝ) * ((Nat.log 2 (2 * n) : ℝ) + 1) := by
      exact_mod_cast e2_reserve_le_bound n R R3 S_primes
    have hsum : ((2 * R.card + R3.card + 10 * S_primes.card : ℕ) : ℝ) ≤
        13 * (n : ℝ) ^ (45 / 100 : ℝ) := by
      push_cast
      linarith
    have hlog_le : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ (4 / Real.log 2) * Real.log (n : ℝ) :=
      nat_log2_two_mul_le hn
    have h2' : (Real.log (n : ℝ)) ^ 2 ≤ (δ * Real.log 2 / 52) * (n : ℝ) ^ (55 / 100 : ℝ) :=
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h2).le
    rw [le_div_iff₀ hlogn_pos]
    calc
      (e2_reserve n R R3 S_primes : ℝ) * Real.log (n : ℝ)
        ≤ (13 * (n : ℝ) ^ (45 / 100 : ℝ) * ((4 / Real.log 2) * Real.log (n : ℝ))) *
            Real.log (n : ℝ) := by
          have h1' : (e2_reserve n R R3 S_primes : ℝ) ≤
              13 * (n : ℝ) ^ (45 / 100 : ℝ) * ((4 / Real.log 2) * Real.log (n : ℝ)) := by
            have h0 : 0 ≤ (Nat.log 2 (2 * n) : ℝ) + 1 := by positivity
            have h0' : 0 ≤ 13 * (n : ℝ) ^ (45 / 100 : ℝ) := by positivity
            exact hdet.trans (mul_le_mul hsum hlog_le h0 h0')
          exact mul_le_mul_of_nonneg_right h1' hlogn_pos.le
      _ = (52 / Real.log 2) * (n : ℝ) ^ (45 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ (52 / Real.log 2) * (n : ℝ) ^ (45 / 100 : ℝ) *
            ((δ * Real.log 2 / 52) * (n : ℝ) ^ (55 / 100 : ℝ)) := by
          have hpos : 0 ≤ (52 / Real.log 2) * (n : ℝ) ^ (45 / 100 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left h2' hpos
      _ = δ * ((n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ)) := by
          field_simp [hlog2_pos.ne']
      _ = δ * (n : ℝ) := by rw [hmul_eq]
  · have hdet : (e3_reserve n R S_primes : ℝ) ≤ 9 * (R.card : ℝ) + 45 * (S_primes.card : ℝ) := by
      exact_mod_cast e3_reserve_le_bound n R S_primes
    have hsum : (e3_reserve n R S_primes : ℝ) ≤ 54 * (n : ℝ) ^ (45 / 100 : ℝ) := by linarith
    have h1' : Real.log (n : ℝ) ≤ (δ / 54) * (n : ℝ) ^ (55 / 100 : ℝ) := by
      simpa [pow_one] using ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1).le
    rw [le_div_iff₀ hlogn_pos]
    calc
      (e3_reserve n R S_primes : ℝ) * Real.log (n : ℝ)
        ≤ (54 * (n : ℝ) ^ (45 / 100 : ℝ)) * ((δ / 54) * (n : ℝ) ^ (55 / 100 : ℝ)) :=
          mul_le_mul hsum h1' hlogn_pos.le (by positivity)
      _ = δ * ((n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ)) := by ring
      _ = δ * (n : ℝ) := by rw [hmul_eq]

/-! ### Part B: Complete-Bipartite Simple-Flow & Chunk-Prime Shell Pairing -/

/-- Complete-bipartite simple-flow wrapper around `Erdos390Absorber.column_stride_pairing`:
if `m_A(a) * (m_B(b) + 1) ≤ M` for all values `(a, b)`, there exists a permutation `σ` of `Fin M`
making `i ↦ (A i, B (σ i))` injective. -/
theorem complete_bipartite_simple_flow {M : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fin M → α) (B : Fin M → β)
    (hmult : ∀ a b,
      (Finset.univ.filter (fun i => A i = a)).card *
        ((Finset.univ.filter (fun j => B j = b)).card + 1) ≤ M) :
    ∃ σ : Equiv.Perm (Fin M), Function.Injective (fun i => (A i, B (σ i))) := by
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hM0⟩⟩
  set Δ_A := Finset.univ.sup (fun i : Fin M => (Finset.univ.filter (fun k => A k = A i)).card)
  set Δ_B := Finset.univ.sup (fun j : Fin M => (Finset.univ.filter (fun k => B k = B j)).card)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun i : Fin M => (Finset.univ.filter (fun k => A k = A i)).card)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun j : Fin M => (Finset.univ.filter (fun k => B k = B j)).card)
  have hA : ∀ x, (Finset.univ.filter (fun i => A i = x)).card ≤ Δ_A := by
    intro x
    by_cases hfx : (Finset.univ.filter (fun i => A i = x)).Nonempty
    · obtain ⟨i, hi⟩ := hfx
      have hAi : A i = x := (Finset.mem_filter.mp hi).2
      rw [← hAi]
      exact Finset.le_sup (f := fun i : Fin M => (Finset.univ.filter (fun k => A k = A i)).card)
        (Finset.mem_univ i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfx, Finset.card_empty]
      exact Nat.zero_le _
  have hB : ∀ y, (Finset.univ.filter (fun j => B j = y)).card ≤ Δ_B := by
    intro y
    by_cases hfy : (Finset.univ.filter (fun j => B j = y)).Nonempty
    · obtain ⟨j, hj⟩ := hfy
      have hBj : B j = y := (Finset.mem_filter.mp hj).2
      rw [← hBj]
      exact Finset.le_sup (f := fun j : Fin M => (Finset.univ.filter (fun k => B k = B j)).card)
        (Finset.mem_univ j)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfy, Finset.card_empty]
      exact Nat.zero_le _
  have hM : Δ_A * (Δ_B + 1) ≤ M := by
    dsimp only [Δ_A, Δ_B]
    rw [hi₀, hj₀]
    exact hmult (A i₀) (B j₀)
  exact Erdos390Absorber.column_stride_pairing A B hA hB hM

/-- Pair `Y₀`-smooth chunks `A : Fin M → ℕ` with primes `P : Fin M → ℕ` above `Y₀` in a shell
`(n, 2n]` so all `M` products `A i * P (σ i)` are pairwise distinct. -/
theorem pair_chunks_with_primes_in_shell {M n Y₀ : ℕ}
    (A P : Fin M → ℕ)
    (hA_smooth : ∀ i, ∀ q, q.Prime → q ∣ A i → q ≤ Y₀)
    (hP_prime : ∀ j, (P j).Prime)
    (hP_gt : ∀ j, Y₀ < P j)
    (hbound : ∀ i j, A i * P j ∈ Finset.Ioc n (2 * n))
    (hmult : ∀ a p,
      (Finset.univ.filter (fun i => A i = a)).card *
        ((Finset.univ.filter (fun j => P j = p)).card + 1) ≤ M) :
    ∃ σ : Equiv.Perm (Fin M),
      Function.Injective (fun i => A i * P (σ i)) ∧
      let T := Finset.univ.image (fun i => A i * P (σ i))
      T.card = M ∧
      T ⊆ Finset.Ioc n (2 * n) ∧
      (∏ x ∈ T, x) = (∏ i, A i) * (∏ j, P j) := by
  obtain ⟨σ, hσ_inj⟩ := complete_bipartite_simple_flow A P hmult
  have hinj : Function.Injective (fun i => A i * P (σ i)) := by
    intro i j heq
    dsimp only at heq
    have hPi := hP_prime (σ i)
    have hPj := hP_prime (σ j)
    have hdvd : P (σ i) ∣ A j * P (σ j) := by
      rw [← heq]
      exact dvd_mul_left (P (σ i)) (A i)
    have hP_eq : P (σ i) = P (σ j) := by
      rcases hPi.dvd_mul.mp hdvd with hA | hP
      · have hle := hA_smooth j (P (σ i)) hPi hA
        have hgt := hP_gt (σ i)
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hPi hPj).mp hP
    have hA_eq : A i = A j := by
      rw [hP_eq] at heq
      exact Nat.eq_of_mul_eq_mul_right hPj.pos heq
    exact hσ_inj (Prod.ext hA_eq hP_eq)
  refine ⟨σ, hinj, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hbound i (σ i)
  · rw [Finset.prod_image (fun i _ j _ h => hinj h), Finset.prod_mul_distrib, Equiv.prod_comp σ P]

end Erdos390Stage5
