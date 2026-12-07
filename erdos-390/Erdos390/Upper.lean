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
public import Erdos390.Lower
public import Erdos390.PNT
public import Erdos390.SmoothU
public import Erdos390.UpperFlow
public import Erdos390.UpperMid
public import Erdos390.Stage4Base
public import Erdos390.Stage5
public import Erdos390.UpperGlue
public import Erdos390.ValuationBounds

/-!
# Erdős Problem 390: Six-Stage Upper Bound Assembly

This file assembles Stages 1–3 (`Erdos390UpperFlow`, `Erdos390UpperMid`), Stage 4.1 (`Erdos390Stage4Base`),
Stage 4.2 (parametrized cleanly by the `Stage42PackProp` contract), and Stage 5 (`Erdos390Stage5`)
through `Erdos390UpperGlue.exists_rep_of_six_stages` to obtain the asymptotic upper bound
representation theorem matching `Erdos390Bridge.erdos_390_of_upper`.
-/

@[expose] public section

open scoped Nat
open Filter Asymptotics Topology Real

namespace Erdos390Upper

/-! ### Section 1: Factorization Glue Lemmas -/

/-- If every element of `A ⊆ (n, 2n]` is `Y`-smooth, then `v_p(∏ A) = 0` for all primes `p > Y`. -/
theorem factorization_prod_eq_zero_of_smooth {n Y p : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Ioc n (2 * n))
    (hA_smooth : ∀ b ∈ A, ∀ q, q.Prime → q ∣ b → q ≤ Y)
    (hp : p.Prime) (hp_gt : Y < p) :
    (∏ b ∈ A, b).factorization p = 0 := by
  have hnz : ∀ b ∈ A, b ≠ 0 := fun b hb => by
    have := (Finset.mem_Ioc.mp (hA_sub hb)).1
    omega
  rw [Nat.factorization_prod_apply hnz]
  refine Finset.sum_eq_zero fun b hb => ?_
  refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
  have hle := hA_smooth b hb p hp hdvd
  omega

/-- If every element of `A ⊆ (n, 2n]` is `29`-rough, then `v_p(∏ A) = 0` for all primes `p ≤ 23`. -/
theorem factorization_prod_eq_zero_of_rough {n p : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Ioc n (2 * n))
    (hA_rough : ∀ b ∈ A, ∀ q, q.Prime → q ∣ b → 29 ≤ q)
    (hp : p.Prime) (hp_le : p ≤ 23) :
    (∏ b ∈ A, b).factorization p = 0 := by
  have hnz : ∀ b ∈ A, b ≠ 0 := fun b hb => by
    have := (Finset.mem_Ioc.mp (hA_sub hb)).1
    omega
  rw [Nat.factorization_prod_apply hnz]
  refine Finset.sum_eq_zero fun b hb => ?_
  refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
  have hge := hA_rough b hb p hp hdvd
  omega

/-- Helper: prime factorization of `∏ q ∈ S, q ^ f q` when `S` consists of primes. -/
private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (f : ℕ → ℕ) {p : ℕ} :
    (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := by
  have hnz : ∀ q ∈ S, q ^ f q ≠ 0 := fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.factorization_prod_apply hnz]
  have hterm : ∀ q ∈ S, (q ^ f q).factorization p = if q = p then f q else 0 := fun q hq => by
    rw [(hS q hq).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Prime-by-prime factorization of the Stage 5 combined product `(∏ T_tail) * (∏ T_gad)`. -/
theorem factorization_stage5_prod {n : ℕ} {T_tail T_gad R R3 S_primes : Finset ℕ}
    {e2 e3 : ℕ} {c : ℕ → ℕ}
    (hT_tail_sub : T_tail ⊆ Finset.Ioc n (2 * n))
    (hT_gad_sub : T_gad ⊆ Finset.Ioc n (2 * n))
    (hR_prime : ∀ r ∈ R, r.Prime)
    (hR3_prime : ∀ r' ∈ R3, r'.Prime)
    (hS_prime : ∀ q ∈ S_primes, q.Prime)
    (hprod : (∏ b ∈ T_tail, b) * (∏ b ∈ T_gad, b) =
      2 ^ e2 * 3 ^ e3 * (∏ q ∈ S_primes, q ^ c q) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r'))
    (p : ℕ) :
    (∏ b ∈ T_tail, b).factorization p + (∏ b ∈ T_gad, b).factorization p =
      (if p = 2 then e2 else 0) + (if p = 3 then e3 else 0) +
      (if p ∈ S_primes then c p else 0) + (if p ∈ R then 2 else 0) +
      (if p ∈ R3 then 1 else 0) := by
  have hnz_tail : (∏ b ∈ T_tail, b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => by
    have := (Finset.mem_Ioc.mp (hT_tail_sub hb)).1; omega
  have hnz_gad : (∏ b ∈ T_gad, b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => by
    have := (Finset.mem_Ioc.mp (hT_gad_sub hb)).1; omega
  have hnz_S : (∏ q ∈ S_primes, q ^ c q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS_prime q hq).ne_zero
  have hnz_R : (∏ r ∈ R, r ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hR_prime r hr).ne_zero
  have hnz_R3 : (∏ r' ∈ R3, r') ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r' hr' => (hR3_prime r' hr').ne_zero
  have hlhs : ((∏ b ∈ T_tail, b) * (∏ b ∈ T_gad, b)).factorization p =
      (∏ b ∈ T_tail, b).factorization p + (∏ b ∈ T_gad, b).factorization p := by
    rw [Nat.factorization_mul hnz_tail hnz_gad, Finsupp.add_apply]
  rw [← hlhs, hprod]
  have h23 : 2 ^ e2 * 3 ^ e3 ≠ 0 := mul_ne_zero (by positivity) (by positivity)
  have h23S : 2 ^ e2 * 3 ^ e3 * (∏ q ∈ S_primes, q ^ c q) ≠ 0 := mul_ne_zero h23 hnz_S
  have h23SR : 2 ^ e2 * 3 ^ e3 * (∏ q ∈ S_primes, q ^ c q) * (∏ r ∈ R, r ^ 2) ≠ 0 :=
    mul_ne_zero h23S hnz_R
  rw [Nat.factorization_mul h23SR hnz_R3, Finsupp.add_apply,
    Nat.factorization_mul h23S hnz_R, Finsupp.add_apply,
    Nat.factorization_mul h23 hnz_S, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  have h2 : (2 ^ e2).factorization p = if p = 2 then e2 else 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
    by_cases h : p = 2 <;> simp [h, eq_comm]
  have h3 : (3 ^ e3).factorization p = if p = 3 then e3 else 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply]
    by_cases h : p = 3 <;> simp [h, eq_comm]
  have hS : (∏ q ∈ S_primes, q ^ c q).factorization p = if p ∈ S_primes then c p else 0 :=
    factorization_prod_prime_pow hS_prime c
  have hR : (∏ r ∈ R, r ^ 2).factorization p = if p ∈ R then 2 else 0 :=
    factorization_prod_prime_pow hR_prime (fun _ => 2)
  have hR3 : (∏ r' ∈ R3, r').factorization p = if p ∈ R3 then 1 else 0 := by
    have heq : (∏ r' ∈ R3, r') = ∏ r' ∈ R3, r' ^ 1 :=
      Finset.prod_congr rfl fun _ _ => (pow_one _).symm
    rw [heq]
    exact factorization_prod_prime_pow hR3_prime (fun _ => 1)
  rw [h2, h3, hS, hR, hR3]

/-! ### Section 2: `S_primes` Exact-Cardinality Padding and Asymptotic Thresholds -/

/-- Helper: `log^k n / n^s → 0` for `s > 0`. -/
private lemma tendsto_log_pow_div_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ k / x ^ s) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero
  exact h1.comp tendsto_natCast_atTop_atTop

/-- Helper: PNT lower/upper bounds on `Nat.primeCounting ⌊n ^ α⌋₊` for `α > 0`. -/
private lemma primeCounting_rpow_bounds {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (2 * α)) * (n : ℝ) ^ α / Real.log (n : ℝ) ≤
        (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤
        (2 / α) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
  have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hPNT := Erdos390PNT.primeCounting_real_isEquivalent.comp_tendsto hrpow
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α / Real.log ((n : ℝ) ^ α) ≠ 0 := by
    filter_upwards [hrpow.eventually (eventually_gt_atTop 1)] with n hn
    exact div_ne_zero (by linarith) (Real.log_pos hn).ne'
  have hlim : Tendsto
      (fun n : ℕ => (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) /
        ((n : ℝ) ^ α / Real.log ((n : ℝ) ^ α)))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hPNT
  filter_upwards [eventually_ge_atTop 2, hrpow.eventually (eventually_gt_atTop 1),
    hlim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hlim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn hgt1 h1 h2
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

/-- Helper: cardinality of primes in `Finset.Ioc a b` equals `primeCounting b - primeCounting a`. -/
private lemma card_primes_Ioc {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Icc 0 m).filter Nat.Prime).card := fun m => by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨Nat.zero_le _, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hpc b, hpc a]
  have hunion : (Finset.Icc 0 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime =
      (Finset.Icc 0 b).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨_, hx⟩, hp⟩ | ⟨⟨_, hx⟩, hp⟩) <;> exact ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
    · rintro ⟨⟨_, hx⟩, hp⟩
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨⟨Nat.zero_le _, hxa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hx⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  omega

/-- Exact-cardinality padding of `S₀` up to `K_S = ⌊n^{0.36}⌋₊` using primes in
`(⌊n^{0.50}⌋₊, Y n]` (automatically disjoint from `R ∪ R3 ⊆ (⌊n^{0.40}⌋₊, ⌊n^{0.50}⌋₊]`),
extending `c` by `0` on the padding primes so `e2_reserve` and `e3_reserve` depend only on `K_S`. -/
theorem pad_S_primes_eventually :
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      let K_S := ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊
      ∀ (R R3 S₀ : Finset ℕ) (c : ℕ → ℕ),
        R ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime →
        R3 ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime →
        S₀ ⊆ (Finset.Icc 29 Y).filter Nat.Prime →
        Disjoint S₀ (R ∪ R3) →
        S₀.card ≤ K_S →
        (∀ q ∈ S₀, c q ≤ 10) →
        ∃ (S_primes : Finset ℕ) (c' : ℕ → ℕ),
          S_primes ⊆ (Finset.Icc 29 Y).filter Nat.Prime ∧
          Disjoint S_primes (R ∪ R3) ∧
          S_primes.card = K_S ∧
          (∀ q ∈ S_primes, c' q ≤ 10) ∧
          (∀ p, (if p ∈ S_primes then c' p else 0) = (if p ∈ S₀ then c p else 0)) := by
  have h65 := primeCounting_rpow_bounds (α := (13 / 20 : ℝ)) (by norm_num)
  have h50 := primeCounting_rpow_bounds (α := (50 / 100 : ℝ)) (by norm_num)
  have h50_65 := (tendsto_log_pow_div_rpow 0 (s := (15 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num))
  have h36_65 := (tendsto_log_pow_div_rpow 1 (s := (29 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  have h50_gt := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 50 / 100)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (30 : ℝ))
  filter_upwards [eventually_ge_atTop 4, h65, h50, h50_65, h36_65, h50_gt]
    with n hn hpi65 hpi50 hs50 hs36 h50_30
  simp only [Function.comp_apply] at h50_30
  intro Y K_S R R3 S₀ c hR hR3 hS₀ hdisj_S₀ hcard_S₀ hc
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h50_le_65 : ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ ≤ Y :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  set P_pad : Finset ℕ := (Finset.Ioc ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ Y).filter Nat.Prime
  have hP_card : 2 * K_S ≤ P_pad.card := by
    have hcard_eq : P_pad.card =
        Nat.primeCounting Y - Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ :=
      card_primes_Ioc h50_le_65
    have hpc_le : Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ ≤ Nat.primeCounting Y :=
      Nat.monotone_primeCounting h50_le_65
    have hmul1 : (n : ℝ) ^ (50 / 100 : ℝ) * (n : ℝ) ^ (15 / 100 : ℝ) = (n : ℝ) ^ (13 / 20 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hs50' : 1 < (1 / 20 : ℝ) * (n : ℝ) ^ (15 / 100 : ℝ) := by
      simpa [pow_zero] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs50
    have h50_le : (4 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) ≤
        (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) := by
      have hnum : 4 * (n : ℝ) ^ (50 / 100 : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) := by
        calc 4 * (n : ℝ) ^ (50 / 100 : ℝ) = 4 * (n : ℝ) ^ (50 / 100 : ℝ) * 1 := (mul_one _).symm
          _ ≤ 4 * (n : ℝ) ^ (50 / 100 : ℝ) * ((1 / 20 : ℝ) * (n : ℝ) ^ (15 / 100 : ℝ)) := by gcongr
          _ = (1 / 5 : ℝ) * ((n : ℝ) ^ (50 / 100 : ℝ) * (n : ℝ) ^ (15 / 100 : ℝ)) := by ring
          _ = (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) := by rw [hmul1]
      exact div_le_div_of_nonneg_right hnum hlogn_pos.le
    have hmul2 : (n : ℝ) ^ (36 / 100 : ℝ) * (n : ℝ) ^ (29 / 100 : ℝ) = (n : ℝ) ^ (13 / 20 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hs36' : Real.log (n : ℝ) < (1 / 10 : ℝ) * (n : ℝ) ^ (29 / 100 : ℝ) := by
      simpa [pow_one] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hs36
    have h36_le : 2 * (n : ℝ) ^ (36 / 100 : ℝ) ≤
        (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn_pos]
      calc 2 * (n : ℝ) ^ (36 / 100 : ℝ) * Real.log (n : ℝ)
        _ ≤ 2 * (n : ℝ) ^ (36 / 100 : ℝ) * ((1 / 10 : ℝ) * (n : ℝ) ^ (29 / 100 : ℝ)) := by gcongr
        _ = (1 / 5 : ℝ) * ((n : ℝ) ^ (36 / 100 : ℝ) * (n : ℝ) ^ (29 / 100 : ℝ)) := by ring
        _ = (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) := by rw [hmul2]
    have hKS_le : (K_S : ℝ) ≤ (n : ℝ) ^ (36 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hpi65_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) ≤
        (Nat.primeCounting Y : ℝ) := by
      have hY_eq : Y = ⌊(n : ℝ) ^ (13 / 20 : ℝ)⌋₊ := rfl
      rw [hY_eq]
      have h1 := hpi65.1
      have hcoef : (1 / 2 : ℝ) ≤ 1 / (2 * ((13 : ℝ) / 20)) := by norm_num
      have hpos : 0 ≤ (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) := by positivity
      have h2 : (1 / 2 : ℝ) * ((n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ)) ≤
          (1 / (2 * ((13 : ℝ) / 20))) * ((n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef hpos
      have h3 : (1 / (2 * ((13 : ℝ) / 20))) * ((n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ)) =
          (1 / (2 * ((13 : ℝ) / 20))) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) := by ring
      have h4 : (1 / 2 : ℝ) * ((n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ)) =
          (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) := by ring
      linarith
    have hpi50_hi : (Nat.primeCounting ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ : ℝ) ≤
        4 * (n : ℝ) ^ (50 / 100 : ℝ) / Real.log (n : ℝ) := by
      have h1 := hpi50.2
      have hrew : (2 / (50 / 100 : ℝ)) = 4 := by norm_num
      rw [hrew] at h1
      exact h1
    have hreal : ((2 * K_S : ℕ) : ℝ) ≤ (P_pad.card : ℝ) := by
      have hdiff : (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) +
          (1 / 5 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) ≤
          (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) / Real.log (n : ℝ) := by
        rw [← add_div, ← add_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hn_pos.le _)) hlogn_pos.le
      rw [hcard_eq, Nat.cast_sub hpc_le]
      push_cast
      linarith
    exact_mod_cast hreal
  have hdiff_ge : K_S - S₀.card ≤ (P_pad \ S₀).card := by
    have h1 := Finset.le_card_sdiff S₀ P_pad
    omega
  obtain ⟨S_pad, hSpad_sub, hSpad_card⟩ := Finset.exists_subset_card_eq hdiff_ge
  have hdisj_pad : Disjoint S₀ S_pad := by
    rw [Finset.disjoint_right]
    intro q hq
    exact (Finset.mem_sdiff.mp (hSpad_sub hq)).2
  have hfl50_ge : 30 ≤ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ := Nat.le_floor h50_30
  let S_primes : Finset ℕ := S₀ ∪ S_pad
  let c' : ℕ → ℕ := fun p => if p ∈ S₀ then c p else 0
  refine ⟨S_primes, c', ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hq0 | hqp
    · exact hS₀ hq0
    · have hmem := (Finset.mem_sdiff.mp (hSpad_sub hqp)).1
      simp only [P_pad, Finset.mem_filter, Finset.mem_Ioc] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmem.1.2⟩, hmem.2⟩
  · rw [Finset.disjoint_union_left]
    refine ⟨hdisj_S₀, ?_⟩
    rw [Finset.disjoint_left]
    intro q hqp hqR
    have hmem := (Finset.mem_sdiff.mp (hSpad_sub hqp)).1
    simp only [P_pad, Finset.mem_filter, Finset.mem_Ioc] at hmem
    rcases Finset.mem_union.mp hqR with hr | hr3
    · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR hr)).1).2
      omega
    · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3 hr3)).1).2
      omega
  · rw [Finset.card_union_of_disjoint hdisj_pad, hSpad_card]
    omega
  · intro q _
    dsimp only [c']
    split_ifs with hq0
    · exact hc q hq0
    · exact Nat.zero_le 10
  · intro p
    dsimp only [c']
    by_cases hp0 : p ∈ S₀
    · have hpS : p ∈ S_primes := Finset.mem_union_left S_pad hp0
      simp [hp0, hpS]
    · simp [hp0]

/-- Elementary asymptotic threshold inequalities needed across Stages 1–5. -/
theorem eventually_stage_thresholds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      let loA := ⌊(n : ℝ) ^ ((351 : ℝ) / 1000)⌋₊
      let hiB := ⌊(n : ℝ) ^ ((649 : ℝ) / 1000)⌋₊
      400 ≤ n ∧
      4 * 3 ^ 10 * Y ≤ n ∧
      Y ≤ n / Erdos390UpperMid.M_cut ∧
      Y ≤ n / 14 ∧
      4 * Erdos390UpperMid.M_cut ≤ 2 * (n / Y) ∧
      2 * (n / Y) < loA ∧
      hiB ≤ Y ∧
      29 ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ∧
      ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ ≤ Y ∧
      t n ≤ n ∧
      (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) ∧
      1000 ≤ t n / Y := by
  intro t
  have hC0_gt : (1551 / 10000 : ℝ) < Erdos390UpperMid.C0 := by
    unfold Erdos390UpperMid.C0; norm_num
  have hC0_pos : 0 < Erdos390UpperMid.C0 + ε := by linarith
  have ht_lim : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (Erdos390UpperMid.C0 + ε)) :=
    Erdos390UpperGlue.tendsto_floor_mul_div_n_div_log (Erdos390UpperMid.C0 + ε) hC0_pos
  have h35 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 35 / 100)).comp
    tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max ((4 * 3 ^ 10 : ℕ) : ℝ) ((2 * Erdos390UpperMid.M_cut + 2 : ℕ) : ℝ)))
  have h001 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (5 : ℝ))
  have h65 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hlog_div_35 := (tendsto_log_pow_div_rpow 1 (s := (35 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 10000 by norm_num))
  have hlog_gt := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop 400, h35, h001, h65, hlog_div_35, hlog_gt,
    ht_lim.eventually (lt_mem_nhds (show (155 / 1000 : ℝ) < Erdos390UpperMid.C0 + ε by linarith)),
    ht_lim.eventually (gt_mem_nhds (show Erdos390UpperMid.C0 + ε < 1 / 2 by
      unfold Erdos390UpperMid.C0; linarith))]
    with n hn h35_ge h001_ge h65_ge hlog35 hlog1 ht_lo ht_hi
  simp only [Function.comp_apply] at h35_ge h001_ge h65_ge hlog1
  intro Y loA hiB
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  have hY_leR : (Y : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hY_geR : (n : ℝ) ^ (13 / 20 : ℝ) - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
  have hY_pos : 0 < Y := Nat.floor_pos.mpr (by linarith)
  have hmul35 : (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h4310 : 4 * 3 ^ 10 * Y ≤ n := by
    have h1 : ((4 * 3 ^ 10 : ℕ) : ℝ) ≤ (n : ℝ) ^ (35 / 100 : ℝ) := le_trans (le_max_left _ _) h35_ge
    have hreal : ((4 * 3 ^ 10 * Y : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc ((4 * 3 ^ 10 : ℕ) : ℝ) * (Y : ℝ)
        _ ≤ (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) :=
            mul_le_mul h1 hY_leR (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hmul35
    exact_mod_cast hreal
  have h2M_mul_Y : 2 * Erdos390UpperMid.M_cut * Y ≤ n := by
    have h1 : ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤ (n : ℝ) ^ (35 / 100 : ℝ) := by
      have := le_trans (le_max_right _ _) h35_ge; push_cast at this ⊢; linarith
    have hreal : ((2 * Erdos390UpperMid.M_cut * Y : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hrew : (2 : ℝ) * (Erdos390UpperMid.M_cut : ℝ) * (Y : ℝ) =
          ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) * (Y : ℝ) := by push_cast; ring
      rw [hrew]
      calc ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) * (Y : ℝ)
        _ ≤ (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) :=
            mul_le_mul h1 hY_leR (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hmul35
    exact_mod_cast hreal
  have hY_Mcut : Y ≤ n / Erdos390UpperMid.M_cut := by
    have hMpos : 0 < Erdos390UpperMid.M_cut := by have := Erdos390UpperMid.M_cut_ge; omega
    rw [Nat.le_div_iff_mul_le hMpos]
    nlinarith
  have hY_14 : Y ≤ n / 14 :=
    hY_Mcut.trans (Nat.div_le_div_left (by have := Erdos390UpperMid.M_cut_ge; omega) (by omega))
  have h4M_le_2nY : 4 * Erdos390UpperMid.M_cut ≤ 2 * (n / Y) := by
    have h2M_le_nY : 2 * Erdos390UpperMid.M_cut ≤ n / Y :=
      (Nat.le_div_iff_mul_le hY_pos).mpr h2M_mul_Y
    omega
  have h2nY_lt : 2 * (n / Y) < loA := by
    have hY_half : (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) ≤ (Y : ℝ) := by linarith
    have hnY_le : ((n / Y : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (35 / 100 : ℝ) := by
      have hdiv : ((n / Y : ℕ) : ℝ) ≤ (n : ℝ) / (Y : ℝ) := Nat.cast_div_le
      have h1 : (n : ℝ) / (Y : ℝ) ≤ (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ)) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hY_half
      have h2 : (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ)) = 2 * (n : ℝ) ^ (35 / 100 : ℝ) := by
        rw [div_eq_iff (by positivity)]
        linarith [hmul35]
      linarith
    have hmul001 : (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) =
        (n : ℝ) ^ ((351 : ℝ) / 1000) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hloA_ge : (n : ℝ) ^ ((351 : ℝ) / 1000) - 1 < (loA : ℝ) := Nat.sub_one_lt_floor _
    have h5 : 5 * (n : ℝ) ^ (35 / 100 : ℝ) ≤ (n : ℝ) ^ ((351 : ℝ) / 1000) := by
      calc 5 * (n : ℝ) ^ (35 / 100 : ℝ) = (n : ℝ) ^ (35 / 100 : ℝ) * 5 := by ring
        _ ≤ (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left h001_ge (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((351 : ℝ) / 1000) := hmul001
    have h35_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (35 / 100 : ℝ) := by
      have := le_trans (le_max_left _ _) h35_ge; push_cast at this; linarith
    have hreal : ((2 * (n / Y) : ℕ) : ℝ) < (loA : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have hhiB_le : hiB ≤ Y :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have h40_29 : 29 ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ := by
    have hle : (n : ℝ) ^ (35 / 100 : ℝ) ≤ (n : ℝ) ^ (40 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h35_ge29 : (29 : ℝ) ≤ (n : ℝ) ^ (35 / 100 : ℝ) := by
      have := le_trans (le_max_left _ _) h35_ge; push_cast at this; linarith
    exact Nat.le_floor (by linarith)
  have h50_Y : ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ ≤ Y :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have ht_ge : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) :=
    ((lt_div_iff₀ hden_pos).mp ht_lo).le
  have ht_le : t n ≤ n := by
    have h1 : (t n : ℝ) < (1 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) :=
      (div_lt_iff₀ hden_pos).mp ht_hi
    have h2 : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le hlog1
    have hreal : (t n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  have ht_div_Y : 1000 ≤ t n / Y := by
    rw [Nat.le_div_iff_mul_le hY_pos]
    have hlog35' : Real.log (n : ℝ) < (1 / 10000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ) := by
      simpa [pow_one] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlog35
    have h1000 : (1000 : ℝ) * (Y : ℝ) ≤ (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      calc 1000 * (Y : ℝ) * Real.log (n : ℝ)
        _ ≤ 1000 * (n : ℝ) ^ (13 / 20 : ℝ) * ((1 / 10000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ)) := by
            have h1 : 1000 * (Y : ℝ) ≤ 1000 * (n : ℝ) ^ (13 / 20 : ℝ) := by linarith
            exact mul_le_mul h1 hlog35'.le hlog_pos.le (by positivity)
        _ = (1 / 10 : ℝ) * ((n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ)) := by ring
        _ = (1 / 10 : ℝ) * (n : ℝ) := by rw [hmul35]
        _ ≤ (155 / 1000 : ℝ) * (n : ℝ) := by linarith
    have hreal : ((1000 * Y : ℕ) : ℝ) ≤ (t n : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  exact ⟨hn, h4310, hY_Mcut, hY_14, h4M_le_2nY, h2nY_lt, hhiB_le, h40_29, h50_Y,
    ht_le, ht_ge, ht_div_Y⟩

/-! ### Section 3: Stage 4.2 Contract and Full Six-Stage Assembly -/

/-- Exact Stage 4.2 (`Erdos390Stage4Pack`) packing contract. -/
def Stage42PackProp : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3201 →
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U : ℕ → Finset ℕ := fun n => Erdos390SmoothU.smoothU n (t n) (2 * Erdos390UpperMid.M_cut)
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      ∀ (R R3 : Finset ℕ),
        R ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime →
        R3 ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime →
        Disjoint R R3 →
        R.card = ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ →
        R3.card = ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ →
      ∀ (e : ℕ → ℕ),
        (∀ p, p.Prime → 29 ≤ p → p ≤ Y →
          e p ≤ (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization p) →
        (∀ p, p.Prime → 29 ≤ p → p ≤ Y →
          ⌊(1 / 5 : ℝ) * (t n : ℝ) / (p : ℝ)⌋₊ ≤ e p) →
        (∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y →
          ⌊(97 / 100 : ℝ) * (t n : ℝ) / (p : ℝ)⌋₊ ≤ e p) →
        ((45 / 100 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) ≤
          ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime, (e p : ℝ) * Real.log (p : ℝ)) →
        (∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ n / Y →
          (1 - (1053 / 1000 : ℝ) * (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
              ((t n : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
          (e p : ℝ) ≤
            ((1001 / 1000 : ℝ) - (949 / 1000 : ℝ) *
                (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
              ((t n : ℝ) / (p : ℝ)) + 2) →
        (∀ p, p.Prime → n / Y < p → p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ →
          (37 / 100 : ℝ) * ((t n : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
          (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) + 2) →
        (∀ p, p.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < p → p ≤ Y →
          (974 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
          (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) + 2) →
        ∃ (T_42 S₀ : Finset ℕ) (c : ℕ → ℕ),
          T_42 ⊆ Finset.Ioc n (2 * n) ∧
          (∀ x ∈ T_42, ∀ p, p.Prime → p ∣ x → p ≤ Y) ∧
          (∀ x ∈ T_42, ∀ p, p.Prime → p ∣ x → 29 ≤ p) ∧
          S₀ ⊆ (Finset.Icc 29 Y).filter Nat.Prime ∧
          Disjoint S₀ (R ∪ R3) ∧
          S₀.card ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊ ∧
          (∀ q ∈ S₀, c q ≤ 10) ∧
          (∀ p, p.Prime → 29 ≤ p → p ≤ Y →
            (∏ x ∈ T_42, x).factorization p + (if p ∈ S₀ then c p else 0) = e p)

/-- Helper: `P9` residual supply bounds (all `q ∈ P9` simultaneously) for `0 < ε < 1 / 3201`. -/
private lemma eventually_P9_residual_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    let M := 2 * Erdos390UpperMid.M_cut
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U : ℕ → Finset ℕ := fun n => Erdos390SmoothU.smoothU n (t n) M
    ∀ᶠ n : ℕ in atTop,
      (∀ q ∈ Erdos390UpperFlow.P9,
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q) ∧
      (∀ q ∈ Erdos390UpperFlow.P9,
        (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
            (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q : ℕ) : ℝ) ≤
          (1 / 3100 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) ∧
      (ε / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization 2 -
            (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 2 : ℕ) : ℝ) ∧
      (ε / 3 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization 3 -
            (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 3 : ℕ) : ℝ) := by
  intro M t U
  have hM : 28 ≤ M := by have := Erdos390UpperMid.M_cut_ge; omega
  have ht_eq : ∀ n : ℕ,
      t n = Nat.floor ((Erdos390UpperFlow.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)) := fun n => by
    dsimp only [t]
    rw [Erdos390ValuationBounds.C0_eq]
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ Erdos390UpperFlow.P9,
      (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q ≤
        (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q := by
    rw [Finset.eventually_all]
    intro q hq
    filter_upwards [Erdos390UpperGlue.eventually_T_12_factorization_le_rhs M hM hε0 hq] with n h
    simpa only [U, ht_eq n] using h
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ Erdos390UpperFlow.P9,
      (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
          (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q : ℕ) : ℝ) ≤
        (1 / 3100 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [Finset.eventually_all]
    intro q hq
    have hlim := Erdos390UpperGlue.tendsto_P9_residual M hM hε0 hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Erdos390UpperFlow.P9_spec q hq).2.1
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hlt_lim : ε / ((q : ℝ) - 1) < (1 / 3100 : ℝ) / ((q : ℝ) - 1) :=
      div_lt_div_of_pos_right (by linarith) hq1_pos
    filter_upwards [eventually_gt_atTop 1, hlim.eventually (gt_mem_nhds hlt_lim)] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hlt' : (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q : ℕ) : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)) < (1 / 3100 : ℝ) / ((q : ℝ) - 1) := by
      simpa only [U, ht_eq n] using hlt
    exact ((div_lt_iff₀ hden_pos).mp hlt').le
  have h3 : ∀ᶠ n : ℕ in atTop,
      (ε / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization 2 -
            (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 2 : ℕ) : ℝ) := by
    have hq2 : (2 : ℕ) ∈ Erdos390UpperFlow.P9 := by decide
    have hlim := Erdos390UpperGlue.tendsto_P9_residual M hM hε0 hq2
    have hlt_lim : ε / 2 < ε / ((2 : ℝ) - 1) := by norm_num; linarith
    filter_upwards [eventually_gt_atTop 1, hlim.eventually (lt_mem_nhds hlt_lim)] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hlt' : ε / 2 < (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization 2 -
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 2 : ℕ) : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)) := by
      simpa only [U, ht_eq n] using hlt
    exact ((lt_div_iff₀ hden_pos).mp hlt').le
  have h4 : ∀ᶠ n : ℕ in atTop,
      (ε / 3 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization 3 -
            (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 3 : ℕ) : ℝ) := by
    have hq3 : (3 : ℕ) ∈ Erdos390UpperFlow.P9 := by decide
    have hlim := Erdos390UpperGlue.tendsto_P9_residual M hM hε0 hq3
    have hlt_lim : ε / 3 < ε / ((3 : ℝ) - 1) := by norm_num; linarith
    filter_upwards [eventually_gt_atTop 1, hlim.eventually (lt_mem_nhds hlt_lim)] with n hn hlt
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))
    have hlt' : ε / 3 < (((Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization 3 -
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 3 : ℕ) : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)) := by
      simpa only [U, ht_eq n] using hlt
    exact ((lt_div_iff₀ hden_pos).mp hlt').le
  filter_upwards [h1, h2, h3, h4] with n a b c d
  exact ⟨a, b, c, d⟩

/-- Pointwise Stage 4.2 demand verification: non-overconsumption + lower/upper bounds on `e_42`. -/
private lemma stage42_demand_bounds {n t_n Y loA hiB RHS : ℕ}
    {T_mid T_41 R R3 : Finset ℕ}
    (hn2 : 2 ≤ n)
    (hY_Mcut : Y ≤ n / Erdos390UpperMid.M_cut)
    (h4M_le_2nY : 4 * Erdos390UpperMid.M_cut ≤ 2 * (n / Y))
    (h2nY_lt : 2 * (n / Y) < loA)
    (hloA_le40 : loA ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊)
    (h50_le_hiB : ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ ≤ hiB)
    (ht_le : t_n ≤ n)
    (ht_ge : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t_n : ℝ))
    (ht_div_Y : 1000 ≤ t_n / Y)
    (hR_sub : R ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime)
    (hR3_sub : R3 ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime)
    (hRHS_ge_U : ∀ p,
      (∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization p ≤
        RHS.factorization p)
    (hTmid_zero_band : ∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p = 0)
    (hTmid_margin : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p ≤ RHS.factorization p ∧
      ⌊(1 / 5 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ ≤
        RHS.factorization p - (∏ b ∈ T_mid, b).factorization p)
    (hT41_ge29 : ∀ p, p.Prime → 29 ≤ p →
      (∏ b ∈ T_41, b).factorization p ≤
        if loA < p ∧ p ≤ hiB then
          Nat.ceil ((139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) / 40
        else 0) :
    let r_gad : ℕ → ℕ := fun p => if p ∈ R then 2 else if p ∈ R3 then 1 else 0
    let e_42 : ℕ → ℕ := fun p =>
      RHS.factorization p - (∏ b ∈ T_mid, b).factorization p -
        (∏ b ∈ T_41, b).factorization p - r_gad p
    (∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p + r_gad p ≤
        RHS.factorization p) ∧
    (∀ p, p.Prime → 29 ≤ p → p ≤ Y → e_42 p ≤ RHS.factorization p) ∧
    (∀ p, p.Prime → 29 ≤ p → p ≤ Y → ⌊(1 / 5 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ ≤ e_42 p) ∧
    (∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y → ⌊(97 / 100 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ ≤ e_42 p) := by
  intro r_gad e_42
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h41_real_le : ∀ p, p.Prime → 29 ≤ p →
      ((∏ b ∈ T_41, b).factorization p : ℝ) ≤
        (139 / 6200 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 1 / 40 := by
    intro p hp hp29
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have h41_le := hT41_ge29 p hp hp29
    by_cases hband : loA < p ∧ p ≤ hiB
    · rw [ite_eq_left hband] at h41_le
      set x : ℝ := (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)
      have hx_nn : 0 ≤ x := by positivity
      have h40_nat : 40 * (∏ b ∈ T_41, b).factorization p ≤ Nat.ceil x :=
        (Nat.mul_le_mul_left 40 h41_le).trans (Nat.mul_div_le _ 40)
      have h40_R : (40 : ℝ) * ((∏ b ∈ T_41, b).factorization p : ℝ) ≤ (Nat.ceil x : ℝ) := by
        exact_mod_cast h40_nat
      have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
      have hx_le : x ≤ (139 / 155 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by
        have hdiv : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (t_n : ℝ) / (p : ℝ) :=
          div_le_div_of_nonneg_right ht_ge hp_pos.le
        have hrew : x = (139 / 155 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) := by
          dsimp only [x]; ring
        rw [hrew]; linarith
      linarith
    · rw [ite_eq_right hband] at h41_le
      have h0 : (∏ b ∈ T_41, b).factorization p = 0 := by omega
      rw [h0]; simp only [Nat.cast_zero]; positivity
  have hmid_41_gad_le : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p + r_gad p ≤
        RHS.factorization p := by
    intro p hp hp29 hpY
    by_cases hband : loA < p ∧ p ≤ hiB
    · have hmid0 : (∏ b ∈ T_mid, b).factorization p = 0 :=
        hTmid_zero_band p hp (by omega) hpY
      have hrgad_le2 : r_gad p ≤ 2 := by dsimp only [r_gad]; split_ifs <;> omega
      have hdiv_le : t_n / p ≤ RHS.factorization p :=
        (Erdos390ValuationBounds.factorization_prod_U_ge_div hp (by omega) (by omega) ht_le).trans
          (hRHS_ge_U p)
      have h1000 : 1000 ≤ t_n / p := ht_div_Y.trans (Nat.div_le_div_left hpY hp.pos)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h1000R : (1000 : ℝ) ≤ (t_n : ℝ) / (p : ℝ) :=
        le_trans (by exact_mod_cast h1000 : (1000 : ℝ) ≤ ((t_n / p : ℕ) : ℝ)) Nat.cast_div_le
      have hdiv_gt : (t_n : ℝ) / (p : ℝ) - 1 < ((t_n / p : ℕ) : ℝ) := by
        have h1 : t_n < p * (t_n / p + 1) := by
          have := Nat.div_add_mod t_n p; have := Nat.mod_lt t_n hp.pos; nlinarith
        have h1R : (t_n : ℝ) < (p : ℝ) * (((t_n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        have h2 : (t_n : ℝ) / (p : ℝ) < ((t_n / p : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ hp_pos).mpr (by linarith)
        linarith
      have h41R := h41_real_le p hp hp29
      have hrgadR : (r_gad p : ℝ) ≤ 2 := by exact_mod_cast hrgad_le2
      have hRHS_R : ((t_n / p : ℕ) : ℝ) ≤ (RHS.factorization p : ℝ) := by exact_mod_cast hdiv_le
      have hreal : (((∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p + r_gad p : ℕ) : ℝ) ≤
          (RHS.factorization p : ℝ) := by
        rw [hmid0, zero_add]; push_cast; linarith
      exact_mod_cast hreal
    · have h41_0 : (∏ b ∈ T_41, b).factorization p = 0 := by
        have h := hT41_ge29 p hp hp29
        rw [ite_eq_right hband] at h
        omega
      have hrgad_0 : r_gad p = 0 := by
        dsimp only [r_gad]
        have hnotR : p ∉ R := fun hr => by
          have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1
          exact hband ⟨by omega, by omega⟩
        have hnotR3 : p ∉ R3 := fun hr => by
          have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3_sub hr)).1
          exact hband ⟨by omega, by omega⟩
        simp [hnotR, hnotR3]
      have hmid_le : (∏ b ∈ T_mid, b).factorization p ≤ RHS.factorization p :=
        (hTmid_margin p hp hp29 hpY).1
      omega
  have he42_ub : ∀ p, p.Prime → 29 ≤ p → p ≤ Y → e_42 p ≤ RHS.factorization p := fun p _ _ _ => by
    dsimp only [e_42]; omega
  have he42_hi_lb : ∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y →
      ⌊(97 / 100 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ ≤ e_42 p := by
    intro p hp hp_gt hpY
    have hMcut_ge : 1000 ≤ Erdos390UpperMid.M_cut := Erdos390UpperMid.M_cut_ge
    have hp29 : 29 ≤ p := by omega
    have hmid0 : (∏ b ∈ T_mid, b).factorization p = 0 := hTmid_zero_band p hp hp_gt hpY
    have hrgad_le2 : r_gad p ≤ 2 := by dsimp only [r_gad]; split_ifs <;> omega
    have hdiv_le : t_n / p ≤ RHS.factorization p :=
      (Erdos390ValuationBounds.factorization_prod_U_ge_div hp (by omega) (by omega) ht_le).trans
        (hRHS_ge_U p)
    have h1000 : 1000 ≤ t_n / p := ht_div_Y.trans (Nat.div_le_div_left hpY hp.pos)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have h1000R : (1000 : ℝ) ≤ (t_n : ℝ) / (p : ℝ) :=
      le_trans (by exact_mod_cast h1000 : (1000 : ℝ) ≤ ((t_n / p : ℕ) : ℝ)) Nat.cast_div_le
    have hdiv_gt : (t_n : ℝ) / (p : ℝ) - 1 < ((t_n / p : ℕ) : ℝ) := by
      have h1 : t_n < p * (t_n / p + 1) := by
        have := Nat.div_add_mod t_n p; have := Nat.mod_lt t_n hp.pos; nlinarith
      have h1R : (t_n : ℝ) < (p : ℝ) * (((t_n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      have h2 : (t_n : ℝ) / (p : ℝ) < ((t_n / p : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hp_pos).mpr (by linarith)
      linarith
    have htot := hmid_41_gad_le p hp hp29 hpY
    have he42_add : e_42 p + (∏ b ∈ T_41, b).factorization p + r_gad p = RHS.factorization p := by
      dsimp only [e_42]; rw [hmid0, Nat.sub_zero]; omega
    have he42_addR : (e_42 p : ℝ) + ((∏ b ∈ T_41, b).factorization p : ℝ) + (r_gad p : ℝ) =
        (RHS.factorization p : ℝ) := by exact_mod_cast he42_add
    have h41R := h41_real_le p hp hp29
    have hrgadR : (r_gad p : ℝ) ≤ 2 := by exact_mod_cast hrgad_le2
    have hRHS_R : ((t_n / p : ℕ) : ℝ) ≤ (RHS.factorization p : ℝ) := by exact_mod_cast hdiv_le
    refine Nat.floor_le_of_le ?_
    have hrew : (97 / 100 : ℝ) * (t_n : ℝ) / (p : ℝ) = (97 / 100 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by ring
    linarith
  have he42_lb : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      ⌊(1 / 5 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ ≤ e_42 p := by
    intro p hp hp29 hpY
    by_cases hp_gt : 2 * (n / Y) < p
    · have hle_fl : ⌊(1 / 5 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ ≤
          ⌊(97 / 100 : ℝ) * (t_n : ℝ) / (p : ℝ)⌋₊ := by
        apply Nat.floor_mono
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        apply div_le_div_of_nonneg_right _ hp_pos.le
        have : (0 : ℝ) ≤ (t_n : ℝ) := Nat.cast_nonneg _
        linarith
      exact hle_fl.trans (he42_hi_lb p hp hp_gt hpY)
    · have hnot_band : ¬ (loA < p ∧ p ≤ hiB) := by omega
      have h41_0 : (∏ b ∈ T_41, b).factorization p = 0 := by
        have h := hT41_ge29 p hp hp29
        rw [ite_eq_right hnot_band] at h
        omega
      have hrgad_0 : r_gad p = 0 := by
        dsimp only [r_gad]
        have hnotR : p ∉ R := fun hr => by
          have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1
          omega
        have hnotR3 : p ∉ R3 := fun hr => by
          have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3_sub hr)).1
          omega
        simp [hnotR, hnotR3]
      have hmarg := (hTmid_margin p hp hp29 hpY).2
      dsimp only [e_42]
      rw [h41_0, hrgad_0, Nat.sub_zero, Nat.sub_zero]
      exact hmarg
  exact ⟨hmid_41_gad_le, he42_ub, he42_lb, he42_hi_lb⟩

/-- Direct wrapper applying `Erdos390UpperMid.exists_T_mid_profile` to
`t n := ⌊(Erdos390UpperMid.C0 + ε) * n / log n⌋₊` and
`U n := Erdos390SmoothU.smoothU n (t n) (2 * Erdos390UpperMid.M_cut)`. -/
private lemma exists_T_mid_profile_smoothU {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    let t := fun n : ℕ => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U := fun n : ℕ => Erdos390SmoothU.smoothU n (t n) (2 * Erdos390UpperMid.M_cut)
    ∀ᶠ n : ℕ in atTop, ∃ T_mid : Finset ℕ,
      T_mid ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Erdos390UpperMid.Y n ∧
        Erdos390UpperMid.Y n < p ∧ p ≤ n / 14 ∧ b = q * p) ∧
      (∀ p, p.Prime → Erdos390UpperMid.Y n < p → p ≤ n / 14 →
        (∏ b ∈ T_mid, b).factorization p =
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization p) ∧
      (∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
        (∏ b ∈ T_mid, b).factorization p = 0) ∧
      (∀ q, q.Prime → 2 * (n / Erdos390UpperMid.Y n) < q → q ≤ Erdos390UpperMid.Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) ∧
      (∀ q, q.Prime → 29 ≤ q → q ≤ Erdos390UpperMid.Y n →
        (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q ∧
        ⌊(1 / 5 : ℝ) * (t n : ℝ) / (q : ℝ)⌋₊ ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q) ∧
      (∀ q, q.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ q → q ≤ n / Erdos390UpperMid.Y n →
        (949 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
            ((t n : ℝ) / (q : ℝ)) ≤
          ((∏ b ∈ T_mid, b).factorization q : ℝ) ∧
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤
          (1053 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
            ((t n : ℝ) / (q : ℝ))) ∧
      (∀ q, q.Prime → n / Erdos390UpperMid.Y n < q →
        q ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ →
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤ (60 / 100 : ℝ) * ((t n : ℝ) / (q : ℝ))) ∧
      (∀ q, q.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ < q →
        q ≤ Erdos390UpperMid.Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) := by
  intro t U
  have hc_pos : 0 < Erdos390UpperMid.C0 + ε := by
    rw [Erdos390ValuationBounds.C0_eq]
    linarith [Erdos390UpperFlow.C0_pos]
  have ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (Erdos390UpperMid.C0 + ε)) :=
    Erdos390UpperGlue.tendsto_floor_mul_div_n_div_log (Erdos390UpperMid.C0 + ε) hc_pos
  have hM_ge : 1 ≤ 2 * Erdos390UpperMid.M_cut := by
    have := Erdos390UpperMid.M_cut_ge
    omega
  refine Erdos390UpperMid.exists_T_mid_profile hε0 hε1 t ht U
    (fun n => Erdos390SmoothU.smoothU_subset n (t n) (2 * Erdos390UpperMid.M_cut))
    (fun n u hu p hp hdvd => ?_)
    (fun n u hu hsm => ?_)
    (fun q hq _ _ => Erdos390SmoothU.tendsto_factorization_prod_smoothU
      (2 * Erdos390UpperMid.M_cut) hM_ge q hq (Erdos390UpperMid.C0 + ε) hc_pos t ht)
  · have hle := (Erdos390SmoothU.mem_smoothU.mp hu).2 p hp hdvd
    rwa [Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega : 0 < 2)] at hle
  · rw [Erdos390SmoothU.mem_smoothU]
    refine ⟨hu, fun p hp hdvd => ?_⟩
    rw [Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega : 0 < 2)]
    exact hsm p hp hdvd

/-- Asymptotic auxiliary thresholds for the 3-band sharp `e_42` profile bounds. -/
private lemma eventually_profile_thresholds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      let qlo := ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊
      4 * Erdos390UpperMid.M_cut ≤ qlo ∧
      qlo ≤ n / Y ∧
      2 * n + t n < qlo ^ 252 ∧
      2012000 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (t n : ℝ) := by
  intro t
  have h004 : ∀ᶠ n : ℕ in atTop,
      max ((4 * Erdos390UpperMid.M_cut : ℕ) : ℝ) 2 ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (4 : ℝ) / 1000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have h008 : ∀ᶠ n : ℕ in atTop,
      3 * (2 : ℝ) ^ (252 : ℕ) < (n : ℝ) ^ ((8 : ℝ) / 1000) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (8 : ℝ) / 1000)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hlog50 : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) < (155 / (1000 * 2012000) : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    filter_upwards [eventually_gt_atTop 1,
      (h0.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 155 / (1000 * 2012000)))] with n hn hlt
    have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    exact (div_lt_iff₀ hpos).mp hlt
  filter_upwards [eventually_stage_thresholds hε0 hε1, h004, h008, hlog50]
    with n hthr hq004 hq008 hlog_half
  rcases hthr with ⟨hn400, _, _, _, _, _, _, _, _, ht_le, ht_ge, _⟩
  set Y := Erdos390UpperMid.Y n
  set qlo := ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hqlo_4M : 4 * Erdos390UpperMid.M_cut ≤ qlo :=
    Nat.le_floor (le_trans (le_max_left _ _) hq004)
  have hY_pos : 0 < Y := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := Real.one_le_rpow hn1 (by norm_num)
    exact Nat.floor_pos.mpr h1
  have hqlo_le_nY : qlo ≤ n / Y := by
    rw [Nat.le_div_iff_mul_le hY_pos]
    have hq_le : (qlo : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hreal : ((qlo * Y : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (qlo : ℝ) * (Y : ℝ)
        _ ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) * (n : ℝ) ^ ((13 : ℝ) / 20) :=
            mul_le_mul hq_le hY_le (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (((4 : ℝ) / 1000) + ((13 : ℝ) / 20)) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hreal
  have h252 : 2 * n + t n < qlo ^ 252 := by
    have hq2 : (2 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 1000) := le_trans (le_max_right _ _) hq004
    have hq_half : (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000) ≤ (qlo : ℝ) := by
      have hq_gt : (n : ℝ) ^ ((4 : ℝ) / 1000) - 1 < (qlo : ℝ) :=
        Nat.sub_one_lt_floor ((n : ℝ) ^ ((4 : ℝ) / 1000))
      linarith
    have hpow_ge : ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) ^ (252 : ℕ) ≤ (qlo : ℝ) ^ (252 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hq_half 252
    have hpow_eq : ((1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 1000)) ^ (252 : ℕ) =
        ((1 / 2 : ℝ) ^ (252 : ℕ)) * ((n : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 1000)) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((4 : ℝ) / 1000)) 252,
        ← Real.rpow_mul hn_pos.le]
      congr 1
      have h1 : (n : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 1000) = (n : ℝ) ^ ((1 : ℝ) + (8 : ℝ) / 1000) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      rw [h1]
      congr 1
      norm_num
    have h3n_lt : (3 : ℝ) * (n : ℝ) < (qlo : ℝ) ^ (252 : ℕ) := by
      have h1 : (3 : ℝ) * (n : ℝ) =
          ((1 / 2 : ℝ) ^ (252 : ℕ)) * ((n : ℝ) * (3 * (2 : ℝ) ^ (252 : ℕ))) := by
        have h2 : ((1 / 2 : ℝ) ^ (252 : ℕ)) * (2 : ℝ) ^ (252 : ℕ) = 1 := by
          rw [← mul_pow]; norm_num
        linarith [show ((1 / 2 : ℝ) ^ (252 : ℕ)) * ((n : ℝ) * (3 * (2 : ℝ) ^ (252 : ℕ))) =
          3 * (n : ℝ) * (((1 / 2 : ℝ) ^ (252 : ℕ)) * (2 : ℝ) ^ (252 : ℕ)) by ring]
      have h2 : ((1 / 2 : ℝ) ^ (252 : ℕ)) * ((n : ℝ) * (3 * (2 : ℝ) ^ (252 : ℕ))) <
          ((1 / 2 : ℝ) ^ (252 : ℕ)) * ((n : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 1000)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq008 hn_pos) (by positivity)
      linarith
    have hreal : ((2 * n + t n : ℕ) : ℝ) < ((qlo ^ 252 : ℕ) : ℝ) := by
      have ht_le' : t n ≤ n := ht_le
      have hle3 : ((2 * n + t n : ℕ) : ℝ) ≤ (3 : ℝ) * (n : ℝ) := by
        exact_mod_cast (show 2 * n + t n ≤ 3 * n by omega)
      push_cast at hle3 ⊢
      linarith
    exact_mod_cast hreal
  have ht_half : 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (t n : ℝ) := by
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      have h2 := mul_le_mul_of_nonneg_left hlog_half.le
        (show (0 : ℝ) ≤ 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) by positivity)
      calc 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)
        _ ≤ 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) *
              ((155 / (1000 * 2012000) : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := h2
        _ = (155 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = (155 / 1000 : ℝ) * (n : ℝ) := by rw [hmul]
    linarith
  exact ⟨hqlo_4M, hqlo_le_nY, h252, ht_half⟩

/-- Helper: two-sided profile bounds on `v_p(choose (2n) n * ∏ smoothU)` for `p ∈ [n^0.004, Y]`. -/
private lemma rhs_factorization_profile_bounds {n t_n Y : ℕ}
    (hn2 : 2 ≤ n) (hY_Mcut : Y ≤ n / Erdos390UpperMid.M_cut) (ht_le : t_n ≤ n)
    (hqlo_4M : 4 * Erdos390UpperMid.M_cut ≤ ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊)
    (h252 : 2 * n + t_n < ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ^ 252)
    (ht_half : 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (t_n : ℝ)) :
    let RHS := Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u
    (∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ Y →
      (t_n : ℝ) / (p : ℝ) - 1 ≤ (RHS.factorization p : ℝ)) ∧
    (∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ Y →
      (RHS.factorization p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 2) := by
  intro RHS
  set U_n := Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut)
  set qlo := ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊
  have hMcut_ge : 1000 ≤ Erdos390UpperMid.M_cut := Erdos390UpperMid.M_cut_ge
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_U : (∏ u ∈ U_n, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  have hRHS_add : ∀ p, RHS.factorization p =
      (Nat.choose (2 * n) n).factorization p + (∏ u ∈ U_n, u).factorization p := fun p => by
    dsimp only [RHS]
    rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro p hp hp_lo hpY
    have hdiv_le : t_n / p ≤ RHS.factorization p := by
      have h1 : t_n / p ≤ (∏ u ∈ U_n, u).factorization p :=
        Erdos390ValuationBounds.factorization_prod_U_ge_div hp (by omega) (by omega) ht_le
      rw [hRHS_add p]; omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hdiv_gt : (t_n : ℝ) / (p : ℝ) - 1 < ((t_n / p : ℕ) : ℝ) := by
      have h1 : t_n < p * (t_n / p + 1) := by
        have := Nat.div_add_mod t_n p; have := Nat.mod_lt t_n hp.pos; nlinarith
      have h1R : (t_n : ℝ) < (p : ℝ) * (((t_n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      have h2 : (t_n : ℝ) / (p : ℝ) < ((t_n / p : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hp_pos).mpr (by linarith)
      linarith
    have hcast : ((t_n / p : ℕ) : ℝ) ≤ (RHS.factorization p : ℝ) := by exact_mod_cast hdiv_le
    linarith
  · intro p hp hp_lo _
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have htp_nn : 0 ≤ (t_n : ℝ) / (p : ℝ) := by positivity
    rw [hRHS_add p, Nat.cast_add]
    by_cases hsq : 2 * n + t_n < p ^ 2
    · have hch : (Nat.choose (2 * n) n).factorization p ≤ 1 :=
        Erdos390ValuationBounds.factorization_choose_le_one_of_sq_gt hp (by omega)
      have hU : (∏ u ∈ U_n, u).factorization p ≤ t_n / p + 1 :=
        Erdos390ValuationBounds.factorization_prod_U_le_of_sq_gt n t_n (2 * Erdos390UpperMid.M_cut) p hp hsq
      have hchR : ((Nat.choose (2 * n) n).factorization p : ℝ) ≤ 1 := by exact_mod_cast hch
      have hUR : ((∏ u ∈ U_n, u).factorization p : ℝ) ≤ ((t_n / p : ℕ) : ℝ) + 1 := by
        exact_mod_cast hU
      have hdivR : ((t_n / p : ℕ) : ℝ) ≤ (t_n : ℝ) / (p : ℝ) := Nat.cast_div_le
      linarith
    · have hp_sq : p ^ 2 ≤ 2 * n + t_n := by omega
      have hch_log : (Nat.choose (2 * n) n).factorization p ≤ 251 := by
        have h1 := Erdos390UpperGlue.factorization_choose_le_log n p hp
        have h2 : 2 * n < p ^ 252 :=
          lt_of_lt_of_le (by omega : 2 * n < qlo ^ 252) (Nat.pow_le_pow_left hp_lo 252)
        have h3 : Nat.log p (2 * n) < 252 := Nat.log_lt_of_lt_pow (by omega) h2
        omega
      have hU_log : Nat.log p (2 * n + t_n) ≤ 251 := by
        have h2 : 2 * n + t_n < p ^ 252 :=
          lt_of_lt_of_le h252 (Nat.pow_le_pow_left hp_lo 252)
        have h3 : Nat.log p (2 * n + t_n) < 252 := Nat.log_lt_of_lt_pow (by omega) h2
        omega
      have hU_geo := Erdos390ValuationBounds.factorization_prod_U_le_geo_real n t_n
        (2 * Erdos390UpperMid.M_cut) p hp
      have hp_ge2001 : (2001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2001 ≤ p by omega)
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hgeo_rat : (t_n : ℝ) / ((p : ℝ) - 1) ≤ (10005 / 10000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by
        have hmul : (t_n : ℝ) / ((p : ℝ) - 1) =
            ((p : ℝ) / ((p : ℝ) - 1)) * ((t_n : ℝ) / (p : ℝ)) := by
          field_simp [hp_pos.ne', hp1_pos.ne']
        rw [hmul]
        refine mul_le_mul_of_nonneg_right ?_ htp_nn
        rw [div_le_iff₀ hp1_pos]
        linarith
      have hp_le_2sqrt : (p : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsqR : (p : ℝ) ^ (2 : ℕ) ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
            exact_mod_cast (show p ^ 2 ≤ 3 * n by omega)
          have h2 : (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 4 * (n : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
            norm_num
          push_cast at h1
          linarith
        nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
      have h503 : (503 : ℝ) ≤ (5 / 10000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by
        have h1 : 1006000 * (p : ℝ) ≤ (t_n : ℝ) := by linarith
        have h2 : (1006000 : ℝ) ≤ (t_n : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
        linarith
      have hchR : ((Nat.choose (2 * n) n).factorization p : ℝ) ≤ 251 := by exact_mod_cast hch_log
      have hUlogR : (Nat.log p (2 * n + t_n) : ℝ) ≤ 251 := by exact_mod_cast hU_log
      linarith

/-- Helper: sharp 3-band profile bounds on Stage 4.2 demand `e_42` from `exists_T_mid_profile`. -/
private lemma stage42_profile_bounds {n t_n M Y loA hiB : ℕ}
    {T_mid T_41 R R3 : Finset ℕ}
    (hM_eq : M = 2 * Erdos390UpperMid.M_cut)
    (hn2 : 2 ≤ n) (hY_pos : 0 < Y) (hY_Mcut : Y ≤ n / Erdos390UpperMid.M_cut)
    (h4M_le_2nY : 4 * Erdos390UpperMid.M_cut ≤ 2 * (n / Y))
    (h2nY_le_Y : 2 * (n / Y) ≤ Y)
    (h2nY_lt : 2 * (n / Y) < loA)
    (hloA_le40 : loA ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊)
    (ht_le : t_n ≤ n)
    (ht_ge : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t_n : ℝ))
    (ht_div_Y : 1000 ≤ t_n / Y)
    (hqlo_4M : 4 * Erdos390UpperMid.M_cut ≤ ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊)
    (hqlo_le_nY : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ n / Y)
    (h252 : 2 * n + t_n < ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ^ 252)
    (ht_half : 2012000 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (t_n : ℝ))
    (hR_sub : R ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime)
    (hR3_sub : R3 ⊆ (Finset.Ioc ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊).filter Nat.Prime)
    (hTmid_b1 : ∀ q, q.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ q → q ≤ n / Y →
      (949 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
          ((t_n : ℝ) / (q : ℝ)) ≤
        ((∏ b ∈ T_mid, b).factorization q : ℝ) ∧
      ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤
        (1053 / 1000 : ℝ) * (Real.log (q : ℝ) / (Real.log (n : ℝ) - Real.log (q : ℝ))) *
          ((t_n : ℝ) / (q : ℝ)))
    (hTmid_b2 : ∀ q, q.Prime → n / Y < q → q ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ →
      ((∏ b ∈ T_mid, b).factorization q : ℝ) ≤ (60 / 100 : ℝ) * ((t_n : ℝ) / (q : ℝ)))
    (hTmid_b3 : ∀ q, q.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < q → q ≤ Y →
      (∏ b ∈ T_mid, b).factorization q = 0)
    (hT41_ge29 : ∀ p, p.Prime → 29 ≤ p →
      (∏ b ∈ T_41, b).factorization p ≤
        if loA < p ∧ p ≤ hiB then
          Nat.ceil ((139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) / 40
        else 0)
    (hmid_41_gad_le : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p +
        (if p ∈ R then 2 else if p ∈ R3 then 1 else 0) ≤
          (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization p) :
    let RHS := Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u
    let r_gad : ℕ → ℕ := fun p => if p ∈ R then 2 else if p ∈ R3 then 1 else 0
    let e_42 : ℕ → ℕ := fun p =>
      RHS.factorization p - (∏ b ∈ T_mid, b).factorization p -
        (∏ b ∈ T_41, b).factorization p - r_gad p
    (∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ n / Y →
      (1 - (1053 / 1000 : ℝ) * (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
          ((t_n : ℝ) / (p : ℝ)) - 2 ≤ (e_42 p : ℝ) ∧
      (e_42 p : ℝ) ≤
        ((1001 / 1000 : ℝ) - (949 / 1000 : ℝ) *
            (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
          ((t_n : ℝ) / (p : ℝ)) + 2) ∧
    (∀ p, p.Prime → n / Y < p → p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ →
      (37 / 100 : ℝ) * ((t_n : ℝ) / (p : ℝ)) - 2 ≤ (e_42 p : ℝ) ∧
      (e_42 p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 2) ∧
    (∀ p, p.Prime → ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < p → p ≤ Y →
      (974 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) - 2 ≤ (e_42 p : ℝ) ∧
      (e_42 p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 2) := by
  intro RHS r_gad e_42
  subst hM_eq
  set qlo := ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊
  have hMcut_ge : 1000 ≤ Erdos390UpperMid.M_cut := Erdos390UpperMid.M_cut_ge
  have ⟨hRHS_lb, hRHS_ub⟩ :=
    rhs_factorization_profile_bounds hn2 hY_Mcut ht_le hqlo_4M h252 ht_half
  have h121_le : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ ≤ 2 * (n / Y) := by
    apply Nat.floor_le_of_le
    have hdiv_lt : (n : ℝ) / (Y : ℝ) < ((n / Y : ℕ) : ℝ) + 1 := by
      have hY_posR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY_pos
      rw [div_lt_iff₀ hY_posR]
      have h1 : n < Y * (n / Y + 1) := by
        have := Nat.div_add_mod n Y; have := Nat.mod_lt n hY_pos; nlinarith
      have h1R : (n : ℝ) < (Y : ℝ) * (((n / Y : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hnY_ge : (2000 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := by exact_mod_cast (show 2000 ≤ n / Y by omega)
    push_cast
    linarith
  have hnY_le_121 : n / Y ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ := by
    apply Nat.le_floor
    have h1 : ((n / Y : ℕ) : ℝ) ≤ (n : ℝ) / (Y : ℝ) := Nat.cast_div_le
    have h2 : (0 : ℝ) ≤ (n : ℝ) / (Y : ℝ) := by positivity
    linarith
  have he42_eqR : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (e_42 p : ℝ) = (RHS.factorization p : ℝ) - ((∏ b ∈ T_mid, b).factorization p : ℝ) -
        ((∏ b ∈ T_41, b).factorization p : ℝ) - (r_gad p : ℝ) := by
    intro p hp hp29 hpY
    have hle : (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p + r_gad p ≤
        RHS.factorization p := hmid_41_gad_le p hp hp29 hpY
    have hnat : e_42 p + (∏ b ∈ T_mid, b).factorization p +
        (∏ b ∈ T_41, b).factorization p + r_gad p = RHS.factorization p := by
      dsimp only [e_42]; omega
    have hR : (e_42 p : ℝ) + ((∏ b ∈ T_mid, b).factorization p : ℝ) +
        ((∏ b ∈ T_41, b).factorization p : ℝ) + (r_gad p : ℝ) = (RHS.factorization p : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hbelow_loA : ∀ p, p.Prime → 29 ≤ p → p ≤ 2 * (n / Y) →
      (∏ b ∈ T_41, b).factorization p = 0 ∧ r_gad p = 0 := by
    intro p hp hp29 hp_le
    have hnot : ¬ (loA < p ∧ p ≤ hiB) := by omega
    have h41_0 : (∏ b ∈ T_41, b).factorization p = 0 := by
      have h := hT41_ge29 p hp hp29
      rw [ite_eq_right hnot] at h
      omega
    have hrgad_0 : r_gad p = 0 := by
      dsimp only [r_gad]
      have hnotR : p ∉ R := fun hr => by
        have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1
        omega
      have hnotR3 : p ∉ R3 := fun hr => by
        have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3_sub hr)).1
        omega
      simp [hnotR, hnotR3]
    exact ⟨h41_0, hrgad_0⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Band 1: `qlo ≤ p ≤ n / Y`
    intro p hp hp_lo hp_hi
    have hpY : p ≤ Y := by omega
    have hp29 : 29 ≤ p := by omega
    have ⟨h41_0, hrgad_0⟩ := hbelow_loA p hp hp29 (by omega)
    have heq := he42_eqR p hp hp29 hpY
    rw [h41_0, hrgad_0, Nat.cast_zero, sub_zero, sub_zero] at heq
    have ⟨hmid_lo, hmid_hi⟩ := hTmid_b1 p hp hp_lo hp_hi
    have hlb : (t_n : ℝ) / (p : ℝ) - 1 ≤ (RHS.factorization p : ℝ) := hRHS_lb p hp hp_lo hpY
    have hub : (RHS.factorization p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 2 :=
      hRHS_ub p hp hp_lo hpY
    constructor <;> linarith
  · -- Band 2: `n / Y < p ≤ ⌊(121 / 100) * (n / Y)⌋₊`
    intro p hp hp_lo hp_hi
    have hp_qlo : qlo ≤ p := by omega
    have hpY : p ≤ Y := by omega
    have hp29 : 29 ≤ p := by omega
    have ⟨h41_0, hrgad_0⟩ := hbelow_loA p hp hp29 (hp_hi.trans h121_le)
    have heq := he42_eqR p hp hp29 hpY
    rw [h41_0, hrgad_0, Nat.cast_zero, sub_zero, sub_zero] at heq
    have hmid_hi := hTmid_b2 p hp hp_lo hp_hi
    have hlb : (t_n : ℝ) / (p : ℝ) - 1 ≤ (RHS.factorization p : ℝ) := hRHS_lb p hp hp_qlo hpY
    have hub : (RHS.factorization p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 2 :=
      hRHS_ub p hp hp_qlo hpY
    have htp_nn : 0 ≤ (t_n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmid_nn : (0 : ℝ) ≤ ((∏ b ∈ T_mid, b).factorization p : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  · -- Band 3: `⌊(121 / 100) * (n / Y)⌋₊ < p ≤ Y`
    intro p hp hp_lo hpY
    have hp_qlo : qlo ≤ p := by omega
    have hp29 : 29 ≤ p := by omega
    have heq := he42_eqR p hp hp29 hpY
    have hmid0 := hTmid_b3 p hp hp_lo hpY
    rw [hmid0, Nat.cast_zero, sub_zero] at heq
    have hlb : (t_n : ℝ) / (p : ℝ) - 1 ≤ (RHS.factorization p : ℝ) := hRHS_lb p hp hp_qlo hpY
    have hub : (RHS.factorization p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 2 :=
      hRHS_ub p hp hp_qlo hpY
    have h41_le : ((∏ b ∈ T_41, b).factorization p : ℝ) ≤
        (139 / 6200 : ℝ) * ((t_n : ℝ) / (p : ℝ)) + 1 / 40 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h41_nat := hT41_ge29 p hp hp29
      by_cases hband : loA < p ∧ p ≤ hiB
      · rw [ite_eq_left hband] at h41_nat
        set x : ℝ := (139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hx_nn : 0 ≤ x := by positivity
        have h40_nat : 40 * (∏ b ∈ T_41, b).factorization p ≤ Nat.ceil x :=
          (Nat.mul_le_mul_left 40 h41_nat).trans (Nat.mul_div_le _ 40)
        have h40_R : (40 : ℝ) * ((∏ b ∈ T_41, b).factorization p : ℝ) ≤ (Nat.ceil x : ℝ) := by
          exact_mod_cast h40_nat
        have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
        have hx_le : x ≤ (139 / 155 : ℝ) * ((t_n : ℝ) / (p : ℝ)) := by
          have hdiv : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ) ≤ (t_n : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right ht_ge hp_pos.le
          have hrew : x = (139 / 155 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ)) := by
            dsimp only [x]; ring
          rw [hrew]; linarith
        linarith
      · rw [ite_eq_right hband] at h41_nat
        have h0 : (∏ b ∈ T_41, b).factorization p = 0 := by omega
        rw [h0, Nat.cast_zero]
        have htp_nn : 0 ≤ (t_n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
    have hrgad_le2 : (r_gad p : ℝ) ≤ 2 := by
      exact_mod_cast (show r_gad p ≤ 2 by dsimp only [r_gad]; split_ifs <;> omega)
    have h1000 : 1000 ≤ t_n / p := ht_div_Y.trans (Nat.div_le_div_left hpY hp.pos)
    have h1000R : (1000 : ℝ) ≤ (t_n : ℝ) / (p : ℝ) :=
      le_trans (by exact_mod_cast h1000 : (1000 : ℝ) ≤ ((t_n / p : ℕ) : ℝ)) Nat.cast_div_le
    have h41_nn : (0 : ℝ) ≤ ((∏ b ∈ T_41, b).factorization p : ℝ) := Nat.cast_nonneg _
    have hrgad_nn : (0 : ℝ) ≤ (r_gad p : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith

/-! ### Section 3a: Total Log-Weight Lower Bound for Stage 4.2 -/

/-- For `m > 0` and `m.primeFactors ⊆ P`, `log m = ∑ p ∈ P, v_p(m) * log p`. -/
private lemma log_nat_eq_sum_factorization {m : ℕ} (hm : 0 < m) {P : Finset ℕ}
    (hP : m.primeFactors ⊆ P) :
    Real.log (m : ℝ) = ∑ p ∈ P, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hcast : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    conv_lhs => rw [← hprod]
    push_cast
    rfl
  rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  have hterm : ∑ p ∈ m.primeFactors, Real.log ((p : ℝ) ^ m.factorization p) =
      ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) :=
    Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (m.factorization p)
  rw [hterm]
  refine Finset.sum_subset hP fun p _ hpnot => ?_
  have h0 : m.factorization p = 0 := by
    rw [← Nat.support_factorization] at hpnot
    exact Finsupp.notMem_support_iff.mp hpnot
  simp [h0]

/-- Step identity for `Chebyshev.theta` on natural numbers. -/
private lemma chebyshev_theta_succ (b : ℕ) :
    Chebyshev.theta ((b + 1 : ℕ) : ℝ) - Chebyshev.theta (b : ℝ) =
      if (b + 1).Prime then Real.log ((b + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 (b + 1) = insert (b + 1) (Finset.Icc 0 b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : b + 1 ∉ Finset.Icc 0 b := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
    ring
  · ring

/-- Exact summation-by-parts identity for `∑_{a < p ≤ b} log p / p`. -/
private lemma sum_log_div_prime_Ioc_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      Chebyshev.theta (b : ℝ) / (b : ℝ) - Chebyshev.theta (a : ℝ) / (a : ℝ) +
      ∑ k ∈ Finset.Ico a b, Chebyshev.theta (k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotIoc : m + 1 ∉ Finset.Ioc a m := by simp
    have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotIco : m ∉ Finset.Ico a m := by simp
    rw [hIoc, Finset.filter_insert, hIco, Finset.sum_insert hnotIco]
    have hstep := chebyshev_theta_succ m
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs with hp
    · rw [Finset.sum_insert (fun h => hnotIoc (Finset.mem_filter.mp h).1), ih]
      rw [ite_eq_left hp] at hstep
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hstep ⊢
      have hθ1 : Chebyshev.theta ((m : ℝ) + 1) = Chebyshev.theta (m : ℝ) + Real.log ((m : ℝ) + 1) := by
        linarith
      have hkey : Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) + Chebyshev.theta (m : ℝ) / (m : ℝ) =
          (Chebyshev.theta (m : ℝ) + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) +
            Chebyshev.theta (m : ℝ) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
        field_simp [hm_ne, show (m : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hθ1]; linarith
    · rw [ih]
      rw [ite_eq_right hp] at hstep
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hstep ⊢
      have hθ1 : Chebyshev.theta ((m : ℝ) + 1) = Chebyshev.theta (m : ℝ) := by linarith
      have hkey : Chebyshev.theta (m : ℝ) / (m : ℝ) =
          Chebyshev.theta (m : ℝ) / ((m : ℝ) + 1) +
            Chebyshev.theta (m : ℝ) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
        field_simp [hm_ne, show (m : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hθ1]; linarith

/-- Elementary upper bound `∑_{a < p ≤ b} log p / p ≤ C * (log b - log a + 1)` from `θ(k) ≤ C * k`. -/
private lemma sum_log_div_prime_Ioc_le {C : ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hθ : ∀ k ∈ Finset.Icc a b, Chebyshev.theta (k : ℝ) ≤ C * (k : ℝ)) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      C * (Real.log (b : ℝ) - Real.log (a : ℝ) + 1) := by
  rw [sum_log_div_prime_Ioc_eq ha hab]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθb : Chebyshev.theta (b : ℝ) / (b : ℝ) ≤ C := by
    rw [div_le_iff₀ hb_pos]
    exact hθ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  have hθa_nonneg : 0 ≤ Chebyshev.theta (a : ℝ) / (a : ℝ) := by
    refine div_nonneg ?_ ha_pos.le
    rw [Chebyshev.theta_eq_sum_Icc]
    refine Finset.sum_nonneg fun p hp => Real.log_nonneg ?_
    exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
  have hsum_le :
      ∑ k ∈ Finset.Ico a b, Chebyshev.theta (k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
        C * (Real.log (b : ℝ) - Real.log (a : ℝ)) := by
    have htele : ∑ k ∈ Finset.Ico a b, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) =
        Real.log (b : ℝ) - Real.log (a : ℝ) := by
      clear hθ hb_pos hθb
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        push_cast
        ring
    rw [← htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hdiff_nonneg : 0 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hk_pos (by linarith)
    have hθk : Chebyshev.theta (k : ℝ) ≤ C * (k : ℝ) :=
      hθ k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)
    have hstep1 : Chebyshev.theta (k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
        C * (1 / ((k : ℝ) + 1)) := by
      calc Chebyshev.theta (k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))
        _ ≤ (C * (k : ℝ)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hθk hdiff_nonneg
        _ = C * (1 / ((k : ℝ) + 1)) := by field_simp [hk_pos.ne', hk1_pos.ne']; ring
    have hlog_step : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
      have hrew : -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      rw [hrew] at hexp
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
      linarith
    have hC_nonneg : 0 ≤ C := by
      have h0 : 0 ≤ Chebyshev.theta (a : ℝ) := by
        rw [Chebyshev.theta_eq_sum_Icc]
        exact Finset.sum_nonneg fun p hp =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      have ha_le := hθ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
      nlinarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hlog_step hC_nonneg)
  linarith

/-- Elementary upper bound `∑_{a < p ≤ b} 1 / p ≤ C * (log b - log a + 1) / log a`. -/
private lemma sum_inv_prime_Ioc_le {C : ℝ} {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hθ : ∀ k ∈ Finset.Icc a b, Chebyshev.theta (k : ℝ) ≤ C * (k : ℝ)) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      C * (Real.log (b : ℝ) - Real.log (a : ℝ) + 1) / Real.log (a : ℝ) := by
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  rw [le_div_iff₀ hloga_pos, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (sum_log_div_prime_Ioc_le (by omega) hab hθ)
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log ha_pos (by exact_mod_cast hp.1.1.le)
  calc Real.log (a : ℝ) * (1 / (p : ℝ)) = Real.log (a : ℝ) / (p : ℝ) := by ring
    _ ≤ Real.log (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hlog_le hp_pos.le

/-- Asymptotic limit `log ⌊n ^ α⌋₊ / log n → α` for `α > 0`. -/
private lemma tendsto_log_floor_rpow_div_log {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ)) atTop (𝓝 α) := by
  have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hlog_inv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlo : Tendsto (fun n : ℕ => α - Real.log 2 * (Real.log (n : ℝ))⁻¹) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog_inv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1, hrpow.eventually (eventually_ge_atTop (2 : ℝ))] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hfl_ge : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor ((n : ℝ) ^ α); linarith
    have hlog_ge : Real.log ((1 / 2 : ℝ) * (n : ℝ) ^ α) ≤ Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) :=
      Real.log_le_log (by positivity) hfl_ge
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos α).ne',
      Real.log_rpow hn_pos α, one_div, Real.log_inv] at hlog_ge
    rw [le_div_iff₀ hlog_pos]
    have hrew : (α - Real.log 2 * (Real.log (n : ℝ))⁻¹) * Real.log (n : ℝ) =
        α * Real.log (n : ℝ) - Real.log 2 := by
      field_simp [hlog_pos.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 1, hrpow.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hfl_pos : (0 : ℝ) < (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hge
    have hlog_le : Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ Real.log ((n : ℝ) ^ α) :=
      Real.log_le_log hfl_pos (Nat.floor_le (by positivity))
    rw [Real.log_rpow hn_pos α] at hlog_le
    exact (div_le_iff₀ hlog_pos).mpr hlog_le

/-- Generic asymptotic piece bound on `(⌊n ^ α⌋₊, ⌊n ^ β⌋₊]`. -/
private lemma eventually_piece_ratio_bound {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : (1 - α) * ((1005 / 1000 : ℝ) * (β - α) / α) < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.log ((2 * (n : ℝ)) / (⌊(n : ℝ) ^ α⌋₊ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (⌊(n : ℝ) ^ β⌋₊ : ℝ) - Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) /
          Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ)) ≤
      c * Real.log (n : ℝ) := by
  have hA := tendsto_log_floor_rpow_div_log hα
  have hB := tendsto_log_floor_rpow_div_log hβ
  have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hnum1 : Tendsto (fun n : ℕ => Real.log 2 * (Real.log (n : ℝ))⁻¹ + 1 -
      Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (1 - α)) := by
    have h1 := (((tendsto_const_nhds (x := Real.log 2)).mul hinv).add
      (tendsto_const_nhds (x := (1 : ℝ)))).sub hA
    convert h1 using 2
    ring
  have hnum2 : Tendsto (fun n : ℕ => (1005 / 1000 : ℝ) *
      (Real.log (⌊(n : ℝ) ^ β⌋₊ : ℝ) / Real.log (n : ℝ) -
        Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹) /
      (Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((1005 / 1000 : ℝ) * (β - α) / α)) := by
    have h1 := ((hB.sub hA).add hinv)
    have h2 := ((tendsto_const_nhds (x := (1005 / 1000 : ℝ))).mul h1).div hA hα.ne'
    convert h2 using 2
    ring
  have hprod := hnum1.mul hnum2
  have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hrpow.eventually (eventually_ge_atTop (2 : ℝ)),
    hprod.eventually (gt_mem_nhds hc)] with n hn hge hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hfl_ge2 : (2 : ℝ) ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hge
  have hfl_pos : (0 : ℝ) < (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by linarith
  have hlogA_ne : Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by linarith)).ne'
  have hrew1 : Real.log ((2 * (n : ℝ)) / (⌊(n : ℝ) ^ α⌋₊ : ℝ)) =
      (Real.log 2 * (Real.log (n : ℝ))⁻¹ + 1 -
        Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
    rw [Real.log_div (by positivity) hfl_pos.ne', Real.log_mul (by norm_num) hn_pos.ne']
    field_simp [hlog_pos.ne']
  have hrew2 : (1005 / 1000 : ℝ) *
      (Real.log (⌊(n : ℝ) ^ β⌋₊ : ℝ) - Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) /
        Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) =
      (1005 / 1000 : ℝ) *
        (Real.log (⌊(n : ℝ) ^ β⌋₊ : ℝ) / Real.log (n : ℝ) -
          Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹) /
        (Real.log (⌊(n : ℝ) ^ α⌋₊ : ℝ) / Real.log (n : ℝ)) := by
    field_simp [hlog_pos.ne', hlogA_ne]
  rw [hrew1, hrew2]
  have hmul := mul_le_mul_of_nonneg_right hlt.le hlog_pos.le
  linarith

/-- Pointwise upper bound on the `P9` log-weight of `∏ u ∈ U_n, u`. -/
private lemma p9_weight_prod_U_le {n t_n M : ℕ}
    (hn400 : 400 ≤ n) (ht_le : t_n ≤ n)
    (hlog_ge100k : (100000 : ℝ) ≤ Real.log (n : ℝ))
    (hlog_le_t : 4 * Real.log (n : ℝ) ≤ (t_n : ℝ)) :
    ∑ q ∈ Erdos390UpperFlow.P9,
      ((∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t_n : ℝ) := by linarith
  have hlog3n : (Nat.log 2 (2 * n + t_n) + 1 : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * n + t_n)) ≤ (3 * n : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (2 * n + t_n) ≤ 2 * n + t_n :=
        Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 * n + t_n ≤ 3 * n := by omega
      exact_mod_cast h1.trans h2
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by norm_num) hn_pos.ne'] at hlog
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hlog3_le : Real.log 3 ≤ 2 := by
      have h := Real.exp_one_gt_d9
      have h2 : (3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have h3 := Real.log_le_log (by norm_num) h2
      rw [Real.log_exp] at h3; linarith
    have hmul : (1 / 2 : ℝ) * (Nat.log 2 (2 * n + t_n) : ℝ) ≤
        (Nat.log 2 (2 * n + t_n) : ℝ) * Real.log 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
    linarith
  have hterm : ∀ q ∈ Erdos390UpperFlow.P9,
      ((∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q : ℝ) * Real.log (q : ℝ) ≤
        4 * ((t_n : ℝ) + 4 * Real.log (n : ℝ)) := by
    intro q hq
    have hspec := Erdos390UpperFlow.P9_spec q hq
    have hgeo := Erdos390ValuationBounds.factorization_prod_U_le_geo_real n t_n M q hspec.1
    have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hspec.2.1
      linarith
    have hdiv_le : (t_n : ℝ) / ((q : ℝ) - 1) ≤ (t_n : ℝ) := div_le_self ht_pos.le hq1
    have hlogq_le_nat : Nat.log q (2 * n + t_n) ≤ Nat.log 2 (2 * n + t_n) :=
      Nat.log_anti_left (by omega) hspec.2.1
    have hlogq_leR : (Nat.log q (2 * n + t_n) + 1 : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      have : (Nat.log q (2 * n + t_n) : ℝ) ≤ (Nat.log 2 (2 * n + t_n) : ℝ) := by
        exact_mod_cast hlogq_le_nat
      linarith
    have hlogq_le4 : Real.log (q : ℝ) ≤ 4 := by
      have hq23 : (q : ℝ) ≤ 23 := by exact_mod_cast hspec.2.2
      have h23 : (23 : ℝ) ≤ Real.exp 4 := by
        have h := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have h2_ge : (7 : ℝ) ≤ Real.exp 2 := by nlinarith
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have hle := Real.log_le_log (Nat.cast_pos.mpr hspec.1.pos) (hq23.trans h23)
      rw [Real.log_exp] at hle; exact hle
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hspec.1.one_le)
    have hfac_le : ((∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q : ℝ) ≤
        (t_n : ℝ) + 4 * Real.log (n : ℝ) := by linarith
    calc ((∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q : ℝ) * Real.log (q : ℝ)
      _ ≤ ((t_n : ℝ) + 4 * Real.log (n : ℝ)) * 4 :=
          mul_le_mul hfac_le hlogq_le4 hlogq_nn (by positivity)
      _ = 4 * ((t_n : ℝ) + 4 * Real.log (n : ℝ)) := by ring
  have hsum_le : ∑ q ∈ Erdos390UpperFlow.P9,
      ((∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q : ℝ) * Real.log (q : ℝ) ≤
        36 * ((t_n : ℝ) + 4 * Real.log (n : ℝ)) := by
    have hcard : Erdos390UpperFlow.P9.card = 9 := by decide
    calc ∑ q ∈ Erdos390UpperFlow.P9,
          ((∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q : ℝ) * Real.log (q : ℝ)
      _ ≤ ∑ _q ∈ Erdos390UpperFlow.P9, (4 * ((t_n : ℝ) + 4 * Real.log (n : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = 36 * ((t_n : ℝ) + 4 * Real.log (n : ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have h72 : 36 * ((t_n : ℝ) + 4 * Real.log (n : ℝ)) ≤ 72 * (t_n : ℝ) := by linarith
  have h200 : 72 * (t_n : ℝ) ≤ (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ge100k (show (0 : ℝ) ≤ (2 / 1000 : ℝ) * (t_n : ℝ) by positivity)
    linarith
  linarith

/-- Part 1 of asymptotic inequalities for the `(45 / 100) * t * log n` total log-weight lower bound. -/
private lemma eventually_log_weight_bounds_part1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    let M := 2 * Erdos390UpperMid.M_cut
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U : ℕ → Finset ℕ := fun n => Erdos390SmoothU.smoothU n (t n) M
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      let Z₁ := ⌊(n : ℝ) ^ (72 / 100 : ℝ)⌋₊
      let Z₂ := ⌊(n : ℝ) ^ (80 / 100 : ℝ)⌋₊
      let Z₃ := ⌊(n : ℝ) ^ (90 / 100 : ℝ)⌋₊
      let B := n / Erdos390UpperMid.M_cut
      (29 ≤ Y ∧ Y ≤ Z₁ ∧ Z₁ ≤ Z₂ ∧ Z₂ ≤ Z₃ ∧ Z₃ ≤ B ∧ B ≤ n / 14) ∧
      (∀ k ∈ Finset.Icc Y (n / 14), Chebyshev.theta (k : ℝ) ≤ (1005 / 1000 : ℝ) * (k : ℝ)) ∧
      ((995 / 1000 : ℝ) * (t n : ℝ) ≤ ((U n).card : ℝ)) ∧
      (∑ q ∈ Erdos390UpperFlow.P9,
        ((∏ u ∈ U n, u).factorization q : ℝ) * Real.log (q : ℝ) ≤
          (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) ∧
      (2 * n + t n < Y ^ 2) ∧
      ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Y : ℝ) + 1) ≤
        (353 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Chebyshev.theta (B : ℝ) ≤ (7 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) := by
  intro M t U
  have hC0_gt : (1551 / 10000 : ℝ) < Erdos390UpperMid.C0 := by unfold Erdos390UpperMid.C0; norm_num
  have hC0_pos : 0 < Erdos390UpperMid.C0 + ε := by linarith
  have hM1 : 1 ≤ M := by have := Erdos390UpperMid.M_cut_ge; omega
  have ht_lim := Erdos390UpperGlue.tendsto_floor_mul_div_n_div_log (Erdos390UpperMid.C0 + ε) hC0_pos
  have hU_lim := Erdos390SmoothU.tendsto_card_smoothU M hM1 (Erdos390UpperMid.C0 + ε) t ht_lim
  have hU_ratio : Tendsto (fun n : ℕ => ((U n).card : ℝ) / (t n : ℝ)) atTop (𝓝 1) := by
    have hdiv := hU_lim.div ht_lim hC0_pos.ne'
    rw [div_self hC0_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have hden_ne : (n : ℝ) / Real.log (n : ℝ) ≠ 0 :=
      (div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn))).ne'
    simp only [Pi.div_apply, U, t]
    field_simp [hden_ne, hlog_ne]
  have hθ_lim : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hx => hx.ne')).mp
      Erdos390PNT.chebyshev_theta_isEquivalent
  obtain ⟨Kθ, hKθ⟩ := eventually_atTop.mp
    (hθ_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 1005 / 1000)))
  have hY_atTop : Tendsto (fun n : ℕ => Erdos390UpperMid.Y n) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp
      tendsto_natCast_atTop_atTop)
  have h10_ge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10 / 100)).comp
    tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) (10 : ℝ)))
  have h30_ge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 30 / 100)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (20 : ℝ))
  have hlog_ge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (100000 : ℝ))
  have hlog2_div_n := (tendsto_log_pow_div_rpow 2 (s := (55 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))
  have hlogY_lim := tendsto_log_floor_rpow_div_log (α := (13 / 20 : ℝ)) (by norm_num)
  have hinv_log : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h353_lim : Tendsto (fun n : ℕ => (1005 / 1000 : ℝ) *
      (1 - Real.log (Erdos390UpperMid.Y n : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹))
      atTop (𝓝 ((1005 / 1000 : ℝ) * (1 - 13 / 20))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlogY_lim).add hinv_log
    have h2 := (tendsto_const_nhds (x := (1005 / 1000 : ℝ))).mul h1
    convert h2 using 1
    · funext n; simp [Erdos390UpperMid.Y]
    · congr 1; ring
  filter_upwards [
    eventually_stage_thresholds hε0 hε1,
    hY_atTop.eventually (eventually_ge_atTop (max 29 (Nat.ceil Kθ + 1))),
    hU_ratio.eventually (lt_mem_nhds (by norm_num : (995 / 1000 : ℝ) < 1)),
    h10_ge, h30_ge, hlog_ge, hlog2_div_n,
    h353_lim.eventually (gt_mem_nhds (by norm_num : (1005 / 1000 : ℝ) * (1 - 13 / 20) < 353 / 1000))]
    with n hthr hY_big hU_ge h10 h30 hlog_big hlog2 h353
  simp only [Function.comp_apply] at h10 h30 hlog_big
  rcases hthr with ⟨hn400, _, _, _, _, _, _, _, _, ht_le, ht_ge, _⟩
  intro Y Z₁ Z₂ Z₃ B
  have ht_le' : t n ≤ n := ht_le
  have ht_ge' : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) := ht_ge
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hMcut_ge : 1000 ≤ Erdos390UpperMid.M_cut := Erdos390UpperMid.M_cut_ge
  have hY2 : 29 ≤ Y := le_trans (le_max_left _ _) hY_big
  have hYZ1 : Y ≤ Z₁ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hZ1Z2 : Z₁ ≤ Z₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hZ2Z3 : Z₂ ≤ Z₃ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hZ3B : Z₃ ≤ B := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Erdos390UpperMid.M_cut)]
    have hmul : (n : ℝ) ^ (90 / 100 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hZ3_le : (Z₃ : ℝ) ≤ (n : ℝ) ^ (90 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hM_le : (Erdos390UpperMid.M_cut : ℝ) ≤ (n : ℝ) ^ (10 / 100 : ℝ) := by
      have := le_trans (le_max_left _ _) h10; push_cast at this; linarith
    have hreal : ((Z₃ * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (Z₃ : ℝ) * (Erdos390UpperMid.M_cut : ℝ)
        _ ≤ (n : ℝ) ^ (90 / 100 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ) :=
            mul_le_mul hZ3_le hM_le (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) := hmul
    exact_mod_cast hreal
  have hB14 : B ≤ n / 14 := Nat.div_le_div_left (by omega) (by omega)
  have hθ_bd : ∀ k ∈ Finset.Icc Y (n / 14), Chebyshev.theta (k : ℝ) ≤ (1005 / 1000 : ℝ) * (k : ℝ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_ge : Kθ ≤ (k : ℝ) := by
      have h1 : Nat.ceil Kθ + 1 ≤ Y := le_trans (le_max_right _ _) hY_big
      have h2 : Kθ ≤ (Nat.ceil Kθ : ℝ) := Nat.le_ceil Kθ
      have h3 : ((Nat.ceil Kθ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil Kθ ≤ k)
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_iff₀ hk_pos).mp (hKθ (k : ℝ) hk_ge)).le
  have ht_pos : (0 : ℝ) < (t n : ℝ) := by
    have : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    linarith
  have hU_card : (995 / 1000 : ℝ) * (t n : ℝ) ≤ ((U n).card : ℝ) :=
    ((lt_div_iff₀ ht_pos).mp hU_ge).le
  have hlog_le_t : 4 * Real.log (n : ℝ) ≤ (t n : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ 2 < (1 / 100000 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlog2
    have h2 : (n : ℝ) ^ (55 / 100 : ℝ) ≤ (n : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (55 / 100 : ℝ) ≤ 1)
      simpa using this
    have h3 : (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) ≤ (1 / 100000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    have h4 : (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) = Real.log (n : ℝ) := by
      field_simp [hlog_pos.ne']
    linarith
  have hP9_wt := p9_weight_prod_U_le (M := M) hn400 ht_le' hlog_big hlog_le_t
  have hYsq : 2 * n + t n < Y ^ 2 := by
    have hY_half : (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) ≤ (Y : ℝ) := by
      have h65_ge : (2 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) := by
        have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (30 / 100 : ℝ) := by linarith
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ (13 / 20 : ℝ))
      dsimp only [Y, Erdos390UpperMid.Y]
      linarith
    have hsq_eq : (n : ℝ) ^ (13 / 20 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) =
        (n : ℝ) * (n : ℝ) ^ (30 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos, show (13 / 20 : ℝ) + 13 / 20 = 1 + 30 / 100 by norm_num,
        Real.rpow_add hn_pos, Real.rpow_one]
    have hreal : ((2 * n + t n : ℕ) : ℝ) < ((Y ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h3n : (2 : ℝ) * (n : ℝ) + (t n : ℝ) ≤ 3 * (n : ℝ) := by
        have htR : (t n : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le'
        linarith
      have hsq_ge : (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (30 / 100 : ℝ)) ≤ (Y : ℝ) ^ 2 := by
        rw [← hsq_eq, sq]
        have := mul_le_mul hY_half hY_half (by positivity) (Nat.cast_nonneg Y)
        linarith
      have h20n : 20 * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (30 / 100 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right h30 hn_pos.le
        linarith
      linarith
    exact_mod_cast hreal
  have h353_bd : (1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Y : ℝ) + 1) ≤
      (353 / 1000 : ℝ) * Real.log (n : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_le : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n Erdos390UpperMid.M_cut
    have hlogB_le : Real.log (B : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hB_pos hB_le
    have h1 := mul_le_mul_of_nonneg_right h353.le hlog_pos.le
    have hrew : (1005 / 1000 : ℝ) *
        (1 - Real.log (Y : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹) * Real.log (n : ℝ) =
        (1005 / 1000 : ℝ) * (Real.log (n : ℝ) - Real.log (Y : ℝ) + 1) := by
      field_simp [hlog_pos.ne']
    rw [hrew] at h1
    linarith
  have hθB_bd : Chebyshev.theta (B : ℝ) ≤ (7 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    have h1 := hθ_bd B (Finset.mem_Icc.mpr ⟨by omega, hB14⟩)
    have hB_le : (B : ℝ) ≤ (n : ℝ) / 1000 := by
      have hmul : B * 1000 ≤ n := by
        have hdm := Nat.div_mul_le_self n Erdos390UpperMid.M_cut
        exact (Nat.mul_le_mul_left B hMcut_ge).trans hdm
      have hmulR : (B : ℝ) * 1000 ≤ (n : ℝ) := by exact_mod_cast hmul
      linarith
    have htL : (155 / 1000 : ℝ) * (n : ℝ) ≤ (t n : ℝ) * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right ht_ge' hlog_pos.le
      have hrew : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
          (155 / 1000 : ℝ) * (n : ℝ) := by field_simp [hlog_pos.ne']
      linarith
    linarith
  exact ⟨⟨hY2, hYZ1, hZ1Z2, hZ2Z3, hZ3B, hB14⟩, hθ_bd, hU_card, hP9_wt, hYsq, h353_bd, hθB_bd⟩

/-- Part 2a of asymptotic inequalities: piecewise ratio bounds `P1..P4`. -/
private lemma eventually_log_weight_bounds_part2a {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      let Z₁ := ⌊(n : ℝ) ^ (72 / 100 : ℝ)⌋₊
      let Z₂ := ⌊(n : ℝ) ^ (80 / 100 : ℝ)⌋₊
      let Z₃ := ⌊(n : ℝ) ^ (90 / 100 : ℝ)⌋₊
      let B := n / Erdos390UpperMid.M_cut
      (Real.log ((2 * (n : ℝ)) / (Y : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (Z₁ : ℝ) - Real.log (Y : ℝ) + 1) / Real.log (Y : ℝ)) ≤
          (39 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Z₁ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (Z₂ : ℝ) - Real.log (Z₁ : ℝ) + 1) / Real.log (Z₁ : ℝ)) ≤
          (33 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Z₂ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (Z₃ : ℝ) - Real.log (Z₂ : ℝ) + 1) / Real.log (Z₂ : ℝ)) ≤
          (26 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Z₃ : ℝ) + 1) / Real.log (Z₃ : ℝ)) ≤
          (12 / 1000 : ℝ) * Real.log (n : ℝ)) := by
  have hp1 := eventually_piece_ratio_bound (α := 13 / 20) (β := 72 / 100) (c := 39 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hp2 := eventually_piece_ratio_bound (α := 72 / 100) (β := 80 / 100) (c := 33 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hp3 := eventually_piece_ratio_bound (α := 80 / 100) (β := 90 / 100) (c := 26 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hp4 := eventually_piece_ratio_bound (α := 90 / 100) (β := 1) (c := 12 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_log_weight_bounds_part1 hε0 hε1, hp1, hp2, hp3, hp4]
    with n hpt1 hP1 hP2 hP3 hP4
  rcases hpt1 with ⟨⟨hY2, hYZ1, hZ1Z2, hZ2Z3, hZ3B, _⟩, _, _, _, _, _, _⟩
  intro Y Z₁ Z₂ Z₃ B
  have hP4_bd : Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Z₃ : ℝ) + 1) / Real.log (Z₃ : ℝ)) ≤
        (12 / 1000 : ℝ) * Real.log (n : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_le : (B : ℝ) ≤ (⌊(n : ℝ) ^ (1 : ℝ)⌋₊ : ℝ) := by
      rw [Real.rpow_one, Nat.floor_natCast]
      exact_mod_cast Nat.div_le_self n Erdos390UpperMid.M_cut
    have hlogB : Real.log (B : ℝ) ≤ Real.log (⌊(n : ℝ) ^ (1 : ℝ)⌋₊ : ℝ) :=
      Real.log_le_log hB_pos hB_le
    have hlogZ3_pos : 0 < Real.log (Z₃ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z₃ by omega))
    have hlog2nZ3_nn : 0 ≤ Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (Nat.cast_pos.mpr (by omega))]
      have : (Z₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hZ3B.trans (Nat.div_le_self n _))
      linarith
    have hle : (1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Z₃ : ℝ) + 1) / Real.log (Z₃ : ℝ) ≤
        (1005 / 1000 : ℝ) * (Real.log (⌊(n : ℝ) ^ (1 : ℝ)⌋₊ : ℝ) - Real.log (Z₃ : ℝ) + 1) /
          Real.log (Z₃ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlogZ3_pos.le
    exact (mul_le_mul_of_nonneg_left hle hlog2nZ3_nn).trans hP4
  exact ⟨hP1, hP2, hP3, hP4_bd⟩

/-- Part 2b of asymptotic inequalities: `log(2n/Y)`, `π(n/14) * log(2 M_cut)`, `log(2n)`, and `r_gad`. -/
private lemma eventually_log_weight_bounds_part2b {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      (Real.log ((2 * (n : ℝ)) / (Y : ℝ)) ≤ (6 / 10 : ℝ) * Real.log (Y : ℝ)) ∧
      ((Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤
        (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log (2 * (n : ℝ)) ≤ (101 / 100 : ℝ) * Real.log (n : ℝ)) ∧
      (((2 * ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ : ℕ) : ℝ) *
        Real.log (n : ℝ) ≤ (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) := by
  intro t
  have hlog_ge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max (100000 : ℝ)
      (100000 * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ))))
  have hlog2_div_n := (tendsto_log_pow_div_rpow 2 (s := (55 / 100 : ℝ)) (by norm_num)).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))
  have hlogY_lim := tendsto_log_floor_rpow_div_log (α := (13 / 20 : ℝ)) (by norm_num)
  have hpi14_lim := Erdos390SmoothU.tendsto_primeCounting_nat_div 14 (by omega)
  filter_upwards [
    eventually_stage_thresholds hε0 hε1,
    hlog_ge, hlog2_div_n,
    hlogY_lim.eventually (lt_mem_nhds (by norm_num : (64 / 100 : ℝ) < 13 / 20)),
    hpi14_lim.eventually (gt_mem_nhds (by norm_num : (1 / 14 : ℝ) < 1 / 10))]
    with n hthr hlog_big hlog2 hlogY_lo hpi14
  simp only [Function.comp_apply] at hlog_big
  rcases hthr with ⟨hn400, _, _, _, _, _, _, h40_29, h50_Y, _, ht_ge, _⟩
  intro Y
  have ht_ge' : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t n : ℝ) := ht_ge
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge100k : (100000 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hMcut_ge : 1000 ≤ Erdos390UpperMid.M_cut := Erdos390UpperMid.M_cut_ge
  have h40_50 : ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hY29 : 29 ≤ Y := h40_29.trans (h40_50.trans h50_Y)
  have htL : (155 / 1000 : ℝ) * (n : ℝ) ≤ (t n : ℝ) * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right ht_ge' hlog_pos.le
    have hrew : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        (155 / 1000 : ℝ) * (n : ℝ) := by field_simp [hlog_pos.ne']
    linarith
  have hlog2nY_le : Real.log ((2 * (n : ℝ)) / (Y : ℝ)) ≤ (6 / 10 : ℝ) * Real.log (Y : ℝ) := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div (by positivity) hY_pos.ne', Real.log_mul (by norm_num) hn_pos.ne']
    have h1 : (64 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Y : ℝ) :=
      ((lt_div_iff₀ hlog_pos).mp hlogY_lo).le
    have hlog2_le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hpi14_bd : (Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤
      (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    have hden_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have hpi_le : (Nat.primeCounting (n / 14) : ℝ) ≤ (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) :=
      ((div_lt_iff₀ hden_pos).mp hpi14).le
    have hlogM_le : 100000 * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) hlog_big
    have hlogM_nn : 0 ≤ Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * Erdos390UpperMid.M_cut by omega))
    have hstep1 : (Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤
        (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / 100000) :=
      mul_le_mul hpi_le (by linarith) hlogM_nn (by positivity)
    have hrew : (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / 100000) =
        (1 / 1000000 : ℝ) * (n : ℝ) := by field_simp [hlog_pos.ne']; ring
    linarith
  have hlog2n_bd : Real.log (2 * (n : ℝ)) ≤ (101 / 100 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    have hlog2_le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hrgad_bd :
      ((2 * ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ : ℕ) : ℝ) *
        Real.log (n : ℝ) ≤ (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    have h45 : (⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
      Nat.floor_le (by positivity)
    have h43 : (⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (45 / 100 : ℝ) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hlog_lt : Real.log (n : ℝ) < (1 / 100000 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ 2 < (1 / 100000 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlog2
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left hlog_pos.le (by linarith)
      linarith
    have hmul : (n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 : 3 * (n : ℝ) ^ (45 / 100 : ℝ) * Real.log (n : ℝ) ≤ (3 / 100000 : ℝ) * (n : ℝ) := by
      calc 3 * (n : ℝ) ^ (45 / 100 : ℝ) * Real.log (n : ℝ)
        _ ≤ 3 * (n : ℝ) ^ (45 / 100 : ℝ) * ((1 / 100000 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_lt.le (by positivity)
        _ = (3 / 100000 : ℝ) * ((n : ℝ) ^ (45 / 100 : ℝ) * (n : ℝ) ^ (55 / 100 : ℝ)) := by ring
        _ = (3 / 100000 : ℝ) * (n : ℝ) := by rw [hmul]
    have hcast : ((2 * ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤
        3 * (n : ℝ) ^ (45 / 100 : ℝ) := by push_cast; linarith
    have hstep := mul_le_mul_of_nonneg_right hcast hlog_pos.le
    linarith
  exact ⟨hlog2nY_le, hpi14_bd, hlog2n_bd, hrgad_bd⟩

/-- All asymptotic inequalities needed for the `(45 / 100) * t * log n` total log-weight lower bound. -/
private lemma eventually_log_weight_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    let M := 2 * Erdos390UpperMid.M_cut
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U : ℕ → Finset ℕ := fun n => Erdos390SmoothU.smoothU n (t n) M
    ∀ᶠ n : ℕ in atTop,
      let Y := Erdos390UpperMid.Y n
      let Z₁ := ⌊(n : ℝ) ^ (72 / 100 : ℝ)⌋₊
      let Z₂ := ⌊(n : ℝ) ^ (80 / 100 : ℝ)⌋₊
      let Z₃ := ⌊(n : ℝ) ^ (90 / 100 : ℝ)⌋₊
      let B := n / Erdos390UpperMid.M_cut
      (29 ≤ Y ∧ Y ≤ Z₁ ∧ Z₁ ≤ Z₂ ∧ Z₂ ≤ Z₃ ∧ Z₃ ≤ B ∧ B ≤ n / 14) ∧
      (∀ k ∈ Finset.Icc Y (n / 14), Chebyshev.theta (k : ℝ) ≤ (1005 / 1000 : ℝ) * (k : ℝ)) ∧
      ((995 / 1000 : ℝ) * (t n : ℝ) ≤ ((U n).card : ℝ)) ∧
      (∑ q ∈ Erdos390UpperFlow.P9,
        ((∏ u ∈ U n, u).factorization q : ℝ) * Real.log (q : ℝ) ≤
          (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) ∧
      (2 * n + t n < Y ^ 2) ∧
      ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Y : ℝ) + 1) ≤
        (353 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Chebyshev.theta (B : ℝ) ≤ (7 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Y : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (Z₁ : ℝ) - Real.log (Y : ℝ) + 1) / Real.log (Y : ℝ)) ≤
          (39 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Z₁ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (Z₂ : ℝ) - Real.log (Z₁ : ℝ) + 1) / Real.log (Z₁ : ℝ)) ≤
          (33 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Z₂ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (Z₃ : ℝ) - Real.log (Z₂ : ℝ) + 1) / Real.log (Z₂ : ℝ)) ≤
          (26 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Z₃ : ℝ) + 1) / Real.log (Z₃ : ℝ)) ≤
          (12 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log ((2 * (n : ℝ)) / (Y : ℝ)) ≤ (6 / 10 : ℝ) * Real.log (Y : ℝ)) ∧
      ((Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤
        (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) ∧
      (Real.log (2 * (n : ℝ)) ≤ (101 / 100 : ℝ) * Real.log (n : ℝ)) ∧
      (((2 * ⌊(n : ℝ) ^ (45 / 100 : ℝ)⌋₊ + ⌊(n : ℝ) ^ (43 / 100 : ℝ)⌋₊ : ℕ) : ℝ) *
        Real.log (n : ℝ) ≤ (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ)) := by
  filter_upwards [eventually_log_weight_bounds_part1 hε0 hε1,
    eventually_log_weight_bounds_part2a hε0 hε1,
    eventually_log_weight_bounds_part2b hε0 hε1] with n h1 h2a h2b
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7⟩
  rcases h2a with ⟨b1, b2, b3, b4⟩
  rcases h2b with ⟨b5, b6, b7, b8⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8⟩

/-- Part 1 of total log-weight bound: `W(∏ U; [29, Y]) ≥ (633 / 1000) * t_n * log n`. -/
private lemma stage42_weight_U_ge
    {n t_n Y B : ℕ}
    (hn400 : 400 ≤ n) (hY2 : 29 ≤ Y) (hYB : Y ≤ B) (hB14 : B ≤ n / 14)
    (hB_eq : B = n / Erdos390UpperMid.M_cut)
    (hθ_bd : ∀ k ∈ Finset.Icc Y (n / 14), Chebyshev.theta (k : ℝ) ≤ (1005 / 1000 : ℝ) * (k : ℝ))
    (hU_card : (995 / 1000 : ℝ) * (t_n : ℝ) ≤
      ((Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut)).card : ℝ))
    (hP9_wt : ∑ q ∈ Erdos390UpperFlow.P9,
      ((∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization q : ℝ) *
        Real.log (q : ℝ) ≤ (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hYsq : 2 * n + t_n < Y ^ 2)
    (h353 : (1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Y : ℝ) + 1) ≤
      (353 / 1000 : ℝ) * Real.log (n : ℝ))
    (hθB : Chebyshev.theta (B : ℝ) ≤ (7 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ)) :
    (633 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) ≤
      ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
        ((∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization p : ℝ) *
          Real.log (p : ℝ) := by
  set M := 2 * Erdos390UpperMid.M_cut
  set U_n := Erdos390SmoothU.smoothU n t_n M
  set P29Y := (Finset.Icc 29 Y).filter Nat.Prime
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hne_U : (∏ u ∈ U_n, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  have hU_pos : 0 < ∏ u ∈ U_n, u := Nat.pos_of_ne_zero hne_U
  have h2nM_eq : 2 * n / M = B := by
    rw [hB_eq]; exact Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega)
  have hlog_U_ge : (995 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) ≤ Real.log ((∏ u ∈ U_n, u : ℕ) : ℝ) := by
    have hcast : ((∏ u ∈ U_n, u : ℕ) : ℝ) = ∏ u ∈ U_n, (u : ℝ) := by push_cast; rfl
    rw [hcast, Real.log_prod (fun u hu => Nat.cast_ne_zero.mpr (Erdos390SmoothU.mem_smoothU_pos hu).ne')]
    have hsum_ge : (U_n.card : ℝ) * Real.log (n : ℝ) ≤ ∑ u ∈ U_n, Real.log (u : ℝ) := by
      calc (U_n.card : ℝ) * Real.log (n : ℝ)
        _ = ∑ _u ∈ U_n, Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ U_n, Real.log (u : ℝ) := by
            refine Finset.sum_le_sum fun u hu => Real.log_le_log hn_pos ?_
            have := (Finset.mem_Ioc.mp (Erdos390SmoothU.smoothU_subset n t_n M hu)).1
            exact_mod_cast (show n ≤ u by omega)
    have hmul := mul_le_mul_of_nonneg_right hU_card hlogn_pos.le
    linarith
  have hpf_sub : (∏ u ∈ U_n, u).primeFactors ⊆ (Finset.Icc 0 B).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hp.1⟩
    obtain ⟨u, hu, hpu⟩ := (hp.1.prime.dvd_finsetProd_iff id).mp hp.2.1
    have hle := (Erdos390SmoothU.mem_smoothU.mp hu).2 p hp.1 hpu
    omega
  have hlog_split := log_nat_eq_sum_factorization hU_pos hpf_sub
  have hpart : (Finset.Icc 0 B).filter Nat.Prime =
      Erdos390UpperFlow.P9 ∪ P29Y ∪ (Finset.Ioc Y B).filter Nat.Prime := by
    ext p
    simp only [P29Y, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpB⟩, hp⟩
      by_cases hp23 : p ≤ 23
      · exact Or.inl (Or.inl (Erdos390UpperFlow.prime_le_23_mem_P9 hp hp23))
      · by_cases hpY : p ≤ Y
        · have hp29 : 29 ≤ p := by
            have : p ≠ 24 := fun h => by subst h; exact absurd hp (by decide)
            have : p ≠ 25 := fun h => by subst h; exact absurd hp (by decide)
            have : p ≠ 26 := fun h => by subst h; exact absurd hp (by decide)
            have : p ≠ 27 := fun h => by subst h; exact absurd hp (by decide)
            have : p ≠ 28 := fun h => by subst h; exact absurd hp (by decide)
            omega
          exact Or.inl (Or.inr ⟨⟨hp29, hpY⟩, hp⟩)
        · exact Or.inr ⟨⟨by omega, hpB⟩, hp⟩
    · rintro ((hP9 | ⟨⟨_, hpY⟩, hp⟩) | ⟨⟨_, hpB⟩, hp⟩)
      · have hspec := Erdos390UpperFlow.P9_spec p hP9
        exact ⟨⟨Nat.zero_le _, by omega⟩, hspec.1⟩
      · exact ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
      · exact ⟨⟨Nat.zero_le _, hpB⟩, hp⟩
  have hd1 : Disjoint Erdos390UpperFlow.P9 P29Y := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Erdos390UpperFlow.P9_spec p h1).2.2
    simp only [P29Y, Finset.mem_filter, Finset.mem_Icc] at h2
    omega
  have hd2 : Disjoint (Erdos390UpperFlow.P9 ∪ P29Y) ((Finset.Ioc Y B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h2
    rcases Finset.mem_union.mp h1 with hP9 | h29
    · have := (Erdos390UpperFlow.P9_spec p hP9).2.2
      omega
    · simp only [P29Y, Finset.mem_filter, Finset.mem_Icc] at h29
      omega
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1] at hlog_split
  have hW_hi : ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime,
      ((∏ u ∈ U_n, u).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (360 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
    have hterm : ∀ p ∈ (Finset.Ioc Y B).filter Nat.Prime,
        ((∏ u ∈ U_n, u).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (t_n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) + Real.log (p : ℝ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hsq : 2 * n + t_n < p ^ 2 :=
        lt_of_lt_of_le hYsq (Nat.pow_le_pow_left hp.1.1.le 2)
      have hle := Erdos390ValuationBounds.factorization_prod_U_le_of_sq_gt n t_n M p hp.2 hsq
      have hleR : ((∏ u ∈ U_n, u).factorization p : ℝ) ≤ (t_n : ℝ) / (p : ℝ) + 1 := by
        have h1 : ((∏ u ∈ U_n, u).factorization p : ℝ) ≤ ((t_n / p : ℕ) : ℝ) + 1 := by
          exact_mod_cast hle
        have h2 : ((t_n / p : ℕ) : ℝ) ≤ (t_n : ℝ) / (p : ℝ) := Nat.cast_div_le
        linarith
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      calc ((∏ u ∈ U_n, u).factorization p : ℝ) * Real.log (p : ℝ)
        _ ≤ ((t_n : ℝ) / (p : ℝ) + 1) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hleR hlogp_nn
        _ = (t_n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) + Real.log (p : ℝ) := by ring
    have hsum1 : ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime,
        ((∏ u ∈ U_n, u).factorization p : ℝ) * Real.log (p : ℝ) ≤
          (t_n : ℝ) * (∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime, Real.log (p : ℝ) := by
      calc ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime,
            ((∏ u ∈ U_n, u).factorization p : ℝ) * Real.log (p : ℝ)
        _ ≤ ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime,
              ((t_n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) + Real.log (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpart1 : ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        (353 / 1000 : ℝ) * Real.log (n : ℝ) :=
      (sum_log_div_prime_Ioc_le (by omega) hYB
        (fun k hk => hθ_bd k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans hB14⟩))).trans h353
    have hpart2 : ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime, Real.log (p : ℝ) ≤
        Chebyshev.theta (B : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨Nat.zero_le _, hp.1.2⟩, hp.2⟩
    have hmul1 := mul_le_mul_of_nonneg_left hpart1 (Nat.cast_nonneg t_n)
    linarith
  linarith

/-- Part 2 of total log-weight bound: `W(T_mid; [29, Y]) ≤ (121 / 1000) * t_n * log n`. -/
private lemma stage42_weight_Tmid_le
    {n t_n Y Z₁ Z₂ Z₃ B : ℕ} {T_mid : Finset ℕ}
    (hn400 : 400 ≤ n)
    (hord : 29 ≤ Y ∧ Y ≤ Z₁ ∧ Z₁ ≤ Z₂ ∧ Z₂ ≤ Z₃ ∧ Z₃ ≤ B ∧ B ≤ n / 14)
    (hB_eq : B = n / Erdos390UpperMid.M_cut)
    (hθ_bd : ∀ k ∈ Finset.Icc Y (n / 14), Chebyshev.theta (k : ℝ) ≤ (1005 / 1000 : ℝ) * (k : ℝ))
    (hYsq : 2 * n + t_n < Y ^ 2)
    (hθB : Chebyshev.theta (B : ℝ) ≤ (7 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hP1 : Real.log ((2 * (n : ℝ)) / (Y : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (Z₁ : ℝ) - Real.log (Y : ℝ) + 1) / Real.log (Y : ℝ)) ≤
        (39 / 1000 : ℝ) * Real.log (n : ℝ))
    (hP2 : Real.log ((2 * (n : ℝ)) / (Z₁ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (Z₂ : ℝ) - Real.log (Z₁ : ℝ) + 1) / Real.log (Z₁ : ℝ)) ≤
        (33 / 1000 : ℝ) * Real.log (n : ℝ))
    (hP3 : Real.log ((2 * (n : ℝ)) / (Z₂ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (Z₃ : ℝ) - Real.log (Z₂ : ℝ) + 1) / Real.log (Z₂ : ℝ)) ≤
        (26 / 1000 : ℝ) * Real.log (n : ℝ))
    (hP4 : Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Z₃ : ℝ) + 1) / Real.log (Z₃ : ℝ)) ≤
        (12 / 1000 : ℝ) * Real.log (n : ℝ))
    (hlog2nY : Real.log ((2 * (n : ℝ)) / (Y : ℝ)) ≤ (6 / 10 : ℝ) * Real.log (Y : ℝ))
    (hpi14 : (Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤
      (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hTmid_sub : T_mid ⊆ Finset.Ioc n (2 * n))
    (hTmid_semi : ∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y ∧ Y < p ∧ p ≤ n / 14 ∧ b = q * p)
    (hTmid_eq : ∀ p, p.Prime → Y < p → p ≤ n / 14 →
      (∏ b ∈ T_mid, b).factorization p =
        (Nat.choose (2 * n) n *
          ∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization p) :
    ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
      ((∏ b ∈ T_mid, b).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (121 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
  rcases hord with ⟨hY2, hYZ1, hZ1Z2, hZ2Z3, hZ3B, hB14⟩
  set M := 2 * Erdos390UpperMid.M_cut
  set U_n := Erdos390SmoothU.smoothU n t_n M
  set RHS := Nat.choose (2 * n) n * ∏ u ∈ U_n, u
  set P29Y := (Finset.Icc 29 Y).filter Nat.Prime
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_U : (∏ u ∈ U_n, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  have h2nM_eq : 2 * n / M = B := by
    rw [hB_eq]; exact Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega)
  let f : ℕ → ℝ := fun p =>
    if p ≤ Z₁ then Real.log ((2 * (n : ℝ)) / (Y : ℝ))
    else if p ≤ Z₂ then Real.log ((2 * (n : ℝ)) / (Z₁ : ℝ))
    else if p ≤ Z₃ then Real.log ((2 * (n : ℝ)) / (Z₂ : ℝ))
    else if p ≤ B then Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ))
    else Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ)
  have hTmid_ne : ∀ b ∈ T_mid, b ≠ 0 := fun b hb => by
    have := (Finset.mem_Ioc.mp (hTmid_sub hb)).1; omega
  have hswap1 : ∑ r ∈ P29Y, ((∏ b ∈ T_mid, b).factorization r : ℝ) * Real.log (r : ℝ) =
      ∑ b ∈ T_mid, ∑ r ∈ P29Y, (b.factorization r : ℝ) * Real.log (r : ℝ) := by
    trans (∑ r ∈ P29Y, ∑ b ∈ T_mid, (b.factorization r : ℝ) * Real.log (r : ℝ))
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.factorization_prod_apply hTmid_ne, Nat.cast_sum, Finset.sum_mul]
    · exact Finset.sum_comm
  have hswap2 : ∑ p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime,
      ((∏ b ∈ T_mid, b).factorization p : ℝ) * f p =
      ∑ b ∈ T_mid, ∑ p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime,
        (b.factorization p : ℝ) * f p := by
    trans (∑ p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime,
        ∑ b ∈ T_mid, (b.factorization p : ℝ) * f p)
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.factorization_prod_apply hTmid_ne, Nat.cast_sum, Finset.sum_mul]
    · exact Finset.sum_comm
  have hle_b : ∀ b ∈ T_mid,
      ∑ r ∈ P29Y, (b.factorization r : ℝ) * Real.log (r : ℝ) ≤
        ∑ p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime, (b.factorization p : ℝ) * f p := by
    intro b hb
    rcases hTmid_semi b hb with ⟨q, p, hqP, hpP, hq29, hqY, hYp, hp14, rfl⟩
    have hqp_le : q * p ≤ 2 * n := (Finset.mem_Ioc.mp (hTmid_sub hb)).2
    have hfac : ∀ r : ℕ, (q * p).factorization r =
        (if q = r then 1 else 0) + (if p = r then 1 else 0) := fun r => by
      rw [Nat.factorization_mul hqP.ne_zero hpP.ne_zero, Finsupp.add_apply,
        hqP.factorization, hpP.factorization, Finsupp.single_apply, Finsupp.single_apply]
    have hlhs : ∑ r ∈ P29Y, ((q * p).factorization r : ℝ) * Real.log (r : ℝ) = Real.log (q : ℝ) := by
      have hq_mem : q ∈ P29Y :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq29, hqY.le⟩, hqP⟩
      rw [Finset.sum_eq_single q]
      · rw [hfac q, ite_eq_left rfl, ite_eq_right (by omega : p ≠ q)]; simp
      · intro r hr hrq
        simp only [P29Y, Finset.mem_filter, Finset.mem_Icc] at hr
        rw [hfac r, ite_eq_right (Ne.symm hrq), ite_eq_right (by omega : p ≠ r)]; simp
      · intro h; exact absurd hq_mem h
    have hrhs : ∑ p' ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime,
        ((q * p).factorization p' : ℝ) * f p' = f p := by
      have hp_mem : p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hYp, hp14⟩, hpP⟩
      rw [Finset.sum_eq_single p]
      · rw [hfac p, ite_eq_right (by omega : q ≠ p), ite_eq_left rfl]; simp
      · intro p' hp' hpp'
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp'
        rw [hfac p', ite_eq_right (by omega : q ≠ p'), ite_eq_right (Ne.symm hpp')]; simp
      · intro h; exact absurd hp_mem h
    rw [hlhs, hrhs]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqP.pos
    have hq_le_div : ∀ A : ℕ, 0 < A → A < p → (q : ℝ) ≤ (2 * (n : ℝ)) / (A : ℝ) := fun A hA hAp => by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hA)]
      have h1 : q * A ≤ 2 * n := (Nat.mul_le_mul_left q hAp.le).trans hqp_le
      exact_mod_cast h1
    dsimp only [f]
    split_ifs with h1 h2 h3 h4
    · exact Real.log_le_log hq_pos (hq_le_div Y (by omega) hYp)
    · exact Real.log_le_log hq_pos (hq_le_div Z₁ (by omega) (by omega))
    · exact Real.log_le_log hq_pos (hq_le_div Z₂ (by omega) (by omega))
    · exact Real.log_le_log hq_pos (hq_le_div Z₃ (by omega) (by omega))
    · have hBp : B < p := by omega
      have hMcut_pos : 0 < Erdos390UpperMid.M_cut := by have := Erdos390UpperMid.M_cut_ge; omega
      have hlt : n < p * Erdos390UpperMid.M_cut := by
        rw [hB_eq] at hBp
        have hdiv := Nat.lt_div_mul_add hMcut_pos (a := n)
        have h1 : n / Erdos390UpperMid.M_cut * Erdos390UpperMid.M_cut + Erdos390UpperMid.M_cut =
            (n / Erdos390UpperMid.M_cut + 1) * Erdos390UpperMid.M_cut := by ring
        rw [h1] at hdiv
        exact lt_of_lt_of_le hdiv (Nat.mul_le_mul_right _ (by omega))
      have hqp_lt : q * p < (2 * Erdos390UpperMid.M_cut) * p := by
        have h2n_lt : 2 * n < (2 * Erdos390UpperMid.M_cut) * p := by
          have : 2 * n < 2 * (p * Erdos390UpperMid.M_cut) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          linarith
        exact lt_of_le_of_lt hqp_le h2n_lt
      have hqM : q ≤ 2 * Erdos390UpperMid.M_cut := (Nat.lt_of_mul_lt_mul_right hqp_lt).le
      exact Real.log_le_log hq_pos (by exact_mod_cast hqM)
  have hmid_le_sum : ∑ r ∈ P29Y, ((∏ b ∈ T_mid, b).factorization r : ℝ) * Real.log (r : ℝ) ≤
      ∑ p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime, (RHS.factorization p : ℝ) * f p := by
    rw [hswap1]
    refine (Finset.sum_le_sum hle_b).trans ?_
    rw [← hswap2]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [hTmid_eq p hp.2 hp.1.1 hp.1.2]
  have hsplit_Ioc : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ∀ g : ℕ → ℝ,
        ∑ p ∈ (Finset.Ioc a c).filter Nat.Prime, g p =
          (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, g p) +
          (∑ p ∈ (Finset.Ioc b c).filter Nat.Prime, g p) := fun a b c hab hbc g => by
    have hu : (Finset.Ioc a c).filter Nat.Prime =
        (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.Ioc b c).filter Nat.Prime := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hx : x ≤ b
        · exact Or.inl ⟨⟨h1, hx⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hd : Disjoint ((Finset.Ioc a b).filter Nat.Prime) ((Finset.Ioc b c).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hpiece_bd : ∀ (A C : ℕ) (c_bd : ℝ),
      Y ≤ A → A ≤ C → C ≤ B →
      (∀ p ∈ (Finset.Ioc A C).filter Nat.Prime, f p = Real.log ((2 * (n : ℝ)) / (A : ℝ))) →
      Real.log ((2 * (n : ℝ)) / (A : ℝ)) *
        ((1005 / 1000 : ℝ) * (Real.log (C : ℝ) - Real.log (A : ℝ) + 1) / Real.log (A : ℝ)) ≤
          c_bd * Real.log (n : ℝ) →
      ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, (RHS.factorization p : ℝ) * f p ≤
        c_bd * (t_n : ℝ) * Real.log (n : ℝ) +
        (12 / 10 : ℝ) * ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log (p : ℝ) := by
    intro A C c_bd hYA hAC hCB hf_eq hratio
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogA_le_Y : Real.log ((2 * (n : ℝ)) / (A : ℝ)) ≤ Real.log ((2 * (n : ℝ)) / (Y : ℝ)) :=
      Real.log_le_log (by have : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
        (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast hYA))
    have hlogA_nn : 0 ≤ Real.log ((2 * (n : ℝ)) / (A : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (Nat.cast_pos.mpr (by omega))]
      have : A ≤ n := hAC.trans (hCB.trans (hB14.trans (Nat.div_le_self n 14)))
      have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hterm : ∀ p ∈ (Finset.Ioc A C).filter Nat.Prime,
        (RHS.factorization p : ℝ) * f p ≤
          (t_n : ℝ) * Real.log ((2 * (n : ℝ)) / (A : ℝ)) * (1 / (p : ℝ)) +
          (12 / 10 : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      rw [hf_eq p hp]
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hsq : 2 * n + t_n < p ^ 2 :=
        lt_of_lt_of_le hYsq (Nat.pow_le_pow_left (by omega : Y ≤ p) 2)
      have hsq2 : 2 * n < p ^ 2 := by omega
      have hch := Erdos390ValuationBounds.factorization_choose_le_one_of_sq_gt hp.2 hsq2
      have hU : (∏ u ∈ U_n, u).factorization p ≤ t_n / p + 1 :=
        Erdos390ValuationBounds.factorization_prod_U_le_of_sq_gt n t_n M p hp.2 hsq
      have hRHS_le : (RHS.factorization p : ℝ) ≤ (t_n : ℝ) / (p : ℝ) + 2 := by
        have hfac_eq : RHS.factorization p =
            (Nat.choose (2 * n) n).factorization p + (∏ u ∈ U_n, u).factorization p := by
          dsimp only [RHS]; rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply]
        have h1 : (RHS.factorization p : ℝ) ≤ ((t_n / p : ℕ) : ℝ) + 2 := by
          have : RHS.factorization p ≤ t_n / p + 2 := by omega
          exact_mod_cast this
        have h2 : ((t_n / p : ℕ) : ℝ) ≤ (t_n : ℝ) / (p : ℝ) := Nat.cast_div_le
        linarith
      have hlogY_le_p : Real.log (Y : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : Y ≤ p))
      have h2f : 2 * Real.log ((2 * (n : ℝ)) / (A : ℝ)) ≤ (12 / 10 : ℝ) * Real.log (p : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hRHS_le hlogA_nn
      have hrew : ((t_n : ℝ) / (p : ℝ) + 2) * Real.log ((2 * (n : ℝ)) / (A : ℝ)) =
          (t_n : ℝ) * Real.log ((2 * (n : ℝ)) / (A : ℝ)) * (1 / (p : ℝ)) +
          2 * Real.log ((2 * (n : ℝ)) / (A : ℝ)) := by ring
      linarith
    calc ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, (RHS.factorization p : ℝ) * f p
      _ ≤ ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime,
            ((t_n : ℝ) * Real.log ((2 * (n : ℝ)) / (A : ℝ)) * (1 / (p : ℝ)) +
              (12 / 10 : ℝ) * Real.log (p : ℝ)) := Finset.sum_le_sum hterm
      _ = (t_n : ℝ) * (Real.log ((2 * (n : ℝ)) / (A : ℝ)) *
            ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          (12 / 10 : ℝ) * ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ (t_n : ℝ) * (c_bd * Real.log (n : ℝ)) +
          (12 / 10 : ℝ) * ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log (p : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) t_n)) le_rfl
          have hinv := sum_inv_prime_Ioc_le (by omega) hAC
            (fun k hk => hθ_bd k (Finset.mem_Icc.mpr ⟨hYA.trans (Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans (hCB.trans hB14)⟩))
          exact (mul_le_mul_of_nonneg_left hinv hlogA_nn).trans hratio
      _ = c_bd * (t_n : ℝ) * Real.log (n : ℝ) +
          (12 / 10 : ℝ) * ∑ p ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log (p : ℝ) := by ring
  have hS1 := hpiece_bd Y Z₁ (39 / 1000) le_rfl hYZ1 (hZ1Z2.trans (hZ2Z3.trans hZ3B))
    (fun p hp => by simp only [f, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, ↓reduceIte]) hP1
  have hS2 := hpiece_bd Z₁ Z₂ (33 / 1000) hYZ1 hZ1Z2 (hZ2Z3.trans hZ3B)
    (fun p hp => by
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hnot1 : ¬ p ≤ Z₁ := by omega
      simp only [f, hnot1, h.2, ↓reduceIte]) hP2
  have hS3 := hpiece_bd Z₂ Z₃ (26 / 1000) (hYZ1.trans hZ1Z2) hZ2Z3 hZ3B
    (fun p hp => by
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hnot1 : ¬ p ≤ Z₁ := by omega
      have hnot2 : ¬ p ≤ Z₂ := by omega
      simp only [f, hnot1, hnot2, h.2, ↓reduceIte]) hP3
  have hS4 := hpiece_bd Z₃ B (12 / 1000) (hYZ1.trans (hZ1Z2.trans hZ2Z3)) hZ3B le_rfl
    (fun p hp => by
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hnot1 : ¬ p ≤ Z₁ := by omega
      have hnot2 : ¬ p ≤ Z₂ := by omega
      have hnot3 : ¬ p ≤ Z₃ := by omega
      simp only [f, hnot1, hnot2, hnot3, h.2, ↓reduceIte]) hP4
  have hS5 : ∑ p ∈ (Finset.Ioc B (n / 14)).filter Nat.Prime, (RHS.factorization p : ℝ) * f p ≤
      (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
    have hlogM_nn : 0 ≤ Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) :=
      Real.log_nonneg (by have := Erdos390UpperMid.M_cut_ge; exact_mod_cast (show 1 ≤ 2 * Erdos390UpperMid.M_cut by omega))
    have hterm : ∀ p ∈ (Finset.Ioc B (n / 14)).filter Nat.Prime,
        (RHS.factorization p : ℝ) * f p ≤ Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hnot1 : ¬ p ≤ Z₁ := by omega
      have hnot2 : ¬ p ≤ Z₂ := by omega
      have hnot3 : ¬ p ≤ Z₃ := by omega
      have hnot4 : ¬ p ≤ B := by omega
      have hf5 : f p = Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) := by
        simp only [f, hnot1, hnot2, hnot3, hnot4, ↓reduceIte]
      rw [hf5]
      have hU0 : (∏ u ∈ U_n, u).factorization p = 0 :=
        Erdos390SmoothU.factorization_prod_smoothU_eq_zero_of_gt hp.2 (by omega)
      have hch1 : (Nat.choose (2 * n) n).factorization p ≤ 1 :=
        Erdos390ValuationBounds.factorization_choose_le_one_of_sq_gt hp.2
          (lt_of_lt_of_le (by omega : 2 * n < Y ^ 2) (Nat.pow_le_pow_left (by omega : Y ≤ p) 2))
      have hRHS1 : (RHS.factorization p : ℝ) ≤ 1 := by
        have hfac_eq : RHS.factorization p =
            (Nat.choose (2 * n) n).factorization p + (∏ u ∈ U_n, u).factorization p := by
          dsimp only [RHS]; rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply]
        exact_mod_cast (show RHS.factorization p ≤ 1 by omega)
      calc (RHS.factorization p : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ)
        _ ≤ 1 * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hRHS1 hlogM_nn
        _ = Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) := one_mul _
    have hcard_le : ((Finset.Ioc B (n / 14)).filter Nat.Prime).card ≤ Nat.primeCounting (n / 14) := by
      rw [card_primes_Ioc hB14]; exact Nat.sub_le _ _
    calc ∑ p ∈ (Finset.Ioc B (n / 14)).filter Nat.Prime, (RHS.factorization p : ℝ) * f p
      _ ≤ ∑ _p ∈ (Finset.Ioc B (n / 14)).filter Nat.Prime,
            Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (((Finset.Ioc B (n / 14)).filter Nat.Prime).card : ℝ) *
            Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogM_nn
      _ ≤ (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := hpi14
  have hθ_sum :
      (∑ p ∈ (Finset.Ioc Y Z₁).filter Nat.Prime, Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc Z₁ Z₂).filter Nat.Prime, Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc Z₂ Z₃).filter Nat.Prime, Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc Z₃ B).filter Nat.Prime, Real.log (p : ℝ)) ≤
      Chebyshev.theta (B : ℝ) := by
    have hcomb : (∑ p ∈ (Finset.Ioc Y Z₁).filter Nat.Prime, Real.log (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc Z₁ Z₂).filter Nat.Prime, Real.log (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc Z₂ Z₃).filter Nat.Prime, Real.log (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc Z₃ B).filter Nat.Prime, Real.log (p : ℝ)) =
        ∑ p ∈ (Finset.Ioc Y B).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [hsplit_Ioc Y Z₃ B (by omega) hZ3B, hsplit_Ioc Y Z₂ Z₃ (by omega) hZ2Z3,
        hsplit_Ioc Y Z₁ Z₂ hYZ1 hZ1Z2]
    rw [hcomb, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨Nat.zero_le _, hp.1.2⟩, hp.2⟩
  have hfull_split :
      ∑ p ∈ (Finset.Ioc Y (n / 14)).filter Nat.Prime, (RHS.factorization p : ℝ) * f p =
      (∑ p ∈ (Finset.Ioc Y Z₁).filter Nat.Prime, (RHS.factorization p : ℝ) * f p) +
      (∑ p ∈ (Finset.Ioc Z₁ Z₂).filter Nat.Prime, (RHS.factorization p : ℝ) * f p) +
      (∑ p ∈ (Finset.Ioc Z₂ Z₃).filter Nat.Prime, (RHS.factorization p : ℝ) * f p) +
      (∑ p ∈ (Finset.Ioc Z₃ B).filter Nat.Prime, (RHS.factorization p : ℝ) * f p) +
      (∑ p ∈ (Finset.Ioc B (n / 14)).filter Nat.Prime, (RHS.factorization p : ℝ) * f p) := by
    rw [hsplit_Ioc Y B (n / 14) (by omega) hB14, hsplit_Ioc Y Z₃ B (by omega) hZ3B,
      hsplit_Ioc Y Z₂ Z₃ (by omega) hZ2Z3, hsplit_Ioc Y Z₁ Z₂ hYZ1 hZ1Z2]
  have htl_nn : 0 ≤ (t_n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  change ∑ r ∈ P29Y, ((∏ b ∈ T_mid, b).factorization r : ℝ) * Real.log (r : ℝ) ≤ _
  linarith

/-- Part 3 of total log-weight bound: `W(T_41; [29, Y]) ≤ (49 / 1000) * t_n * log n`. -/
private lemma stage42_weight_T41_le
    {n t_n Y : ℕ} {T_41 : Finset ℕ} {target : ℕ → ℕ}
    (hn400 : 400 ≤ n)
    (ht_ge : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t_n : ℝ))
    (hlog2n : Real.log (2 * (n : ℝ)) ≤ (101 / 100 : ℝ) * Real.log (n : ℝ))
    (hT41_sub : T_41 ⊆ Finset.Ioc n (2 * n))
    (hT41_uniq : ∀ b ∈ T_41, ∃ q ∈ Erdos390Stage4Base.P9, ∀ q' ∈ Erdos390Stage4Base.P9, q' ∣ b ↔ q' = q)
    (hT41_P9 : ∀ q ∈ Erdos390Stage4Base.P9, (∏ b ∈ T_41, b).factorization q = target q)
    (htarget_ub : ∀ q ∈ Erdos390Stage4Base.P9,
      (target q : ℝ) ≤ (1 / 310 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ))) :
    ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
      ((∏ b ∈ T_41, b).factorization p : ℝ) * Real.log (p : ℝ) ≤
        (49 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
  set P29Y := (Finset.Icc 29 Y).filter Nat.Prime
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hT41_ne : ∀ b ∈ T_41, b ≠ 0 := fun b hb => by
    have := (Finset.mem_Ioc.mp (hT41_sub hb)).1; omega
  have hW_le_card : ∑ p ∈ P29Y, ((∏ b ∈ T_41, b).factorization p : ℝ) * Real.log (p : ℝ) ≤
      (T_41.card : ℝ) * Real.log (2 * (n : ℝ)) := by
    have hswap : ∑ p ∈ P29Y, ((∏ b ∈ T_41, b).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ b ∈ T_41, ∑ p ∈ P29Y, (b.factorization p : ℝ) * Real.log (p : ℝ) := by
      trans (∑ p ∈ P29Y, ∑ b ∈ T_41, (b.factorization p : ℝ) * Real.log (p : ℝ))
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.factorization_prod_apply hT41_ne, Nat.cast_sum, Finset.sum_mul]
      · exact Finset.sum_comm
    rw [hswap]
    calc ∑ b ∈ T_41, ∑ p ∈ P29Y, (b.factorization p : ℝ) * Real.log (p : ℝ)
      _ ≤ ∑ _b ∈ T_41, Real.log (2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb_pos : 0 < b := Nat.pos_of_ne_zero (hT41_ne b hb)
          have hb_le2n : b ≤ 2 * n := (Finset.mem_Ioc.mp (hT41_sub hb)).2
          have hle_b : ∑ p ∈ P29Y, (b.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (b : ℝ) := by
            rw [log_nat_eq_sum_factorization hb_pos (Finset.subset_union_left (s₂ := P29Y))]
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right ?_
            intro p hp _
            have hp1 : 1 ≤ p := by
              rcases Finset.mem_union.mp hp with hpf | h29
              · exact (Nat.prime_of_mem_primeFactors hpf).one_le
              · exact (Finset.mem_filter.mp h29).2.one_le
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp1))
          exact hle_b.trans (Real.log_le_log (Nat.cast_pos.mpr hb_pos) (by exact_mod_cast hb_le2n))
      _ = (T_41.card : ℝ) * Real.log (2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : T_41.card ≤ ∑ q ∈ Erdos390Stage4Base.P9, target q := by
    have h1 : T_41.card ≤ ∑ b ∈ T_41, ∑ q ∈ Erdos390Stage4Base.P9, b.factorization q := by
      calc T_41.card = ∑ _b ∈ T_41, 1 := by simp
        _ ≤ ∑ b ∈ T_41, ∑ q ∈ Erdos390Stage4Base.P9, b.factorization q := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hT41_uniq b hb with ⟨q, hq, hiff⟩
            have hqdvd : q ∣ b := (hiff q hq).mpr rfl
            have hqP : q.Prime := (Erdos390UpperFlow.P9_spec q hq).1
            have hpos : 1 ≤ b.factorization q :=
              (hqP.pow_dvd_iff_le_factorization (hT41_ne b hb)).mp (by simpa using hqdvd)
            exact hpos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
    rw [Finset.sum_comm] at h1
    refine h1.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Nat.factorization_prod_apply hT41_ne, hT41_P9 q hq]
  have hsum_P9 : ∑ q ∈ Erdos390Stage4Base.P9, (1 : ℝ) / ((q : ℝ) - 1) ≤ 23 / 10 := by
    unfold Erdos390Stage4Base.P9; norm_num
  have hcard_R : (T_41.card : ℝ) ≤ (23 / 3100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have h1 : (T_41.card : ℝ) ≤ ∑ q ∈ Erdos390Stage4Base.P9, (target q : ℝ) := by exact_mod_cast hcard_le
    have h2 : ∑ q ∈ Erdos390Stage4Base.P9, (target q : ℝ) ≤
        (1 / 310 : ℝ) * (∑ q ∈ Erdos390Stage4Base.P9, (1 : ℝ) / ((q : ℝ) - 1)) *
          ((n : ℝ) / Real.log (n : ℝ)) := by
      calc ∑ q ∈ Erdos390Stage4Base.P9, (target q : ℝ)
        _ ≤ ∑ q ∈ Erdos390Stage4Base.P9,
              (1 / 310 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)) :=
            Finset.sum_le_sum htarget_ub
        _ = (1 / 310 : ℝ) * (∑ q ∈ Erdos390Stage4Base.P9, (1 : ℝ) / ((q : ℝ) - 1)) *
              ((n : ℝ) / Real.log (n : ℝ)) := by
            rw [← Finset.sum_mul, Finset.mul_sum]
            refine congrArg (· * _) (Finset.sum_congr rfl fun q _ => by ring)
    have hden_nn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := div_nonneg hn_pos.le hlogn_pos.le
    have h3 : (1 / 310 : ℝ) * (∑ q ∈ Erdos390Stage4Base.P9, (1 : ℝ) / ((q : ℝ) - 1)) ≤ 23 / 3100 := by
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hden_nn))
  have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega))
  have hstep1 : (T_41.card : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (23 / 3100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * ((101 / 100 : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul hcard_R hlog2n hlog2n_nn (by positivity)
  have hrew1 : (23 / 3100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) *
      ((101 / 100 : ℝ) * Real.log (n : ℝ)) = (2323 / 310000 : ℝ) * (n : ℝ) := by
    field_simp [hlogn_pos.ne']; ring
  have htL : (155 / 1000 : ℝ) * (n : ℝ) ≤ (t_n : ℝ) * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right ht_ge hlogn_pos.le
    have hrew2 : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        (155 / 1000 : ℝ) * (n : ℝ) := by field_simp [hlogn_pos.ne']
    linarith
  linarith

/-- Part 4 of total log-weight bound: `W(r_gad; [29, Y]) ≤ (2 / 1000) * t_n * log n`. -/
private lemma stage42_weight_rgad_le
    {n t_n Y : ℕ} {R R3 : Finset ℕ}
    (hn400 : 400 ≤ n) (hYn : Y ≤ n)
    (hrgad_bd : ((2 * R.card + R3.card : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ)) :
    ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
      ((if p ∈ R then 2 else if p ∈ R3 then 1 else 0 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) := by
  set P29Y := (Finset.Icc 29 Y).filter Nat.Prime
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hterm : ∀ p ∈ P29Y,
      ((if p ∈ R then 2 else if p ∈ R3 then 1 else 0 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ((if p ∈ R then (2 : ℝ) else 0) + (if p ∈ R3 then (1 : ℝ) else 0)) * Real.log (n : ℝ) := by
    intro p hp
    simp only [P29Y, Finset.mem_filter, Finset.mem_Icc] at hp
    have hr_le : ((if p ∈ R then 2 else if p ∈ R3 then 1 else 0 : ℕ) : ℝ) ≤
        (if p ∈ R then (2 : ℝ) else 0) + (if p ∈ R3 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (by exact_mod_cast hp.1.2.trans hYn)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    exact mul_le_mul hr_le hlogp_le hlogp_nn (by positivity)
  have hle : ∑ p ∈ P29Y,
      ((if p ∈ R then 2 else if p ∈ R3 then 1 else 0 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ((2 * R.card + R3.card : ℕ) : ℝ) * Real.log (n : ℝ) := by
    calc ∑ p ∈ P29Y, ((if p ∈ R then 2 else if p ∈ R3 then 1 else 0 : ℕ) : ℝ) * Real.log (p : ℝ)
      _ ≤ ∑ p ∈ P29Y, ((if p ∈ R then (2 : ℝ) else 0) + (if p ∈ R3 then (1 : ℝ) else 0)) *
            Real.log (n : ℝ) := Finset.sum_le_sum hterm
      _ = ((∑ p ∈ P29Y, if p ∈ R then (2 : ℝ) else 0) +
           (∑ p ∈ P29Y, if p ∈ R3 then (1 : ℝ) else 0)) * Real.log (n : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ ((2 * R.card + R3.card : ℕ) : ℝ) * Real.log (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlogn_pos.le
          have h1 : ∑ p ∈ P29Y, (if p ∈ R then (2 : ℝ) else 0) = 2 * ((P29Y.filter (· ∈ R)).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
          have h2 : ∑ p ∈ P29Y, (if p ∈ R3 then (1 : ℝ) else 0) = ((P29Y.filter (· ∈ R3)).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
          have hc1 : (P29Y.filter (· ∈ R)).card ≤ R.card :=
            Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
          have hc2 : (P29Y.filter (· ∈ R3)).card ≤ R3.card :=
            Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
          rw [h1, h2]
          push_cast
          have hc1R : ((P29Y.filter (· ∈ R)).card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hc1
          have hc2R : ((P29Y.filter (· ∈ R3)).card : ℝ) ≤ (R3.card : ℝ) := by exact_mod_cast hc2
          linarith
  exact hle.trans hrgad_bd

/-- Pointwise Stage 4.2 total log-weight lower bound `≥ (45 / 100) * t * log n`. -/
private lemma stage42_log_weight_lower_bound
    {n t_n Y Z₁ Z₂ Z₃ B : ℕ}
    {T_mid T_41 R R3 : Finset ℕ}
    {target : ℕ → ℕ}
    (hn400 : 400 ≤ n)
    (hord : 29 ≤ Y ∧ Y ≤ Z₁ ∧ Z₁ ≤ Z₂ ∧ Z₂ ≤ Z₃ ∧ Z₃ ≤ B ∧ B ≤ n / 14)
    (hB_eq : B = n / Erdos390UpperMid.M_cut)
    (ht_ge : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t_n : ℝ))
    (hθ_bd : ∀ k ∈ Finset.Icc Y (n / 14), Chebyshev.theta (k : ℝ) ≤ (1005 / 1000 : ℝ) * (k : ℝ))
    (hU_card : (995 / 1000 : ℝ) * (t_n : ℝ) ≤
      ((Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut)).card : ℝ))
    (hP9_wt : ∑ q ∈ Erdos390UpperFlow.P9,
      ((∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization q : ℝ) *
        Real.log (q : ℝ) ≤ (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hYsq : 2 * n + t_n < Y ^ 2)
    (h353 : (1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Y : ℝ) + 1) ≤
      (353 / 1000 : ℝ) * Real.log (n : ℝ))
    (hθB : Chebyshev.theta (B : ℝ) ≤ (7 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hP1 : Real.log ((2 * (n : ℝ)) / (Y : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (Z₁ : ℝ) - Real.log (Y : ℝ) + 1) / Real.log (Y : ℝ)) ≤
        (39 / 1000 : ℝ) * Real.log (n : ℝ))
    (hP2 : Real.log ((2 * (n : ℝ)) / (Z₁ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (Z₂ : ℝ) - Real.log (Z₁ : ℝ) + 1) / Real.log (Z₁ : ℝ)) ≤
        (33 / 1000 : ℝ) * Real.log (n : ℝ))
    (hP3 : Real.log ((2 * (n : ℝ)) / (Z₂ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (Z₃ : ℝ) - Real.log (Z₂ : ℝ) + 1) / Real.log (Z₂ : ℝ)) ≤
        (26 / 1000 : ℝ) * Real.log (n : ℝ))
    (hP4 : Real.log ((2 * (n : ℝ)) / (Z₃ : ℝ)) *
      ((1005 / 1000 : ℝ) * (Real.log (B : ℝ) - Real.log (Z₃ : ℝ) + 1) / Real.log (Z₃ : ℝ)) ≤
        (12 / 1000 : ℝ) * Real.log (n : ℝ))
    (hlog2nY : Real.log ((2 * (n : ℝ)) / (Y : ℝ)) ≤ (6 / 10 : ℝ) * Real.log (Y : ℝ))
    (hpi14 : (Nat.primeCounting (n / 14) : ℝ) * Real.log ((2 * Erdos390UpperMid.M_cut : ℕ) : ℝ) ≤
      (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hlog2n : Real.log (2 * (n : ℝ)) ≤ (101 / 100 : ℝ) * Real.log (n : ℝ))
    (hrgad_bd : ((2 * R.card + R3.card : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      (2 / 1000 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ))
    (hTmid_sub : T_mid ⊆ Finset.Ioc n (2 * n))
    (hTmid_semi : ∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y ∧ Y < p ∧ p ≤ n / 14 ∧ b = q * p)
    (hTmid_eq : ∀ p, p.Prime → Y < p → p ≤ n / 14 →
      (∏ b ∈ T_mid, b).factorization p =
        (Nat.choose (2 * n) n *
          ∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization p)
    (hT41_sub : T_41 ⊆ Finset.Ioc n (2 * n))
    (hT41_uniq : ∀ b ∈ T_41, ∃ q ∈ Erdos390Stage4Base.P9, ∀ q' ∈ Erdos390Stage4Base.P9, q' ∣ b ↔ q' = q)
    (hT41_P9 : ∀ q ∈ Erdos390Stage4Base.P9, (∏ b ∈ T_41, b).factorization q = target q)
    (htarget_ub : ∀ q ∈ Erdos390Stage4Base.P9,
      (target q : ℝ) ≤ (1 / 310 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)))
    (hmid_41_gad_le : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p +
        (if p ∈ R then 2 else if p ∈ R3 then 1 else 0) ≤
        (Nat.choose (2 * n) n *
          ∏ u ∈ Erdos390SmoothU.smoothU n t_n (2 * Erdos390UpperMid.M_cut), u).factorization p) :
    let M := 2 * Erdos390UpperMid.M_cut
    let U_n := Erdos390SmoothU.smoothU n t_n M
    let RHS := Nat.choose (2 * n) n * ∏ u ∈ U_n, u
    let r_gad : ℕ → ℕ := fun p => if p ∈ R then 2 else if p ∈ R3 then 1 else 0
    let e_42 : ℕ → ℕ := fun p =>
      RHS.factorization p - (∏ b ∈ T_mid, b).factorization p -
        (∏ b ∈ T_41, b).factorization p - r_gad p
    (45 / 100 : ℝ) * (t_n : ℝ) * Real.log (n : ℝ) ≤
      ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime, (e_42 p : ℝ) * Real.log (p : ℝ) := by
  intro M U_n RHS r_gad e_42
  set P29Y := (Finset.Icc 29 Y).filter Nat.Prime
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_U : (∏ u ∈ U_n, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  have hYB : Y ≤ B := hord.2.1.trans (hord.2.2.1.trans (hord.2.2.2.1.trans hord.2.2.2.2.1))
  have hYn : Y ≤ n := hYB.trans (hord.2.2.2.2.2.trans (Nat.div_le_self n 14))
  have hW_U := stage42_weight_U_ge hn400 hord.1 hYB hord.2.2.2.2.2 hB_eq hθ_bd hU_card hP9_wt hYsq h353 hθB
  have hW_mid := stage42_weight_Tmid_le hn400 hord hB_eq hθ_bd hYsq hθB hP1 hP2 hP3 hP4 hlog2nY hpi14
    hTmid_sub hTmid_semi hTmid_eq
  have hW_41 := stage42_weight_T41_le (Y := Y) hn400 ht_ge hlog2n hT41_sub hT41_uniq hT41_P9 htarget_ub
  have hW_gad := stage42_weight_rgad_le (Y := Y) hn400 hYn hrgad_bd
  have hcomb : ∑ p ∈ P29Y, ((∏ u ∈ U_n, u).factorization p : ℝ) * Real.log (p : ℝ) -
      ∑ p ∈ P29Y, ((∏ b ∈ T_mid, b).factorization p : ℝ) * Real.log (p : ℝ) -
      ∑ p ∈ P29Y, ((∏ b ∈ T_41, b).factorization p : ℝ) * Real.log (p : ℝ) -
      ∑ p ∈ P29Y, (r_gad p : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ P29Y, (e_42 p : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [P29Y, Finset.mem_filter, Finset.mem_Icc] at hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have hU_le_RHS : (∏ u ∈ U_n, u).factorization p ≤ RHS.factorization p := by
      dsimp only [RHS]; rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply]; omega
    have hle := hmid_41_gad_le p hp.2 hp.1.1 hp.1.2
    have he_cast : ((∏ u ∈ U_n, u).factorization p : ℝ) -
        ((∏ b ∈ T_mid, b).factorization p : ℝ) -
        ((∏ b ∈ T_41, b).factorization p : ℝ) - (r_gad p : ℝ) ≤ (e_42 p : ℝ) := by
      have hnat : (∏ u ∈ U_n, u).factorization p ≤
          e_42 p + (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p + r_gad p := by
        dsimp only [e_42]; omega
      have hR : ((∏ u ∈ U_n, u).factorization p : ℝ) ≤
          (e_42 p : ℝ) + ((∏ b ∈ T_mid, b).factorization p : ℝ) +
          ((∏ b ∈ T_41, b).factorization p : ℝ) + (r_gad p : ℝ) := by exact_mod_cast hnat
      linarith
    have hmul := mul_le_mul_of_nonneg_right he_cast hlogp_nn
    linarith
  have htl_nn : 0 ≤ (t_n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  dsimp only [P29Y, U_n, M, r_gad] at hcomb ⊢
  linarith

/-- Pointwise assembly of the six disjoint stages into `Erdos390UpperGlue.exists_rep_of_six_stages`. -/
private lemma six_stage_assembly_at {n t_n M Y e2_res e3_res : ℕ}
    {T_mid T_41 T_42 T_tail T_gad R R3 S_primes S₀ : Finset ℕ}
    {c c' : ℕ → ℕ}
    (hM28 : 28 ≤ M) (hn400 : 400 ≤ n) (hY_14 : Y ≤ n / 14) (h29_Y : 29 ≤ Y)
    (hRR3_disj : Disjoint R R3) (hS_disj : Disjoint S_primes (R ∪ R3))
    (hR_prime : ∀ r ∈ R, r.Prime) (hR_ge29 : ∀ r ∈ R, 29 ≤ r)
    (hR3_prime : ∀ r' ∈ R3, r'.Prime) (hR3_ge29 : ∀ r' ∈ R3, 29 ≤ r')
    (hS_prime : ∀ q ∈ S_primes, q.Prime) (hS_ge29 : ∀ q ∈ S_primes, 29 ≤ q)
    (hTmid_sub : T_mid ⊆ Finset.Ioc n (2 * n))
    (hTmid_semi : ∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Y ∧ Y < p ∧ p ≤ n / 14 ∧ b = q * p)
    (hTmid_eq : ∀ p, p.Prime → Y < p → p ≤ n / 14 →
      (∏ b ∈ T_mid, b).factorization p =
        (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization p)
    (hTmid_zero_outer : ∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
      (∏ b ∈ T_mid, b).factorization p = 0)
    (hT12_le_rhs : ∀ q ∈ Erdos390UpperFlow.P9,
      (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q ≤
        (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q)
    (he2_le_resid : e2_res ≤
      (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization 2 -
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 2)
    (he3_le_resid : e3_res ≤
      (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization 3 -
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 3)
    (hT41_sub : T_41 ⊆ Finset.Ioc n (2 * n))
    (hT41_n4 : ∀ b ∈ T_41, ¬ (4 ∣ b))
    (hT41_smooth : ∀ b ∈ T_41, ∀ p, p.Prime → p ∣ b → p ≤ Y)
    (hT41_uniq : ∀ b ∈ T_41, ∃ q ∈ Erdos390Stage4Base.P9, ∀ q' ∈ Erdos390Stage4Base.P9, q' ∣ b ↔ q' = q)
    (hT41_P9 : ∀ q ∈ Erdos390Stage4Base.P9, (∏ b ∈ T_41, b).factorization q =
      ((Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization q -
        (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q) -
        (if q = 2 then e2_res else if q = 3 then e3_res else 0))
    (hT42_sub : T_42 ⊆ Finset.Ioc n (2 * n))
    (hT42_smooth : ∀ x ∈ T_42, ∀ p, p.Prime → p ∣ x → p ≤ Y)
    (hT42_rough : ∀ x ∈ T_42, ∀ p, p.Prime → p ∣ x → 29 ≤ p)
    (hmid_41_gad_le : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ b ∈ T_mid, b).factorization p + (∏ b ∈ T_41, b).factorization p +
        (if p ∈ R then 2 else if p ∈ R3 then 1 else 0) ≤
        (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization p)
    (hT42_fac : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ x ∈ T_42, x).factorization p + (if p ∈ S₀ then c p else 0) =
        (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t_n M, u).factorization p -
          (∏ b ∈ T_mid, b).factorization p - (∏ b ∈ T_41, b).factorization p -
          (if p ∈ R then 2 else if p ∈ R3 then 1 else 0))
    (hc'_eq : ∀ p, (if p ∈ S_primes then c' p else 0) = (if p ∈ S₀ then c p else 0))
    (hTtail_sub : T_tail ⊆ Finset.Ioc n (2 * n))
    (hTgad_sub : T_gad ⊆ Finset.Ioc n (2 * n))
    (hTtail_4 : ∀ b ∈ T_tail, 4 ∣ b)
    (hTgad_4 : ∀ b ∈ T_gad, 4 ∣ b)
    (hTtail_struct : ∀ b ∈ T_tail, (∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
      ∃ q ∈ S_primes, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = q))
    (hTgad_struct : ∀ b ∈ T_gad, (∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
      ∃ r ∈ R ∪ R3, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = r))
    (hprod5 : (∏ b ∈ T_tail, b) * (∏ b ∈ T_gad, b) =
      2 ^ e2_res * 3 ^ e3_res * (∏ q ∈ S_primes, q ^ c' q) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r')) :
    ∃ S ⊆ Finset.Ioc n (2 * n + t_n), ∏ x ∈ S, x = n ! := by
  refine Erdos390UpperGlue.exists_rep_of_six_stages hY_14 (Erdos390SmoothU.smoothU_subset n t_n M)
    (fun q hq => ⟨hS_prime q hq, by have := hS_ge29 q hq; omega⟩) hS_disj
    (Erdos390UpperFlow.T_12_subset n) hTmid_sub hT41_sub hT42_sub hTtail_sub hTgad_sub
    (fun x hx => Erdos390UpperGlue.T_12_has_prime_gt hx) ?_ ?_
    (fun x hx => ⟨hT42_smooth x hx, hT42_rough x hx⟩)
    (fun x hx => ⟨(hTtail_struct x hx).1, hTtail_4 x hx, (hTtail_struct x hx).2⟩)
    (fun x hx => ⟨(hTgad_struct x hx).1, hTgad_4 x hx, (hTgad_struct x hx).2⟩) ?_
  · intro x hx
    rcases hTmid_semi x hx with ⟨q, p, hqP, hpP, _, hqY, hYp, hp14, rfl⟩
    refine ⟨fun r hr hrqp => ?_, p, hpP, dvd_mul_left p q, hYp⟩
    rcases hr.dvd_mul.mp hrqp with hrq | hrp
    · rw [(Nat.prime_dvd_prime_iff_eq hr hqP).mp hrq]; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hr hpP).mp hrp]; exact hp14
  · intro x hx
    refine ⟨hT41_smooth x hx, hT41_n4 x hx, ?_⟩
    rcases hT41_uniq x hx with ⟨q, hq, hiff⟩
    exact ⟨q, hq, (hiff q hq).mpr rfl⟩
  · intro p hp
    have h5_fac := factorization_stage5_prod hTtail_sub hTgad_sub
      hR_prime hR3_prime hS_prime hprod5 p
    by_cases hp14 : n / 14 < p
    · have h12 := (Erdos390UpperGlue.factorization_rhs_eq_T_12_large (t := t_n) M hM28 hn400 hp hp14).symm
      have hmid0 := hTmid_zero_outer p hp (Or.inr hp14)
      have hpY : Y < p := by omega
      have h41_0 := factorization_prod_eq_zero_of_smooth hT41_sub hT41_smooth hp hpY
      have h42_0 := factorization_prod_eq_zero_of_smooth hT42_sub hT42_smooth hp hpY
      have htail_0 := factorization_prod_eq_zero_of_smooth hTtail_sub
        (fun x hx => (hTtail_struct x hx).1) hp hpY
      have hgad_0 := factorization_prod_eq_zero_of_smooth hTgad_sub
        (fun x hx => (hTgad_struct x hx).1) hp hpY
      omega
    · by_cases hpY : Y < p
      · have hp_le14 : p ≤ n / 14 := by omega
        have hp_notP9 : p ∉ Erdos390UpperFlow.P9 := fun h => by
          have := (Erdos390UpperFlow.P9_spec p h).2.2; omega
        have h12_0 := Erdos390UpperFlow.factorization_prod_T_12_small_nonP9 hn400 hp hp_le14 hp_notP9
        have hmid_eq := hTmid_eq p hp hpY hp_le14
        have h41_0 := factorization_prod_eq_zero_of_smooth hT41_sub hT41_smooth hp hpY
        have h42_0 := factorization_prod_eq_zero_of_smooth hT42_sub hT42_smooth hp hpY
        have htail_0 := factorization_prod_eq_zero_of_smooth hTtail_sub
          (fun x hx => (hTtail_struct x hx).1) hp hpY
        have hgad_0 := factorization_prod_eq_zero_of_smooth hTgad_sub
          (fun x hx => (hTgad_struct x hx).1) hp hpY
        omega
      · by_cases hp23 : p ≤ 23
        · have hpP9 : p ∈ Erdos390UpperFlow.P9 := Erdos390UpperFlow.prime_le_23_mem_P9 hp hp23
          have hmid0 := hTmid_zero_outer p hp (Or.inl hp23)
          have h42_0 := factorization_prod_eq_zero_of_rough hT42_sub hT42_rough hp hp23
          have h41_eq := hT41_P9 p hpP9
          have hnotS : p ∉ S_primes := fun h => by have := hS_ge29 p h; omega
          have hnotR : p ∉ R := fun h => by have := hR_ge29 p h; omega
          have hnotR3 : p ∉ R3 := fun h => by have := hR3_ge29 p h; omega
          have h12_le := hT12_le_rhs p hpP9
          simp only [hnotS, hnotR, hnotR3, ↓reduceIte, add_zero] at h5_fac
          by_cases hp2 : p = 2
          · subst hp2; simp at h5_fac h41_eq; omega
          · by_cases hp3 : p = 3
            · subst hp3; simp at h5_fac h41_eq; omega
            · simp [hp2, hp3] at h5_fac h41_eq; omega
        · have hp29 : 29 ≤ p := by
            have hnot24 : p ≠ 24 := fun h => by subst h; exact absurd hp (by decide)
            have hnot25 : p ≠ 25 := fun h => by subst h; exact absurd hp (by decide)
            have hnot26 : p ≠ 26 := fun h => by subst h; exact absurd hp (by decide)
            have hnot27 : p ≠ 27 := fun h => by subst h; exact absurd hp (by decide)
            have hnot28 : p ≠ 28 := fun h => by subst h; exact absurd hp (by decide)
            omega
          have hp_leY : p ≤ Y := by omega
          have hp_le14 : p ≤ n / 14 := by omega
          have hp_notP9 : p ∉ Erdos390UpperFlow.P9 := fun h => by
            have := (Erdos390UpperFlow.P9_spec p h).2.2; omega
          have h12_0 := Erdos390UpperFlow.factorization_prod_T_12_small_nonP9 hn400 hp hp_le14 hp_notP9
          have h42_eq := hT42_fac p hp hp29 hp_leY
          have hle_tot := hmid_41_gad_le p hp hp29 hp_leY
          have hp_ne2 : p ≠ 2 := by omega
          have hp_ne3 : p ≠ 3 := by omega
          simp only [hp_ne2, hp_ne3, ↓reduceIte, zero_add] at h5_fac
          rw [hc'_eq p] at h5_fac
          have hrgad_eq : (if p ∈ R then 2 else 0) + (if p ∈ R3 then 1 else 0) =
              if p ∈ R then 2 else if p ∈ R3 then 1 else 0 := by
            by_cases hpR : p ∈ R
            · have hpR3 : p ∉ R3 := Finset.disjoint_left.mp hRR3_disj hpR
              simp [hpR, hpR3]
            · simp [hpR]
          omega

/-- Six-stage upper-bound representation for small `0 < ε < 1 / 3201`, given `Stage42PackProp`. -/
theorem exists_rep_upper_small_of_stage42 (h42 : Stage42PackProp)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) :
    ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset ℕ,
        S ⊆ Finset.Ioc n
          (2 * n + Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))) ∧
        ∏ x ∈ S, x = n ! := by
  let M : ℕ := 2 * Erdos390UpperMid.M_cut
  let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
  let U : ℕ → Finset ℕ := fun n => Erdos390SmoothU.smoothU n (t n) M
  have hε100 : ε < 1 / 100 := by linarith
  have hM28 : 28 ≤ M := by have := Erdos390UpperMid.M_cut_ge; omega
  filter_upwards [
    eventually_stage_thresholds hε0 hε1,
    eventually_profile_thresholds hε0 hε1,
    exists_T_mid_profile_smoothU hε0 hε100,
    eventually_P9_residual_bounds hε0 hε1,
    Erdos390Stage4Base.stage41_P9_peeling_eventually_65_tight,
    Erdos390Stage5.exists_stage5_pools,
    Erdos390Stage5.stage5_reserves_eventually_le (δ := ε / 4) (by positivity),
    pad_S_primes_eventually,
    eventually_log_weight_bounds hε0 hε1,
    h42 hε0 hε1]
    with n hthr hprof hmid hP9 h41 hpools hres hpad hwt hpack42
  rcases hthr with ⟨hn400, h4310, hY_Mcut, hY_14, h4M_le_2nY, h2nY_lt, hhiB_le,
    h40_29, h50_Y, ht_le, ht_ge, ht_div_Y⟩
  rcases hprof with ⟨hqlo_4M, hqlo_le_nY, h252, ht_half⟩
  rcases hmid with ⟨T_mid, hTmid_sub, hTmid_semi, hTmid_eq, hTmid_zero_outer,
    hTmid_zero_band, hTmid_margin, hTmid_b1, hTmid_b2, hTmid_b3⟩
  rcases hP9 with ⟨hT12_le_rhs, hP9_ub, hP9_2_lb, hP9_3_lb⟩
  rcases hpools with ⟨R, R3, hR_sub, hR3_sub, hRR3_disj, hR_card, hR3_card, hpool_caps⟩
  set Y : ℕ := Erdos390UpperMid.Y n
  set loA : ℕ := ⌊(n : ℝ) ^ ((351 : ℝ) / 1000)⌋₊
  set hiB : ℕ := ⌊(n : ℝ) ^ ((649 : ℝ) / 1000)⌋₊
  set K_S : ℕ := ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊
  set RHS : ℕ := Nat.choose (2 * n) n * ∏ u ∈ U n, u
  have hne_ch : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hne_U : (∏ u ∈ U n, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  have hRHS_ge_U : ∀ p, (∏ u ∈ U n, u).factorization p ≤ RHS.factorization p := fun p => by
    dsimp only [RHS]
    rw [Nat.factorization_mul hne_ch hne_U, Finsupp.add_apply]
    omega
  -- Step 1: Precompute exact `{2, 3}` reserves using dummy finset of cardinality `K_S`.
  let S_dummy : Finset ℕ := Finset.range K_S
  have hSdummy_card : S_dummy.card = K_S := Finset.card_range K_S
  set e2_res : ℕ := Erdos390Stage5.e2_reserve n R R3 S_dummy
  set e3_res : ℕ := Erdos390Stage5.e3_reserve n R S_dummy
  have ⟨he2_res_leR, he3_res_leR⟩ := hres R R3 S_dummy hR_card.le hR3_card.le hSdummy_card.le
  have hden_nonneg : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    positivity
  have he2_le_resid :
      e2_res ≤ RHS.factorization 2 - (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 2 := by
    have hrew : (ε / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) =
        (ε / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hleR : (e2_res : ℝ) ≤
        ((RHS.factorization 2 - (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 2 : ℕ) : ℝ) := by
      linarith
    exact_mod_cast hleR
  have he3_le_resid :
      e3_res ≤ RHS.factorization 3 - (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 3 := by
    have hrew : (ε / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) =
        (ε / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hleR : (e3_res : ℝ) ≤
        ((RHS.factorization 3 - (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization 3 : ℕ) : ℝ) := by
      linarith
    exact_mod_cast hleR
  -- Step 2: Run Stage 4.1 (`stage41_P9_peeling_eventually_65_tight`) on `P9` residual targets.
  let target : ℕ → ℕ := fun q =>
    (RHS.factorization q - (∏ x ∈ Erdos390UpperFlow.T_12 n, x).factorization q) -
      (if q = 2 then e2_res else if q = 3 then e3_res else 0)
  have htarget_ub : ∀ q ∈ Erdos390Stage4Base.P9,
      (target q : ℝ) ≤ (1 / 3100 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)) := by
    intro q hq
    exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (hP9_ub q hq)
  have htarget_ub310 : ∀ q ∈ Erdos390Stage4Base.P9,
      (target q : ℝ) ≤ (1 / 310 : ℝ) / ((q : ℝ) - 1) * ((n : ℝ) / Real.log (n : ℝ)) := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Erdos390UpperFlow.P9_spec q hq).2.1
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    exact (htarget_ub q hq).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) hden_nonneg)
  let e_ceil : ℕ → ℕ := fun p =>
    Nat.ceil ((139 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) / (p : ℝ))
  obtain ⟨T_41, hT41_sub, hT41_n4, hT41_smooth, hT41_uniq, hT41_P9, hT41_ge29⟩ :=
    h41 target e_ceil htarget_ub (fun p _ _ _ => Nat.le_ceil _)
  -- Step 3: Form exact Stage 4.2 demand `e_42` and run Stage 4.2 (`hpack42`).
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hloA_le40 : loA ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have h50_le_hiB : ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ ≤ hiB :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have ⟨hmid_41_gad_le, he42_ub, he42_lb, he42_hi_lb⟩ :=
    stage42_demand_bounds (by omega : 2 ≤ n) hY_Mcut h4M_le_2nY h2nY_lt hloA_le40 h50_le_hiB
      ht_le ht_ge ht_div_Y hR_sub hR3_sub hRHS_ge_U hTmid_zero_band hTmid_margin hT41_ge29
  rcases hwt with ⟨hwt_ord, hθ_bd, hU_card, hP9_wt, hYsq, h353, hθB, hP1, hP2, hP3, hP4,
    hlog2nY, hpi14, hlog2n, hrgad_bd⟩
  have hrgad_bd' : ((2 * R.card + R3.card : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      (2 / 1000 : ℝ) * (t n : ℝ) * Real.log (n : ℝ) := by
    rw [hR_card, hR3_card]; exact hrgad_bd
  have he42_wt := stage42_log_weight_lower_bound hn400 hwt_ord rfl ht_ge hθ_bd hU_card hP9_wt
    hYsq h353 hθB hP1 hP2 hP3 hP4 hlog2nY hpi14 hlog2n hrgad_bd'
    hTmid_sub hTmid_semi hTmid_eq hT41_sub hT41_uniq hT41_P9 htarget_ub310 hmid_41_gad_le
  have hY_pos : 0 < Y := by have := hwt_ord.1; omega
  have h40_50 : ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (50 / 100 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have h2nY_le_Y : 2 * (n / Y) ≤ Y := by omega
  have ⟨he42_b1, he42_b2, he42_b3⟩ :=
    stage42_profile_bounds rfl (by omega : 2 ≤ n) hY_pos hY_Mcut h4M_le_2nY h2nY_le_Y h2nY_lt hloA_le40
      ht_le ht_ge ht_div_Y hqlo_4M hqlo_le_nY h252 ht_half hR_sub hR3_sub
      hTmid_b1 hTmid_b2 hTmid_b3 hT41_ge29 hmid_41_gad_le
  obtain ⟨T_42, S₀, c, hT42_sub, hT42_smooth, hT42_rough, hS₀_sub, hS₀_disj, hS₀_card,
    hc_le10, hT42_fac⟩ :=
    hpack42 R R3 hR_sub hR3_sub hRR3_disj hR_card hR3_card _ he42_ub he42_lb he42_hi_lb he42_wt
      he42_b1 he42_b2 he42_b3
  -- Step 4: Pad `S₀` to exact cardinality `K_S` and run Stage 5 (`stage5_absorb_tail_and_23`).
  obtain ⟨S_primes, c', hS_sub, hS_disj, hS_card, hc'_le10, hc'_eq⟩ :=
    hpad R R3 S₀ c hR_sub hR3_sub hS₀_sub hS₀_disj hS₀_card hc_le10
  have hR_prime : ∀ r ∈ R, r.Prime := fun r hr => (Finset.mem_filter.mp (hR_sub hr)).2
  have hR_ge29 : ∀ r ∈ R, 29 ≤ r := fun r hr => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1).1; omega
  have hR_leY : ∀ r ∈ R, r ≤ Y := fun r hr => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub hr)).1).2; omega
  have hR3_prime : ∀ r' ∈ R3, r'.Prime := fun r' hr' => (Finset.mem_filter.mp (hR3_sub hr')).2
  have hR3_ge29 : ∀ r' ∈ R3, 29 ≤ r' := fun r' hr' => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3_sub hr')).1).1; omega
  have hR3_leY : ∀ r' ∈ R3, r' ≤ Y := fun r' hr' => by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3_sub hr')).1).2; omega
  have hS_prime : ∀ q ∈ S_primes, q.Prime := fun q hq => (Finset.mem_filter.mp (hS_sub hq)).2
  have hS_ge29 : ∀ q ∈ S_primes, 29 ≤ q := fun q hq =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub hq)).1).1
  have hS_leY : ∀ q ∈ S_primes, q ≤ Y := fun q hq =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub hq)).1).2
  have ⟨hcap3, hcap2⟩ := hpool_caps S_primes hS_card.le
  obtain ⟨T_tail, T_gad, hTtail_sub, hTgad_sub, hTtail_4, hTgad_4, hTtail_struct, hTgad_struct,
    _, hprod5⟩ :=
    Erdos390Stage5.stage5_absorb_tail_and_23 h4310 R R3 S_primes
      hR_prime (fun r hr => by have := hR_ge29 r hr; omega) hR_leY
      hR3_prime (fun r' hr' => by have := hR3_ge29 r' hr'; omega) hR3_leY
      hS_prime (fun q hq => by have := hS_ge29 q hq; omega) hS_leY
      hRR3_disj hS_disj hcap3 hcap2 c' hc'_le10
  have he2_eq : Erdos390Stage5.e2_reserve n R R3 S_primes = e2_res := by
    simp [e2_res, Erdos390Stage5.e2_reserve, hS_card, hSdummy_card]
  have he3_eq : Erdos390Stage5.e3_reserve n R S_primes = e3_res := by
    simp [e3_res, Erdos390Stage5.e3_reserve, hS_card, hSdummy_card]
  rw [he2_eq, he3_eq] at hprod5
  -- Step 5: Assemble all 6 disjoint stages into `Erdos390UpperGlue.exists_rep_of_six_stages`.
  exact six_stage_assembly_at hM28 hn400 hY_14 (by omega) hRR3_disj hS_disj
    hR_prime hR_ge29 hR3_prime hR3_ge29 hS_prime hS_ge29
    hTmid_sub hTmid_semi hTmid_eq hTmid_zero_outer
    hT12_le_rhs he2_le_resid he3_le_resid
    hT41_sub hT41_n4 hT41_smooth hT41_uniq hT41_P9
    hT42_sub hT42_smooth hT42_rough hmid_41_gad_le hT42_fac hc'_eq
    hTtail_sub hTgad_sub hTtail_4 hTgad_4 hTtail_struct hTgad_struct hprod5

/-- Full asymptotic upper-bound representation for all `ε > 0`, given `Stage42PackProp`,
matching `Erdos390Bridge.erdos_390_of_upper` definitionally. -/
theorem exists_rep_upper_of_stage42 (h42 : Stage42PackProp) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset ℕ,
        S ⊆ Finset.Ioc n
          (2 * n + Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))) ∧
        ∏ x ∈ S, x = n ! := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 3202)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 / 3201 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  filter_upwards [exists_rep_upper_small_of_stage42 h42 hε'0 hε'1, eventually_gt_atTop 1]
    with n hS hn
  rcases hS with ⟨S, hS_sub, hS_prod⟩
  refine ⟨S, hS_sub.trans (Finset.Ioc_subset_Ioc_right ?_), hS_prod⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hfl_le : Nat.floor ((Erdos390Lower.C0 + ε') * (n : ℝ) / Real.log (n : ℝ)) ≤
      Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)) := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hn_nonneg) hlog_pos.le
  omega

end Erdos390Upper
