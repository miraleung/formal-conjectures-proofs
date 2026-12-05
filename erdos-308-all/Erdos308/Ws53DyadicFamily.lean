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
public import Erdos308.Ws53ClearingCore
public import Erdos308.Ws53Olson
public import Erdos308.Ws53DyadicFourier
public import Erdos308.Ws53SmallLoss

/-!
# Erdős Problem 308: Dyadic Prime-Chain `ClearingFamily` Construction and Reservoir Bound

Constructs the concrete `ClearingFamily N (N / (2^a * M))` combining `smallRes` (`p ≤ √N`)
with `2^s`-scaled dyadic prime-chain reservoirs `2^s • dyadicSet M_min M a` (`√N < p ≤ N / L₀`),
and proves its exact harmonic-sum upper bound splitting into `R_small + R_large_dyadic`.
-/

@[expose] public section

namespace Erdos308Ws53DyadicFamily

open Erdos308Ws53ClearingCore Erdos308Ws53Olson Erdos308Ws53DyadicFourier Erdos308Ws53SmallLoss

/-- Power-of-two shift scaling `dyadicSet M_min M a` close to `N / p`. -/
def dyadicShift (N M a p : ℕ) : ℕ :=
  Nat.log 2 ((N / p) / (2 ^ a * M))

/-- Clearing reservoir for `(p, e)`: uses `smallRes` for `p ≤ √N` and `2^s`-scaled `dyadicSet`
for `√N < p`. -/
def dyadicRes (N M_min M a p e : ℕ) : Finset ℕ :=
  if p ≤ Nat.sqrt N then
    Erdos308Ws53SmallLoss.smallRes N p e
  else
    (Erdos308Ws53DyadicFourier.dyadicSet M_min M a).image
      (fun m => 2 ^ dyadicShift N M a p * m)

/-! ### Helper lemmas for the small-prime and large-prime branches -/

private lemma smallRes_covers {N p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ r : ZMod p, ∃ S ⊆ smallRes N p e, ∑ m ∈ S, ((m : ZMod p)⁻¹) = r := by
  have : Fact p.Prime := ⟨hp⟩
  intro r
  set b := smallShift N p e
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2b_ne : ((2 ^ b : ℕ) : ZMod p) ≠ 0 := by
    push_cast
    exact pow_ne_zero b h2_ne
  have hKb := smallK_bounds hp hp3
  have hlo : 1 ≤ p - smallK p := by omega
  have hhi : p - 1 < p := by omega
  have hlen : p - 1 + 1 - (p - smallK p) = smallK p := by omega
  have hcard :
      (p = 3 ∧ 2 ≤ p - 1 + 1 - (p - smallK p)) ∨
      (p = 5 ∧ 4 ≤ p - 1 + 1 - (p - smallK p)) ∨
      (7 ≤ p ∧ 4 * p - 3 ≤ (p - 1 + 1 - (p - smallK p)) ^ 2) := by
    simpa [hlen] using hKb.2
  obtain ⟨S₀, hS₀sub, hS₀sum⟩ :=
    zmod_inv_Icc_subsetSum_eq_univ hp hp3 (p - smallK p) (p - 1) hlo hhi hcard
      (((2 ^ b : ℕ) : ZMod p) * r)
  refine ⟨S₀.image (fun m₀ => 2 ^ b * m₀), Finset.image_subset_image hS₀sub, ?_⟩
  rw [Finset.sum_image]
  · have hterm : ∀ m₀ : ℕ, (((2 ^ b * m₀ : ℕ) : ZMod p)⁻¹) =
        (((2 ^ b : ℕ) : ZMod p)⁻¹) * ((m₀ : ZMod p)⁻¹) := by
      intro m₀
      push_cast
      rw [mul_inv]
    simp_rw [hterm, ← Finset.mul_sum, hS₀sum]
    exact inv_mul_cancel_left₀ h2b_ne r
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hxy

private lemma pow_succ_le_of_le_sqrt {N p e : ℕ} (hp_le : p ≤ Nat.sqrt N)
    (hor : e = 1 ∨ p ^ (e + 1) ≤ N) : p ^ (e + 1) ≤ N := by
  rcases hor with rfl | h
  · calc p ^ (1 + 1) = p * p := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hp_le hp_le
      _ ≤ N := Nat.sqrt_le N
  · exact h

private lemma exp_eq_one_of_sqrt_lt {N p e : ℕ} (he : 1 ≤ e) (hp_gt : Nat.sqrt N < p)
    (hor : e = 1 ∨ p ^ (e + 1) ≤ N) : e = 1 := by
  rcases hor with rfl | h
  · rfl
  · exfalso
    have hlt : N < p * p := by
      calc N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
        _ ≤ p * p := Nat.mul_le_mul hp_gt hp_gt
    have hp_pos : 0 < p := by omega
    have h2 : p * p ≤ p ^ (e + 1) := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp_pos (by omega)
    omega

private lemma dyadic_denom_bound {N L₀ p : ℕ} (hL0_pos : 0 < L₀) (hp_pos : 0 < p)
    (_hp_le : p ≤ N / L₀) :
    N / L₀ < 2 * (p * 2 ^ Nat.log 2 ((N / p) / L₀)) := by
  set q := (N / p) / L₀
  set s := Nat.log 2 q
  have hq_lt : q < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
  have hNp_lt : N / p < (q + 1) * L₀ := by
    have hdiv : L₀ * q + (N / p) % L₀ = N / p := Nat.div_add_mod (N / p) L₀
    have hmod : (N / p) % L₀ < L₀ := Nat.mod_lt (N / p) hL0_pos
    nlinarith
  have hNp_succ : N / p + 1 ≤ 2 ^ (s + 1) * L₀ := by
    have h1 : (q + 1) * L₀ ≤ 2 ^ (s + 1) * L₀ := Nat.mul_le_mul_right L₀ hq_lt
    omega
  have hN_lt : N < p * (N / p + 1) := by
    have hdiv := Nat.div_add_mod N p
    have hmod := Nat.mod_lt N hp_pos
    nlinarith
  have hN_lt2 : N < L₀ * (2 * (p * 2 ^ s)) := by
    calc N < p * (N / p + 1) := hN_lt
      _ ≤ p * (2 ^ (s + 1) * L₀) := Nat.mul_le_mul_left p hNp_succ
      _ = L₀ * (2 * (p * 2 ^ s)) := by rw [pow_succ]; ring
  have hNL0_le : L₀ * (N / L₀) ≤ N := Nat.mul_div_le N L₀
  have hmul_lt : L₀ * (N / L₀) < L₀ * (2 * (p * 2 ^ s)) := lt_of_le_of_lt hNL0_le hN_lt2
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-! ### Concrete `ClearingFamily` construction -/

/-- The concrete `ClearingFamily N (N / (2^a * M))` combining `smallRes` for `p ≤ √N` with
`2^s`-scaled dyadic prime-chain reservoirs `dyadicSet M_min M a` for `√N < p ≤ N / (2^a * M)`. -/
def dyadicFamily (N M_min M a : ℕ) (_hN : 70000 ≤ N)
    (hMmin : 3 ≤ M_min) (hM : M_min < M) (ha : 2 ≤ a)
    (hL0_sq : (2 ^ a * M) * (2 ^ a * M) < N)
    (hcov : ∀ p s, p.Prime → Nat.sqrt N < p → p ≤ N / (2 ^ a * M) →
      ∀ r : ZMod p,
        ∃ S : Finset ℕ, S ⊆ (Erdos308Ws53DyadicFourier.dyadicSet M_min M a).image (fun m => 2 ^ s * m) ∧
          ∑ m ∈ S, ((m : ZMod p)⁻¹) = r) :
    Erdos308Ws53ClearingCore.ClearingFamily N (N / (2 ^ a * M)) where
  res := dyadicRes N M_min M a
  mem_pos := by
    rintro ⟨p, e⟩ hpe m hm
    rcases mem_activePairs.mp hpe with ⟨hp, hp3, -, -, -, -⟩
    dsimp only [dyadicRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_mem_pos hp hp3 hm
    · rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
      have hm₀_pos : 1 ≤ m₀ := (Finset.mem_Icc.mp (dyadicSet_subset_Icc M_min M a hm₀)).1
      exact Nat.mul_pos (pow_pos (by omega) _) hm₀_pos
  mul_le := by
    rintro ⟨p, e⟩ hpe m hm
    rcases mem_activePairs.mp hpe with ⟨hp, hp3, hpy, he1, hpeN, hor⟩
    dsimp only [dyadicRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_mul_le hp3 (pow_succ_le_of_le_sqrt hp_le hor) hm
    · push Not at hp_le
      have he_eq : e = 1 := exp_eq_one_of_sqrt_lt he1 hp_le hor
      subst he_eq
      rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
      set L₀ := 2 ^ a * M
      have hL0_pos : 0 < L₀ := Nat.mul_pos (pow_pos (by omega) a) (by omega)
      have hm₀_le : m₀ ≤ L₀ := (Finset.mem_Icc.mp (dyadicSet_subset_Icc M_min M a hm₀)).2
      have hpL0_le : p * L₀ ≤ N := by
        calc p * L₀ ≤ (N / L₀) * L₀ := Nat.mul_le_mul_right L₀ hpy
          _ ≤ N := Nat.div_mul_le_self N L₀
      have hL0_le_Np : L₀ ≤ N / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hpL0_le)
      have hq_pos : 0 < (N / p) / L₀ := Nat.div_pos hL0_le_Np hL0_pos
      have hpow_le : 2 ^ dyadicShift N M a p ≤ (N / p) / L₀ :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
      calc p ^ 1 * (2 ^ dyadicShift N M a p * m₀)
          = p * (2 ^ dyadicShift N M a p * m₀) := by rw [pow_one]
        _ ≤ p * (((N / p) / L₀) * L₀) :=
            Nat.mul_le_mul_left p (Nat.mul_le_mul hpow_le hm₀_le)
        _ ≤ p * (N / p) := Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)
        _ ≤ N := Nat.mul_div_le N p
  prime_factors_lt := by
    rintro ⟨p, e⟩ hpe m hm q hq hqdvd
    rcases mem_activePairs.mp hpe with ⟨hp, hp3, -, -, -, -⟩
    dsimp only [dyadicRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_prime_factors_lt hp hp3 hm hq hqdvd
    · push Not at hp_le
      rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
      rcases hq.dvd_mul.mp hqdvd with hq2 | hqm₀
      · have hq_le_2 : q ≤ 2 := Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hq2)
        omega
      · have hq_le_M : q ≤ M := dyadicSet_prime_dvd_le (by omega) hm₀ hq hqm₀
        have hM_lt_L0 : M < 2 ^ a * M := by
          have h2a : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
          nlinarith
        have hL0_le_sqrt : 2 ^ a * M ≤ Nat.sqrt N := Nat.le_sqrt.mpr (le_of_lt hL0_sq)
        omega
  not_forbidden := by
    rintro ⟨p, e⟩ hpe m hm hforb
    rcases mem_activePairs.mp hpe with ⟨hp, hp3, -, he1, -, hor⟩
    rcases mem_forbiddenPowSet.mp hforb with
      ⟨-, -, q, f, hq, hq3, -, hf2, hqf_le, hN_lt, hqfdvd⟩
    dsimp only [dyadicRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_not_forbidden hp hp3 he1 (pow_succ_le_of_le_sqrt hp_le hor) hm
        hq hq3 hf2 hqf_le hN_lt hqfdvd
    · push Not at hp_le
      have he_eq : e = 1 := exp_eq_one_of_sqrt_lt he1 hp_le hor
      subst he_eq
      rw [pow_one] at hqfdvd
      rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
      by_cases hqp : q = p
      · subst hqp
        have hq2_dvd : q ^ 2 ∣ q * (2 ^ dyadicShift N M a q * m₀) :=
          dvd_trans (pow_dvd_pow q hf2) hqfdvd
        rw [sq] at hq2_dvd
        have hq_dvd_prod : q ∣ 2 ^ dyadicShift N M a q * m₀ :=
          (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_dvd
        rcases hq.dvd_mul.mp hq_dvd_prod with hq2 | hqm₀
        · have : q ≤ 2 := Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hq2)
          omega
        · have hq_le_M : q ≤ M := dyadicSet_prime_dvd_le (by omega) hm₀ hq hqm₀
          have h2a : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
          have hL0_le_sqrt : 2 ^ a * M ≤ Nat.sqrt N := Nat.le_sqrt.mpr (le_of_lt hL0_sq)
          nlinarith
      · have hcop : Nat.Coprime (q ^ f) p :=
          (hq.coprime_iff_not_dvd.mpr
            (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))).pow_left f
        have hqf_dvd : q ^ f ∣ 2 ^ dyadicShift N M a p * m₀ :=
          hcop.dvd_of_dvd_mul_left hqfdvd
        have hq2_dvd : q ^ 2 ∣ 2 ^ dyadicShift N M a p * m₀ :=
          dvd_trans (pow_dvd_pow q hf2) hqf_dvd
        exact dyadicSet_no_odd_sq_dvd hm₀ hq (by omega) hq2_dvd
  covers := by
    rintro ⟨p, e⟩ hpe r
    rcases mem_activePairs.mp hpe with ⟨hp, hp3, hpy, -, -, -⟩
    dsimp only [dyadicRes]
    split_ifs with hp_le
    · exact smallRes_covers hp hp3 r
    · push Not at hp_le
      exact hcov p (dyadicShift N M a p) hp hp_le hpy r

/-! ### Harmonic-sum upper bound on `reservoirUnion (dyadicFamily ...)` -/

/-- Exact harmonic-sum upper bound on the total clearing reservoir of `dyadicFamily`, splitting
into the small-prime contribution `≤ 2 / N^(1/4)` and the large-prime dyadic prime-chain
contribution `≤ 2 · H(dyadicSet) · π((√N, N/L₀]) / (N/L₀)`. -/
theorem dyadicFamily_reservoirUnion_sum_le (N M_min M a : ℕ) (hN : 70000 ≤ N)
    (hMmin : 3 ≤ M_min) (hM : M_min < M) (ha : 2 ≤ a)
    (hL0_sq : (2 ^ a * M) * (2 ^ a * M) < N)
    (hcov : ∀ p s, p.Prime → Nat.sqrt N < p → p ≤ N / (2 ^ a * M) →
      ∀ r : ZMod p,
        ∃ S : Finset ℕ, S ⊆ (Erdos308Ws53DyadicFourier.dyadicSet M_min M a).image (fun m => 2 ^ s * m) ∧
          ∑ m ∈ S, ((m : ZMod p)⁻¹) = r) :
    ∑ n ∈ Erdos308Ws53ClearingCore.reservoirUnion
        (dyadicFamily N M_min M a hN hMmin hM ha hL0_sq hcov), (1 : ℝ) / n
    ≤ (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) +
      2 * (∑ m ∈ Erdos308Ws53DyadicFourier.dyadicSet M_min M a, (1 : ℝ) / m) *
      ((((Finset.Ioc (Nat.sqrt N) (N / (2 ^ a * M))).filter Nat.Prime).card : ℝ) /
        ((N / (2 ^ a * M) : ℕ) : ℝ)) := by
  set L₀ := 2 ^ a * M
  set F := dyadicFamily N M_min M a hN hMmin hM ha hL0_sq hcov
  have hL0_pos : 0 < L₀ := Nat.mul_pos (pow_pos (by omega) a) (by omega)
  -- Step 1: Decompose `reservoirUnion F` into disjoint active pairs, then split at `p ≤ √N`.
  rw [reservoirUnion, Finset.sum_biUnion (reservoirSet_pairwiseDisjoint F)]
  rw [← Finset.sum_filter_add_sum_filter_not (activePairs N (N / L₀)) (fun pe => pe.1 ≤ Nat.sqrt N)]
  -- Step 2: Bound the small-prime part (`p ≤ √N`) by `sum_smallPrimeRes_le`.
  have hsmall :
      ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => pe.1 ≤ Nat.sqrt N),
        ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n
      ≤ (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
    set B_small :=
      ((Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime ×ˢ Finset.Icc 1 (Nat.log 2 N)).filter
        (fun pe => pe.1 ^ (pe.2 + 1) ≤ N)
    have hsub : (activePairs N (N / L₀)).filter (fun pe => pe.1 ≤ Nat.sqrt N) ⊆ B_small := by
      rintro ⟨p, e⟩ hpe
      rw [Finset.mem_filter] at hpe
      rcases mem_activePairs.mp hpe.1 with ⟨hp, hp3, -, he1, hpeN, hor⟩
      have hpe_succ : p ^ (e + 1) ≤ N := pow_succ_le_of_le_sqrt hpe.2 hor
      have he_log : e ≤ Nat.log 2 N := by
        apply Nat.le_log_of_pow_le (by norm_num)
        exact le_trans (Nat.pow_le_pow_left (by omega) e) hpeN
      simp only [B_small, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hp3, hpe.2⟩, hp⟩, ⟨he1, he_log⟩⟩, hpe_succ⟩
    have hrewrite :
        ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => pe.1 ≤ Nat.sqrt N),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n =
        ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => pe.1 ≤ Nat.sqrt N),
          ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun pe hpe => ?_
      rw [Finset.mem_filter] at hpe
      have hp := (mem_activePairs.mp hpe.1).1
      have hres : F.res pe.1 pe.2 = smallRes N pe.1 pe.2 := by
        show dyadicRes N M_min M a pe.1 pe.2 = smallRes N pe.1 pe.2
        simp [dyadicRes, hpe.2]
      rw [reservoirSet, hres, Finset.sum_image]
      intro a₁ _ a₂ _ hab
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hab
    rw [hrewrite]
    have hle_B :
        ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => pe.1 ≤ Nat.sqrt N),
          ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) ≤
        ∑ pe ∈ B_small,
          ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have hB_eq :
        ∑ pe ∈ B_small,
          ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) =
        ∑ p ∈ (Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime,
          ∑ e ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N),
            ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) := by
      dsimp only [B_small]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
    exact le_trans hle_B (hB_eq ▸ sum_smallPrimeRes_le N hN)
  -- Step 3: Bound the large-prime part (`√N < p ≤ N / L₀`).
  have hlarge :
      ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => ¬ pe.1 ≤ Nat.sqrt N),
        ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n
      ≤ 2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m) *
        ((((Finset.Ioc (Nat.sqrt N) (N / L₀)).filter Nat.Prime).card : ℝ) /
          ((N / L₀ : ℕ) : ℝ)) := by
    set P_large := (Finset.Ioc (Nat.sqrt N) (N / L₀)).filter Nat.Prime
    have hsub :
        (activePairs N (N / L₀)).filter (fun pe => ¬ pe.1 ≤ Nat.sqrt N) ⊆
          P_large.image (fun p => (p, 1)) := by
      rintro ⟨p, e⟩ hpe
      rw [Finset.mem_filter] at hpe
      rcases mem_activePairs.mp hpe.1 with ⟨hp, -, hpy, he1, -, hor⟩
      have hp_gt : Nat.sqrt N < p := lt_of_not_ge hpe.2
      have he_eq : e = 1 := exp_eq_one_of_sqrt_lt he1 hp_gt hor
      subst he_eq
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hpy⟩, hp⟩, rfl⟩
    have hle_img :
        ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => ¬ pe.1 ≤ Nat.sqrt N),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n ≤
        ∑ pe ∈ P_large.image (fun p => (p, 1)),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have himg_eq :
        ∑ pe ∈ P_large.image (fun p => (p, 1)),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n =
        ∑ p ∈ P_large, ∑ n ∈ reservoirSet F p 1, (1 : ℝ) / n := by
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ hab
      exact (Prod.mk.inj hab).1
    have hNL0_pos_nat : 0 < N / L₀ := by
      apply Nat.div_pos _ hL0_pos
      have : L₀ ≤ L₀ * L₀ := Nat.le_mul_self L₀
      omega
    have hNL0_pos : (0 : ℝ) < ((N / L₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hNL0_pos_nat
    have hHD_nonneg : 0 ≤ ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hterm_le : ∀ p ∈ P_large,
        ∑ n ∈ reservoirSet F p 1, (1 : ℝ) / n ≤
          2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m) / ((N / L₀ : ℕ) : ℝ) := by
      intro p hp_mem
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_ioc, hp⟩
      rcases Finset.mem_Ioc.mp hp_ioc with ⟨hp_gt, hp_le⟩
      have hnot_le : ¬ p ≤ Nat.sqrt N := not_le.mpr hp_gt
      have hres : F.res p 1 =
          (dyadicSet M_min M a).image (fun m => 2 ^ dyadicShift N M a p * m) := by
        show dyadicRes N M_min M a p 1 = _
        simp [dyadicRes, hnot_le]
      rw [reservoirSet, hres, Finset.sum_image, Finset.sum_image]
      · have hfactor :
            ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / ((p ^ 1 * (2 ^ dyadicShift N M a p * m) : ℕ) : ℝ) =
              ((1 : ℝ) / ((p * 2 ^ dyadicShift N M a p : ℕ) : ℝ)) *
                ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [pow_one]
          push_cast
          ring
        rw [hfactor]
        have hnat_bound : N / L₀ < 2 * (p * 2 ^ dyadicShift N M a p) :=
          dyadic_denom_bound hL0_pos hp.pos hp_le
        have hden_pos : (0 : ℝ) < ((p * 2 ^ dyadicShift N M a p : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hp.pos (pow_pos (by omega) _))
        have hinv_le :
            (1 : ℝ) / ((p * 2 ^ dyadicShift N M a p : ℕ) : ℝ) ≤ 2 / ((N / L₀ : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hden_pos hNL0_pos]
          have hR : ((N / L₀ : ℕ) : ℝ) ≤ 2 * ((p * 2 ^ dyadicShift N M a p : ℕ) : ℝ) := by
            exact_mod_cast le_of_lt hnat_bound
          linarith
        calc ((1 : ℝ) / ((p * 2 ^ dyadicShift N M a p : ℕ) : ℝ)) *
              ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / (m : ℝ)
            ≤ (2 / ((N / L₀ : ℕ) : ℝ)) * ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / (m : ℝ) :=
              mul_le_mul_of_nonneg_right hinv_le hHD_nonneg
          _ = 2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / (m : ℝ)) / ((N / L₀ : ℕ) : ℝ) := by
              ring
      · intro a₁ _ a₂ _ hab
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hab
      · intro a₁ _ a₂ _ hab
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 1) hab
    calc ∑ pe ∈ (activePairs N (N / L₀)).filter (fun pe => ¬ pe.1 ≤ Nat.sqrt N),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n
        ≤ ∑ p ∈ P_large, ∑ n ∈ reservoirSet F p 1, (1 : ℝ) / n := himg_eq ▸ hle_img
      _ ≤ ∑ _p ∈ P_large,
          2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m) / ((N / L₀ : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = (P_large.card : ℝ) *
          (2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m) / ((N / L₀ : ℕ) : ℝ)) := by
          simp
      _ = 2 * (∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m) *
          ((P_large.card : ℝ) / ((N / L₀ : ℕ) : ℝ)) := by
          ring
  linarith

end Erdos308Ws53DyadicFamily
