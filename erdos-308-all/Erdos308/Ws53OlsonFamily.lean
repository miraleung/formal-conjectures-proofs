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
public import Erdos308.Ws53SmallLoss

/-!
# Erdős Problem 308: Olson `ClearingFamily` Construction and Reservoir Bound

Constructs the concrete `ClearingFamily N y` combining `smallRes` (`p ≤ √N`) with
upper-interval Olson reservoirs `[⌊N/p⌋ - K(p) + 1, ⌊N/p⌋]` (`√N < p ≤ y`), and proves
its exact harmonic-sum upper bound splitting into `R_small + R_large_olson`.
-/

@[expose] public section

namespace Erdos308Ws53OlsonFamily

open Erdos308Ws53ClearingCore Erdos308Ws53Olson Erdos308Ws53SmallLoss

/-- Concrete clearing reservoir for `(p, e)`: uses `smallRes N p e` for `p ≤ √N` and the
upper Olson interval `[⌊N/p⌋ - smallK p + 1, ⌊N/p⌋]` for `p > √N`. -/
def olsonRes (N p e : ℕ) : Finset ℕ :=
  if p ≤ Nat.sqrt N then
    Erdos308Ws53SmallLoss.smallRes N p e
  else
    Finset.Icc (N / p - Erdos308Ws53SmallLoss.smallK p + 1) (N / p)

section Helpers

private lemma pow_succ_le_of_le_sqrt {N y p e : ℕ}
    (hpe : (p, e) ∈ activePairs N y) (hp_le : p ≤ Nat.sqrt N) :
    p ^ (e + 1) ≤ N := by
  rcases (mem_activePairs.mp hpe).2.2.2.2.2 with rfl | hsucc
  · rw [pow_two]
    exact Nat.le_sqrt.mp hp_le
  · exact hsucc

private lemma lt_sq_of_sqrt_lt {N p : ℕ} (hp_gt : Nat.sqrt N < p) : N < p ^ 2 := by
  have h1 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  have h2 : Nat.sqrt N + 1 ≤ p := hp_gt
  have h3 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ p * p := Nat.mul_le_mul h2 h2
  rw [sq]
  exact lt_of_lt_of_le h1 h3

private lemma eq_one_of_sqrt_lt {N y p e : ℕ}
    (hpe : (p, e) ∈ activePairs N y) (hp_gt : Nat.sqrt N < p) : e = 1 := by
  have hinfo := mem_activePairs.mp hpe
  have hp : p.Prime := hinfo.1
  have he1 : 1 ≤ e := hinfo.2.2.2.1
  have hpeN : p ^ e ≤ N := hinfo.2.2.2.2.1
  have hsq : N < p ^ 2 := lt_sq_of_sqrt_lt hp_gt
  by_contra hne
  have he2 : 2 ≤ e := by omega
  have hle : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
  omega

private lemma seven_le_of_sqrt_lt {N p : ℕ} (hN : 70000 ≤ N) (hp_gt : Nat.sqrt N < p) :
    7 ≤ p := by
  have hsq : 264 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  omega

private lemma div_lt_of_sqrt_lt {N p : ℕ} (hp_gt : Nat.sqrt N < p) : N / p < p := by
  have hsq : N < p * p := by simpa [sq] using lt_sq_of_sqrt_lt hp_gt
  exact Nat.div_lt_of_lt_mul hsq

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := sum_union_le_of_nonneg (t a) (s.biUnion t) f hf
    linarith

private lemma sum_inv_Icc_le_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (m : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  induction b, hab using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, div_self (ne_of_gt ha_pos), Real.log_one]
  | succ k hk ih =>
    have hIcc : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hinv := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hinv
      have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hlog_eq : Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) =
        Real.log ((k : ℝ) / (a : ℝ)) + (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
      rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt ha_pos),
          Real.log_div (ne_of_gt hk_pos) (ne_of_gt ha_pos)]
      ring
    linarith

end Helpers

/-- Concrete `ClearingFamily N y` built from `smallRes` (`p ≤ √N`) and upper-interval Olson
reservoirs (`√N < p ≤ y`). -/
def olsonFamily (N y : ℕ) (hN : 70000 ≤ N) (hy : y ≤ N)
    (hy_olson : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y →
      Erdos308Ws53SmallLoss.smallK p + 1 ≤ N / p) :
    Erdos308Ws53ClearingCore.ClearingFamily N y where
  res := olsonRes N
  mem_pos := by
    rintro ⟨p, e⟩ hpe m hm
    have hinfo := mem_activePairs.mp hpe
    have hp : p.Prime := hinfo.1
    have hp3 : 3 ≤ p := hinfo.2.1
    dsimp only [olsonRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_mem_pos hp hp3 hm
    · have hm1 := (Finset.mem_Icc.mp hm).1
      omega
  mul_le := by
    rintro ⟨p, e⟩ hpe m hm
    have hinfo := mem_activePairs.mp hpe
    have hp3 : 3 ≤ p := hinfo.2.1
    dsimp only [olsonRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_mul_le hp3 (pow_succ_le_of_le_sqrt hpe hp_le) hm
    · have hp_gt : Nat.sqrt N < p := Nat.lt_of_not_ge hp_le
      have he1 : e = 1 := eq_one_of_sqrt_lt hpe hp_gt
      have hm_le : m ≤ N / p := (Finset.mem_Icc.mp hm).2
      rw [he1, pow_one]
      calc p * m ≤ p * (N / p) := Nat.mul_le_mul_left p hm_le
        _ ≤ N := Nat.mul_div_le N p
  prime_factors_lt := by
    rintro ⟨p, e⟩ hpe m hm q hq hqm
    have hinfo := mem_activePairs.mp hpe
    have hp : p.Prime := hinfo.1
    have hp3 : 3 ≤ p := hinfo.2.1
    dsimp only [olsonRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_prime_factors_lt hp hp3 hm hq hqm
    · have hp_gt : Nat.sqrt N < p := Nat.lt_of_not_ge hp_le
      have hm_Icc := Finset.mem_Icc.mp hm
      have hm_pos : 0 < m := by omega
      have hq_le_m : q ≤ m := Nat.le_of_dvd hm_pos hqm
      have hdiv_lt : N / p < p := div_lt_of_sqrt_lt hp_gt
      omega
  not_forbidden := by
    rintro ⟨p, e⟩ hpe m hm hforb
    have hinfo := mem_activePairs.mp hpe
    have hp : p.Prime := hinfo.1
    have hp3 : 3 ≤ p := hinfo.2.1
    have hpy : p ≤ y := hinfo.2.2.1
    have he1 : 1 ≤ e := hinfo.2.2.2.1
    have _hpN : p ≤ N := le_trans hpy hy
    rcases mem_forbiddenPowSet.mp hforb with
      ⟨_, _, q, f, hq, hq3, _, hf2, hqf_le, hN_lt, hdvd⟩
    dsimp only [olsonRes] at hm
    split_ifs at hm with hp_le
    · exact smallRes_not_forbidden hp hp3 he1 (pow_succ_le_of_le_sqrt hpe hp_le)
        hm hq hq3 hf2 hqf_le hN_lt hdvd
    · have hp_gt : Nat.sqrt N < p := Nat.lt_of_not_ge hp_le
      have he_eq : e = 1 := eq_one_of_sqrt_lt hpe hp_gt
      rw [he_eq, pow_one] at hdvd
      have hm_Icc := Finset.mem_Icc.mp hm
      have hm_pos : 0 < m := by omega
      have hdiv_lt : N / p < p := div_lt_of_sqrt_lt hp_gt
      by_cases hqp : q = p
      · subst hqp
        have hq2_dvd : q ^ 2 ∣ q * m := dvd_trans (pow_dvd_pow q hf2) hdvd
        rw [sq] at hq2_dvd
        have hq_dvd_m : q ∣ m := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_dvd
        have hq_le_m : q ≤ m := Nat.le_of_dvd hm_pos hq_dvd_m
        omega
      · have hcop : Nat.Coprime (q ^ f) p :=
          (hq.coprime_iff_not_dvd.mpr
            (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))).pow_left f
        have hqf_dvd_m : q ^ f ∣ m := hcop.dvd_of_dvd_mul_left hdvd
        have hqf_le_m : q ^ f ≤ m := Nat.le_of_dvd hm_pos hqf_dvd_m
        have hqf_lt_p : q ^ f < p := by omega
        have hqf_pos : 0 < q ^ f := pow_pos hq.pos f
        have hpow_le : q ^ (f + 1) ≤ q ^ f * q ^ f := by
          calc q ^ (f + 1) ≤ q ^ (f + f) := Nat.pow_le_pow_right hq.pos (by omega)
            _ = q ^ f * q ^ f := pow_add q f f
        have hmul_lt : q ^ f * q ^ f < p * q ^ f :=
          Nat.mul_lt_mul_of_pos_right hqf_lt_p hqf_pos
        have hmul_le_N : p * q ^ f ≤ N := by
          calc p * q ^ f ≤ p * (N / p) := Nat.mul_le_mul_left p (le_trans hqf_le_m hm_Icc.2)
            _ ≤ N := Nat.mul_div_le N p
        omega
  covers := by
    rintro ⟨p, e⟩ hpe r
    have hinfo := mem_activePairs.mp hpe
    have hp : p.Prime := hinfo.1
    have hp3 : 3 ≤ p := hinfo.2.1
    have hpy : p ≤ y := hinfo.2.2.1
    have : Fact p.Prime := ⟨hp⟩
    dsimp only [olsonRes]
    split_ifs with hp_le
    · have hKb := smallK_bounds hp hp3
      set K := smallK p
      set b := smallShift N p e
      have hlen : p - 1 + 1 - (p - K) = K := by omega
      have hcard : (p = 3 ∧ 2 ≤ p - 1 + 1 - (p - K)) ∨
          (p = 5 ∧ 4 ≤ p - 1 + 1 - (p - K)) ∨
          (7 ≤ p ∧ 4 * p - 3 ≤ (p - 1 + 1 - (p - K)) ^ 2) := by
        rw [hlen]
        exact hKb.2
      obtain ⟨S₀, hS₀_sub, hS₀_sum⟩ :=
        zmod_inv_Icc_subsetSum_eq_univ hp hp3 (p - K) (p - 1) (by omega) (by omega) hcard
          (((2 ^ b : ℕ) : ZMod p) * r)
      refine ⟨S₀.image (fun m₀ => 2 ^ b * m₀), Finset.image_subset_image hS₀_sub, ?_⟩
      have h2_pos : 0 < 2 ^ b := pow_pos (by omega) b
      rw [Finset.sum_image (fun x _ y' _ hxy => Nat.eq_of_mul_eq_mul_left h2_pos hxy)]
      have h2_ne : ((2 ^ b : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 ^ b := (ZMod.natCast_eq_zero_iff (2 ^ b) p).mp h0
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
        omega
      have hsum_eq :
          ∑ m₀ ∈ S₀, (((2 ^ b * m₀ : ℕ) : ZMod p)⁻¹) =
            ((2 ^ b : ℕ) : ZMod p)⁻¹ * ∑ m₀ ∈ S₀, ((m₀ : ZMod p)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₀ _ => ?_
        rw [Nat.cast_mul, mul_inv, mul_comm]
      rw [hsum_eq, hS₀_sum, inv_mul_cancel_left₀ h2_ne]
    · have hp_gt : Nat.sqrt N < p := Nat.lt_of_not_ge hp_le
      have hp7 : 7 ≤ p := seven_le_of_sqrt_lt hN hp_gt
      have hdiv_lt : N / p < p := div_lt_of_sqrt_lt hp_gt
      have hK_le : smallK p + 1 ≤ N / p := hy_olson p hp hp_gt hpy
      have hKb := (smallK_bounds hp hp3).2
      have hsq : 4 * p - 3 ≤ (smallK p) ^ 2 := by
        rcases hKb with ⟨h3, _⟩ | ⟨h5, _⟩ | ⟨_, hsq⟩
        · omega
        · omega
        · exact hsq
      have hlen : N / p + 1 - (N / p - smallK p + 1) = smallK p := by omega
      have hcard : (p = 3 ∧ 2 ≤ N / p + 1 - (N / p - smallK p + 1)) ∨
          (p = 5 ∧ 4 ≤ N / p + 1 - (N / p - smallK p + 1)) ∨
          (7 ≤ p ∧ 4 * p - 3 ≤ (N / p + 1 - (N / p - smallK p + 1)) ^ 2) :=
        Or.inr (Or.inr ⟨hp7, hlen.symm ▸ hsq⟩)
      exact zmod_inv_Icc_subsetSum_eq_univ hp hp3
        (N / p - smallK p + 1) (N / p) (by omega) hdiv_lt hcard r

/-- Exact harmonic-sum upper bound for `olsonFamily`, splitting into `R_small + R_large_olson`. -/
theorem olsonFamily_reservoirUnion_sum_le (N y : ℕ) (hN : 70000 ≤ N) (hy : y ≤ N)
    (hy_olson : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y →
      Erdos308Ws53SmallLoss.smallK p + 1 ≤ N / p) :
    ∑ n ∈ Erdos308Ws53ClearingCore.reservoirUnion (olsonFamily N y hN hy hy_olson), (1 : ℝ) / n
    ≤ (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) +
      ∑ p ∈ (Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime,
        (1 / (p : ℝ)) * Real.log (((N / p : ℕ) : ℝ) /
          ((N / p - Erdos308Ws53SmallLoss.smallK p : ℕ) : ℝ)) := by
  set F := olsonFamily N y hN hy hy_olson
  -- Expand disjoint union over `activePairs N y`
  rw [reservoirUnion, Finset.sum_biUnion (reservoirSet_pairwiseDisjoint F)]
  -- Split `activePairs N y` into `p ≤ √N` and `p > √N`
  rw [← Finset.sum_filter_add_sum_filter_not (activePairs N y) (fun pe => pe.1 ≤ Nat.sqrt N)]
  -- Bound the small-prime part (`p ≤ √N`) by `sum_smallPrimeRes_le`
  have hsmall_part :
      ∑ pe ∈ (activePairs N y).filter (fun pe => pe.1 ≤ Nat.sqrt N),
        ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n
      ≤ (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
    set P_small := (Finset.Icc 3 (Nat.sqrt N)).filter Nat.Prime
    set E_small : ℕ → Finset ℕ := fun p =>
      (Finset.Icc 1 (Nat.log 2 N)).filter (fun e => p ^ (e + 1) ≤ N)
    set T_small : Finset (ℕ × ℕ) :=
      P_small.biUnion (fun p => (E_small p).image (fun e => (p, e)))
    have hsub : (activePairs N y).filter (fun pe => pe.1 ≤ Nat.sqrt N) ⊆ T_small := by
      rintro ⟨p, e⟩ hmem
      rcases Finset.mem_filter.mp hmem with ⟨hpe, hp_le⟩
      have hinfo := mem_activePairs.mp hpe
      rcases hinfo with ⟨hp, hp3, _, he1, hpeN, _⟩
      have hsucc : p ^ (e + 1) ≤ N := pow_succ_le_of_le_sqrt hpe hp_le
      have he_log : e ≤ Nat.log 2 N := by
        apply Nat.le_log_of_pow_le (by norm_num)
        exact le_trans (Nat.pow_le_pow_left (by omega) e) hpeN
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_le⟩, hp⟩,
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_log⟩, hsucc⟩, rfl⟩⟩
    have hrewrite :
        ∑ pe ∈ (activePairs N y).filter (fun pe => pe.1 ≤ Nat.sqrt N),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n =
        ∑ pe ∈ (activePairs N y).filter (fun pe => pe.1 ≤ Nat.sqrt N),
          ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun ⟨p, e⟩ hmem => ?_
      rcases Finset.mem_filter.mp hmem with ⟨hpe, hp_le⟩
      have hp : p.Prime := (mem_activePairs.mp hpe).1
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      simp only [reservoirSet, F, olsonFamily, olsonRes, ite_eq_left hp_le]
      exact Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hpe_pos hab)
    have hT_disj : Set.PairwiseDisjoint (P_small : Set ℕ)
        (fun p => (E_small p).image (fun e => (p, e))) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨e₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hT_sum :
        ∑ pe ∈ T_small, ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) =
        ∑ p ∈ P_small, ∑ e ∈ E_small p,
          ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) := by
      rw [Finset.sum_biUnion hT_disj]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact Finset.sum_image (fun a _ b _ hab => congrArg Prod.snd hab)
    calc ∑ pe ∈ (activePairs N y).filter (fun pe => pe.1 ≤ Nat.sqrt N),
          ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n
        = ∑ pe ∈ (activePairs N y).filter (fun pe => pe.1 ≤ Nat.sqrt N),
            ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) := hrewrite
      _ ≤ ∑ pe ∈ T_small,
            ∑ m ∈ smallRes N pe.1 pe.2, (1 : ℝ) / ((pe.1 ^ pe.2 * m : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      _ = ∑ p ∈ P_small, ∑ e ∈ E_small p,
            ∑ m ∈ smallRes N p e, (1 : ℝ) / ((p ^ e * m : ℕ) : ℝ) := hT_sum
      _ ≤ (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := sum_smallPrimeRes_le N hN
  -- Bound the large-prime part (`√N < p ≤ y`) by the Olson logarithmic sum
  have hlarge_part :
      ∑ pe ∈ (activePairs N y).filter (fun pe => ¬ pe.1 ≤ Nat.sqrt N),
        ∑ n ∈ reservoirSet F pe.1 pe.2, (1 : ℝ) / n
      ≤ ∑ p ∈ (Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime,
          (1 / (p : ℝ)) * Real.log (((N / p : ℕ) : ℝ) /
            ((N / p - smallK p : ℕ) : ℝ)) := by
    have hset_eq :
        (activePairs N y).filter (fun pe => ¬ pe.1 ≤ Nat.sqrt N) =
          ((Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime).image (fun p => (p, 1)) := by
      ext ⟨p, e⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ioc, Prod.mk.injEq]
      constructor
      · rintro ⟨hpe, hnot⟩
        have hp_gt : Nat.sqrt N < p := Nat.lt_of_not_ge hnot
        have hinfo := mem_activePairs.mp hpe
        have he1 : e = 1 := eq_one_of_sqrt_lt hpe hp_gt
        exact ⟨p, ⟨⟨hp_gt, hinfo.2.2.1⟩, hinfo.1⟩, rfl, he1.symm⟩
      · rintro ⟨p', ⟨⟨hp_gt, hpy⟩, hp⟩, rfl, rfl⟩
        have hp7 : 7 ≤ p' := seven_le_of_sqrt_lt hN hp_gt
        refine ⟨mem_activePairs.mpr ⟨hp, by omega, hpy, le_rfl, ?_, Or.inl rfl⟩, by omega⟩
        rw [pow_one]
        exact le_trans hpy hy
    rw [hset_eq, Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    refine Finset.sum_le_sum fun p hp_mem => ?_
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp⟩
    rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hp_gt, hpy⟩
    have hnot_le : ¬ p ≤ Nat.sqrt N := by omega
    have hK_le : smallK p + 1 ≤ N / p := hy_olson p hp hp_gt hpy
    simp only [reservoirSet, F, olsonFamily, olsonRes, ite_eq_right hnot_le, pow_one]
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.pos hab)]
    have hfac :
        ∑ m ∈ Finset.Icc (N / p - smallK p + 1) (N / p), (1 : ℝ) / ((p * m : ℕ) : ℝ) =
          (1 / (p : ℝ)) * ∑ m ∈ Finset.Icc (N / p - smallK p + 1) (N / p), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring
    rw [hfac]
    have hlog := sum_inv_Icc_le_log (N / p - smallK p) (N / p) (by omega) (by omega)
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- Harmonic-sum upper bound on `skippedSet N y` (multiples in `[1, N]` of primes `> y`),
reindexed by cofactor `m ∈ [1, ⌊N / (y + 1)⌋]` and prime `p ∈ (y, ⌊N / m⌋]`. -/
theorem sum_skippedSet_le (N y : ℕ) :
    ∑ n ∈ Erdos308Ws53ClearingCore.skippedSet N y, (1 : ℝ) / n
    ≤ ∑ m ∈ Finset.Icc 1 (N / (y + 1)),
        (1 / (m : ℝ)) * ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p := by
  set M := Finset.Icc 1 (N / (y + 1))
  set T : ℕ → Finset ℕ := fun m =>
    ((Finset.Ioc y (N / m)).filter Nat.Prime).image (fun p => p * m)
  have hsub : skippedSet N y ⊆ M.biUnion T := by
    intro n hn
    rcases mem_skippedSet.mp hn with ⟨hn1, hnN, p, hp, hyp, ⟨m, rfl⟩⟩
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hn1
      · exact hm
    have hm_le : m ≤ N / (y + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc m * (y + 1) = (y + 1) * m := mul_comm _ _
        _ ≤ p * m := Nat.mul_le_mul_right m (by omega)
        _ ≤ N := hnN
    have hp_le : p ≤ N / m := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact hnN
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyp, hp_le⟩, hp⟩, rfl⟩⟩
  calc ∑ n ∈ skippedSet N y, (1 : ℝ) / n
      ≤ ∑ n ∈ M.biUnion T, (1 : ℝ) / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ m ∈ M, ∑ n ∈ T m, (1 : ℝ) / n :=
        sum_biUnion_le_of_nonneg M T (fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
    _ = ∑ m ∈ M, (1 / (m : ℝ)) * ∑ p ∈ (Finset.Ioc y (N / m)).filter Nat.Prime, (1 : ℝ) / p := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        dsimp only [T]
        rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hm_pos hab),
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        push_cast
        ring

end Erdos308Ws53OlsonFamily
