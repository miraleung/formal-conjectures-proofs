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
public import Erdos995.Defs
public import Erdos995.Ws50Spike
public import Erdos995.Ws50Indep
public import Erdos995.Ws50Block
public import Erdos995.Ws50Params
public import Erdos995.Ws50Series
public import Erdos995.Ws50Finish

/-!
# Bridge for Erdős Problem 995 Disproof

Assembles the stage blocks, series convergence, dyadic independence,
and local amplification into the counterexample `(n, f)` disproving `Erdos995.erdos_995`.
-/


@[expose] public section

namespace Ws50Bridge

open MeasureTheory Filter Asymptotics Set

/-- Starting exponent count `P₀` of stage `k`. -/
abbrev P₀ (k : ℕ) : ℕ := (Ws50Params.stageState k).P₀

/-- Target height `B_k` of stage `k`. -/
abbrev B (k : ℕ) : ℕ := Ws50Params.B_stage k (P₀ k)

/-- Trial count `T_k` of stage `k`. -/
abbrev T (k : ℕ) : ℕ := Ws50Params.T_stage k (P₀ k)

/-- Block length `L_k` of stage `k`. -/
abbrev L (k : ℕ) : ℕ := Ws50Params.L_stage k (P₀ k)

/-- Spike depth `d_k` of stage `k`. -/
abbrev d (k : ℕ) : ℕ := Ws50Params.d_stage k (P₀ k)

/-- Spike spacing `D_k` of stage `k`. -/
abbrev D (k : ℕ) : ℕ := Ws50Params.D_stage k (P₀ k)

/-- The `k`-th dyadic spike block `F_k`. -/
noncomputable def F (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Ws50Params.lam k / (L k : ℝ)) *
    ∑ q ∈ Finset.Icc 1 (L k), Ws50Spike.spike (d k) ((2 : ℝ) ^ (q * D k) * x)

/-- The counterexample function `f = ∑' k, F_k`. -/
noncomputable def f (x : ℝ) : ℝ := ∑' k, F k x

private lemma L_pos (k : ℕ) : 1 ≤ L k := by
  unfold L Ws50Params.L_stage Ws50Params.ℓ_rec
  omega

private lemma d_pos (k : ℕ) : 1 ≤ d k := by
  dsimp only [d]
  unfold Ws50Params.d_stage
  have hB : 100 ≤ B k := Ws50Params.B_stage_ge_100 k (P₀ k)
  have hL : 1 ≤ L k := L_pos k
  have harg : 1 < 64 * (B k) ^ 2 * L k * 2 ^ (k + 2) := by
    have h1 : 1 ≤ (B k) ^ 2 := by nlinarith
    have h2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by decide)
    have hmul : 1 ≤ (B k) ^ 2 * L k * 2 ^ (k + 2) := by
      calc 1 = 1 * 1 * 1 := rfl
        _ ≤ (B k) ^ 2 * L k * 2 ^ (k + 2) := by gcongr
    calc 1 < 64 := by decide
      _ = 64 * 1 := by ring
      _ ≤ 64 * ((B k) ^ 2 * L k * 2 ^ (k + 2)) := by gcongr
      _ = 64 * (B k) ^ 2 * L k * 2 ^ (k + 2) := by ring
  exact Nat.clog_pos (by decide) harg

private lemma d_pow_ge (k : ℕ) :
    (64 : ℝ) * (B k : ℝ) ^ 2 * (L k : ℝ) / Ws50Params.lam k ≤ (2 : ℝ) ^ (d k) := by
  have hle : 64 * (B k) ^ 2 * L k * 2 ^ (k + 2) ≤
      2 ^ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) :=
    Nat.le_pow_clog (by decide) _
  change (64 : ℝ) * (B k : ℝ) ^ 2 * (L k : ℝ) / Ws50Params.lam k ≤
    (2 : ℝ) ^ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2))
  unfold Ws50Params.lam
  rw [div_eq_mul_inv, zpow_neg]
  norm_cast
  rw [inv_inv]
  exact_mod_cast hle

private lemma d_pow_lt (k : ℕ) :
    (2 : ℝ) ^ (d k) < 128 * (B k : ℝ) ^ 2 * (L k : ℝ) * (2 : ℝ) ^ (k + 2) := by
  have hB : 100 ≤ B k := Ws50Params.B_stage_ge_100 k (P₀ k)
  have hL : 1 ≤ L k := L_pos k
  have harg : 1 < 64 * (B k) ^ 2 * L k * 2 ^ (k + 2) := by
    have h1 : 1 ≤ (B k) ^ 2 := by nlinarith
    have h2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by decide)
    have hmul : 1 ≤ (B k) ^ 2 * L k * 2 ^ (k + 2) := by
      calc 1 = 1 * 1 * 1 := rfl
        _ ≤ (B k) ^ 2 * L k * 2 ^ (k + 2) := by gcongr
    calc 1 < 64 := by decide
      _ = 64 * 1 := by ring
      _ ≤ 64 * ((B k) ^ 2 * L k * 2 ^ (k + 2)) := by gcongr
      _ = 64 * (B k) ^ 2 * L k * 2 ^ (k + 2) := by ring
  have hc_pos : 1 ≤ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) :=
    Nat.clog_pos (by decide) harg
  have hlt : 2 ^ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) <
      2 * (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) := by
    by_contra hge
    push Not at hge
    have hpow_eq : 2 ^ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) =
        2 * 2 ^ (Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) - 1) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hc_pos]
    rw [hpow_eq] at hge
    have hle' : 64 * (B k) ^ 2 * L k * 2 ^ (k + 2) ≤
        2 ^ (Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) - 1) := by omega
    have hclog := (Nat.clog_le_iff_le_pow (by decide)).2 hle'
    omega
  have hreal : (2 : ℝ) ^ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) <
      2 * (64 * (B k : ℝ) ^ 2 * (L k : ℝ) * (2 : ℝ) ^ (k + 2)) := by
    exact_mod_cast hlt
  change (2 : ℝ) ^ Nat.clog 2 (64 * (B k) ^ 2 * L k * 2 ^ (k + 2)) <
    128 * (B k : ℝ) ^ 2 * (L k : ℝ) * (2 : ℝ) ^ (k + 2)
  linarith

private lemma F_eq_block (k : ℕ) (x : ℝ) :
    F k x = Erdos50Block.block (Ws50Params.lam k) (L k) (d k) (D k) 0 x := by
  unfold F Erdos50Block.block Erdos50Block.spikeLocal Ws50Spike.spike
  simp only [Nat.zero_add]

private lemma F_periodic (k : ℕ) : Function.Periodic (F k) 1 := by
  intro x
  unfold F
  congr 2
  ext q
  have hpow : (2 : ℝ) ^ (q * D k) * (x + 1) =
      (2 : ℝ) ^ (q * D k) * x + ((2 ^ (q * D k) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hpow]
  simpa [mul_one] using
    (Ws50Spike.spike_periodic (d k)).nat_mul (2 ^ (q * D k)) ((2 : ℝ) ^ (q * D k) * x)

lemma f_periodic : Function.Periodic f 1 := by
  intro x
  unfold f
  simp_rw [F_periodic _ x]

private lemma F_memLp (k : ℕ) : MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  unfold F
  refine MemLp.const_mul ?_ _
  have hsum : ∀ q ∈ Finset.Icc 1 (L k),
      MemLp (fun x => Ws50Spike.spike (d k) ((2 : ℝ) ^ (q * D k) * x)) 2
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun q _ => Ws50Spike.spike_memLp (d k) (q * D k)
  simpa using memLp_finsetSum (Finset.Icc 1 (L k)) hsum

private lemma F_integral_zero (k : ℕ) : ∫ x in (0 : ℝ)..1, F k x = 0 := by
  unfold F
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp only [mul_eq_zero, Real.sqrt_eq_zero']
    right
    refine Finset.sum_eq_zero fun q _ => ?_
    have hint0 : IntervalIntegrable (Ws50Spike.spike (d k)) volume 0 1 := by
      have hmem := Ws50Spike.spike_memLp (d k) 0
      simp only [pow_zero, one_mul] at hmem
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
        (hmem.integrable (by norm_num))
    rw [Ws50Spike.integral_dilate_eq _ (Ws50Spike.spike_periodic (d k)) hint0]
    exact Ws50Spike.integral_spike (d k) (d_pos k)
  · intro q _
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
      ((Ws50Spike.spike_memLp (d k) (q * D k)).integrable (by norm_num))

private lemma F_integral_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = Ws50Params.lam k := by
  have hlam_nn : 0 ≤ Ws50Params.lam k := by unfold Ws50Params.lam; positivity
  have hL_pos : (0 : ℝ) < L k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (L_pos k)
  have hsq : ∀ x : ℝ, (F k x) ^ 2 = (Ws50Params.lam k / (L k : ℝ)) *
      ∑ q₁ ∈ Finset.Icc 1 (L k), ∑ q₂ ∈ Finset.Icc 1 (L k),
        Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
          Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x) := by
    intro x
    unfold F
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlam_nn hL_pos.le), sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hinner : ∀ q₁ ∈ Finset.Icc 1 (L k),
        ∫ x in (0 : ℝ)..1, ∑ q₂ ∈ Finset.Icc 1 (L k),
          Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
            Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x) = 1 := by
      intro q₁ hq₁
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single q₁]
        · have hsq_eq : ∀ x, Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
              Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) =
              (Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x)) ^ 2 := fun x => (sq _).symm
          simp_rw [hsq_eq]
          have hper : Function.Periodic (fun y => (Ws50Spike.spike (d k) y) ^ 2) 1 := fun y => by
            dsimp only; rw [Ws50Spike.spike_periodic (d k) y]
          have hint : IntervalIntegrable (fun y => (Ws50Spike.spike (d k) y) ^ 2) volume 0 1 := by
            have hmem := Ws50Spike.spike_memLp (d k) 0
            simp only [pow_zero, one_mul] at hmem
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 hmem.integrable_sq
          rw [Ws50Spike.integral_dilate_eq (fun y => (Ws50Spike.spike (d k) y) ^ 2) hper hint]
          exact Ws50Spike.integral_spike_sq (d k) (d_pos k)
        · intro q₂ _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsep : q₂ * D k + d k ≤ q₁ * D k := by
              dsimp only [d, D]
              unfold Ws50Params.D_stage
              have hle : q₂ + 1 ≤ q₁ := hlt
              nlinarith
            have hmul_comm : ∀ x,
                Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
                  Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x) =
                Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x) *
                  Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) := fun x => mul_comm _ _
            simp_rw [hmul_comm]
            exact Ws50Spike.integral_spike_dilate_mul_zero (d k) (d k) (q₂ * D k) (q₁ * D k)
              (d_pos k) (d_pos k) hsep
          · have hsep : q₁ * D k + d k ≤ q₂ * D k := by
              dsimp only [d, D]
              unfold Ws50Params.D_stage
              have hle : q₁ + 1 ≤ q₂ := hgt
              nlinarith
            exact Ws50Spike.integral_spike_dilate_mul_zero (d k) (d k) (q₁ * D k) (q₂ * D k)
              (d_pos k) (d_pos k) hsep
        · intro hmem; exact absurd hq₁ hmem
      · intro q₂ _
        have hm1 := Ws50Spike.spike_memLp (d k) (q₁ * D k)
        have hm2 := Ws50Spike.spike_memLp (d k) (q₂ * D k)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
          (hm1.integrable_mul hm2)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    simp only [nsmul_eq_mul, mul_one]
    field_simp
  · intro q₁ _
    have h_int : ∀ q₂ ∈ Finset.Icc 1 (L k),
        IntervalIntegrable (fun x => Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
          Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x)) volume 0 1 := by
      intro q₂ _
      have hm1 := Ws50Spike.spike_memLp (d k) (q₁ * D k)
      have hm2 := Ws50Spike.spike_memLp (d k) (q₂ * D k)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
        (hm1.integrable_mul hm2)
    have hsum_eq : (fun x => ∑ q₂ ∈ Finset.Icc 1 (L k),
        Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
          Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x)) =
        ∑ q₂ ∈ Finset.Icc 1 (L k), fun x =>
          Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₁ * D k) * x) *
            Ws50Spike.spike (d k) ((2 : ℝ) ^ (q₂ * D k) * x) := by
      ext x; simp
    rw [hsum_eq]
    exact IntervalIntegrable.sum (Finset.Icc 1 (L k)) h_int

private lemma F_lower (k : ℕ) (x : ℝ) :
    -((2 : ℝ) ^ (-(k + 2 : ℤ)) / (4 * 100)) ≤ F k x := by
  rw [F_eq_block]
  have hlam : 0 < Ws50Params.lam k := by unfold Ws50Params.lam; positivity
  have h1 := Erdos50Block.block_lower_floor (Ws50Params.lam k) hlam (B k) (L k) (d k) (D k) 0
    (Ws50Params.B_stage_ge_100 k (P₀ k)) (L_pos k) (d_pow_ge k) x
  have hB : (100 : ℝ) ≤ (B k : ℝ) := by exact_mod_cast Ws50Params.B_stage_ge_100 k (P₀ k)
  have h2 : -((2 : ℝ) ^ (-(k + 2 : ℤ)) / (4 * 100)) ≤ -(Ws50Params.lam k / (4 * (B k : ℝ))) := by
    unfold Ws50Params.lam
    rw [neg_le_neg_iff]
    gcongr
  exact le_trans h2 h1

lemma f_memLp : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (Ws50Series.l2_series_convergence F_memLp F_integral_zero F_integral_sq F_lower).2.1

lemma f_integral_zero : ∫ x in (0 : ℝ)..1, f x = 0 :=
  (Ws50Series.l2_series_convergence F_memLp F_integral_zero F_integral_sq F_lower).2.2.1

/-- Stage `k` good event: at least one trial `t < T k` has a central hit. -/
private def stageEvent (k : ℕ) : Set ℝ :=
  ⋃ t ∈ Finset.range (T k), ⋃ h ∈ Finset.Icc (Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) t) + 1) (L k + 1),
    Ws50Indep.dyadicSpikeEvent (Ws50Params.M_at k t + h * D k) (d k)

private lemma stageEvent_measurableSet (k : ℕ) : MeasurableSet (stageEvent k) := by
  unfold stageEvent
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun t _ => ?_
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun h _ =>
    Ws50Indep.dyadicSpikeEvent_measurableSet _ _

private lemma stageEvent_subset (k : ℕ) : stageEvent k ⊆ Set.Ico (0 : ℝ) 1 := by
  unfold stageEvent
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨_, _, _, _, hx'⟩
  exact hx'.1

private lemma stageEvent_fail_prob (k : ℕ) :
    volume (Set.Ico (0 : ℝ) 1 \ stageEvent k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 2 : ℤ))) := by
  let S_idx : Finset ℕ :=
    (Finset.range (T k)).biUnion fun t =>
      (Finset.Icc (Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) t) + 1) (L k + 1)).image
        fun h => Ws50Params.M_at k t + h * D k
  let emb := S_idx.orderEmbOfFin rfl
  have hcompl_eq : Set.Ico (0 : ℝ) 1 \ stageEvent k =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ i : Fin S_idx.card, (Ws50Indep.dyadicSpikeEvent (emb i) (d k))ᶜ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, stageEvent,
      Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨hx0, hnot⟩
      refine ⟨hx0, fun i => ?_⟩
      have hi_mem : emb i ∈ S_idx := S_idx.orderEmbOfFin_mem rfl i
      simp only [S_idx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hi_mem
      rcases hi_mem with ⟨t, ht, h, hh, heq⟩
      rw [← heq]
      exact hnot t (Finset.mem_range.2 ht) h hh
    · rintro ⟨hx0, hall⟩
      refine ⟨hx0, fun t ht h hh => ?_⟩
      have hmem : Ws50Params.M_at k t + h * D k ∈ S_idx := by
        simp only [S_idx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨t, Finset.mem_range.1 ht, h, hh, rfl⟩
      let iso := S_idx.orderIsoOfFin rfl
      let i : Fin S_idx.card := iso.symm ⟨Ws50Params.M_at k t + h * D k, hmem⟩
      have hi : emb i = Ws50Params.M_at k t + h * D k := by
        change (iso i : ℕ) = _
        simp [i]
      simpa [hi] using hall i
  have hsep : ∀ i j : Fin S_idx.card, i < j → emb i + d k ≤ emb j := by
    intro i j hij
    have hlt : emb i < emb j := emb.strictMono hij
    have hi_mem : emb i ∈ S_idx := S_idx.orderEmbOfFin_mem rfl i
    have hj_mem : emb j ∈ S_idx := S_idx.orderEmbOfFin_mem rfl j
    simp only [S_idx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hi_mem hj_mem
    rcases hi_mem with ⟨t₁, _, h₁, _, heq₁⟩
    rcases hj_mem with ⟨t₂, _, h₂, _, heq₂⟩
    have hm_mod : ∀ t, ∃ q, Ws50Params.M_at k t = (Ws50Params.stageState k).m_last + q * D k := by
      intro t; exact ⟨t * (L k + 2), rfl⟩
    obtain ⟨q₁, hq₁⟩ := hm_mod t₁
    obtain ⟨q₂, hq₂⟩ := hm_mod t₂
    have h1 : emb i = (Ws50Params.stageState k).m_last + (q₁ + h₁) * D k := by
      rw [← heq₁, hq₁]; ring
    have h2 : emb j = (Ws50Params.stageState k).m_last + (q₂ + h₂) * D k := by
      rw [← heq₂, hq₂]; ring
    rw [h1, h2] at hlt ⊢
    have hq_lt : q₁ + h₁ < q₂ + h₂ := by
      by_contra hge
      have hle : q₂ + h₂ ≤ q₁ + h₁ := Nat.le_of_not_lt hge
      have : (Ws50Params.stageState k).m_last + (q₂ + h₂) * D k ≤
          (Ws50Params.stageState k).m_last + (q₁ + h₁) * D k := by
        gcongr
      omega
    have hD_ge : d k ≤ D k := by dsimp only [d, D]; unfold Ws50Params.D_stage; omega
    have hstep : (q₁ + h₁) * D k + D k ≤ (q₂ + h₂) * D k := by
      have : q₁ + h₁ + 1 ≤ q₂ + h₂ := hq_lt
      calc (q₁ + h₁) * D k + D k = (q₁ + h₁ + 1) * D k := by ring
        _ ≤ (q₂ + h₂) * D k := by gcongr
    dsimp only [d, D] at hD_ge hstep ⊢
    omega
  rw [hcompl_eq, Ws50Indep.volume_inter_compl_dyadicSpikeEvent S_idx.card emb (fun _ => d k)
    (fun _ => d_pos k) hsep]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1_nonneg : 0 ≤ 1 - (2 : ℝ) ^ (-(d k : ℤ)) := by
    have : (2 : ℝ) ^ (-(d k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  rw [← ENNReal.ofReal_pow h1_nonneg]
  apply ENNReal.ofReal_le_ofReal
  -- Lower bound S_idx.card ≥ n_c * T k where 7 * L k ≤ 8 * n_c
  let n_c := L k - Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1)) + 1
  have hnc : 7 * L k ≤ 8 * n_c := by
    have hL : L k = 8 * Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1)) := rfl
    omega
  have hcard : n_c * T k ≤ S_idx.card := by
    have hdisj : (Finset.range (T k) : Set ℕ).PairwiseDisjoint fun t =>
        (Finset.Icc (Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) t) + 1) (L k + 1)).image
          fun h => Ws50Params.M_at k t + h * D k := by
      intro t₁ ht₁ t₂ ht₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_image, Finset.mem_Icc] at hv₁ hv₂
      rcases hv₁ with ⟨h₁, ⟨_, hh₁⟩, rfl⟩
      rcases hv₂ with ⟨h₂, ⟨_, hh₂⟩, heq⟩
      have hD : 1 ≤ D k := by unfold D Ws50Params.D_stage; omega
      have hℓ₁ : 1 ≤ h₁ := by omega
      have hℓ₂ : 1 ≤ h₂ := by omega
      have hM_eq : ∀ t, Ws50Params.M_at k t = (Ws50Params.stageState k).m_last + t * (L k + 2) * D k :=
        fun _ => rfl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hM : Ws50Params.M_at k t₁ + (L k + 1) * D k <
            Ws50Params.M_at k t₂ + 1 * D k := by
          have ht_le : t₁ + 1 ≤ t₂ := hlt
          have h1 : (t₁ + 1) * (L k + 2) * D k ≤ t₂ * (L k + 2) * D k := by gcongr
          rw [hM_eq t₁, hM_eq t₂]
          have hstep : t₁ * (L k + 2) * D k + (L k + 1) * D k <
              (t₁ + 1) * (L k + 2) * D k + 1 * D k := by
            have hadd : (t₁ + 1) * (L k + 2) * D k = t₁ * (L k + 2) * D k + (L k + 2) * D k := by ring
            rw [hadd]
            have hlt_mul : (L k + 1) * D k < (L k + 2) * D k := by
              rw [show (L k + 2) * D k = (L k + 1) * D k + D k by ring]
              omega
            omega
          omega
        have : Ws50Params.M_at k t₁ + h₁ * D k ≤ Ws50Params.M_at k t₁ + (L k + 1) * D k := by gcongr
        have : Ws50Params.M_at k t₂ + 1 * D k ≤ Ws50Params.M_at k t₂ + h₂ * D k := by gcongr
        omega
      · have hM : Ws50Params.M_at k t₂ + (L k + 1) * D k <
            Ws50Params.M_at k t₁ + 1 * D k := by
          have ht_le : t₂ + 1 ≤ t₁ := hgt
          have h1 : (t₂ + 1) * (L k + 2) * D k ≤ t₁ * (L k + 2) * D k := by gcongr
          rw [hM_eq t₂, hM_eq t₁]
          have hstep : t₂ * (L k + 2) * D k + (L k + 1) * D k <
              (t₂ + 1) * (L k + 2) * D k + 1 * D k := by
            have hadd : (t₂ + 1) * (L k + 2) * D k = t₂ * (L k + 2) * D k + (L k + 2) * D k := by ring
            rw [hadd]
            have hlt_mul : (L k + 1) * D k < (L k + 2) * D k := by
              rw [show (L k + 2) * D k = (L k + 1) * D k + D k by ring]
              omega
            omega
          omega
        have : Ws50Params.M_at k t₂ + h₂ * D k ≤ Ws50Params.M_at k t₂ + (L k + 1) * D k := by gcongr
        have : Ws50Params.M_at k t₁ + 1 * D k ≤ Ws50Params.M_at k t₁ + h₁ * D k := by gcongr
        omega
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ t ∈ Finset.range (T k),
        n_c ≤ ((Finset.Icc (Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) t) + 1) (L k + 1)).image
          fun h => Ws50Params.M_at k t + h * D k).card := by
      intro t ht
      rw [Finset.card_image_of_injective]
      · rw [Nat.card_Icc]
        have hT : 1 ≤ T k := Ws50Params.T_stage_pos k (P₀ k)
        have ht_le : t ≤ T k - 1 := by simp only [Finset.mem_range] at ht; omega
        have hmono : Ws50Params.P_at (P₀ k) t ≤ Ws50Params.P_at (P₀ k) (T k - 1) :=
          Ws50Params.P_at_mono _ ht_le
        have hℓ_mono : Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) t) ≤
            Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1)) := by
          unfold Ws50Params.ℓ_rec; omega
        have hL_ge : Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1)) ≤ L k := by
          change Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1)) ≤
            8 * Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1))
          omega
        dsimp only [n_c, T, L, P₀] at hT ht_le hmono hℓ_mono hL_ge ⊢
        omega
      · intro a b hab
        have hD : 0 < D k := by unfold D Ws50Params.D_stage; omega
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel hab)
    calc n_c * T k = ∑ _t ∈ Finset.range (T k), n_c := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hpow_le : (1 - (2 : ℝ) ^ (-(d k : ℤ))) ^ S_idx.card ≤
      (1 - (2 : ℝ) ^ (-(d k : ℤ))) ^ (n_c * T k) := by
    apply pow_le_pow_of_le_one h1_nonneg
    · have : 0 ≤ (2 : ℝ) ^ (-(d k : ℤ)) := by positivity
      linarith
    · exact hcard
  exact le_trans hpow_le (Erdos50.stage_fail_prob_le k (B k) (L k) (d k)
    (Ws50Params.B_stage_ge_100 k (P₀ k)) (L_pos k) (d_pow_lt k) (T k) rfl n_c hnc)

/-- Main disproof of `Erdos995.erdos_995` via the dyadic spike counterexample `(Ws50Params.n, f)`. -/
theorem disproof
    (h : ∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
      MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ∫ x in (0 : ℝ)..1, f x = 0 →
      ∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (fun N => ∑ j ∈ Finset.range N, f (Int.fract (α * (n j : ℝ)))) =o[atTop]
          fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))) : False := by
  have hae_o := h Ws50Params.n Ws50Params.n_lacunary f f_memLp f_integral_zero
  have hae_sum := (Ws50Series.l2_series_convergence F_memLp F_integral_zero F_integral_sq F_lower).2.2.2
  have hae_pull := Ws50Series.ae_forall_fract_two_pow_mul hae_sum Ws50Params.m
  have hae_both : ∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ((fun N => ∑ j ∈ Finset.range N, f (Int.fract (α * (Ws50Params.n j : ℝ)))) =o[atTop]
        fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))) ∧
      (∀ j, (Summable (fun k => F k (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α))) ∧
        -1 ≤ f (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)) ∧
        ∀ k, -1 ≤ f (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)) -
          F k (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)))) :=
    hae_o.and hae_pull
  -- Restrict to `Ico 0 1 ⊆ Icc 0 1`
  have hae_ico : ∀ᵐ α ∂volume, α ∈ Set.Ico (0 : ℝ) 1 →
      ((fun N => ∑ j ∈ Finset.range N, f (Int.fract (α * (Ws50Params.n j : ℝ)))) =o[atTop]
        fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))) ∧
      (∀ j, (Summable (fun k => F k (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α))) ∧
        -1 ≤ f (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)) ∧
        ∀ k, -1 ≤ f (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)) -
          F k (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)))) := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_both
    filter_upwards [hae_both] with α hα hmem
    exact hα ⟨hmem.1, hmem.2.le⟩
  have hpos_inter : volume (⋂ k, stageEvent k) ≠ 0 :=
    Erdos50.pos_measure_iInter stageEvent stageEvent_measurableSet stageEvent_subset stageEvent_fail_prob
  have hex : ∃ α ∈ ⋂ k, stageEvent k,
      ((fun N => ∑ j ∈ Finset.range N, f (Int.fract (α * (Ws50Params.n j : ℝ)))) =o[atTop]
        fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))) ∧
      (∀ j, (Summable (fun k => F k (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α))) ∧
        -1 ≤ f (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)) ∧
        ∀ k, -1 ≤ f (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)) -
          F k (Int.fract ((2 : ℝ) ^ Ws50Params.m j * α)))) := by
    by_contra hnot
    have hzero : volume (⋂ k, stageEvent k) = 0 := by
      refine measure_mono_null (fun α hα => ?_) (ae_iff.1 hae_ico)
      simp only [Classical.not_imp]
      exact ⟨stageEvent_subset 0 (Set.mem_iInter.1 hα 0), fun h_all => hnot ⟨α, hα, h_all⟩⟩
    exact hpos_inter hzero
  rcases hex with ⟨α, hα_stage, hα_o, hα_lb⟩
  -- For each k, pick a successful trial t_k < T k and endpoint N_seq k
  have hchoice : ∀ k : ℕ, ∃ t < T k,
      ∃ h ∈ Finset.Icc (Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) t) + 1) (L k + 1),
        Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k t + h * D k) * α) < (2 : ℝ) ^ (-(d k : ℤ)) := by
    intro k
    have hk := Set.mem_iInter.1 hα_stage k
    unfold stageEvent at hk
    simp only [Set.mem_iUnion, exists_prop] at hk
    rcases hk with ⟨t, ht, h, hh, hlt⟩
    exact ⟨t, Finset.mem_range.1 ht, h, hh, hlt.2⟩
  choose t_seq ht_seq h_seq hh_seq hhit_seq using hchoice
  let N_seq : ℕ → ℕ := fun k => Ws50Params.P_at (P₀ k) (t_seq k + 1)
  have hN_tendsto : Tendsto N_seq atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (Ws50Params.stageState_P₀_strictMono.tendsto_atTop)
    exact Ws50Params.P_at_ge_self (P₀ k) (t_seq k + 1)
  have hN_large : ∀ k : ℕ,
      (k + 2 : ℝ) * ((N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k : ℝ)))) ≤
        ∑ j ∈ Finset.range (N_seq k), f (Int.fract (α * (Ws50Params.n j : ℝ))) := by
    intro k
    let P_kt := Ws50Params.P_at (P₀ k) (t_seq k)
    let ℓ_kt := Ws50Params.ℓ_rec P_kt
    have hN_eq : N_seq k = P_kt + ℓ_kt := by
      change Ws50Params.P_at (P₀ k) (t_seq k + 1) = P_kt + ℓ_kt
      rw [Ws50Params.P_at_succ]
      rfl
    have hsplit : ∑ j ∈ Finset.range (N_seq k), f (Int.fract (α * (Ws50Params.n j : ℝ))) =
        (∑ j ∈ Finset.range P_kt, f (Int.fract (α * (Ws50Params.n j : ℝ)))) +
        (∑ r ∈ Finset.Icc 1 ℓ_kt, f (Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α))) := by
      rw [hN_eq, Finset.sum_range_add]
      congr 1
      have hbij : ∑ x ∈ Finset.range ℓ_kt, f (Int.fract (α * (Ws50Params.n (P_kt + x) : ℝ))) =
          ∑ r ∈ Finset.Icc 1 ℓ_kt, f (Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α)) := by
        refine Finset.sum_bij (fun x _ => x + 1) (fun x hx => by simp only [Finset.mem_range] at hx; simp only [Finset.mem_Icc]; omega)
          (fun a _ b _ hab => by omega) (fun r hr => ⟨r - 1, by simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hr; omega⟩)
          fun x hx => ?_
        have hx_lt : x < ℓ_kt := Finset.mem_range.1 hx
        have hk_j : Ws50Params.stageOf (P_kt + x) = k := by
          rw [Ws50Params.stageOf_eq_iff]
          refine ⟨le_trans (Ws50Params.P_at_ge_self _ _) (Nat.le_add_right _ _), ?_⟩
          rw [Ws50Params.stageState_P₀_succ]
          have h1 : P_kt + x < P_kt + ℓ_kt := by omega
          have h2 : P_kt + ℓ_kt = Ws50Params.P_at (P₀ k) (t_seq k + 1) := by
            rw [Ws50Params.P_at_succ]; rfl
          have h3 : Ws50Params.P_at (P₀ k) (t_seq k + 1) ≤ Ws50Params.N_star_stage k (P₀ k) :=
            Ws50Params.P_at_mono _ (by have := ht_seq k; dsimp only [T] at this; omega)
          dsimp only [P₀] at h1 h2 h3 ⊢
          omega
        have ht_j : Ws50Params.blockOf (P_kt + x) = t_seq k := by
          rw [Ws50Params.blockOf_eq_iff, hk_j]
          refine ⟨le_trans (le_refl _) (Nat.le_add_right _ _), ?_⟩
          rw [Ws50Params.P_at_succ]
          unfold Ws50Params.P_step
          change P_kt + x < P_kt + ℓ_kt
          omega
        have hr_j : Ws50Params.offsetOf (P_kt + x) = x + 1 := by
          unfold Ws50Params.offsetOf
          rw [hk_j, ht_j]
          change P_kt + x - P_kt + 1 = x + 1
          omega
        have hm_j : Ws50Params.m (P_kt + x) = Ws50Params.M_at k (t_seq k) + (x + 1) * D k := by
          unfold Ws50Params.m Ws50Params.trial_exp
          rw [hk_j, ht_j, hr_j]
        have hn_j : (Ws50Params.n (P_kt + x) : ℝ) = (2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + (x + 1) * D k) := by
          unfold Ws50Params.n
          rw [hm_j]
          push_cast; rfl
        rw [hn_j, mul_comm α]
      exact hbij
    -- Bound the first sum by -P_kt
    have hfirst : - (P_kt : ℝ) ≤ ∑ j ∈ Finset.range P_kt, f (Int.fract (α * (Ws50Params.n j : ℝ))) := by
      calc - (P_kt : ℝ) = ∑ _j ∈ Finset.range P_kt, (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
          have hmul : α * (Ws50Params.n j : ℝ) = (2 : ℝ) ^ Ws50Params.m j * α := by
            unfold Ws50Params.n; push_cast; ring
          rw [hmul]
          exact (hα_lb j).2.1
    -- Bound the second sum using local_amplification + (f - F k ≥ -1)
    have hsecond_split :
        (∑ r ∈ Finset.Icc 1 ℓ_kt, F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α)) - (ℓ_kt : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 ℓ_kt, f (Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α)) := by
      have hterm : ∀ r ∈ Finset.Icc 1 ℓ_kt,
          F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α) - 1 ≤
          f (Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α)) := by
        intro r hr
        -- Find j = P_kt + (r - 1) so m j = M_at k (t_seq k) + r * D k
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hr2 : r ≤ ℓ_kt := (Finset.mem_Icc.1 hr).2
        let j := P_kt + (r - 1)
        have hk_j : Ws50Params.stageOf j = k := by
          rw [Ws50Params.stageOf_eq_iff]
          refine ⟨le_trans (Ws50Params.P_at_ge_self _ _) (Nat.le_add_right _ _), ?_⟩
          rw [Ws50Params.stageState_P₀_succ]
          have h1 : j < P_kt + ℓ_kt := by omega
          have h2 : P_kt + ℓ_kt = Ws50Params.P_at (P₀ k) (t_seq k + 1) := by
            rw [Ws50Params.P_at_succ]; rfl
          have h3 : Ws50Params.P_at (P₀ k) (t_seq k + 1) ≤ Ws50Params.N_star_stage k (P₀ k) :=
            Ws50Params.P_at_mono _ (by have := ht_seq k; dsimp only [T] at this; omega)
          dsimp only [P₀] at h1 h2 h3 ⊢
          omega
        have ht_j : Ws50Params.blockOf j = t_seq k := by
          rw [Ws50Params.blockOf_eq_iff, hk_j]
          refine ⟨Nat.le_add_right _ _, ?_⟩
          rw [Ws50Params.P_at_succ]; unfold Ws50Params.P_step
          change j < P_kt + ℓ_kt; omega
        have hr_j : Ws50Params.offsetOf j = r := by
          unfold Ws50Params.offsetOf; rw [hk_j, ht_j]
          change P_kt + (r - 1) - P_kt + 1 = r; omega
        have hm_j : Ws50Params.m j = Ws50Params.M_at k (t_seq k) + r * D k := by
          unfold Ws50Params.m Ws50Params.trial_exp; rw [hk_j, ht_j, hr_j]
        have hlb := (hα_lb j).2.2 k
        rw [hm_j] at hlb
        have hF_per : F k (Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α)) =
            F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α) := by
          have h := ((F_periodic k).int_mul
            ⌊(2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α⌋
            (Int.fract ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α))).symm
          simpa [mul_one, Int.fract_add_floor] using h
        linarith
      calc (∑ r ∈ Finset.Icc 1 ℓ_kt, F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α)) - (ℓ_kt : ℝ)
          = ∑ r ∈ Finset.Icc 1 ℓ_kt, (F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α) - 1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hamp : 2 * (B k : ℝ) * (ℓ_kt : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 ℓ_kt, F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α) := by
      have hF_eq : ∀ r, F k ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α) =
          Erdos50Block.block (Ws50Params.lam k) (L k) (d k) (D k) 0
            ((2 : ℝ) ^ (Ws50Params.M_at k (t_seq k) + r * D k) * α) := fun r => F_eq_block k _
      simp_rw [hF_eq]
      have hlam0 : 0 < Ws50Params.lam k := by unfold Ws50Params.lam; positivity
      have hlam1 : Ws50Params.lam k ≤ 1 := by
        unfold Ws50Params.lam
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hℓ1 : 1 ≤ ℓ_kt := by unfold ℓ_kt Ws50Params.ℓ_rec; omega
      have hℓL : 8 * ℓ_kt ≤ L k := by
        have hmono : Ws50Params.P_at (P₀ k) (t_seq k) ≤ Ws50Params.P_at (P₀ k) (T k - 1) :=
          Ws50Params.P_at_mono _ (by have := ht_seq k; dsimp only [T, P₀] at this ⊢; omega)
        have hℓ_mono : Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (t_seq k)) ≤
            Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1)) := by
          unfold Ws50Params.ℓ_rec; omega
        change 8 * Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (t_seq k)) ≤
          8 * Ws50Params.ℓ_rec (Ws50Params.P_at (P₀ k) (T k - 1))
        omega
      have hhit' : ∃ h ∈ Finset.Icc (ℓ_kt + 1) (L k + 1),
          Int.fract ((2 : ℝ) ^ (0 + Ws50Params.M_at k (t_seq k) + h * D k) * α) < (2 : ℝ) ^ (-(d k : ℤ)) :=
        ⟨h_seq k, hh_seq k, by simpa [Nat.zero_add] using hhit_seq k⟩
      exact Erdos50Block.local_amplification (Ws50Params.lam k) hlam0 hlam1 (B k) (L k) (d k) (D k)
        0 (Ws50Params.M_at k (t_seq k)) ℓ_kt α (Ws50Params.B_stage_ge_100 k (P₀ k)) hℓ1 hℓL
        (d_pow_ge k) hhit'
    have hsum_ge : ((B k : ℝ) - 1) * (N_seq k : ℝ) ≤
        ∑ j ∈ Finset.range (N_seq k), f (Int.fract (α * (Ws50Params.n j : ℝ))) := by
      have hN_le : (N_seq k : ℝ) ≤ (21 / 20 : ℝ) * (ℓ_kt : ℝ) := by
        have hnat : P_kt + ℓ_kt ≤ 21 * ℓ_kt / 20 := Ws50Params.N_le_ell P_kt
        have h20 : 20 * (P_kt + ℓ_kt) ≤ 21 * ℓ_kt := by
          unfold ℓ_kt Ws50Params.ℓ_rec at *; omega
        have hreal : (20 : ℝ) * (N_seq k : ℝ) ≤ 21 * (ℓ_kt : ℝ) := by
          rw [hN_eq]; exact_mod_cast h20
        linarith
      have hB0 : (0 : ℝ) ≤ (B k : ℝ) := by positivity
      have h1 : (B k : ℝ) * (N_seq k : ℝ) ≤ 2 * (B k : ℝ) * (ℓ_kt : ℝ) := by nlinarith
      rw [hsplit]
      have hN_real : (N_seq k : ℝ) = (P_kt : ℝ) + (ℓ_kt : ℝ) := by rw [hN_eq]; push_cast; rfl
      linarith
    have hlog_mono : Real.sqrt (Real.log (Real.log (N_seq k : ℝ))) ≤
        Real.sqrt (Real.log (Real.log (Ws50Params.N_star_stage k (P₀ k) : ℝ))) := by
      apply Real.sqrt_le_sqrt
      have hN_ge : (20 : ℝ) ≤ (N_seq k : ℝ) := by
        have h1 : 20 ≤ N_seq k := by
          rw [hN_eq]
          show 20 ≤ P_kt + 20 * (P_kt + 1)
          omega
        exact_mod_cast h1
      have hN_le_star : (N_seq k : ℝ) ≤ (Ws50Params.N_star_stage k (P₀ k) : ℝ) := by
        exact_mod_cast Ws50Params.P_at_mono (P₀ k) (by have := ht_seq k; dsimp only [T] at this; omega)
      have hlog1 : 1 ≤ Real.log (N_seq k : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      exact Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hN_le_star)
    have hB_ge : (k + 2 : ℝ) * Real.sqrt (Real.log (Real.log (Ws50Params.N_star_stage k (P₀ k) : ℝ))) ≤
        (B k : ℝ) - 1 := Ws50Params.B_stage_ge_sqrt_log_log k (P₀ k)
    have hk_nn : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
    have hN_nn : (0 : ℝ) ≤ (N_seq k : ℝ) := by positivity
    calc (k + 2 : ℝ) * ((N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k : ℝ))))
        = (N_seq k : ℝ) * ((k + 2 : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k : ℝ)))) := by ring
      _ ≤ (N_seq k : ℝ) * ((k + 2 : ℝ) * Real.sqrt (Real.log (Real.log (Ws50Params.N_star_stage k (P₀ k) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_mono hk_nn) hN_nn
      _ ≤ (N_seq k : ℝ) * ((B k : ℝ) - 1) := mul_le_mul_of_nonneg_left hB_ge hN_nn
      _ = ((B k : ℝ) - 1) * (N_seq k : ℝ) := by ring
      _ ≤ _ := hsum_ge
  have hpos_ev : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) * Real.sqrt (Real.log (Real.log N)) := by
    rw [eventually_atTop]
    refine ⟨16, fun N hN => ?_⟩
    have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp1 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp (Real.exp 1) < (16 : ℝ) := by
      have hlog16 : 11 / 4 < Real.log (16 : ℝ) := by
        have hpow16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [hpow16, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      calc Real.exp (Real.exp 1) < Real.exp (Real.log (16 : ℝ)) :=
            Real.exp_lt_exp.mpr (lt_trans hexp1 hlog16)
        _ = 16 := Real.exp_log (by norm_num)
    have hlog1 : 1 < Real.log (N : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have hlog2 : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlog1
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr hlog2)
  exact Erdos50.not_isLittleO_of_large_seq
    (fun N => ∑ j ∈ Finset.range N, f (Int.fract (α * (Ws50Params.n j : ℝ))))
    N_seq hN_tendsto hN_large hpos_ev hα_o

end Ws50Bridge
