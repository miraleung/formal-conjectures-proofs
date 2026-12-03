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
public import Erdos706.Defs
public import Erdos706.Ws38.AlgebraicPlane

/-!
# Conditional Multiple Averages and Ergodic Decomposition on `D`

Constructs an explicit Følner sequence on `KAlg`, proves Mean Ergodicity (Lemma 3.2),
the ergodic decomposition of `KAlg`-invariant probability measures on `D` via
`condExpKernel`, and Conditional Multiple Averages (Lemma 3.3).
-/


@[expose] public section

open Complex MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise InnerProductSpace symmDiff

namespace Erdos706.Ws38.CondAvg

/-! ### 1. Følner sequences on `KAlg` -/

noncomputable local instance : DecidableEq KAlg := Classical.decEq _

/-- A Følner sequence in `KAlg` is a sequence of nonempty finite sets asymptotically invariant
under multiplication by every element of `KAlg`. -/
structure IsFoelner (Φ : ℕ → Finset KAlg) : Prop where
  nonempty : ∀ N, (Φ N).Nonempty
  foelner : ∀ u : KAlg,
    Tendsto (fun N => (((u • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card) atTop (𝓝 0)

lemma isFoelner_smul {Φ : ℕ → Finset KAlg} (hΦ : IsFoelner Φ) (g : ℕ → KAlg) :
    IsFoelner (fun N => g N • Φ N) where
  nonempty N := (hΦ.nonempty N).smul_finset
  foelner u := by
    have heq : ∀ N,
        (((u • (g N • Φ N)) ∆ (g N • Φ N)).card : ℝ) / (g N • Φ N).card =
          (((u • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card := by
      intro N
      have hcomm : u • (g N • Φ N) = g N • (u • Φ N) := by
        rw [smul_smul, smul_smul, mul_comm]
      rw [hcomm, ← Finset.smul_finset_symmDiff]
      simp [Finset.card_smul_finset]
    simpa only [heq] using hΦ.foelner u

section FoelnerConstruction

noncomputable def enumKAlg : ℕ → KAlg :=
  (exists_surjective_nat KAlg).choose

lemma enumKAlg_surjective : Function.Surjective enumKAlg :=
  (exists_surjective_nat KAlg).choose_spec

noncomputable def boxKAlg (N M : ℕ) : Finset KAlg :=
  (Finset.univ : Finset (Fin N → Fin M)).image
    (fun a => ∏ i : Fin N, (enumKAlg i.1) ^ (a i).1)

private lemma boxKAlg_nonempty (N : ℕ) {M : ℕ} (hM : 0 < M) : (boxKAlg N M).Nonempty := by
  refine ⟨∏ i : Fin N, (enumKAlg i.1) ^ (0 : ℕ), ?_⟩
  rw [boxKAlg, Finset.mem_image]
  refine ⟨fun _ => ⟨0, hM⟩, Finset.mem_univ _, rfl⟩

private lemma boxKAlg_mono (N M : ℕ) : boxKAlg N M ⊆ boxKAlg N (M + 1) := by
  intro x hx
  rw [boxKAlg, Finset.mem_image] at hx ⊢
  obtain ⟨a, _, rfl⟩ := hx
  exact ⟨fun i => ⟨(a i).1, Nat.lt_succ_of_lt (a i).2⟩, Finset.mem_univ _, rfl⟩

private lemma smul_boxKAlg_subset (N M : ℕ) (j : Fin N) :
    enumKAlg j.1 • boxKAlg N M ⊆ boxKAlg N (M + 1) := by
  intro x hx
  rw [Finset.mem_smul_finset] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [boxKAlg, Finset.mem_image] at hy
  obtain ⟨a, _, rfl⟩ := hy
  rw [boxKAlg, Finset.mem_image]
  refine ⟨fun i =>
    if i = j then ⟨(a j).1 + 1, Nat.succ_lt_succ (a j).2⟩
    else ⟨(a i).1, Nat.lt_succ_of_lt (a i).2⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  have hsplit : (∏ i : Fin N, enumKAlg i.1 ^ (if i = j then (a j).1 + 1 else (a i).1)) =
      (enumKAlg j.1 ^ ((a j).1 + 1)) *
        ∏ i ∈ Finset.univ.erase j, enumKAlg i.1 ^ (a i).1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.mp hi).1]
  have hsplit2 : (∏ i : Fin N, enumKAlg i.1 ^ (a i).1) =
      (enumKAlg j.1 ^ (a j).1) * ∏ i ∈ Finset.univ.erase j, enumKAlg i.1 ^ (a i).1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [apply_ite Fin.val]
  rw [hsplit, hsplit2, smul_eq_mul, ← mul_assoc, pow_succ']

private lemma boxKAlg_card_le (N M : ℕ) : (boxKAlg N M).card ≤ M ^ N := by
  calc (boxKAlg N M).card
      ≤ (Finset.univ : Finset (Fin N → Fin M)).card := by
        rw [boxKAlg]; exact Finset.card_image_le
    _ = M ^ N := by simp

lemma exists_good_box_size (N : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ((boxKAlg N (M + 1)).card : ℝ) < (1 + 1 / (2 * (N + 1) : ℝ)) * (boxKAlg N M).card := by
  by_contra hno
  push Not at hno
  set ε : ℝ := 1 / (2 * (N + 1) : ℝ)
  have hε : 0 < ε := by positivity
  have hgrow : ∀ m : ℕ, (1 + ε) ^ m ≤ ((boxKAlg N (m + 1)).card : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, zero_add]
      have h1 : 0 < (boxKAlg N 1).card := Finset.card_pos.mpr (boxKAlg_nonempty N one_pos)
      exact_mod_cast h1
    | succ m ihm =>
      calc (1 + ε) ^ (m + 1)
          = (1 + ε) * (1 + ε) ^ m := by ring
        _ ≤ (1 + ε) * ((boxKAlg N (m + 1)).card : ℝ) :=
            mul_le_mul_of_nonneg_left ihm (by positivity)
        _ ≤ ((boxKAlg N (m + 2)).card : ℝ) := hno (m + 1) (Nat.succ_pos m)
  have hbound : ∀ m : ℕ, (1 + ε) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ N := by
    intro m
    refine (hgrow m).trans ?_
    exact_mod_cast boxKAlg_card_le N (m + 1)
  have hlarge : ∃ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ N < (1 + ε) ^ m := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((Nat.factorial (N + 1) : ℝ) * 2 ^ N / ε ^ (N + 1))
    let m : ℕ := max (2 * N + 2) (K + N)
    have hm1 : N + 1 ≤ m := by omega
    have hm2 : 2 * N + 2 ≤ m := le_max_left _ _
    have hmK : K ≤ m - N := by omega
    have hchoose : ((m - N : ℕ) : ℝ) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) ≤
        (m.choose (N + 1) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hdesc : (m - N) ^ (N + 1) ≤ m.descFactorial (N + 1) := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (m - N) ^ (N + 1)
            = ∏ _i ∈ Finset.range (N + 1), (m - N) := by simp
          _ ≤ ∏ i ∈ Finset.range (N + 1), (m - i) := by
              refine Finset.prod_le_prod fun i hi => ?_
              have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
      have hfac := Nat.descFactorial_eq_factorial_mul_choose m (N + 1)
      have hle_nat : (m - N) ^ (N + 1) ≤ m.choose (N + 1) * (N + 1).factorial := by
        rw [mul_comm, ← hfac]; exact hdesc
      exact_mod_cast hle_nat
    have hbinom : (m.choose (N + 1) : ℝ) * ε ^ (N + 1) ≤ (1 + ε) ^ m := by
      have hmem : N + 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hpow' : (1 + ε) ^ m = (ε + 1) ^ m := by rw [add_comm]
      rw [hpow', add_pow]
      have hle' := Finset.single_le_sum (f := fun k => ε ^ k * (1 : ℝ) ^ (m - k) * m.choose k)
        (fun k _ => by positivity) hmem
      simpa [mul_comm, mul_assoc] using hle'
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ N ≤ (2 * ((m - N : ℕ) : ℝ)) ^ N := by
      gcongr
      have : m + 1 ≤ 2 * (m - N) := by omega
      exact_mod_cast this
    have hlt : (2 * ((m - N : ℕ) : ℝ)) ^ N <
        ((m - N : ℕ) : ℝ) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * ε ^ (N + 1) := by
      have hmN_pos : (0 : ℝ) < ((m - N : ℕ) : ℝ) := by
        have : 0 < m - N := by omega
        exact_mod_cast this
      have hK_lt : (Nat.factorial (N + 1) : ℝ) * 2 ^ N / ε ^ (N + 1) < ((m - N : ℕ) : ℝ) :=
        lt_of_lt_of_le hK (by exact_mod_cast hmK)
      rw [mul_pow, pow_succ, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      have hK_mul : (Nat.factorial (N + 1) : ℝ) * 2 ^ N < ((m - N : ℕ) : ℝ) * ε ^ (N + 1) :=
        (div_lt_iff₀ (by positivity)).mp hK_lt
      calc 2 ^ N * ((m - N : ℕ) : ℝ) ^ N * (Nat.factorial (N + 1) : ℝ)
          = ((m - N : ℕ) : ℝ) ^ N * ((Nat.factorial (N + 1) : ℝ) * 2 ^ N) := by ring
        _ < ((m - N : ℕ) : ℝ) ^ N * (((m - N : ℕ) : ℝ) * ε ^ (N + 1)) := by
            exact mul_lt_mul_of_pos_left hK_mul (by positivity)
        _ = ((m - N : ℕ) : ℝ) ^ N * ((m - N : ℕ) : ℝ) * ε ^ (N + 1) := by ring
    refine ⟨m, lt_of_le_of_lt hpow_le (lt_of_lt_of_le hlt ?_)⟩
    calc ((m - N : ℕ) : ℝ) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * ε ^ (N + 1)
        ≤ (m.choose (N + 1) : ℝ) * ε ^ (N + 1) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ ≤ (1 + ε) ^ m := hbinom
  obtain ⟨m, hm⟩ := hlarge
  linarith [hbound m]

/-- Explicit Følner sequence on `KAlg`. -/
noncomputable def foelnerSeq (N : ℕ) : Finset KAlg :=
  boxKAlg N (exists_good_box_size N).choose

lemma foelnerSeq_isFoelner : IsFoelner foelnerSeq where
  nonempty N := boxKAlg_nonempty N (exists_good_box_size N).choose_spec.1
  foelner u := by
    obtain ⟨k, hk⟩ := enumKAlg_surjective u
    subst hk
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₀ (k + 1), fun N hN => ?_⟩
    have hkN : k < N := lt_of_lt_of_le (Nat.lt_of_succ_le (le_trans (le_max_right _ _) hN)) le_rfl
    have hN₀' : N₀ ≤ N := le_trans (le_max_left _ _) hN
    set M := (exists_good_box_size N).choose
    have hM_pos : 0 < M := (exists_good_box_size N).choose_spec.1
    have hM_lt : ((boxKAlg N (M + 1)).card : ℝ) <
        (1 + 1 / (2 * (N + 1) : ℝ)) * (boxKAlg N M).card :=
      (exists_good_box_size N).choose_spec.2
    have hsub : (enumKAlg k • boxKAlg N M) \ boxKAlg N M ⊆ boxKAlg N (M + 1) \ boxKAlg N M :=
      Finset.sdiff_subset_sdiff (smul_boxKAlg_subset N M ⟨k, hkN⟩) Finset.Subset.rfl
    have hcard_sdiff : ((enumKAlg k • boxKAlg N M) \ boxKAlg N M).card ≤
        (boxKAlg N (M + 1)).card - (boxKAlg N M).card := by
      rw [← Finset.card_sdiff_of_subset (boxKAlg_mono N M)]
      exact Finset.card_le_card hsub
    have hcard_symm : ((enumKAlg k • boxKAlg N M) ∆ (boxKAlg N M)).card =
        2 * ((enumKAlg k • boxKAlg N M) \ boxKAlg N M).card := by
      have heq_card : (enumKAlg k • boxKAlg N M).card = (boxKAlg N M).card :=
        Finset.card_smul_finset _ _
      rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 : (enumKAlg k • boxKAlg N M \ boxKAlg N M).card +
          (enumKAlg k • boxKAlg N M ∩ boxKAlg N M).card = (enumKAlg k • boxKAlg N M).card :=
        Finset.card_sdiff_add_card_inter _ _
      have h2 : (boxKAlg N M \ (enumKAlg k • boxKAlg N M)).card +
          (boxKAlg N M ∩ (enumKAlg k • boxKAlg N M)).card = (boxKAlg N M).card :=
        Finset.card_sdiff_add_card_inter _ _
      rw [Finset.inter_comm] at h2
      omega
    have hcard_pos : (0 : ℝ) < (boxKAlg N M).card := by
      exact_mod_cast Finset.card_pos.mpr (boxKAlg_nonempty N hM_pos)
    have hbound1 : (((enumKAlg k • boxKAlg N M) ∆ (boxKAlg N M)).card : ℝ) / (boxKAlg N M).card ≤
        2 * (((boxKAlg N (M + 1)).card : ℝ) - (boxKAlg N M).card) / (boxKAlg N M).card := by
      gcongr
      rw [hcard_symm]
      push_cast
      have hle : ((enumKAlg k • boxKAlg N M \ boxKAlg N M).card : ℝ) ≤
          ((boxKAlg N (M + 1)).card : ℝ) - (boxKAlg N M).card := by
        have hmono : (boxKAlg N M).card ≤ (boxKAlg N (M + 1)).card :=
          Finset.card_le_card (boxKAlg_mono N M)
        have := hcard_sdiff
        zify [hmono] at this ⊢
        exact_mod_cast this
      linarith
    have hbound2 : 2 * (((boxKAlg N (M + 1)).card : ℝ) - (boxKAlg N M).card) / (boxKAlg N M).card <
        1 / (N + 1 : ℝ) := by
      rw [div_lt_iff₀ hcard_pos]
      have hdiff : ((boxKAlg N (M + 1)).card : ℝ) - (boxKAlg N M).card <
          1 / (2 * (N + 1) : ℝ) * (boxKAlg N M).card := by linarith
      calc 2 * (((boxKAlg N (M + 1)).card : ℝ) - (boxKAlg N M).card)
          < 2 * (1 / (2 * (N + 1) : ℝ) * (boxKAlg N M).card) := by linarith
        _ = 1 / (N + 1 : ℝ) * (boxKAlg N M).card := by
            have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hN1]
    have hbound3 : (1 : ℝ) / (N + 1 : ℝ) < ε := by
      have hN₀_lt : (1 / ε) < N₀ := hN₀
      have hN_lt : (1 / ε) < N + 1 :=
        lt_of_lt_of_le hN₀_lt (by exact_mod_cast Nat.le_succ_of_le hN₀')
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hN_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt hbound1 (lt_trans hbound2 hbound3)

end FoelnerConstruction

/-! ### 2. Lemma 3.2: Mean Ergodicity along Følner sequences -/

section MeanErgodicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed submodule of vectors invariant under a unitary representation `V`. -/
def invSubmodule (V : KAlg →* (H →ₗᵢ[ℂ] H)) : Submodule ℂ H where
  carrier := {x : H | ∀ u : KAlg, V u x = x}
  add_mem' hx hy u := by rw [map_add, hx u, hy u]
  zero_mem' u := by rw [map_zero]
  smul_mem' c x hx u := by rw [map_smul, hx u]

omit [CompleteSpace H] in
lemma isClosed_invSubmodule (V : KAlg →* (H →ₗᵢ[ℂ] H)) :
    IsClosed (invSubmodule V : Set H) := by
  have h : (invSubmodule V : Set H) = ⋂ u : KAlg, {x : H | V u x = x} := by
    ext x; simp [invSubmodule]
  rw [h]
  exact isClosed_iInter fun u => isClosed_eq (V u).continuous continuous_id

instance (V : KAlg →* (H →ₗᵢ[ℂ] H)) : CompleteSpace (invSubmodule V) :=
  (isClosed_invSubmodule V).completeSpace_coe

/-- The Følner averaging operator `Av_{u ∈ Φ} V u`. -/
noncomputable def avgOp (V : KAlg →* (H →ₗᵢ[ℂ] H)) (Φ : Finset KAlg) : H →L[ℂ] H :=
  ((Φ.card : ℂ)⁻¹) • ∑ u ∈ Φ, (V u).toContinuousLinearMap

omit [CompleteSpace H] in
lemma avgOp_apply (V : KAlg →* (H →ₗᵢ[ℂ] H)) (Φ : Finset KAlg) (x : H) :
    avgOp V Φ x = ((Φ.card : ℂ)⁻¹) • ∑ u ∈ Φ, V u x := by
  simp [avgOp]

omit [CompleteSpace H] in
lemma norm_avgOp_le (V : KAlg →* (H →ₗᵢ[ℂ] H)) {Φ : Finset KAlg} (hΦ : Φ.Nonempty) (x : H) :
    ‖avgOp V Φ x‖ ≤ ‖x‖ := by
  rw [avgOp_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hcard : (0 : ℝ) < Φ.card := by exact_mod_cast Finset.card_pos.mpr hΦ
  calc (Φ.card : ℝ)⁻¹ * ‖∑ u ∈ Φ, V u x‖
      ≤ (Φ.card : ℝ)⁻¹ * ∑ u ∈ Φ, ‖V u x‖ := by
        gcongr; exact norm_sum_le _ _
    _ = (Φ.card : ℝ)⁻¹ * (Φ.card * ‖x‖) := by simp
    _ = ‖x‖ := by field_simp [hcard.ne']

omit [CompleteSpace H] in
lemma avgOp_eq_of_mem_invSubmodule (V : KAlg →* (H →ₗᵢ[ℂ] H)) {Φ : Finset KAlg}
    (hΦ : Φ.Nonempty) {x : H} (hx : x ∈ invSubmodule V) : avgOp V Φ x = x := by
  rw [avgOp_apply]
  have hsum : ∑ u ∈ Φ, V u x = (Φ.card : ℂ) • x := by
    calc ∑ u ∈ Φ, V u x
        = ∑ _u ∈ Φ, x := Finset.sum_congr rfl fun u _ => hx u
      _ = Φ.card • x := Finset.sum_const _
      _ = (Φ.card : ℂ) • x := by rw [Nat.cast_smul_eq_nsmul]
  have hcard : (Φ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hΦ).ne'
  rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]

omit [CompleteSpace H] in
lemma avgOp_sub_tendsto_zero (V : KAlg →* (H →ₗᵢ[ℂ] H)) {Φ : ℕ → Finset KAlg}
    (hΦ : IsFoelner Φ) (k : KAlg) (v : H) :
    Tendsto (fun N => avgOp V (Φ N) (V k v - v)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hv : ‖v‖ = 0
  · refine ⟨0, fun N _ => ?_⟩
    have hv0 : v = 0 := norm_eq_zero.mp hv
    simpa [hv0, dist_zero_right] using hε
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have hF := Metric.tendsto_atTop.mp (hΦ.foelner k) (ε / ‖v‖) (div_pos hε hv_pos)
    obtain ⟨N₀, hN₀⟩ := hF
    refine ⟨N₀, fun N hN => ?_⟩
    have hcard_pos : (0 : ℝ) < (Φ N).card := by
      exact_mod_cast Finset.card_pos.mpr (hΦ.nonempty N)
    have hsum_eq : ∑ u ∈ Φ N, V u (V k v - v) =
        ∑ w ∈ (k • Φ N) \ (Φ N), V w v - ∑ u ∈ (Φ N) \ (k • Φ N), V u v := by
      have h1 : ∑ u ∈ Φ N, V u (V k v - v) =
          ∑ u ∈ Φ N, V (u * k) v - ∑ u ∈ Φ N, V u v := by
        simp only [map_sub, Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_mul]; rfl
      have h2 : ∑ u ∈ Φ N, V (u * k) v = ∑ w ∈ k • Φ N, V w v := by
        change _ = ∑ w ∈ (Φ N).image (k * ·), V w v
        rw [Finset.sum_image (fun a _ b _ h => mul_left_cancel h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_comm]
      rw [h1, h2]
      have hs1 : ∑ w ∈ k • Φ N, V w v =
          ∑ w ∈ (k • Φ N) \ (Φ N), V w v + ∑ w ∈ (k • Φ N) ∩ (Φ N), V w v := by
        rw [← Finset.sum_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
          Finset.sdiff_union_inter]
      have hs2 : ∑ u ∈ Φ N, V u v =
          ∑ u ∈ (Φ N) \ (k • Φ N), V u v + ∑ u ∈ (Φ N) ∩ (k • Φ N), V u v := by
        rw [← Finset.sum_union (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right),
          Finset.sdiff_union_inter]
      rw [hs1, hs2, Finset.inter_comm (Φ N) (k • Φ N)]
      abel
    have hnorm : ‖avgOp V (Φ N) (V k v - v)‖ ≤
        ((((k • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card) * ‖v‖ := by
      rw [avgOp_apply, hsum_eq, norm_smul, norm_inv, Complex.norm_natCast]
      have htri : ‖∑ w ∈ (k • Φ N) \ (Φ N), V w v - ∑ u ∈ (Φ N) \ (k • Φ N), V u v‖ ≤
          (((k • Φ N) ∆ (Φ N)).card : ℝ) * ‖v‖ := by
        calc ‖∑ w ∈ (k • Φ N) \ (Φ N), V w v - ∑ u ∈ (Φ N) \ (k • Φ N), V u v‖
            ≤ ‖∑ w ∈ (k • Φ N) \ (Φ N), V w v‖ + ‖∑ u ∈ (Φ N) \ (k • Φ N), V u v‖ :=
              norm_sub_le _ _
          _ ≤ ∑ w ∈ (k • Φ N) \ (Φ N), ‖V w v‖ + ∑ u ∈ (Φ N) \ (k • Φ N), ‖V u v‖ := by
              gcongr <;> exact norm_sum_le _ _
          _ = (((k • Φ N \ Φ N).card + (Φ N \ k • Φ N).card : ℕ) : ℝ) * ‖v‖ := by
              simp only [LinearIsometry.norm_map, Finset.sum_const, nsmul_eq_mul]
              push_cast; ring
          _ = (((k • Φ N) ∆ (Φ N)).card : ℝ) * ‖v‖ := by
              rw [symmDiff_def, Finset.sup_eq_union,
                Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      calc ((Φ N).card : ℝ)⁻¹ *
            ‖∑ w ∈ (k • Φ N) \ (Φ N), V w v - ∑ u ∈ (Φ N) \ (k • Φ N), V u v‖
          ≤ ((Φ N).card : ℝ)⁻¹ * ((((k • Φ N) ∆ (Φ N)).card : ℝ) * ‖v‖) := by gcongr
        _ = ((((k • Φ N) ∆ (Φ N)).card : ℝ) / (Φ N).card) * ‖v‖ := by ring
    have hF' := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hF'
    rw [dist_zero_right]
    exact lt_of_le_of_lt hnorm (by rwa [← lt_div_iff₀ hv_pos])

lemma invSubmodule_orthogonal_le_closure (V : KAlg →* (H →ₗᵢ[ℂ] H)) :
    (invSubmodule V)ᗮ ≤ (Submodule.span ℂ {w : H | ∃ k v, w = V k v - v}).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine Submodule.orthogonal_le fun y hy => ?_
  intro u
  have hy_ortho : ∀ k v, ⟪V k v - v, y⟫_ℂ = 0 := fun k v =>
    (Submodule.mem_orthogonal _ _).mp hy (V k v - v) (Submodule.subset_span ⟨k, v, rfl⟩)
  have hinv_u : V u⁻¹ y = y := by
    have hzero : ⟪V u⁻¹ y - y, V u⁻¹ y - y⟫_ℂ = 0 := by
      have h1 : ⟪V u (V u⁻¹ y - y), y⟫_ℂ = ⟪V u⁻¹ y - y, y⟫_ℂ := by
        rw [← sub_eq_zero, ← inner_sub_left]; exact hy_ortho u (V u⁻¹ y - y)
      have h2 : ⟪V u (V u⁻¹ y - y), y⟫_ℂ = ⟪V u⁻¹ y - y, V u⁻¹ y⟫_ℂ := by
        calc ⟪V u (V u⁻¹ y - y), y⟫_ℂ
            = ⟪V u (V u⁻¹ y - y), V u (V u⁻¹ y)⟫_ℂ := by
              congr 1; change y = (V u * V u⁻¹) y
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
          _ = ⟪V u⁻¹ y - y, V u⁻¹ y⟫_ℂ := (V u).inner_map_map _ _
      rw [inner_sub_right, ← h2, h1, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  calc V u y = V u (V u⁻¹ y) := by rw [hinv_u]
    _ = y := by
        change (V u * V u⁻¹) y = y
        rw [← map_mul, mul_inv_cancel, map_one]; rfl

omit [CompleteSpace H] in
lemma avgOp_tendsto_zero_of_mem_span (V : KAlg →* (H →ₗᵢ[ℂ] H)) {Φ : ℕ → Finset KAlg}
    (hΦ : IsFoelner Φ) {g : H} (hg : g ∈ Submodule.span ℂ {w : H | ∃ k v, w = V k v - v}) :
    Tendsto (fun N => avgOp V (Φ N) g) atTop (𝓝 0) := by
  induction hg using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, v, rfl⟩ := hw
    exact avgOp_sub_tendsto_zero V hΦ k v
  | zero => simp
  | add a b _ _ iha ihb => simpa only [map_add, add_zero] using iha.add ihb
  | smul c a _ iha => simpa only [map_smul, smul_zero] using (tendsto_const_nhds (x := c)).smul iha

/-- **Lemma 3.2 (Mean Ergodicity along Følner sequences)**: for any unitary representation
`V : KAlg →* (H →ₗᵢ[ℂ] H)` and Følner sequence `Φ`, `Av_{u ∈ Φ N} V u` converges strongly to the
orthogonal projection onto the `KAlg`-invariant subspace. -/
theorem mean_ergodic_foelner (V : KAlg →* (H →ₗᵢ[ℂ] H)) {Φ : ℕ → Finset KAlg}
    (hΦ : IsFoelner Φ) (x : H) :
    Tendsto (fun N => avgOp V (Φ N) x) atTop (𝓝 ((invSubmodule V).starProjection x)) := by
  set P := (invSubmodule V).starProjection
  have hx_split : x = P x + (x - P x) := by abel
  have hP_mem : P x ∈ invSubmodule V :=
    ((invSubmodule V).orthogonalProjectionOnto x).2
  have hdiff_ortho : x - P x ∈ (invSubmodule V)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hdiff_cl : x - P x ∈
      (Submodule.span ℂ {w : H | ∃ k v, w = V k v - v}).topologicalClosure :=
    invSubmodule_orthogonal_le_closure V hdiff_ortho
  have h_ortho_tendsto : Tendsto (fun N => avgOp V (Φ N) (x - P x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    change x - P x ∈ closure (Submodule.span ℂ {w : H | ∃ k v, w = V k v - v} : Set H) at hdiff_cl
    rw [Metric.mem_closure_iff] at hdiff_cl
    obtain ⟨g, hg_mem, hg_dist⟩ := hdiff_cl (ε / 2) (half_pos hε)
    have hg_tendsto : Tendsto (fun N => avgOp V (Φ N) g) atTop (𝓝 0) :=
      avgOp_tendsto_zero_of_mem_span V hΦ hg_mem
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hg_tendsto (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_zero_right]
    calc ‖avgOp V (Φ N) (x - P x)‖
        = ‖avgOp V (Φ N) (x - P x - g) + avgOp V (Φ N) g‖ := by
          rw [← map_add, sub_add_cancel]
      _ ≤ ‖avgOp V (Φ N) (x - P x - g)‖ + ‖avgOp V (Φ N) g‖ := norm_add_le _ _
      _ ≤ ‖x - P x - g‖ + ‖avgOp V (Φ N) g‖ := by
          gcongr; exact norm_avgOp_le V (hΦ.nonempty N) _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add ?_ ?_
          · simpa [dist_eq_norm] using hg_dist
          · simpa [dist_zero_right] using hN₀ N hN
      _ = ε := add_halves ε
  have h_all : ∀ N, avgOp V (Φ N) x = P x + avgOp V (Φ N) (x - P x) := by
    intro N
    conv_lhs => rw [hx_split, map_add, avgOp_eq_of_mem_invSubmodule V (hΦ.nonempty N) hP_mem]
  simpa only [h_all, add_zero] using tendsto_const_nhds.add h_ortho_tendsto

/-- Restrict a unitary representation `V` along `u ↦ u ^ d`. -/
noncomputable def powHom (V : KAlg →* (H →ₗᵢ[ℂ] H)) (d : ℤ) : KAlg →* (H →ₗᵢ[ℂ] H) where
  toFun u := V (u ^ d)
  map_one' := by simp
  map_mul' u v := by rw [mul_zpow, map_mul]

omit [CompleteSpace H] in
lemma invSubmodule_powHom_eq (V : KAlg →* (H →ₗᵢ[ℂ] H)) {d : ℤ} (hd : d ≠ 0) :
    invSubmodule (powHom V d) = invSubmodule V := by
  ext x
  constructor
  · intro hx u
    have hsurj : ∃ v : KAlg, v ^ d = u := by
      rcases Int.lt_trichotomy d 0 with hneg | rfl | hpos
      · have hn : 0 < d.natAbs := Int.natAbs_pos.mpr hd
        obtain ⟨v, hv⟩ := kAlg_divisible d.natAbs hn u⁻¹
        refine ⟨v, ?_⟩
        have hd_eq : d = -(d.natAbs : ℤ) := by omega
        rw [hd_eq, zpow_neg, zpow_natCast, hv, inv_inv]
      · exact absurd rfl hd
      · have hn : 0 < d.natAbs := Int.natAbs_pos.mpr hd
        obtain ⟨v, hv⟩ := kAlg_divisible d.natAbs hn u
        refine ⟨v, ?_⟩
        have hd_eq : d = (d.natAbs : ℤ) := by omega
        rw [hd_eq, zpow_natCast, hv]
    obtain ⟨v, rfl⟩ := hsurj
    exact hx v
  · intro hx u
    exact hx (u ^ d)

theorem mean_ergodic_pow_foelner (V : KAlg →* (H →ₗᵢ[ℂ] H)) {Φ : ℕ → Finset KAlg}
    (hΦ : IsFoelner Φ) {d : ℤ} (hd : d ≠ 0) (x : H) :
    Tendsto (fun N => avgOp (powHom V d) (Φ N) x) atTop
      (𝓝 ((invSubmodule V).starProjection x)) := by
  have h := mean_ergodic_foelner (powHom V d) hΦ x
  simpa only [invSubmodule_powHom_eq V hd] using h

end MeanErgodicity

/-! ### 2b. Koopman representation on `Lp ℂ 2 μ` and ergodicity -/

section Koopman

variable {α : Type*} [MeasurableSpace α] [MulAction KAlg α]

/-- Unitary Koopman operator `U u f (a) = f (u⁻¹ • a)` on `Lp ℂ 2 μ`. -/
noncomputable def koopmanOp (μ : Measure α)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun a : α => u • a) μ μ) (u : KAlg) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := Lp.compMeasurePreserving (fun a : α => u⁻¹ • a) (hmp u⁻¹)
  map_add' f g := map_add _ f g
  map_smul' c f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (c • f) (hmp u⁻¹)
    have h2 := Lp.coeFn_compMeasurePreserving f (hmp u⁻¹)
    have hsmul1 : (⇑(c • f) : α → ℂ) =ᵐ[μ] fun a => c • f a := Lp.coeFn_smul c f
    have hsmul2 : (⇑(c • (Lp.compMeasurePreserving (fun a : α => u⁻¹ • a) (hmp u⁻¹) f)) : α → ℂ)
        =ᵐ[μ] fun a => c • (Lp.compMeasurePreserving (fun a : α => u⁻¹ • a) (hmp u⁻¹) f) a :=
      Lp.coeFn_smul c _
    filter_upwards [h1, hsmul2, (hmp u⁻¹).quasiMeasurePreserving.ae hsmul1, h2] with
      a ha1 ha2 ha3 ha5
    simp only [RingHom.id_apply, Function.comp_apply] at ha1 ha2 ha3 ha5 ⊢
    rw [ha1, ha2, ha3, ha5]
  norm_map' f := Lp.norm_compMeasurePreserving f (hmp u⁻¹)

lemma koopmanOp_ae (μ : Measure α)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun a : α => u • a) μ μ)
    (u : KAlg) (f : Lp ℂ 2 μ) :
    (koopmanOp μ hmp u f : α → ℂ) =ᵐ[μ] fun a => f (u⁻¹ • a) :=
  Lp.coeFn_compMeasurePreserving f (hmp u⁻¹)

/-- Unitary Koopman representation `KAlg →* (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ)`. -/
noncomputable def koopman (μ : Measure α)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun a : α => u • a) μ μ) :
    KAlg →* (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun := koopmanOp μ hmp
  map_one' := by
    ext f
    refine (koopmanOp_ae μ hmp 1 f).trans ?_
    filter_upwards with a
    simp
  map_mul' u v := by
    ext f
    have h1 := koopmanOp_ae μ hmp (u * v) f
    have h2 := koopmanOp_ae μ hmp u (koopmanOp μ hmp v f)
    have h3 := (hmp u⁻¹).quasiMeasurePreserving.ae (koopmanOp_ae μ hmp v f)
    filter_upwards [h1, h2, h3] with a ha1 ha2 ha3
    change (koopmanOp μ hmp (u * v) f) a = (koopmanOp μ hmp u (koopmanOp μ hmp v f)) a
    rw [ha1, ha2, ha3, mul_inv_rev, mul_smul]

/-- Ergodicity of a `KAlg`-invariant probability measure `μ`. -/
def IsKAlgErgodic (μ : Measure α) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ s : Set α, MeasurableSet s → (∀ u : KAlg, (fun a => u • a) ⁻¹' s = s) →
      μ s = 0 ∨ μ s = 1

lemma ae_const_of_mem_invSubmodule_koopman {μ : Measure α}
    (hmp : ∀ u : KAlg, MeasurePreserving (fun a : α => u • a) μ μ)
    (herg : IsKAlgErgodic μ) {f : Lp ℂ 2 μ} (hf : f ∈ invSubmodule (koopman μ hmp)) :
    ∀ᵐ a ∂μ, f a = ∫ x, f x ∂μ := by
  have := herg.1
  have hreal_const : ∀ (g : α → ℝ), Measurable g →
      (∀ u : KAlg, ∀ᵐ a ∂μ, g (u⁻¹ • a) = g a) →
      ∃ c : ℝ, ∀ᵐ a ∂μ, g a = c := by
    intro g hg_meas hg_inv
    have hs_meas01 : ∀ r : ℝ, μ {a | r < g a} = 0 ∨ μ {a | r < g a} = 1 := by
      intro r
      let s : Set α := {a | r < g a}
      let s' : Set α := ⋂ u : KAlg, (fun a => u • a) ⁻¹' s
      have hs_meas : MeasurableSet s := measurableSet_lt measurable_const hg_meas
      have hs'_meas : MeasurableSet s' :=
        MeasurableSet.iInter fun u => (hmp u).measurable hs_meas
      have hs'_inv : ∀ u : KAlg, (fun a => u • a) ⁻¹' s' = s' := by
        intro u
        ext a
        simp only [s', Set.mem_preimage, Set.mem_iInter, ← mul_smul]
        constructor
        · intro h v
          simpa [mul_assoc] using h (v * u⁻¹)
        · intro h v
          exact h (v * u)
      have h_ae_eq : ∀ u : KAlg, μ (((fun a => u • a) ⁻¹' s) ∆ s) = 0 := by
        intro u
        have hinv_u := hg_inv u⁻¹
        have hset : (((fun a => u • a) ⁻¹' s) ∆ s : Set α) ⊆
            {a | g (u • a) ≠ g a} := by
          intro a ha
          simp only [Set.mem_symmDiff, Set.mem_preimage, s, Set.mem_ofPred_eq] at ha
          intro heq
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (heq ▸ h1)
          · exact h2 (heq.symm ▸ h1)
        refine measure_mono_null hset ?_
        simpa [ae_iff, inv_inv] using hinv_u
      have hs'_eq_s : μ (s ∆ s') = 0 := by
        have hsub : s ∆ s' ⊆ ⋃ u : KAlg, (((fun a => u • a) ⁻¹' s) ∆ s) := by
          intro a ha
          rcases ha with ⟨ha_s, ha_ns'⟩ | ⟨ha_s', ha_ns⟩
          · simp only [s', Set.mem_iInter, Set.mem_preimage, not_forall] at ha_ns'
            obtain ⟨u, hu⟩ := ha_ns'
            exact Set.mem_iUnion.mpr ⟨u, Or.inr ⟨ha_s, hu⟩⟩
          · have ha_1 : a ∈ (fun a => (1 : KAlg) • a) ⁻¹' s := Set.mem_iInter.mp ha_s' 1
            simp only [one_smul, Set.mem_preimage] at ha_1
            exact absurd ha_1 ha_ns
        exact measure_mono_null hsub (measure_iUnion_null h_ae_eq)
      have hμ_eq : μ s = μ s' := by
        have h1 : μ (s \ s') = 0 := measure_mono_null Set.subset_union_left hs'_eq_s
        have h2 : μ (s' \ s) = 0 := measure_mono_null Set.subset_union_right hs'_eq_s
        have hs_eq : μ s = μ (s ∩ s') := by
          rw [← measure_inter_add_sdiff s hs'_meas, h1, add_zero]
        have hs'_eq : μ s' = μ (s' ∩ s) := by
          rw [← measure_inter_add_sdiff s' hs_meas, h2, add_zero]
        rw [hs_eq, hs'_eq, Set.inter_comm]
      rw [hμ_eq]
      exact herg.2 s' hs'_meas hs'_inv
    let S : Set ℝ := {r : ℝ | μ {a | r < g a} = 1}
    have hS_ne : S.Nonempty := by
      have h_univ : (⋃ n : ℤ, {a : α | (n : ℝ) < g a}) = Set.univ := by
        ext a; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact exists_int_lt (g a)
      by_contra hno
      rw [Set.not_nonempty_iff_eq_empty] at hno
      have h0 : ∀ n : ℤ, μ {a | (n : ℝ) < g a} = 0 := fun n =>
        (hs_meas01 n).resolve_right (fun h1 => by
          have : (n : ℝ) ∈ S := h1
          rw [hno] at this; exact this)
      have h_zero : μ Set.univ = 0 := by
        rw [← h_univ]; exact measure_iUnion_null h0
      simp at h_zero
    have hS_bdd : BddAbove S := by
      have h_tend : Tendsto (fun n : ℕ => μ {a | (n : ℝ) < g a}) atTop (𝓝 0) := by
        have hanti : Antitone (fun n : ℕ => {a : α | (n : ℝ) < g a}) := fun m n hmn a ha => by
          show (m : ℝ) < g a
          exact lt_of_le_of_lt (by exact_mod_cast hmn) ha
        have hinter : (⋂ n : ℕ, {a : α | (n : ℝ) < g a}) = ∅ := by
          ext a; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall, not_lt]
          exact exists_nat_ge (g a)
        have h0 := tendsto_measure_iInter_atTop
          (fun n => (measurableSet_lt measurable_const hg_meas).nullMeasurableSet)
          hanti ⟨0, measure_ne_top μ _⟩
        rwa [hinter, measure_empty] at h0
      obtain ⟨N, hN⟩ := (h_tend.eventually (gt_mem_nhds (zero_lt_one' ENNReal))).exists
      refine ⟨N, fun r hr => ?_⟩
      by_contra hlt
      push Not at hlt
      have hsub : {a : α | (N : ℝ) < g a} ⊇ {a : α | r < g a} := fun a ha => lt_trans hlt ha
      have h1 : (1 : ENNReal) ≤ μ {a | (N : ℝ) < g a} := hr ▸ measure_mono hsub
      exact not_le_of_gt hN h1
    let c : ℝ := sSup S
    refine ⟨c, ?_⟩
    have hle : ∀ᵐ a ∂μ, g a ≤ c := by
      have h_eq : {a : α | ¬ g a ≤ c} = ⋃ n : ℕ, {a : α | c + (1 : ℝ) / (n + 1 : ℝ) < g a} := by
        ext a
        simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
        constructor
        · intro ha
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
          exact ⟨n, by linarith⟩
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
          linarith
      rw [ae_iff, h_eq]
      refine measure_iUnion_null fun n => ?_
      refine (hs_meas01 _).resolve_right fun h1 => ?_
      have hmem : c + 1 / (n + 1 : ℝ) ∈ S := h1
      have hle' := le_csSup hS_bdd hmem
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have hge : ∀ᵐ a ∂μ, c ≤ g a := by
      have h_eq : {a : α | ¬ c ≤ g a} = ⋃ n : ℕ, {a : α | g a ≤ c - (1 : ℝ) / (n + 1 : ℝ)} := by
        ext a
        simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
        constructor
        · intro ha
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
          exact ⟨n, by linarith⟩
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
          linarith
      rw [ae_iff, h_eq]
      refine measure_iUnion_null fun n => ?_
      have hlt : c - 1 / (n + 1 : ℝ) < c := by
        have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      obtain ⟨r, hrS, hr_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hsub : {a : α | g a ≤ c - 1 / (n + 1 : ℝ)} ⊆ ({a : α | r < g a} : Set α)ᶜ := by
        intro a ha
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ha ⊢
        linarith
      have hcompl : μ ({a : α | r < g a} : Set α)ᶜ = 0 := by
        rw [measure_compl (measurableSet_lt measurable_const hg_meas) (measure_ne_top μ _), hrS]
        simp
      exact measure_mono_null hsub hcompl
    filter_upwards [hle, hge] with a ha1 ha2
    exact le_antisymm ha1 ha2
  let g : α → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable f).measurable_mk
  have hg_ae : (f : α → ℂ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_inv : ∀ u : KAlg, ∀ᵐ a ∂μ, g (u⁻¹ • a) = g a := by
    intro u
    have h1 := koopmanOp_ae μ hmp u f
    have h2 : (koopmanOp μ hmp u f : α → ℂ) =ᵐ[μ] f := by
      change (koopman μ hmp u f : α → ℂ) =ᵐ[μ] f
      rw [hf u]
    have h3 := (hmp u⁻¹).quasiMeasurePreserving.ae hg_ae
    filter_upwards [h1, h2, h3, hg_ae] with a ha1 ha2 ha3 ha4
    rw [← ha3, ← ha1, ha2, ha4]
  obtain ⟨c_re, hc_re⟩ :=
    hreal_const (fun a => (g a).re) (Complex.continuous_re.measurable.comp hg_meas)
    (fun u => by filter_upwards [hg_inv u] with a ha; rw [ha])
  obtain ⟨c_im, hc_im⟩ :=
    hreal_const (fun a => (g a).im) (Complex.continuous_im.measurable.comp hg_meas)
    (fun u => by filter_upwards [hg_inv u] with a ha; rw [ha])
  let c : ℂ := ⟨c_re, c_im⟩
  have hfc : ∀ᵐ a ∂μ, f a = c := by
    filter_upwards [hg_ae, hc_re, hc_im] with a ha1 ha2 ha3
    rw [ha1]
    exact Complex.ext ha2 ha3
  have hc_eq : ∫ x, f x ∂μ = c := by
    rw [integral_congr_ae hfc, integral_const]
    simp [Measure.real_def]
  rwa [hc_eq]

lemma starProjection_koopman_eq_const {μ : Measure α}
    (hmp : ∀ u : KAlg, MeasurePreserving (fun a : α => u • a) μ μ)
    (herg : IsKAlgErgodic μ) (f : Lp ℂ 2 μ) :
    ∀ᵐ a ∂μ, ((invSubmodule (koopman μ hmp)).starProjection f : Lp ℂ 2 μ) a = ∫ x, f x ∂μ := by
  have := herg.1
  set P := (invSubmodule (koopman μ hmp)).starProjection
  have hP_mem : P f ∈ invSubmodule (koopman μ hmp) :=
    ((invSubmodule (koopman μ hmp)).orthogonalProjectionOnto f).2
  have hP_const := ae_const_of_mem_invSubmodule_koopman hmp herg hP_mem
  have h_one_mem : Lp.const 2 μ (1 : ℂ) ∈ invSubmodule (koopman μ hmp) := by
    intro u
    apply Lp.ext
    have h1 := koopmanOp_ae μ hmp u (Lp.const 2 μ (1 : ℂ))
    have h2 : (Lp.const 2 μ (1 : ℂ) : α → ℂ) =ᵐ[μ] fun _ => 1 := Lp.coeFn_const 2 μ (1 : ℂ)
    have h3 := (hmp u⁻¹).quasiMeasurePreserving.ae h2
    filter_upwards [h1, h2, h3] with a ha1 ha2 ha3
    change ((koopmanOp μ hmp u) ((Lp.const 2 μ) 1) : α → ℂ) a = _
    rw [ha1, ha3, ha2]
  have h_ortho : ⟪Lp.const 2 μ (1 : ℂ), f - P f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal f)
      _ h_one_mem
  have h_int_eq : ∫ x, (P f) x ∂μ = ∫ x, f x ∂μ := by
    have hinner : ⟪Lp.const 2 μ (1 : ℂ), f - P f⟫_ℂ =
        ∫ x, ⟪(Lp.const 2 μ (1 : ℂ)) x, (f - P f) x⟫_ℂ ∂μ :=
      L2.inner_def (Lp.const 2 μ (1 : ℂ)) (f - P f)
    rw [hinner] at h_ortho
    have h_ae : (fun x => ⟪(Lp.const 2 μ (1 : ℂ)) x, (f - P f) x⟫_ℂ) =ᵐ[μ]
        fun x => f x - (P f) x := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ), Lp.coeFn_sub f (P f)] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply]
      simp
    rw [integral_congr_ae h_ae] at h_ortho
    have hf_int : Integrable (f : α → ℂ) μ := (Lp.memLp f).integrable one_le_two
    have hP_int : Integrable (P f : α → ℂ) μ := (Lp.memLp (P f)).integrable one_le_two
    rw [integral_sub hf_int hP_int, sub_eq_zero] at h_ortho
    exact h_ortho.symm
  rwa [h_int_eq] at hP_const

end Koopman

/-! ### 3. Ergodic Decomposition via `condExpKernel` -/

section ErgodicDecomposition

instance : PolishSpace D := by
  let _ : MetricSpace D := TopologicalSpace.metrizableSpaceMetric D
  exact inferInstance

/-- The σ-algebra of `KAlg`-invariant Borel subsets of `D`. -/
@[instance_reducible]
def m_inv : MeasurableSpace D where
  MeasurableSet' s := MeasurableSet s ∧ ∀ u : KAlg, (fun d => u • d) ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ => rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun u => by rw [Set.preimage_compl, hs.2 u]⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion fun i => (hf i).1,
      fun u => by
        rw [Set.preimage_iUnion]
        exact Set.iUnion_congr fun i => (hf i).2 u⟩

lemma m_inv_le : m_inv ≤ (inferInstance : MeasurableSpace D) := fun _ hs => hs.1

private lemma continuous_smul_D (u : KAlg) : Continuous (fun d : D => u • d) :=
  continuous_const_smul u

private lemma measurable_smul_D (u : KAlg) : Measurable (fun d : D => u • d) :=
  (continuous_smul_D u).measurable

lemma m_inv_measurable_smul (u : KAlg) :
    Measurable[m_inv, m_inv] (fun d : D => u • d) := by
  intro s hs
  rw [hs.2 u]
  exact hs

lemma condExp_comp_smul_ae_eq {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν)
    {f : D → ℂ} (hf : Integrable f ν) (u : KAlg) :
    ν[fun d => f (u • d) | m_inv] =ᵐ[ν] ν[f | m_inv] := by
  have hfu : Integrable (fun d => f (u • d)) ν :=
    (hmp u).integrable_comp hf.aestronglyMeasurable |>.mpr hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq m_inv_le hfu
    (fun s _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp (m := m_inv) (μ := ν) (f := f)).aestronglyMeasurable).symm
  intro s hs _
  have hpre : (fun d => u • d) ⁻¹' s = s := hs.2 u
  have h1 : ∫ d in s, f (u • d) ∂ν = ∫ d, s.indicator f (u • d) ∂ν := by
    rw [← integral_indicator (m_inv_le _ hs)]
    congr 1; ext d
    by_cases hd : u • d ∈ s
    · have hd' : d ∈ s := by rw [← hpre]; exact hd
      simp [hd, hd']
    · have hd' : d ∉ s := fun h => hd (by rw [← hpre] at h; exact h)
      simp [hd, hd']
  symm
  rw [h1, (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
    (s.indicator f), integral_indicator (m_inv_le _ hs), setIntegral_condExp m_inv_le hf hs]

lemma condExp_psi_smul_ae_eq {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν)
    (u : KAlg) (z : EAlg) :
    ν[fun d => ψ z (u • d) | m_inv] =ᵐ[ν] ν[ψ z | m_inv] := by
  have hf : Integrable (ψ z) ν :=
    (ψ z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact condExp_comp_smul_ae_eq hmp hf u

lemma condExpKernel_invariant_ae {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν) :
    ∀ᵐ x ∂ν, ∀ u : KAlg,
      MeasurePreserving (fun d : D => u • d)
        (ProbabilityTheory.condExpKernel ν m_inv x)
        (ProbabilityTheory.condExpKernel ν m_inv x) := by
  have h_each : ∀ (u : KAlg) (z : EAlg),
      ∀ᵐ x ∂ν, ∫ d, ψ z (u • d) ∂(ProbabilityTheory.condExpKernel ν m_inv x) =
        ∫ d, ψ z d ∂(ProbabilityTheory.condExpKernel ν m_inv x) := by
    intro u z
    have hf : Integrable (ψ z) ν :=
      (ψ z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfu : Integrable (fun d => ψ z (u • d)) ν :=
      ((ψ z).continuous.comp (continuous_smul_D u)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hfu
    have h2 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hf
    have h3 := condExp_psi_smul_ae_eq hmp u z
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [← hx1, hx3, hx2]
  rw [ae_all_iff]
  intro u
  have h_all_z : ∀ᵐ x ∂ν, ∀ z : EAlg,
      ∫ d, ψ z (u • d) ∂(ProbabilityTheory.condExpKernel ν m_inv x) =
        ∫ d, ψ z d ∂(ProbabilityTheory.condExpKernel ν m_inv x) :=
    ae_all_iff.mpr (h_each u)
  filter_upwards [h_all_z] with x hx
  refine ⟨measurable_smul_D u, ?_⟩
  refine measure_ext_psi _ _ fun z => ?_
  rw [integral_map (measurable_smul_D u).aemeasurable
    (ψ z).continuous.aestronglyMeasurable]
  exact hx z

lemma condExpKernel_C_sub_eq_zero_ae {ν : Measure D} [IsProbabilityMeasure ν]
    (hC : ν C_sub = 0) :
    ∀ᵐ x ∂ν, ProbabilityTheory.condExpKernel ν m_inv x C_sub = 0 := by
  set κ := ProbabilityTheory.condExpKernel ν m_inv
  let ind : D → ℝ := C_sub.indicator (fun _ => 1)
  have hind_int : Integrable ind ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_C_sub
  have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hind_int
  have hint_zero : ∫ x, (κ x C_sub).toReal ∂ν = 0 := by
    have hae : (fun x => (κ x C_sub).toReal) =ᵐ[ν] fun x => ∫ d, ind d ∂(κ x) := by
      refine ae_of_all ν fun x => ?_
      simp [ind, integral_indicator measurableSet_C_sub, Measure.real_def]
    rw [integral_congr_ae hae, ← integral_congr_ae hcond, integral_condExp m_inv_le]
    simp [ind, integral_indicator measurableSet_C_sub, Measure.real_def, hC]
  have hnn : 0 ≤ᵐ[ν] fun x => (κ x C_sub).toReal := ae_of_all ν fun _ => ENNReal.toReal_nonneg
  have hint_le : Integrable (fun x => (κ x C_sub).toReal) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact ((Kernel.measurable_coe κ measurableSet_C_sub).ennreal_toReal.mono
        m_inv_le le_rfl).aestronglyMeasurable
    · refine ae_of_all ν fun x => ?_
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : κ x C_sub ≤ 1)
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hnn hint_le).mp hint_zero
  filter_upwards [hzero_ae] with x hx
  exact (ENNReal.toReal_eq_zero_iff (κ x C_sub)).mp hx |>.resolve_right
    (measure_ne_top (κ x) C_sub)

private lemma mem_invSubmodule_ae_m_inv_measurable {ν : Measure D}
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν)
    {g : Lp ℂ 2 ν} (hg : g ∈ invSubmodule (koopman ν hmp)) :
    ∃ g₁ : D → ℂ, Measurable[m_inv] g₁ ∧ (g : D → ℂ) =ᵐ[ν] g₁ := by
  let g₀ : D → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).measurable_mk
  have hg₀_ae : (g : D → ℂ) =ᵐ[ν] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  let invSet : Set D := {d : D | ∀ u : KAlg, g₀ (u • d) = g₀ d}
  have hinvSet_meas : MeasurableSet invSet := by
    have : invSet = ⋂ u : KAlg, {d : D | g₀ (u • d) = g₀ d} := by ext d; simp [invSet]
    rw [this]
    exact MeasurableSet.iInter fun u =>
      measurableSet_eq_fun (hg₀_meas.comp (measurable_smul_D u)) hg₀_meas
  have hinvSet_inv : ∀ v : KAlg, (fun d => v • d) ⁻¹' invSet = invSet := by
    intro v
    ext d
    simp only [Set.mem_preimage, invSet, Set.mem_ofPred_eq]
    constructor
    · intro h u
      have h1 := h (u * v⁻¹)
      have h2 := h v⁻¹
      simp only [mul_smul, inv_smul_smul] at h1 h2
      rw [h1, h2]
    · intro h u
      rw [← mul_smul]
      exact (h (u * v)).trans (h v).symm
  let g₁ : D → ℂ := invSet.indicator g₀
  have hg₁_meas : Measurable[m_inv] g₁ := by
    intro s hs
    by_cases h0 : (0 : ℂ) ∈ s
    · have hpre : g₁ ⁻¹' s = (invSet ∩ g₀ ⁻¹' s) ∪ invSetᶜ := by
        ext d
        by_cases hd : d ∈ invSet <;> simp [g₁, hd, h0]
      rw [hpre]
      refine MeasurableSet.union ⟨hinvSet_meas.inter (hg₀_meas hs), fun u => ?_⟩ ?_
      · ext d
        by_cases hd : d ∈ invSet
        · have hd' : u • d ∈ invSet := by rw [← hinvSet_inv u] at hd; exact hd
          have hgd : g₀ (u • d) = g₀ d := hd u
          simp [hd, hd', hgd]
        · have hd' : u • d ∉ invSet := fun h => hd (by
            have : d ∈ (fun x => u • x) ⁻¹' invSet := h
            rwa [hinvSet_inv u] at this)
          simp [hd, hd']
      · exact ⟨hinvSet_meas.compl, fun u => by rw [Set.preimage_compl, hinvSet_inv u]⟩
    · have hpre : g₁ ⁻¹' s = invSet ∩ g₀ ⁻¹' s := by
        ext d
        by_cases hd : d ∈ invSet <;> simp [g₁, hd, h0]
      rw [hpre]
      refine ⟨hinvSet_meas.inter (hg₀_meas hs), fun u => ?_⟩
      ext d
      by_cases hd : d ∈ invSet
      · have hd' : u • d ∈ invSet := by rw [← hinvSet_inv u] at hd; exact hd
        have hgd : g₀ (u • d) = g₀ d := hd u
        simp [hd, hd', hgd]
      · have hd' : u • d ∉ invSet := fun h => hd (by
          have : d ∈ (fun x => u • x) ⁻¹' invSet := h
          rwa [hinvSet_inv u] at this)
        simp [hd, hd']
  have hg₀_inv : ∀ u : KAlg, ∀ᵐ d ∂ν, g₀ (u • d) = g₀ d := by
    intro u
    have h1 := koopmanOp_ae ν hmp u⁻¹ g
    have h2 : (koopmanOp ν hmp u⁻¹ g : D → ℂ) =ᵐ[ν] g := by
      change (koopman ν hmp u⁻¹ g : D → ℂ) =ᵐ[ν] g
      rw [hg u⁻¹]
    have h3 := (hmp u).quasiMeasurePreserving.ae hg₀_ae
    filter_upwards [h1, h2, h3, hg₀_ae] with d hd1 hd2 hd3 hd4
    simp only [inv_inv] at hd1
    rw [← hd3, ← hd1, hd2, hd4]
  have hinvSet_ae : ∀ᵐ d ∂ν, d ∈ invSet := ae_all_iff.mpr hg₀_inv
  refine ⟨g₁, hg₁_meas, ?_⟩
  filter_upwards [hg₀_ae, hinvSet_ae] with d hd1 hd2
  simp [g₁, hd2, hd1]

private lemma starProjection_koopman_eq_condExp {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν)
    (f : C(D, ℂ)) :
    ((invSubmodule (koopman ν hmp)).starProjection
      (ContinuousMap.toLp 2 ν ℂ f) : D → ℂ) =ᵐ[ν] ν[f | m_inv] := by
  let fLp : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ f
  set P := (invSubmodule (koopman ν hmp)).starProjection
  have hP_mem : P fLp ∈ invSubmodule (koopman ν hmp) :=
    ((invSubmodule (koopman ν hmp)).orthogonalProjectionOnto fLp).2
  obtain ⟨g₁, hg₁_meas, hg₁_ae⟩ := mem_invSubmodule_ae_m_inv_measurable hmp hP_mem
  have hf_int : Integrable (f : D → ℂ) ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP_int : Integrable (P fLp : D → ℂ) ν := (Lp.memLp (P fLp)).integrable one_le_two
  have hg₁_int : Integrable g₁ ν := hP_int.congr hg₁_ae
  have h_ae_cond : g₁ =ᵐ[ν] ν[f | m_inv] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq m_inv_le hf_int
      (fun s _ _ => hg₁_int.integrableOn) ?_
      (hg₁_meas.stronglyMeasurable.aestronglyMeasurable)
    intro s hs _
    let ind : Lp ℂ 2 ν := MemLp.toLp (s.indicator fun _ => (1 : ℂ))
      ((memLp_const (1 : ℂ)).indicator (m_inv_le _ hs))
    have hind_mem : ind ∈ invSubmodule (koopman ν hmp) := by
      intro u
      apply Lp.ext
      have h1 := koopmanOp_ae ν hmp u ind
      have h2 : (ind : D → ℂ) =ᵐ[ν] s.indicator fun _ => (1 : ℂ) :=
        MemLp.coeFn_toLp _
      have h3 := (hmp u⁻¹).quasiMeasurePreserving.ae h2
      filter_upwards [h1, h2, h3] with d hd1 hd2 hd3
      change ((koopmanOp ν hmp u ind : Lp ℂ 2 ν) : D → ℂ) d = (ind : D → ℂ) d
      rw [hd1, hd3, hd2]
      have hpre : (fun d => u⁻¹ • d) ⁻¹' s = s := hs.2 u⁻¹
      by_cases hd : u⁻¹ • d ∈ s
      · have hd' : d ∈ s := by rw [← hpre]; exact hd
        simp [hd, hd']
      · have hd' : d ∉ s := fun h => hd (by rw [← hpre] at h; exact h)
        simp [hd, hd']
    have h_ortho : ⟪ind, fLp - P fLp⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal fLp)
        ind hind_mem
    have hinner := L2.inner_def (𝕜 := ℂ) ind (fLp - P fLp)
    rw [hinner] at h_ortho
    have hfLp_ae : (fLp : D → ℂ) =ᵐ[ν] f := ContinuousMap.coeFn_toLp ν f
    have hind_ae : (ind : D → ℂ) =ᵐ[ν] s.indicator fun _ => (1 : ℂ) := MemLp.coeFn_toLp _
    have h_ae : (fun d => ⟪(ind : D → ℂ) d, (fLp - P fLp) d⟫_ℂ) =ᵐ[ν]
        s.indicator (fun d => f d - g₁ d) := by
      filter_upwards [hind_ae, hfLp_ae, hg₁_ae, Lp.coeFn_sub fLp (P fLp)] with d hd1 hd2 hd3 hd4
      rw [hd1, hd4, Pi.sub_apply, hd2, hd3, RCLike.inner_apply]
      by_cases hds : d ∈ s <;> simp [hds]
    rw [integral_congr_ae h_ae, integral_indicator (m_inv_le _ hs)] at h_ortho
    rw [MeasureTheory.integral_sub hf_int.integrableOn hg₁_int.integrableOn, sub_eq_zero] at h_ortho
    exact h_ortho.symm
  exact hg₁_ae.trans h_ae_cond

private lemma kernel_integral_sub_eq_zero_ae {ν : Measure D} [IsProbabilityMeasure ν]
    {g : D → ℂ} (hg_meas : Measurable[m_inv] g) (hg_bdd : ∃ C : ℝ, ∀ d, ‖g d‖ ≤ C) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂(ProbabilityTheory.condExpKernel ν m_inv x), g y = g x := by
  set κ := ProbabilityTheory.condExpKernel ν m_inv
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_meas' : Measurable g := hg_meas.mono m_inv_le le_rfl
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas'.aestronglyMeasurable C (ae_of_all ν hC)
  have hg2_int : Integrable (fun d => ‖g d‖ ^ 2) ν :=
    Integrable.of_bound (hg_meas'.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all ν fun d => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC d) 2)
  have hcond_g : (fun x => ∫ y, g y ∂(κ x)) =ᵐ[ν] g := by
    have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hg_int
    have h2 : ν[g | m_inv] =ᵐ[ν] g :=
      (ae_eq_condExp_of_forall_setIntegral_eq m_inv_le hg_int
        (fun s _ _ => hg_int.integrableOn) (fun _ _ _ => rfl)
        hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx1, hx2]
  have hcond_g2 : ∫ x, (∫ y, ‖g y‖ ^ 2 ∂(κ x)) ∂ν = ∫ y, ‖g y‖ ^ 2 ∂ν := by
    have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hg2_int
    rw [← integral_congr_ae h1, integral_condExp m_inv_le]
  have hint_zero : ∫ x, (∫ y, ‖g y - g x‖ ^ 2 ∂(κ x)) ∂ν = 0 := by
    have h_expand : ∀ x, ∫ y, ‖g y - g x‖ ^ 2 ∂(κ x) =
        (∫ y, ‖g y‖ ^ 2 ∂(κ x)) - 2 * (star (g x) * ∫ y, g y ∂(κ x)).re + ‖g x‖ ^ 2 := by
      intro x
      have hy_g : Integrable g (κ x) :=
        Integrable.of_bound hg_meas'.aestronglyMeasurable C (ae_of_all _ hC)
      have hy_g2 : Integrable (fun y => ‖g y‖ ^ 2) (κ x) :=
        Integrable.of_bound (hg_meas'.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
          (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hC y) 2)
      have hy_re : Integrable (fun y => 2 * (star (g x) * g y).re) (κ x) :=
        (Complex.reCLM.integrable_comp (hy_g.const_mul (star (g x)))).const_mul 2
      have h_pt : (fun y => ‖g y - g x‖ ^ 2) =
          fun y => ‖g y‖ ^ 2 - 2 * (star (g x) * g y).re + ‖g x‖ ^ 2 := by
        ext y
        rw [Complex.sq_norm, Complex.normSq_sub]
        simp only [Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [h_pt]
      have h_add : ∫ y, ‖g y‖ ^ 2 - 2 * (star (g x) * g y).re + ‖g x‖ ^ 2 ∂(κ x) =
          ∫ y, (‖g y‖ ^ 2 - 2 * (star (g x) * g y).re) ∂(κ x) + ∫ _y, ‖g x‖ ^ 2 ∂(κ x) :=
        integral_add (hy_g2.sub hy_re) (integrable_const _)
      rw [h_add, integral_sub hy_g2 hy_re, integral_const, integral_const_mul]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hre_comm : (∫ y, (star (g x) * g y).re ∂(κ x)) =
          (star (g x) * ∫ y, g y ∂(κ x)).re := by
        have h1 := Complex.reCLM.integral_comp_comm (hy_g.const_mul (star (g x)))
        rw [integral_const_mul] at h1
        simpa only [Complex.reCLM_apply] using h1
      rw [hre_comm]
    simp_rw [h_expand]
    have h_ae_mid : (fun x => (∫ y, ‖g y‖ ^ 2 ∂(κ x)) - 2 * (star (g x) * ∫ y, g y ∂(κ x)).re +
        ‖g x‖ ^ 2) =ᵐ[ν] fun x => (∫ y, ‖g y‖ ^ 2 ∂(κ x)) - ‖g x‖ ^ 2 := by
      filter_upwards [hcond_g] with x hx
      rw [hx]
      have hmul : (star (g x) * g x).re = ‖g x‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hmul]
      ring
    rw [integral_congr_ae h_ae_mid]
    have h_k2_int : Integrable (fun x => ∫ y, ‖g y‖ ^ 2 ∂(κ x)) ν := by
      have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hg2_int
      exact (integrable_condExp (m := m_inv) (μ := ν) (f := fun d => ‖g d‖ ^ 2)).congr h1
    rw [integral_sub h_k2_int hg2_int, hcond_g2, sub_self]
  have hnn : 0 ≤ᵐ[ν] fun x => ∫ y, ‖g y - g x‖ ^ 2 ∂(κ x) :=
    ae_of_all ν fun x => integral_nonneg fun _ => sq_nonneg _
  have hint_pos : Integrable (fun x => ∫ y, ‖g y - g x‖ ^ 2 ∂(κ x)) ν := by
    have h_bound : ∀ x, ‖∫ y, ‖g y - g x‖ ^ 2 ∂(κ x)‖ ≤ (2 * C) ^ 2 := by
      intro x
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      calc ∫ y, ‖g y - g x‖ ^ 2 ∂(κ x)
          ≤ ∫ _, (2 * C) ^ 2 ∂(κ x) := by
            refine integral_mono ?_ (integrable_const _) fun y => ?_
            · exact Integrable.of_bound
                ((hg_meas'.sub_const (g x)).norm.pow_const 2).aestronglyMeasurable
                ((2 * C) ^ 2) (ae_of_all _ fun z => by
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  have hle : ‖g z - g x‖ ≤ 2 * C :=
                    (norm_sub_le _ _).trans (by linarith [hC z, hC x])
                  exact pow_le_pow_left₀ (norm_nonneg _) hle 2)
            · have hle : ‖g y - g x‖ ≤ 2 * C :=
                (norm_sub_le _ _).trans (by linarith [hC y, hC x])
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (2 * C) ^ 2 := by simp [Measure.real_def]
    refine Integrable.of_bound ?_ ((2 * C) ^ 2) (ae_of_all ν h_bound)
    have h_meas_xy : @Measurable (D × D) ℝ (m_inv.prod inferInstance) _
        (fun p : D × D => ‖g p.2 - g p.1‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp
        ((hg_meas'.comp (@measurable_snd D D m_inv inferInstance)).sub
          (hg_meas.comp (@measurable_fst D D m_inv inferInstance)))
    exact ((StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      h_meas_xy.stronglyMeasurable).mono m_inv_le).aestronglyMeasurable
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hnn hint_pos).mp hint_zero
  filter_upwards [hzero_ae] with x hx
  have hnn_y : 0 ≤ᵐ[κ x] fun y => ‖g y - g x‖ ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hint_y : Integrable (fun y => ‖g y - g x‖ ^ 2) (κ x) :=
    Integrable.of_bound ((hg_meas'.sub_const (g x)).norm.pow_const 2).aestronglyMeasurable
      ((2 * C) ^ 2) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖g z - g x‖ ≤ 2 * C :=
          (norm_sub_le _ _).trans (by linarith [hC z, hC x])
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2)
  have hy_ae := (integral_eq_zero_iff_of_nonneg_ae hnn_y hint_y).mp hx
  filter_upwards [hy_ae] with y hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy))

private lemma l2_norm_sq_eq_integral {μ : Measure D} (h : Lp ℂ 2 μ) :
    ‖h‖ ^ 2 = ∫ d, ‖(h : D → ℂ) d‖ ^ 2 ∂μ := by
  have h1 := L2.inner_def (𝕜 := ℂ) h h
  have h2 : (⟪h, h⟫_ℂ).re = ‖h‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h2, h1]
  have hint : Integrable (fun d => ⟪(h : D → ℂ) d, (h : D → ℂ) d⟫_ℂ) μ :=
    L2.integrable_inner h h
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [← Complex.reCLM_apply, ← hre]
  refine integral_congr_ae (ae_of_all μ fun d => ?_)
  dsimp only
  simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma condExpKernel_foelner_subseq_ae {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν) (f : C(D, ℝ)) :
    ∃ ns : ℕ → ℕ, ∀ᵐ x ∂ν,
      Tendsto (fun k => ∫ y, ‖(((foelnerSeq (ns k)).card : ℂ)⁻¹ *
        ∑ u ∈ foelnerSeq (ns k), ((f (u⁻¹ • y) : ℝ) : ℂ)) -
        ∫ z, ((f z : ℝ) : ℂ) ∂(ProbabilityTheory.condExpKernel ν m_inv x)‖ ^ 2
        ∂(ProbabilityTheory.condExpKernel ν m_inv x)) atTop (𝓝 0) := by
  set κ := ProbabilityTheory.condExpKernel ν m_inv
  let fC : C(D, ℂ) := ⟨fun d => (f d : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let fLp : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ fC
  let F : ℕ → D → ℂ := fun N d =>
    ((foelnerSeq N).card : ℂ)⁻¹ * ∑ u ∈ foelnerSeq N, fC (u⁻¹ • d)
  have hF_ae : ∀ N, (avgOp (koopman ν hmp) (foelnerSeq N) fLp : D → ℂ) =ᵐ[ν] F N := by
    intro N
    have hsum : (avgOp (koopman ν hmp) (foelnerSeq N) fLp : D → ℂ) =ᵐ[ν]
        fun d => ((foelnerSeq N).card : ℂ)⁻¹ *
          ∑ u ∈ foelnerSeq N, (koopman ν hmp u fLp : D → ℂ) d := by
      have h1 : (avgOp (koopman ν hmp) (foelnerSeq N) fLp : D → ℂ) =ᵐ[ν]
          ((foelnerSeq N).card : ℂ)⁻¹ •
            ∑ u ∈ foelnerSeq N, (koopman ν hmp u fLp : D → ℂ) := by
        rw [avgOp_apply]
        have hs := Lp.coeFn_smul ((foelnerSeq N).card : ℂ)⁻¹
          (∑ u ∈ foelnerSeq N, koopman ν hmp u fLp)
        refine hs.trans ?_
        have hfin : (⇑(∑ u ∈ foelnerSeq N, koopman ν hmp u fLp) : D → ℂ) =ᵐ[ν]
            ∑ u ∈ foelnerSeq N, (koopman ν hmp u fLp : D → ℂ) := by
          induction (foelnerSeq N) using Finset.induction with
          | empty => simpa using Lp.coeFn_zero ℂ 2 ν
          | @insert u s hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu]
            filter_upwards [Lp.coeFn_add (koopman ν hmp u fLp)
              (∑ v ∈ s, koopman ν hmp v fLp), ih] with d hd1 hd2
            simp only [Pi.add_apply] at hd1 hd2 ⊢
            rw [hd1, hd2]
        filter_upwards [hfin] with d hd
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hd ⊢
        rw [hd]
      filter_upwards [h1] with d hd
      simpa [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hd
    have hu_ae : ∀ u ∈ foelnerSeq N,
        (koopman ν hmp u fLp : D → ℂ) =ᵐ[ν] fun d => fC (u⁻¹ • d) := by
      intro u _
      have h1 := koopmanOp_ae ν hmp u fLp
      have h2_0 : (fLp : D → ℂ) =ᵐ[ν] fC := ContinuousMap.coeFn_toLp ν fC
      have h2 := (hmp u⁻¹).quasiMeasurePreserving.ae h2_0
      filter_upwards [h1, h2] with d hd1 hd2
      exact hd1.trans hd2
    have h_all_u : ∀ᵐ d ∂ν, ∀ u ∈ foelnerSeq N,
        (koopman ν hmp u fLp : D → ℂ) d = fC (u⁻¹ • d) := by
      have h_gen : ∀ (S' : Finset KAlg),
          (∀ u ∈ S', (koopman ν hmp u fLp : D → ℂ) =ᵐ[ν] fun d => fC (u⁻¹ • d)) →
          ∀ᵐ d ∂ν, ∀ u ∈ S', (koopman ν hmp u fLp : D → ℂ) d = fC (u⁻¹ • d) := by
        intro S' hS'
        induction S' using Finset.induction with
        | empty => exact ae_of_all ν fun _ _ hu => absurd hu (Finset.notMem_empty _)
        | @insert u s hu ih =>
          filter_upwards [hS' u (Finset.mem_insert_self u s),
            ih (fun v hv => hS' v (Finset.mem_insert_of_mem hv))] with d hd1 hd2 v hv
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact hd1
          · exact hd2 v hvs
      exact h_gen (foelnerSeq N) hu_ae
    filter_upwards [hsum, h_all_u] with d hd1 hd2
    rw [hd1]
    congr 1
    exact Finset.sum_congr rfl fun u hu => hd2 u hu
  let g_fn : D → ℂ := fun x => ∫ y, fC y ∂(κ x)
  have hfC_int : Integrable (fC : D → ℂ) ν :=
    fC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_ae_cond : g_fn =ᵐ[ν] ν[fC | m_inv] :=
    (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hfC_int).symm
  have hg_meas : Measurable[m_inv] g_fn := by
    have h_meas_xy : @Measurable (D × D) ℂ (m_inv.prod inferInstance) _
        (fun p : D × D => fC p.2) :=
      fC.continuous.measurable.comp (@measurable_snd D D m_inv inferInstance)
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      h_meas_xy.stronglyMeasurable).measurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ d, ‖fC d‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range fC.continuous).bddAbove_image
      (f := fun z : ℂ => ‖z‖) continuous_norm.continuousOn
    exact ⟨max C 0, fun d => (hC ⟨fC d, ⟨d, rfl⟩, rfl⟩).trans (le_max_left _ _)⟩
  have hg_bdd : ∀ x, ‖g_fn x‖ ≤ C := by
    intro x
    calc ‖∫ y, fC y ∂(κ x)‖ ≤ ∫ y, ‖fC y‖ ∂(κ x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, C ∂(κ x) := by
          refine integral_mono ?_ (integrable_const _) (fun y => hC y)
          exact (fC.continuous.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      _ = C := by simp [Measure.real_def]
  have hg_const_y := kernel_integral_sub_eq_zero_ae (ν := ν) hg_meas ⟨C, hg_bdd⟩
  have hP_ae := (starProjection_koopman_eq_condExp hmp fC).trans hg_ae_cond.symm
  have h_l2_tend := mean_ergodic_foelner (koopman ν hmp) foelnerSeq_isFoelner fLp
  have h_int_tend : Tendsto (fun N => ∫ d, ‖F N d - g_fn d‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have h_eq : ∀ N, ∫ d, ‖F N d - g_fn d‖ ^ 2 ∂ν =
        ‖avgOp (koopman ν hmp) (foelnerSeq N) fLp -
          (invSubmodule (koopman ν hmp)).starProjection fLp‖ ^ 2 := by
      intro N
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hF_ae N, hP_ae,
        Lp.coeFn_sub (avgOp (koopman ν hmp) (foelnerSeq N) fLp)
          ((invSubmodule (koopman ν hmp)).starProjection fLp)] with d hd1 hd2 hd3
      rw [hd3, Pi.sub_apply, hd1, hd2]
    simp_rw [h_eq]
    have h_sq : Tendsto (fun N =>
        ‖avgOp (koopman ν hmp) (foelnerSeq N) fLp -
          (invSubmodule (koopman ν hmp)).starProjection fLp‖ ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun N => avgOp (koopman ν hmp) (foelnerSeq N) fLp -
          (invSubmodule (koopman ν hmp)).starProjection fLp) atTop (𝓝 0) := by
        have h1 := h_l2_tend.sub
          (tendsto_const_nhds (x := (invSubmodule (koopman ν hmp)).starProjection fLp))
        rwa [sub_self] at h1
      simpa using (hsub.norm).pow 2
    exact h_sq
  let H : ℕ → D → ℝ := fun N x => ∫ y, ‖F N y - g_fn x‖ ^ 2 ∂(κ x)
  have hH_eq : ∀ N, ∫ x, H N x ∂ν = ∫ d, ‖F N d - g_fn d‖ ^ 2 ∂ν := by
    intro N
    have h_ae_x : (fun x => H N x) =ᵐ[ν] fun x => ∫ y, ‖F N y - g_fn y‖ ^ 2 ∂(κ x) := by
      filter_upwards [hg_const_y] with x hx
      refine integral_congr_ae ?_
      filter_upwards [hx] with y hy
      rw [hy]
    rw [integral_congr_ae h_ae_x]
    have hFN_cont : Continuous (F N) :=
      continuous_const.mul (continuous_finsetSum _ fun u _ =>
        fC.continuous.comp (continuous_smul_D u⁻¹))
    have h_diff_int : Integrable (fun y => ‖F N y - g_fn y‖ ^ 2) ν := by
      refine Integrable.of_bound ?_ ((C + C) ^ 2) ?_
      · exact ((hFN_cont.aestronglyMeasurable.sub
          (hg_meas.mono m_inv_le le_rfl).aestronglyMeasurable).norm.pow 2)
      · refine ae_of_all ν fun y => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hFN_le : ‖F N y‖ ≤ C := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hcard : (0 : ℝ) < (foelnerSeq N).card := by
            exact_mod_cast Finset.card_pos.mpr (foelnerSeq_isFoelner.nonempty N)
          calc ((foelnerSeq N).card : ℝ)⁻¹ * ‖∑ u ∈ foelnerSeq N, fC (u⁻¹ • y)‖
              ≤ ((foelnerSeq N).card : ℝ)⁻¹ * ∑ u ∈ foelnerSeq N, ‖fC (u⁻¹ • y)‖ := by
                gcongr; exact norm_sum_le _ _
            _ ≤ ((foelnerSeq N).card : ℝ)⁻¹ * ((foelnerSeq N).card * C) := by
                gcongr
                calc ∑ u ∈ foelnerSeq N, ‖fC (u⁻¹ • y)‖
                    ≤ ∑ _u ∈ foelnerSeq N, C := Finset.sum_le_sum fun u _ => hC _
                  _ = (foelnerSeq N).card * C := by simp
            _ = C := by field_simp [hcard.ne']
        have hle : ‖F N y - g_fn y‖ ≤ C + C :=
          (norm_sub_le _ _).trans (add_le_add hFN_le (hg_bdd y))
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le h_diff_int
    rw [← integral_congr_ae h_cond, integral_condExp m_inv_le]
  have hH_tend : Tendsto (fun N => ∫ x, H N x ∂ν) atTop (𝓝 0) := by
    simpa only [hH_eq] using h_int_tend
  have hH_meas : TendstoInMeasure ν H atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    by_cases hδ_top : δ = ⊤
    · subst hδ_top; exact ⟨0, fun _ _ => le_top⟩
    have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hH_tend (ε * δ.toReal) (mul_pos hε hδ_pos)
    refine ⟨N₀, fun N hN => ?_⟩
    have hH_nn : 0 ≤ᵐ[ν] H N := ae_of_all ν fun x => integral_nonneg fun _ => sq_nonneg _
    have hH_int : Integrable (H N) ν := by
      have hFN_cont : Continuous (F N) :=
        continuous_const.mul (continuous_finsetSum _ fun u _ =>
          fC.continuous.comp (continuous_smul_D u⁻¹))
      have h_meas_xy : @Measurable (D × D) ℝ (m_inv.prod inferInstance) _
          (fun p : D × D => ‖F N p.2 - g_fn p.1‖ ^ 2) :=
        (continuous_norm.pow 2).measurable.comp
          (((hFN_cont.measurable.comp (@measurable_snd D D m_inv inferInstance))).sub
            (hg_meas.comp (@measurable_fst D D m_inv inferInstance)))
      refine Integrable.of_bound
        ((StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
          h_meas_xy.stronglyMeasurable).mono m_inv_le).aestronglyMeasurable
        ((C + C) ^ 2) (ae_of_all ν fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      have h_bound_y : ∀ y, ‖F N y - g_fn x‖ ^ 2 ≤ (C + C) ^ 2 := fun y => by
        have hFN_le : ‖F N y‖ ≤ C := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hcard : (0 : ℝ) < (foelnerSeq N).card := by
            exact_mod_cast Finset.card_pos.mpr (foelnerSeq_isFoelner.nonempty N)
          calc ((foelnerSeq N).card : ℝ)⁻¹ * ‖∑ u ∈ foelnerSeq N, fC (u⁻¹ • y)‖
              ≤ ((foelnerSeq N).card : ℝ)⁻¹ * ∑ u ∈ foelnerSeq N, ‖fC (u⁻¹ • y)‖ := by
                gcongr; exact norm_sum_le _ _
            _ ≤ ((foelnerSeq N).card : ℝ)⁻¹ * ((foelnerSeq N).card * C) := by
                gcongr
                calc ∑ u ∈ foelnerSeq N, ‖fC (u⁻¹ • y)‖
                    ≤ ∑ _u ∈ foelnerSeq N, C := Finset.sum_le_sum fun u _ => hC _
                  _ = (foelnerSeq N).card * C := by simp
            _ = C := by field_simp [hcard.ne']
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add hFN_le (hg_bdd x))) 2
      calc ∫ y, ‖F N y - g_fn x‖ ^ 2 ∂(κ x)
          ≤ ∫ _, (C + C) ^ 2 ∂(κ x) := by
            refine integral_mono ?_ (integrable_const _) h_bound_y
            exact Integrable.of_bound
              ((hFN_cont.sub continuous_const).norm.pow 2).aestronglyMeasurable
              ((C + C) ^ 2) (ae_of_all _ fun y => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_bound_y y)
        _ = (C + C) ^ 2 := by simp [Measure.real_def]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hH_nn hH_int ε
    have h_int_lt : ∫ x, H N x ∂ν < ε * δ.toReal := by
      have h := hN₀ N hN
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun x => integral_nonneg fun _ => sq_nonneg _)] at h
    have hreal_le : ν.real {x | ε ≤ ‖H N x - 0‖} ≤ δ.toReal := by
      have h_eq_set : {x | ε ≤ ‖H N x - 0‖} = {x | ε ≤ H N x} := by
        ext x
        simp only [Set.mem_ofPred_eq, sub_zero]
        rw [Real.norm_of_nonneg (show 0 ≤ H N x from integral_nonneg fun _ => sq_nonneg _)]
      rw [h_eq_set]
      nlinarith
    rw [← ENNReal.ofReal_toReal hδ_top]
    calc ν {x | ε ≤ ‖H N x - 0‖}
        = ENNReal.ofReal (ν.real {x | ε ≤ ‖H N x - 0‖}) :=
          (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hreal_le
  obtain ⟨ns, _, hns_ae⟩ := hH_meas.exists_seq_tendsto_ae
  refine ⟨ns, ?_⟩
  filter_upwards [hns_ae] with x hx
  simpa [H, F, fC, g_fn] using hx

private lemma l2_norm_sub_ind_cont_eq {μ : Measure D} [IsProbabilityMeasure μ]
    {s : Set D} (f : C(D, ℝ)) (indC fC_lp : Lp ℂ 2 μ) (indLp f_lp : Lp ℝ 2 μ)
    (h1 : (indC : D → ℂ) =ᵐ[μ] s.indicator fun _ => (1 : ℂ))
    (h2 : (fC_lp : D → ℂ) =ᵐ[μ] fun d => (f d : ℂ))
    (h3 : (indLp : D → ℝ) =ᵐ[μ] s.indicator fun _ => (1 : ℝ))
    (h4 : (f_lp : D → ℝ) =ᵐ[μ] f) :
    ‖indC - fC_lp‖ = ‖indLp - f_lp‖ := by
  have hsq : ‖indC - fC_lp‖ ^ 2 = ‖indLp - f_lp‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have h_inner := L2.inner_def (𝕜 := ℝ) (indLp - f_lp) (indLp - f_lp)
    rw [real_inner_self_eq_norm_sq] at h_inner
    rw [h_inner]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub indC fC_lp, h1, h2, Lp.coeFn_sub indLp f_lp, h3, h4]
      with y hy1 hy2 hy3 hy4 hy5 hy6
    rw [hy1, Pi.sub_apply, hy2, hy3, hy4, Pi.sub_apply, hy5, hy6, RCLike.inner_apply,
      conj_trivial, ← sq]
    by_cases hy : y ∈ s
    · simp only [hy, Set.indicator_of_mem]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hy]
  nlinarith [norm_nonneg (indC - fC_lp), norm_nonneg (indLp - f_lp)]

private lemma l2_norm_sq_ind_sub_const {μ : Measure D} [IsProbabilityMeasure μ]
    {s : Set D} (hs_meas : MeasurableSet s) (indC : Lp ℂ 2 μ)
    (hind_ae : (indC : D → ℂ) =ᵐ[μ] s.indicator fun _ => (1 : ℂ)) :
    ‖indC - Lp.const 2 μ (μ.real s : ℂ)‖ ^ 2 = μ.real s * (1 - μ.real s) := by
  have hle1 : μ.real s ≤ 1 := by
    rw [Measure.real_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  rw [l2_norm_sq_eq_integral]
  have h_ae : (fun y => ‖((indC - Lp.const 2 μ (μ.real s : ℂ) : Lp ℂ 2 μ) : D → ℂ) y‖ ^ 2) =ᵐ[μ]
      fun y => s.indicator (fun _ => (1 - μ.real s) ^ 2) y +
        sᶜ.indicator (fun _ => (μ.real s) ^ 2) y := by
    filter_upwards [Lp.coeFn_sub indC (Lp.const 2 μ (μ.real s : ℂ)), hind_ae,
      Lp.coeFn_const 2 μ (μ.real s : ℂ)] with y hy1 hy2 hy3
    rw [hy1, Pi.sub_apply, hy2, hy3]
    by_cases hy : y ∈ s
    · simp only [hy, Set.indicator_of_mem, Function.const_apply]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
    · simp [hy, Complex.norm_real]
  rw [integral_congr_ae h_ae, integral_add
    ((integrable_const _).indicator hs_meas) ((integrable_const _).indicator hs_meas.compl),
    integral_indicator hs_meas, integral_indicator hs_meas.compl]
  simp only [setIntegral_const, smul_eq_mul]
  have hcompl : μ.real sᶜ = 1 - μ.real s := by
    rw [Measure.real_def, measure_compl hs_meas (measure_ne_top μ s), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, Measure.real_def]
  rw [hcompl]
  set p : ℝ := μ.real s
  have hring : p * (1 - p) ^ 2 + (1 - p) * p ^ 2 = p * (1 - p) := by ring
  exact hring

private lemma isKAlgErgodic_of_foelner_subseq (μ : Measure D) [IsProbabilityMeasure μ]
    (hx_inv : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (S : Set C(D, ℝ)) (hS_dense : Dense S)
    (hx_f : ∀ f : S, ∃ ns : ℕ → ℕ,
      Tendsto (fun k => ∫ y, ‖(((foelnerSeq (ns k)).card : ℂ)⁻¹ *
        ∑ u ∈ foelnerSeq (ns k), ((f.1 (u⁻¹ • y) : ℝ) : ℂ)) -
        ∫ z, ((f.1 z : ℝ) : ℂ) ∂μ‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    IsKAlgErgodic μ := by
  refine ⟨inferInstance, fun s hs_meas hs_inv => ?_⟩
  by_contra h_neither
  push Not at h_neither
  have hpos1 : 0 < μ.real s := by
    have h0 : μ s ≠ 0 := h_neither.1
    exact ENNReal.toReal_pos h0 (measure_ne_top μ s)
  have hlt1 : μ.real s < 1 := by
    have h1 : μ s ≠ 1 := h_neither.2
    have hle : μ s ≤ 1 := prob_le_one
    have hlt : μ s < 1 := lt_of_le_of_ne hle h1
    rw [Measure.real_def]
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
  let δ : ℝ := min (μ.real s) (1 - μ.real s) / 4
  have hδ : 0 < δ := by positivity
  let indLp : Lp ℝ 2 μ := MemLp.toLp (s.indicator fun _ => (1 : ℝ))
    ((memLp_const (1 : ℝ)).indicator hs_meas)
  have h_bcf_dense := Lp.boundedContinuousFunction_dense ℝ μ (p := 2) (by norm_num)
  rw [Metric.dense_iff] at h_bcf_dense
  obtain ⟨h_bcf_lp, h_bcf_dist, h_bcf_mem⟩ := h_bcf_dense indLp (δ / 2) (half_pos hδ)
  obtain ⟨h_bcf, hh_bcf⟩ := h_bcf_mem
  let h_cont : C(D, ℝ) := h_bcf.toContinuousMap
  have hh_eq : h_bcf_lp = ContinuousMap.toLp 2 μ ℝ h_cont := Subtype.ext hh_bcf.symm
  rw [Metric.dense_iff] at hS_dense
  obtain ⟨f_raw, hf_dist, hf_mem⟩ := hS_dense h_cont (δ / 2) (half_pos hδ)
  let f : S := ⟨f_raw, hf_mem⟩
  obtain ⟨ns, hns⟩ := hx_f f
  let fC : C(D, ℂ) := ⟨fun d => (f.1 d : ℂ), Complex.continuous_ofReal.comp f.1.continuous⟩
  let fLp : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ fC
  let indC : Lp ℂ 2 μ := MemLp.toLp (s.indicator fun _ => (1 : ℂ))
    ((memLp_const (1 : ℂ)).indicator hs_meas)
  have h_dist_ind_f : ‖indC - fLp‖ < δ := by
    have h_ind_h : ‖indLp - ContinuousMap.toLp 2 μ ℝ h_cont‖ < δ / 2 := by
      rw [← hh_eq, ← dist_eq_norm, dist_comm]
      exact h_bcf_dist
    have h_h_f : ‖ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1‖ < δ / 2 := by
      have hle : ‖ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1‖ ≤
          dist f_raw h_cont := by
        have hsq : ‖ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1‖ ^ 2 ≤
            dist f_raw h_cont ^ 2 := by
          have h_inner : ‖ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1‖ ^ 2 =
              ∫ y, ‖h_cont y - f_raw y‖ ^ 2 ∂μ := by
            have h1 := L2.inner_def (𝕜 := ℝ)
              (ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1)
              (ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1)
            rw [real_inner_self_eq_norm_sq] at h1
            rw [h1]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℝ h_cont)
              (ContinuousMap.toLp 2 μ ℝ f.1),
              (ContinuousMap.coeFn_toLp μ h_cont :
                (ContinuousMap.toLp 2 μ ℝ h_cont : D → ℝ) =ᵐ[μ] h_cont),
              (ContinuousMap.coeFn_toLp μ f.1 :
                (ContinuousMap.toLp 2 μ ℝ f.1 : D → ℝ) =ᵐ[μ] f.1)] with y hy1 hy2 hy3
            rw [hy1, Pi.sub_apply, hy2, hy3, real_inner_self_eq_norm_sq]
          rw [h_inner]
          calc ∫ y, ‖h_cont y - f_raw y‖ ^ 2 ∂μ
              ≤ ∫ _, dist f_raw h_cont ^ 2 ∂μ := by
                refine integral_mono ?_ (integrable_const _) fun y => ?_
                · exact ((h_cont.continuous.sub f.1.continuous).norm.pow 2
                    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                · have hle' : ‖h_cont y - f_raw y‖ ≤ dist f_raw h_cont := by
                    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
                    exact ContinuousMap.dist_apply_le_dist y
                  exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
            _ = dist f_raw h_cont ^ 2 := by simp [Measure.real_def]
        nlinarith [norm_nonneg (ContinuousMap.toLp 2 μ ℝ h_cont - ContinuousMap.toLp 2 μ ℝ f.1),
          dist_nonneg (x := f_raw) (y := h_cont)]
      exact lt_of_le_of_lt hle hf_dist
    have h_real_lt : ‖indLp - ContinuousMap.toLp 2 μ ℝ f.1‖ < δ :=
      lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by linarith)
    have h_eq_norm : ‖indC - fLp‖ = ‖indLp - ContinuousMap.toLp 2 μ ℝ f.1‖ :=
      l2_norm_sub_ind_cont_eq f.1 indC fLp indLp (ContinuousMap.toLp 2 μ ℝ f.1)
        (MemLp.coeFn_toLp _) (ContinuousMap.coeFn_toLp μ fC) (MemLp.coeFn_toLp _)
        (ContinuousMap.coeFn_toLp μ f.1 : (ContinuousMap.toLp 2 μ ℝ f.1 : D → ℝ) =ᵐ[μ] f.1)
    rwa [h_eq_norm]
  have hind_inv : indC ∈ invSubmodule (koopman μ hx_inv) := by
    intro u
    apply Lp.ext
    have h1 := koopmanOp_ae μ hx_inv u indC
    have h2 : (indC : D → ℂ) =ᵐ[μ] s.indicator fun _ => (1 : ℂ) := MemLp.coeFn_toLp _
    have h3 := (hx_inv u⁻¹).quasiMeasurePreserving.ae h2
    filter_upwards [h1, h2, h3] with d hd1 hd2 hd3
    change ((koopmanOp μ hx_inv u indC : Lp ℂ 2 μ) : D → ℂ) d = (indC : D → ℂ) d
    rw [hd1, hd3, hd2]
    have hpre : (fun d => u⁻¹ • d) ⁻¹' s = s := hs_inv u⁻¹
    by_cases hd : u⁻¹ • d ∈ s
    · have hd' : d ∈ s := by rw [← hpre]; exact hd
      simp [hd, hd']
    · have hd' : d ∉ s := fun h => hd (by rw [← hpre] at h; exact h)
      simp [hd, hd']
  let c_f : ℂ := ∫ z, fC z ∂μ
  let c_s : ℂ := ((μ.real s : ℝ) : ℂ)
  have h_cs_eq : c_s = ∫ z, (indC : D → ℂ) z ∂μ := by
    rw [integral_congr_ae (MemLp.coeFn_toLp _), integral_indicator hs_meas]
    simp [c_s, Measure.real_def]
  have h_cs_cf : ‖c_s - c_f‖ < δ := by
    have h_cf_eq : c_f = ∫ z, (fLp : D → ℂ) z ∂μ :=
      (integral_congr_ae (ContinuousMap.coeFn_toLp μ fC)).symm
    rw [h_cs_eq, h_cf_eq, ← integral_sub ((Lp.memLp indC).integrable one_le_two)
      ((Lp.memLp fLp).integrable one_le_two)]
    calc ‖∫ z, ((indC : D → ℂ) z - (fLp : D → ℂ) z) ∂μ‖
        ≤ ∫ z, ‖(indC : D → ℂ) z - (fLp : D → ℂ) z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ‖indC - fLp‖ := by
          have h_ae : (fun z => ‖(indC : D → ℂ) z - (fLp : D → ℂ) z‖) =ᵐ[μ]
              fun z => ‖((indC - fLp : Lp ℂ 2 μ) : D → ℂ) z‖ := by
            filter_upwards [Lp.coeFn_sub indC fLp] with z hz; rw [hz, Pi.sub_apply]
          rw [integral_congr_ae h_ae]
          set g := indC - fLp
          set m : ℝ := ∫ w, ‖(g : D → ℂ) w‖ ∂μ
          have hg_int : Integrable (fun z => ‖(g : D → ℂ) z‖) μ :=
            ((Lp.memLp g).norm).integrable one_le_two
          have hg2_int : Integrable (fun z => ‖(g : D → ℂ) z‖ ^ 2) μ := by
            have := Lp.memLp g
            rwa [memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)] at this
          have h_nonneg : 0 ≤ ∫ z, (‖(g : D → ℂ) z‖ - m) ^ 2 ∂μ :=
            integral_nonneg fun _ => sq_nonneg _
          have h_exp : ∫ z, (‖(g : D → ℂ) z‖ - m) ^ 2 ∂μ =
              (∫ z, ‖(g : D → ℂ) z‖ ^ 2 ∂μ) - m ^ 2 := by
            have h_pt : (fun z => (‖(g : D → ℂ) z‖ - m) ^ 2) =
                fun z => (‖(g : D → ℂ) z‖ ^ 2 - 2 * m * ‖(g : D → ℂ) z‖) + m ^ 2 := by
              ext z; ring
            rw [h_pt]
            have h_sub_int : Integrable (fun z => ‖(g : D → ℂ) z‖ ^ 2 - 2 * m * ‖(g : D →
                ℂ) z‖) μ :=
              hg2_int.sub (hg_int.const_mul (2 * m))
            rw [integral_add h_sub_int (integrable_const (m ^ 2)),
              integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const]
            simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
            change (∫ z, ‖(g : D → ℂ) z‖ ^ 2 ∂μ) - 2 * m * m + m ^ 2 = _
            ring
          have h_sq_le : m ^ 2 ≤ ‖g‖ ^ 2 := by
            rw [l2_norm_sq_eq_integral g]
            linarith
          have hm_nn : 0 ≤ m := integral_nonneg fun z => norm_nonneg ((g : D → ℂ) z)
          change m ≤ ‖g‖
          nlinarith [norm_nonneg g]
      _ < δ := h_dist_ind_f
  have h_ind_cf : ‖indC - Lp.const 2 μ c_f‖ ≤ δ := by
    have h_avg_tend : Tendsto (fun k =>
        ‖avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp - Lp.const 2 μ c_f‖) atTop (𝓝 0) := by
      have h_sq_eq : ∀ k,
          ‖avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp - Lp.const 2 μ c_f‖ ^ 2 =
            ∫ y, ‖(((foelnerSeq (ns k)).card : ℂ)⁻¹ *
              ∑ u ∈ foelnerSeq (ns k), fC (u⁻¹ • y)) - c_f‖ ^ 2 ∂μ := by
        intro k
        rw [l2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        have hsum : (avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp : D → ℂ) =ᵐ[μ]
            fun y => ((foelnerSeq (ns k)).card : ℂ)⁻¹ *
              ∑ u ∈ foelnerSeq (ns k), (koopman μ hx_inv u fLp : D → ℂ) y := by
          rw [avgOp_apply]
          have hs := Lp.coeFn_smul ((foelnerSeq (ns k)).card : ℂ)⁻¹
            (∑ u ∈ foelnerSeq (ns k), koopman μ hx_inv u fLp)
          refine hs.trans ?_
          have hfin : (⇑(∑ u ∈ foelnerSeq (ns k), koopman μ hx_inv u fLp) : D → ℂ) =ᵐ[μ]
              ∑ u ∈ foelnerSeq (ns k), (koopman μ hx_inv u fLp : D → ℂ) := by
            induction (foelnerSeq (ns k)) using Finset.induction with
            | empty => simpa using Lp.coeFn_zero ℂ 2 μ
            | @insert u s' hu ih =>
              rw [Finset.sum_insert hu, Finset.sum_insert hu]
              filter_upwards [Lp.coeFn_add (koopman μ hx_inv u fLp)
                (∑ v ∈ s', koopman μ hx_inv v fLp), ih] with d hd1 hd2
              simp only [Pi.add_apply] at hd1 hd2 ⊢; rw [hd1, hd2]
          filter_upwards [hfin] with d hd
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hd ⊢; rw [hd]
        have hu_ae : ∀ u ∈ foelnerSeq (ns k),
            (koopman μ hx_inv u fLp : D → ℂ) =ᵐ[μ] fun y => fC (u⁻¹ • y) := by
          intro u _
          have h1 := koopmanOp_ae μ hx_inv u fLp
          have h2_0 : (fLp : D → ℂ) =ᵐ[μ] fC := ContinuousMap.coeFn_toLp μ fC
          have h2 := (hx_inv u⁻¹).quasiMeasurePreserving.ae h2_0
          filter_upwards [h1, h2] with y hy1 hy2; exact hy1.trans hy2
        have h_all_u : ∀ᵐ y ∂μ, ∀ u ∈ foelnerSeq (ns k),
            (koopman μ hx_inv u fLp : D → ℂ) y = fC (u⁻¹ • y) := by
          have h_gen : ∀ (S' : Finset KAlg),
              (∀ u ∈ S', (koopman μ hx_inv u fLp : D → ℂ) =ᵐ[μ] fun y => fC (u⁻¹ • y)) →
              ∀ᵐ y ∂μ, ∀ u ∈ S', (koopman μ hx_inv u fLp : D → ℂ) y = fC (u⁻¹ • y) := by
            intro S' hS'
            induction S' using Finset.induction with
            | empty => exact ae_of_all μ fun _ _ hu => absurd hu (Finset.notMem_empty _)
            | @insert u s' hu ih =>
              filter_upwards [hS' u (Finset.mem_insert_self u s'),
                ih (fun v hv => hS' v (Finset.mem_insert_of_mem hv))] with y hy1 hy2 v hv
              rcases Finset.mem_insert.mp hv with rfl | hvs
              · exact hy1
              · exact hy2 v hvs
          exact h_gen (foelnerSeq (ns k)) hu_ae
        filter_upwards [hsum, h_all_u,
          Lp.coeFn_const 2 μ c_f,
          Lp.coeFn_sub (avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp) (Lp.const 2 μ c_f)]
          with y hy1 hy2 hy3 hy4
        rw [hy4, Pi.sub_apply, hy1, hy3, Function.const_apply]
        congr 2
        exact congrArg (fun s => ((foelnerSeq (ns k)).card : ℂ)⁻¹ * s - c_f)
          (Finset.sum_congr rfl fun u hu => hy2 u hu)
      have h_sq_tend : Tendsto (fun k =>
          ‖avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp - Lp.const 2 μ c_f‖ ^ 2)
          atTop (𝓝 0) := by
        simp_rw [h_sq_eq]
        simpa only [fC, c_f, ContinuousMap.coe_mk] using hns
      have h_sqrt := h_sq_tend.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using h_sqrt
    refine le_trans (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (h_avg_tend.const_add (‖indC - fLp‖)) fun k => ?_) (by linarith [h_dist_ind_f])
    have h_eq : indC - Lp.const 2 μ c_f =
        avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) (indC - fLp) +
          (avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp - Lp.const 2 μ c_f) := by
      rw [map_sub, avgOp_eq_of_mem_invSubmodule (koopman μ hx_inv)
        (foelnerSeq_isFoelner.nonempty (ns k)) hind_inv]
      abel
    calc ‖indC - Lp.const 2 μ c_f‖
        ≤ ‖avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) (indC - fLp)‖ +
            ‖avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp - Lp.const 2 μ c_f‖ := by
          rw [h_eq]; exact norm_add_le _ _
      _ ≤ ‖indC - fLp‖ +
            ‖avgOp (koopman μ hx_inv) (foelnerSeq (ns k)) fLp - Lp.const 2 μ c_f‖ := by
          gcongr; exact norm_avgOp_le _ (foelnerSeq_isFoelner.nonempty (ns k)) _
  have h_ind_cs : ‖indC - Lp.const 2 μ c_s‖ < 2 * δ := by
    have h_const_norm : ‖Lp.const 2 μ c_f - Lp.const 2 μ c_s‖ = ‖c_f - c_s‖ := by
      have h_sq : ‖Lp.const 2 μ c_f - Lp.const 2 μ c_s‖ ^ 2 = ‖c_f - c_s‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        have h_ae : (fun y => ‖((Lp.const 2 μ c_f - Lp.const 2 μ c_s : Lp ℂ 2 μ) : D →
            ℂ) y‖ ^ 2) =ᵐ[μ]
            fun _ => ‖c_f - c_s‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub (Lp.const 2 μ c_f) (Lp.const 2 μ c_s),
            Lp.coeFn_const 2 μ c_f, Lp.coeFn_const 2 μ c_s] with y hy1 hy2 hy3
          rw [hy1, Pi.sub_apply, hy2, hy3]
          rfl
        rw [integral_congr_ae h_ae]
        simp [Measure.real_def]
      nlinarith [norm_nonneg (Lp.const 2 μ c_f - Lp.const 2 μ c_s), norm_nonneg (c_f - c_s)]
    calc ‖indC - Lp.const 2 μ c_s‖
        ≤ ‖indC - Lp.const 2 μ c_f‖ + ‖Lp.const 2 μ c_f - Lp.const 2 μ c_s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖indC - Lp.const 2 μ c_f‖ + ‖c_f - c_s‖ := by rw [h_const_norm]
      _ < δ + δ := add_lt_add_of_le_of_lt h_ind_cf (by rwa [norm_sub_rev])
      _ = 2 * δ := by ring
  have h_var : ‖indC - Lp.const 2 μ c_s‖ ^ 2 = μ.real s * (1 - μ.real s) :=
    l2_norm_sq_ind_sub_const hs_meas indC (MemLp.coeFn_toLp _)
  have h_lt_sq : μ.real s * (1 - μ.real s) < (2 * δ) ^ 2 := by
    rw [← h_var]
    exact pow_lt_pow_left₀ h_ind_cs (norm_nonneg _) (by norm_num)
  have h_le_min : (2 * δ) ^ 2 ≤ μ.real s * (1 - μ.real s) := by
    have hm_nn : 0 ≤ min (μ.real s) (1 - μ.real s) := le_min hpos1.le (sub_nonneg.mpr hlt1.le)
    have h1 : 2 * δ ≤ min (μ.real s) (1 - μ.real s) := by dsimp [δ]; linarith
    have h2 : (2 * δ) ^ 2 ≤ (min (μ.real s) (1 - μ.real s)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (min (μ.real s) (1 - μ.real s)) ^ 2 ≤ μ.real s * (1 - μ.real s) := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
        (le_min hpos1.le (sub_nonneg.mpr hlt1.le)) hpos1.le
    exact h2.trans h3
  linarith

lemma condExpKernel_ergodic_ae {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν) :
    ∀ᵐ x ∂ν, IsKAlgErgodic (ProbabilityTheory.condExpKernel ν m_inv x) := by
  set κ := ProbabilityTheory.condExpKernel ν m_inv
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense C(D, ℝ)
  have : Countable S := hS_count.to_subtype
  have h_all_f : ∀ᵐ x ∂ν, ∀ f : S, ∃ ns : ℕ → ℕ,
      Tendsto (fun k => ∫ y, ‖(((foelnerSeq (ns k)).card : ℂ)⁻¹ *
        ∑ u ∈ foelnerSeq (ns k), ((f.1 (u⁻¹ • y) : ℝ) : ℂ)) -
        ∫ z, ((f.1 z : ℝ) : ℂ) ∂(κ x)‖ ^ 2 ∂(κ x)) atTop (𝓝 0) := by
    have h_ae : ∀ f : S, ∀ᵐ x ∂ν, ∃ ns : ℕ → ℕ,
        Tendsto (fun k => ∫ y, ‖(((foelnerSeq (ns k)).card : ℂ)⁻¹ *
          ∑ u ∈ foelnerSeq (ns k), ((f.1 (u⁻¹ • y) : ℝ) : ℂ)) -
          ∫ z, ((f.1 z : ℝ) : ℂ) ∂(κ x)‖ ^ 2 ∂(κ x)) atTop (𝓝 0) := fun f => by
      obtain ⟨ns, hns⟩ := condExpKernel_foelner_subseq_ae hmp f.1
      filter_upwards [hns] with x hx
      exact ⟨ns, hx⟩
    exact ae_all_iff.mpr h_ae
  filter_upwards [condExpKernel_invariant_ae hmp, h_all_f] with x hx_inv hx_f
  exact isKAlgErgodic_of_foelner_subseq (κ x) hx_inv S hS_dense hx_f

/-- **Ergodic Decomposition**: for any `KAlg`-invariant Borel probability measure `ν` on `D`,
for `ν`-a.e. `x`, `condExpKernel ν m_inv x` is a `KAlg`-invariant ergodic Borel probability measure
on `D` (with `condExpKernel ν m_inv x C_sub = 0` when `ν C_sub = 0`), and `ν` disintegrates over
`condExpKernel ν m_inv`. -/
theorem ergodic_decomposition {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν) :
    (∀ᵐ x ∂ν, IsProbabilityMeasure (ProbabilityTheory.condExpKernel ν m_inv x)) ∧
    (∀ᵐ x ∂ν, ∀ u : KAlg,
      MeasurePreserving (fun d : D => u • d)
        (ProbabilityTheory.condExpKernel ν m_inv x)
        (ProbabilityTheory.condExpKernel ν m_inv x)) ∧
    (∀ᵐ x ∂ν, IsKAlgErgodic (ProbabilityTheory.condExpKernel ν m_inv x)) ∧
    (ν C_sub = 0 → ∀ᵐ x ∂ν, ProbabilityTheory.condExpKernel ν m_inv x C_sub = 0) ∧
    (∀ {f : D → ℂ}, Integrable f ν →
      ∫ x, (∫ y, f y ∂(ProbabilityTheory.condExpKernel ν m_inv x)) ∂ν = ∫ y, f y ∂ν) := by
  refine ⟨ae_of_all ν (fun _ => inferInstance), condExpKernel_invariant_ae hmp,
    condExpKernel_ergodic_ae hmp, condExpKernel_C_sub_eq_zero_ae, fun hf => ?_⟩
  have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel m_inv_le hf
  rw [← integral_congr_ae h1, integral_condExp m_inv_le]

theorem integral_psi_eq_zero_of_ergodic {ν : Measure D} [IsProbabilityMeasure ν]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) ν ν) (hC : ν C_sub = 0)
    (h_erg : ∀ μ : Measure D, IsKAlgErgodic μ →
      (∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ) →
      μ C_sub = 0 → ∀ z : EAlg, z ≠ 0 → ∫ d, ψ z d ∂μ = 0)
    {z : EAlg} (hz : z ≠ 0) :
    ∫ d, ψ z d ∂ν = 0 := by
  obtain ⟨_, h_inv, h_is_erg, h_C, h_disint⟩ := ergodic_decomposition hmp
  have hf : Integrable (ψ z) ν :=
    (ψ z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← h_disint hf]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h_inv, h_is_erg, h_C hC] with x hx_inv hx_erg hx_C
  exact h_erg _ hx_erg hx_inv hx_C z hz

end ErgodicDecomposition

/-! ### 4. Lemma 3.3: Conditional Multiple Averages -/

section ConditionalMultipleAverages

/-- A sub-σ-algebra of the ambient measurable space on `α`, bundled so it does not pollute
typeclass synthesis for `MeasurableSpace α`. -/
structure SubSigma (α : Type*) [m₀ : MeasurableSpace α] where
  toMeasurableSpace : MeasurableSpace α
  le_ambient : toMeasurableSpace ≤ m₀

/-- Diagonal `KAlg`-action on `D × D`. -/
noncomputable def diagSmul (u : KAlg) (p : D × D) : D × D := (u • p.1, u • p.2)

lemma continuous_diagSmul (u : KAlg) : Continuous (diagSmul u) :=
  (continuous_smul_D u).comp continuous_fst |>.prodMk
    ((continuous_smul_D u).comp continuous_snd)

lemma measurable_diagSmul (u : KAlg) : Measurable (diagSmul u) :=
  (continuous_diagSmul u).measurable

@[simp]
lemma diagSmul_one (p : D × D) : diagSmul 1 p = p := by
  simp [diagSmul]

lemma diagSmul_mul (u v : KAlg) (p : D × D) :
    diagSmul (u * v) p = diagSmul u (diagSmul v p) := by
  simp [diagSmul, mul_smul]

@[simp]
lemma diagSmul_inv_smul (u : KAlg) (p : D × D) :
    diagSmul u⁻¹ (diagSmul u p) = p := by
  simp [diagSmul]

@[simp]
lemma diagSmul_smul_inv (u : KAlg) (p : D × D) :
    diagSmul u (diagSmul u⁻¹ p) = p := by
  simp [diagSmul]

noncomputable def diagSmul_homeomorph (u : KAlg) : Homeomorph (D × D) (D × D) where
  toFun := diagSmul u
  invFun := diagSmul u⁻¹
  left_inv := diagSmul_inv_smul u
  right_inv := diagSmul_smul_inv u
  continuous_toFun := continuous_diagSmul u
  continuous_invFun := continuous_diagSmul u⁻¹

/-- Relative product measure `μ ×_Y μ` on `D × D` over a sub-σ-algebra `Y : SubSigma D`. -/
noncomputable def relProdMeasure (μ : Measure D) [IsFiniteMeasure μ] (Y : SubSigma D) :
    Measure (D × D) :=
  μ.compProd ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
    ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl))

instance instIsProbabilityMeasure_relProdMeasure (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : SubSigma D) : IsProbabilityMeasure (relProdMeasure μ Y) := by
  unfold relProdMeasure
  infer_instance

private lemma condExp_comp_smul_ae_eq_of_inv {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : D → E} (hf : Integrable f μ) (u : KAlg) :
    μ[fun d => f (u • d) | Y.toMeasurableSpace] =ᵐ[μ]
      fun d => μ[f | Y.toMeasurableSpace] (u • d) := by
  have hf_smul : Integrable (fun d => f (u • d)) μ :=
    ((hmp u).integrable_comp_emb (Homeomorph.measurableEmbedding (Homeomorph.smul u))).mpr hf
  have hcond_smul : Integrable (fun d => μ[f | Y.toMeasurableSpace] (u • d)) μ :=
    ((hmp u).integrable_comp_emb (Homeomorph.measurableEmbedding (Homeomorph.smul u))).mpr
      integrable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq Y.le_ambient hf_smul
    (fun s _ _ => hcond_smul.integrableOn)
    (fun s hs _ => ?_) ?_
  · set t : Set D := (fun d : D => u⁻¹ • d) ⁻¹' s
    have ht_mY : MeasurableSet[Y.toMeasurableSpace] t := hmY_inv u⁻¹ hs
    have hpre : (fun d : D => u • d) ⁻¹' t = s := by
      ext d; simp [t]
    have h_lhs : ∫ d in s, μ[f | Y.toMeasurableSpace] (u • d) ∂μ =
        ∫ d in t, μ[f | Y.toMeasurableSpace] d ∂μ := by
      rw [← integral_indicator (Y.le_ambient _ hs), ← integral_indicator (Y.le_ambient _ ht_mY)]
      have h_ind : s.indicator (fun d => μ[f | Y.toMeasurableSpace] (u • d)) =
          fun d => t.indicator (μ[f | Y.toMeasurableSpace]) (u • d) := by
        ext d
        by_cases hd : d ∈ s
        · have hdt : u • d ∈ t := by rw [← Set.mem_preimage, hpre]; exact hd
          simp [hd, hdt]
        · have hdt : u • d ∉ t := by rw [← Set.mem_preimage, hpre]; exact hd
          simp [hd, hdt]
      rw [h_ind]
      exact (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
        (t.indicator (μ[f | Y.toMeasurableSpace]))
    have h_rhs : ∫ d in s, f (u • d) ∂μ = ∫ d in t, f d ∂μ := by
      rw [← integral_indicator (Y.le_ambient _ hs), ← integral_indicator (Y.le_ambient _ ht_mY)]
      have h_ind : s.indicator (fun d => f (u • d)) = fun d => t.indicator f (u • d) := by
        ext d
        by_cases hd : d ∈ s
        · have hdt : u • d ∈ t := by rw [← Set.mem_preimage, hpre]; exact hd
          simp [hd, hdt]
        · have hdt : u • d ∉ t := by rw [← Set.mem_preimage, hpre]; exact hd
          simp [hd, hdt]
      rw [h_ind]
      exact (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
        (t.indicator f)
    rw [h_lhs, h_rhs]
    exact setIntegral_condExp Y.le_ambient hf ht_mY
  · exact StronglyMeasurable.aestronglyMeasurable
      ((stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ)
        (f := f)).comp_measurable (hmY_inv u))

/-- `relProdMeasure μ Y` is invariant under the diagonal `KAlg`-action
whenever `μ` and `Y` are `KAlg`-invariant. -/
theorem relProdMeasure_diagSmul_measurePreserving {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d)) (u : KAlg) :
    MeasurePreserving (diagSmul u) (relProdMeasure μ Y) (relProdMeasure μ Y) := by
  refine ⟨measurable_diagSmul u, ?_⟩
  refine Measure.ext_prod fun {A} {B} hA hB => ?_
  rw [Measure.map_apply (measurable_diagSmul u) (hA.prod hB)]
  have hpre : diagSmul u ⁻¹' (A ×ˢ B) =
      ((fun d : D => u • d) ⁻¹' A) ×ˢ ((fun d : D => u • d) ⁻¹' B) := by
    ext ⟨x, y⟩; simp [diagSmul]
  rw [hpre]
  set κ := (ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
    ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl)
  have h_prod_eval : ∀ (S T : Set D), MeasurableSet S → MeasurableSet T →
      (relProdMeasure μ Y (S ×ˢ T)).toReal =
        ∫ x, S.indicator (fun _ => (1 : ℝ)) x *
          μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x ∂μ := by
    intro S T hS hT
    rw [relProdMeasure, Measure.compProd_apply (hS.prod hT)]
    have h_int_ae : (fun x => (κ x (Prod.mk x ⁻¹' (S ×ˢ T))).toReal) =ᵐ[μ]
        fun x => S.indicator (fun _ => (1 : ℝ)) x *
          μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x := by
      have hT_int : Integrable (T.indicator fun _ => (1 : ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hT
      have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient hT_int
      filter_upwards [hcond] with x hx
      by_cases hxS : x ∈ S
      · have hmk : Prod.mk x ⁻¹' (S ×ˢ T) = T := by ext y; simp [hxS]
        rw [hmk, hx]
        simp [hxS, κ, ProbabilityTheory.Kernel.comap_apply, integral_indicator hT,
          Measure.real_def]
      · have hmk : Prod.mk x ⁻¹' (S ×ˢ T) = ∅ := by ext y; simp [hxS]
        rw [hmk]
        simp [hxS]
    have h_bdd_le : ∀ x, κ x (Prod.mk x ⁻¹' (S ×ˢ T)) < ⊤ := fun x => measure_lt_top _ _
    rw [← integral_toReal _ (ae_of_all μ h_bdd_le)]
    · rw [integral_congr_ae h_int_ae]
    · have h_eq : (fun x => κ x (Prod.mk x ⁻¹' (S ×ˢ T))) =
          fun x => S.indicator (fun _ => (1 : ENNReal)) x * κ x T := by
        ext x
        by_cases hxS : x ∈ S
        · have hmk : Prod.mk x ⁻¹' (S ×ˢ T) = T := by ext y; simp [hxS]
          simp [hxS, hmk]
        · have hmk : Prod.mk x ⁻¹' (S ×ˢ T) = ∅ := by ext y; simp [hxS]
          simp [hxS, hmk]
      rw [h_eq]
      exact ((measurable_const.indicator hS).mul
        (Kernel.measurable_coe κ hT)).aemeasurable
  have h_pull : ∀ (S T : Set D), MeasurableSet S → MeasurableSet T →
      ∫ x, S.indicator (fun _ => (1 : ℝ)) x *
          μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x ∂μ =
        ∫ x, μ[S.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x *
          μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x ∂μ := by
    intro S T hS hT
    have hS_int : Integrable (S.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hS
    have hT_int : Integrable (T.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hT
    have hT_ae : ∀ᵐ x ∂μ, ‖μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x‖ ≤ 1 := by
      have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient hT_int
      filter_upwards [hcond] with x hx
      rw [hx, integral_indicator hT]
      simp only [setIntegral_const, smul_eq_mul, mul_one, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, Measure.real_def]
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h_prod_int : Integrable
        ((S.indicator fun _ => (1 : ℝ)) *
          μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace]) μ := by
      refine Integrable.of_bound
        ((hS_int.aestronglyMeasurable).mul
          ((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
            Y.le_ambient).aestronglyMeasurable) 1 ?_
      filter_upwards [hT_ae] with x hx
      rw [Pi.mul_apply, norm_mul]
      have hSx : ‖S.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
        by_cases h : x ∈ S <;> simp [h]
      nlinarith [norm_nonneg (S.indicator (fun _ => (1 : ℝ)) x),
        norm_nonneg (μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x)]
    have h_cmul := condExp_mul_of_stronglyMeasurable_right (m := Y.toMeasurableSpace)
      (stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ)
        (f := T.indicator fun _ => (1 : ℝ)))
      h_prod_int hS_int
    calc ∫ x, S.indicator (fun _ => (1 : ℝ)) x *
            μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x ∂μ
        = ∫ x, μ[(S.indicator fun _ => (1 : ℝ)) *
            μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] |
            Y.toMeasurableSpace] x ∂μ := (integral_condExp Y.le_ambient).symm
      _ = ∫ x, μ[S.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x *
            μ[T.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x ∂μ :=
          integral_congr_ae h_cmul
  have hA' : MeasurableSet ((fun d : D => u • d) ⁻¹' A) :=
    hA.preimage (continuous_smul_D u).measurable
  have hB' : MeasurableSet ((fun d : D => u • d) ⁻¹' B) :=
    hB.preimage (continuous_smul_D u).measurable
  have h_toReal :
      (relProdMeasure μ Y (((fun d : D => u • d) ⁻¹' A) ×ˢ ((fun d : D => u • d) ⁻¹' B))).toReal =
        (relProdMeasure μ Y (A ×ˢ B)).toReal := by
    rw [h_prod_eval _ _ hA' hB', h_pull _ _ hA' hB', h_prod_eval A B hA hB, h_pull A B hA hB]
    have hA_int : Integrable (A.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA
    have hB_int : Integrable (B.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hB
    have hA_smul : ((fun d : D => u • d) ⁻¹' A).indicator (fun _ => (1 : ℝ)) =
        fun d => A.indicator (fun _ => (1 : ℝ)) (u • d) := by
      ext d; by_cases hd : u • d ∈ A <;> simp [hd]
    have hB_smul : ((fun d : D => u • d) ⁻¹' B).indicator (fun _ => (1 : ℝ)) =
        fun d => B.indicator (fun _ => (1 : ℝ)) (u • d) := by
      ext d; by_cases hd : u • d ∈ B <;> simp [hd]
    have hAeA : μ[((fun d : D => u • d) ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
        Y.toMeasurableSpace] =ᵐ[μ]
        fun d => μ[A.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] (u • d) := by
      rw [hA_smul]; exact condExp_comp_smul_ae_eq_of_inv Y hmp hmY_inv hA_int u
    have hAeB : μ[((fun d : D => u • d) ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
        Y.toMeasurableSpace] =ᵐ[μ]
        fun d => μ[B.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] (u • d) := by
      rw [hB_smul]; exact condExp_comp_smul_ae_eq_of_inv Y hmp hmY_inv hB_int u
    have h_congr : (fun x => μ[((fun d : D => u • d) ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
        Y.toMeasurableSpace] x *
        μ[((fun d : D => u • d) ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
          Y.toMeasurableSpace] x) =ᵐ[μ]
        fun x => μ[A.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] (u • x) *
          μ[B.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] (u • x) := by
      filter_upwards [hAeA, hAeB] with x hxA hxB; rw [hxA, hxB]
    rw [integral_congr_ae h_congr]
    exact (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
      (fun x => μ[A.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x *
        μ[B.indicator (fun _ => (1 : ℝ)) | Y.toMeasurableSpace] x)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_toReal

/-- Ergodicity of a Borel probability measure on `D × D` under the diagonal `KAlg`-action. -/
def IsDiagKAlgErgodic (μ₂ : Measure (D × D)) : Prop :=
  IsProbabilityMeasure μ₂ ∧
    ∀ s : Set (D × D), MeasurableSet s → (∀ u : KAlg, diagSmul u ⁻¹' s = s) →
      μ₂ s = 0 ∨ μ₂ s = 1

/-- Unitary Koopman operator on `Lp ℂ 2 μ₂` for the diagonal `KAlg`-action. -/
noncomputable def diagKoopmanOp (μ₂ : Measure (D × D))
    (hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂) (u : KAlg) :
    Lp ℂ 2 μ₂ →ₗᵢ[ℂ] Lp ℂ 2 μ₂ where
  toFun := Lp.compMeasurePreserving (diagSmul u⁻¹) (hmp₂ u⁻¹)
  map_add' f g := map_add _ f g
  map_smul' c f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (c • f) (hmp₂ u⁻¹)
    have h2 := Lp.coeFn_compMeasurePreserving f (hmp₂ u⁻¹)
    have hsmul1 : (⇑(c • f) : D × D → ℂ) =ᵐ[μ₂] fun p => c • f p := Lp.coeFn_smul c f
    have hsmul2 : (⇑(c • (Lp.compMeasurePreserving (diagSmul u⁻¹) (hmp₂ u⁻¹) f)) :
        D × D → ℂ) =ᵐ[μ₂]
        fun p => c • (Lp.compMeasurePreserving (diagSmul u⁻¹) (hmp₂ u⁻¹) f) p :=
      Lp.coeFn_smul c _
    filter_upwards [h1, hsmul2, (hmp₂ u⁻¹).quasiMeasurePreserving.ae hsmul1, h2] with
      p ha1 ha2 ha3 ha5
    simp only [RingHom.id_apply, Function.comp_apply] at ha1 ha2 ha3 ha5 ⊢
    rw [ha1, ha2, ha3, ha5]
  norm_map' f := Lp.norm_compMeasurePreserving f (hmp₂ u⁻¹)

lemma diagKoopmanOp_ae (μ₂ : Measure (D × D))
    (hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂) (u : KAlg) (f : Lp ℂ 2 μ₂) :
    (diagKoopmanOp μ₂ hmp₂ u f : D × D → ℂ) =ᵐ[μ₂] fun p => (f : D × D → ℂ) (diagSmul u⁻¹ p) :=
  Lp.coeFn_compMeasurePreserving f (hmp₂ u⁻¹)

/-- Group homomorphism `KAlg →* (Lp ℂ 2 μ₂ →ₗᵢ[ℂ] Lp ℂ 2 μ₂)` for the diagonal action. -/
noncomputable def diagKoopman (μ₂ : Measure (D × D))
    (hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂) :
    KAlg →* (Lp ℂ 2 μ₂ →ₗᵢ[ℂ] Lp ℂ 2 μ₂) where
  toFun := diagKoopmanOp μ₂ hmp₂
  map_one' := by
    ext1 f; apply Lp.ext
    filter_upwards [diagKoopmanOp_ae μ₂ hmp₂ 1 f] with p hp
    simpa using hp
  map_mul' u v := by
    ext1 f; apply Lp.ext
    have h1 := diagKoopmanOp_ae μ₂ hmp₂ (u * v) f
    have h2 := diagKoopmanOp_ae μ₂ hmp₂ u (diagKoopmanOp μ₂ hmp₂ v f)
    have h3 := (hmp₂ u⁻¹).quasiMeasurePreserving.ae (diagKoopmanOp_ae μ₂ hmp₂ v f)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    change (diagKoopmanOp μ₂ hmp₂ (u * v) f : D × D → ℂ) p =
      (diagKoopmanOp μ₂ hmp₂ u (diagKoopmanOp μ₂ hmp₂ v f) : D × D → ℂ) p
    rw [hp1, hp2, hp3]
    simp only [mul_inv_rev, diagSmul_mul]

private lemma ae_const_of_mem_invSubmodule_diagKoopman {μ₂ : Measure (D × D)}
    [IsProbabilityMeasure μ₂] (h_erg : IsDiagKAlgErgodic μ₂)
    (hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂)
    {h : Lp ℂ 2 μ₂} (hh : h ∈ invSubmodule (diagKoopman μ₂ hmp₂)) :
    ∃ c : ℂ, h = Lp.const 2 μ₂ c := by
  have h_inv_real : ∀ (g : D × D → ℝ), Measurable g →
      (∀ u : KAlg, (fun p => g (diagSmul u⁻¹ p)) =ᵐ[μ₂] g) →
      ∃ c : ℝ, g =ᵐ[μ₂] fun _ => c := by
    intro g hg_meas hg_inv
    have h_meas_all : ∀ c : ℝ, μ₂ {p | g p ≤ c} = 0 ∨ μ₂ {p | g p ≤ c} = 1 := by
      intro c
      let s : Set (D × D) := {p | ∀ u : KAlg, g (diagSmul u p) ≤ c}
      have hs_meas : MeasurableSet s := by
        have h_eq : s = ⋂ u : KAlg, {p | g (diagSmul u p) ≤ c} := by ext p; simp [s]
        rw [h_eq]
        exact MeasurableSet.iInter fun u =>
          (hg_meas.comp (measurable_diagSmul u)) measurableSet_Iic
      have hs_inv : ∀ u : KAlg, diagSmul u ⁻¹' s = s := by
        intro u
        ext p
        simp only [Set.mem_preimage, s, Set.mem_ofPred_eq]
        refine ⟨fun h v => ?_, fun h v => ?_⟩
        · simpa [diagSmul_mul] using h (v * u⁻¹)
        · simpa [diagSmul_mul] using h (v * u)
      have hs_ae : s =ᵐ[μ₂] {p | g p ≤ c} := by
        have h_all : ∀ᵐ p ∂μ₂, ∀ u : KAlg, g (diagSmul u p) = g p := by
          rw [ae_all_iff]
          intro u
          have hu := hg_inv u⁻¹
          rw [inv_inv] at hu
          exact hu
        filter_upwards [h_all] with p hp
        dsimp only [s]
        exact propext ⟨fun h => by simpa using h 1, fun h u => by
          rw [show g (diagSmul u p) = g p from hp u]
          exact h⟩
      rw [← measure_congr hs_ae]
      exact h_erg.2 s hs_meas hs_inv
    let S : Set ℝ := {c : ℝ | μ₂ {p | g p ≤ c} = 1}
    have hS_ne : S.Nonempty := by
      have h_tend : Tendsto (fun n : ℕ => μ₂ {p | g p ≤ (n : ℝ)}) atTop (𝓝 (μ₂ Set.univ)) := by
        have h_mono : Monotone (fun n : ℕ => {p | g p ≤ (n : ℝ)}) :=
          fun m n hmn p (hp : g p ≤ (m : ℝ)) => le_trans hp (Nat.cast_le.mpr hmn)
        have h_union : (⋃ n : ℕ, {p | g p ≤ (n : ℝ)}) = Set.univ := by
          ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact exists_nat_ge (g p)
        rw [← h_union]
        exact tendsto_measure_iUnion_atTop h_mono
      rw [measure_univ] at h_tend
      obtain ⟨n, hn⟩ :=
        (h_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ENNReal) < 1))).exists
      refine ⟨n, ?_⟩
      rcases h_meas_all n with h0 | h1
      · exfalso
        rw [h0] at hn
        norm_num at hn
      · exact h1
    have hS_bdd : BddBelow S := by
      have h_tend : Tendsto (fun n : ℕ => μ₂ {p | g p ≤ -(n : ℝ)}) atTop (𝓝 (μ₂ ∅)) := by
        have h_anti : Antitone (fun n : ℕ => {p | g p ≤ -(n : ℝ)}) :=
          fun m n hmn p (hp : g p ≤ -(n : ℝ)) => le_trans hp (neg_le_neg (Nat.cast_le.mpr hmn))
        have h_inter : (⋂ n : ℕ, {p | g p ≤ -(n : ℝ)}) = ∅ := by
          ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall, not_le]
          obtain ⟨n, hn⟩ := exists_nat_gt (-g p)
          exact ⟨n, by linarith⟩
        rw [← h_inter]
        exact tendsto_measure_iInter_atTop (fun n => (hg_meas measurableSet_Iic).nullMeasurableSet)
          h_anti ⟨0, measure_ne_top _ _⟩
      rw [measure_empty] at h_tend
      obtain ⟨n, hn⟩ :=
        (h_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ENNReal) < 1 / 2))).exists
      refine ⟨-(n : ℝ), fun c hc => ?_⟩
      by_contra hlt
      push Not at hlt
      have hsub : {p | g p ≤ c} ⊆ {p | g p ≤ -(n : ℝ)} := fun p hp => le_trans hp hlt.le
      have hle1 : 1 ≤ μ₂ {p | g p ≤ -(n : ℝ)} := by rw [← hc]; exact measure_mono hsub
      have heq1 : μ₂ {p | g p ≤ -(n : ℝ)} = 1 := le_antisymm prob_le_one hle1
      rw [heq1] at hn
      norm_num at hn
    let c₀ := sInf S
    refine ⟨c₀, ?_⟩
    have h_le : ∀ᵐ p ∂μ₂, g p ≤ c₀ := by
      have h_eq : {p | g p ≤ c₀} = ⋂ n : ℕ, {p | g p ≤ c₀ + 1 / (n + 1 : ℝ)} := by
        ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h n => le_trans h (le_add_of_nonneg_right (by positivity)), fun h =>
          le_of_forall_pos_le_add fun ε hε => by
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
            exact le_trans (h n) (add_le_add_right hn.le _)⟩
      have h_all : ∀ n : ℕ, μ₂ {p | g p ≤ c₀ + 1 / (n + 1 : ℝ)} = 1 := fun n => by
        obtain ⟨c, hcS, hc_lt⟩ := Real.lt_sInf_add_pos hS_ne (by positivity : 0 < 1 / (n + 1 : ℝ))
        have hsub : {p | g p ≤ c} ⊆ {p | g p ≤ c₀ + 1 / (n + 1 : ℝ)} :=
          fun p hp => le_trans hp hc_lt.le
        exact le_antisymm prob_le_one (by rw [← hcS]; exact measure_mono hsub)
      have h_anti : Antitone (fun n : ℕ => {p | g p ≤ c₀ + 1 / (n + 1 : ℝ)}) := by
        intro m n hmn p (hp : g p ≤ c₀ + 1 / (n + 1 : ℝ))
        refine le_trans hp (add_le_add_right ?_ c₀)
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      have h_tend := tendsto_measure_iInter_atTop
        (fun n => (hg_meas measurableSet_Iic).nullMeasurableSet) h_anti ⟨0, measure_ne_top μ₂ _⟩
      have h_tend1 : Tendsto (fun n : ℕ => μ₂ {p | g p ≤ c₀ + 1 / (n + 1 : ℝ)}) atTop (𝓝 1) := by
        simp_rw [h_all]; exact tendsto_const_nhds
      have h_meas1 : μ₂ {p | g p ≤ c₀} = 1 := by
        rw [h_eq]; exact tendsto_nhds_unique h_tend h_tend1
      have h_meas_s : MeasurableSet {p | g p ≤ c₀} := hg_meas measurableSet_Iic
      have hc0 : μ₂ ({p | g p ≤ c₀}ᶜ) = 0 := by
        rw [measure_compl h_meas_s (measure_ne_top μ₂ _), h_meas1, measure_univ]
        simp
      rw [ae_iff]; convert hc0 using 2; ext p; simp
    have h_ge : ∀ᵐ p ∂μ₂, c₀ ≤ g p := by
      have h_lt : ∀ n : ℕ, μ₂ {p | g p ≤ c₀ - 1 / (n + 1 : ℝ)} = 0 := fun n => by
        rcases h_meas_all (c₀ - 1 / (n + 1 : ℝ)) with h0 | h1
        · exact h0
        · exfalso
          have hmem : c₀ - 1 / (n + 1 : ℝ) ∈ S := h1
          have hle := csInf_le hS_bdd hmem
          linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
      have h_eq : {p | g p < c₀} = ⋃ n : ℕ, {p | g p ≤ c₀ - 1 / (n + 1 : ℝ)} := by
        ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun hp => ?_, fun ⟨n,
          hn⟩ => lt_of_le_of_lt hn (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
        exact ⟨n, by linarith⟩
      have h0 : μ₂ {p | g p < c₀} = 0 := by
        rw [h_eq]; exact measure_iUnion_null h_lt
      rw [ae_iff]; convert h0 using 2; ext p; simp
    filter_upwards [h_le, h_ge] with p hp1 hp2
    exact le_antisymm hp1 hp2
  have h_inv_h : ∀ u : KAlg, (fun p => (h : D × D → ℂ) (diagSmul u⁻¹ p)) =ᵐ[μ₂] h := fun u => by
    have h1 := diagKoopmanOp_ae μ₂ hmp₂ u h
    have h2 : diagKoopmanOp μ₂ hmp₂ u h = h := hh u
    rw [h2] at h1
    exact h1.symm
  obtain ⟨h_fun, hh_meas, hh_ae⟩ := Lp.aestronglyMeasurable h
  have h_re_meas : Measurable fun p => (h_fun p).re :=
    Complex.continuous_re.measurable.comp hh_meas.measurable
  have h_im_meas : Measurable fun p => (h_fun p).im :=
    Complex.continuous_im.measurable.comp hh_meas.measurable
  have h_re_inv : ∀ u : KAlg, (fun p => (h_fun (diagSmul u⁻¹ p)).re) =ᵐ[μ₂]
      fun p => (h_fun p).re := by
    intro u
    have h1 := (hmp₂ u⁻¹).quasiMeasurePreserving.ae hh_ae
    filter_upwards [h1, hh_ae, h_inv_h u] with p hp1 hp2 hp3
    rw [← hp1, hp3, hp2]
  have h_im_inv : ∀ u : KAlg, (fun p => (h_fun (diagSmul u⁻¹ p)).im) =ᵐ[μ₂]
      fun p => (h_fun p).im := by
    intro u
    have h1 := (hmp₂ u⁻¹).quasiMeasurePreserving.ae hh_ae
    filter_upwards [h1, hh_ae, h_inv_h u] with p hp1 hp2 hp3
    rw [← hp1, hp3, hp2]
  obtain ⟨cre, hcre⟩ := h_inv_real (fun p => (h_fun p).re) h_re_meas h_re_inv
  obtain ⟨cim, hcim⟩ := h_inv_real (fun p => (h_fun p).im) h_im_meas h_im_inv
  refine ⟨⟨cre, cim⟩, Lp.ext ?_⟩
  filter_upwards [hh_ae, hcre, hcim, Lp.coeFn_const 2 μ₂ (⟨cre, cim⟩ : ℂ)] with p hp1 hp2 hp3 hp4
  rw [hp1, hp4, Function.const_apply]
  exact Complex.ext hp2 hp3

lemma starProjection_diagKoopman_eq_const {μ₂ : Measure (D × D)} [IsProbabilityMeasure μ₂]
    (h_erg : IsDiagKAlgErgodic μ₂)
    (hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂) (f : Lp ℂ 2 μ₂) :
    (invSubmodule (diagKoopman μ₂ hmp₂)).starProjection f =
      Lp.const 2 μ₂ (∫ p, (f : D × D → ℂ) p ∂μ₂) := by
  have hmem : (invSubmodule (diagKoopman μ₂ hmp₂)).starProjection f ∈
      invSubmodule (diagKoopman μ₂ hmp₂) :=
    ((invSubmodule (diagKoopman μ₂ hmp₂)).orthogonalProjectionOnto f).2
  obtain ⟨c, hc⟩ := ae_const_of_mem_invSubmodule_diagKoopman h_erg hmp₂ hmem
  have h_one : Lp.const 2 μ₂ (1 : ℂ) ∈ invSubmodule (diagKoopman μ₂ hmp₂) := by
    intro u
    apply Lp.ext
    filter_upwards [diagKoopmanOp_ae μ₂ hmp₂ u (Lp.const 2 μ₂ (1 : ℂ)),
      Lp.coeFn_const 2 μ₂ (1 : ℂ),
      (hmp₂ u⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ₂ (1 : ℂ))] with p hp1 hp2 hp3
    change ((diagKoopmanOp μ₂ hmp₂ u (Lp.const 2 μ₂ (1 : ℂ)) : Lp ℂ 2 μ₂) : D × D → ℂ) p =
      (Lp.const 2 μ₂ (1 : ℂ) : D × D → ℂ) p
    rw [hp1, hp3, hp2, Function.const_apply, Function.const_apply]
  have h_ortho : ⟪Lp.const 2 μ₂ (1 : ℂ),
      f - (invSubmodule (diagKoopman μ₂ hmp₂)).starProjection f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp
      ((invSubmodule (diagKoopman μ₂ hmp₂)).sub_starProjection_mem_orthogonal f) _ h_one
  rw [L2.inner_def (𝕜 := ℂ)] at h_ortho
  have h_ae : (fun p => ⟪(Lp.const 2 μ₂ (1 : ℂ) : D × D → ℂ) p,
      (f - (invSubmodule (diagKoopman μ₂ hmp₂)).starProjection f) p⟫_ℂ) =ᵐ[μ₂]
      fun p => (f : D × D → ℂ) p - c := by
    filter_upwards [Lp.coeFn_const 2 μ₂ (1 : ℂ),
      Lp.coeFn_sub f ((invSubmodule (diagKoopman μ₂ hmp₂)).starProjection f),
      Lp.coeFn_const 2 μ₂ c] with p hp1 hp2 hp3
    rw [hp1, hp2, Pi.sub_apply, hc, hp3, Function.const_apply, Function.const_apply,
      RCLike.inner_apply, map_one, mul_one]
  rw [integral_congr_ae h_ae, integral_sub ((Lp.memLp f).integrable one_le_two)
    (integrable_const c), integral_const] at h_ortho
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, sub_eq_zero] at h_ortho
  rw [hc, h_ortho]

lemma diagKoopman_pow_tendsto_zero_foelner {μ₂ : Measure (D × D)} [IsProbabilityMeasure μ₂]
    (h_erg : IsDiagKAlgErgodic μ₂)
    (hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂)
    {Ψ : ℕ → Finset KAlg} (hΨ : IsFoelner Ψ) {d : ℤ} (hd : d ≠ 0)
    {f : Lp ℂ 2 μ₂} (hf0 : ∫ p, (f : D × D → ℂ) p ∂μ₂ = 0) :
    Tendsto (fun N => avgOp (powHom (diagKoopman μ₂ hmp₂) d) (Ψ N) f)
      atTop (𝓝 0) := by
  have h_mean := mean_ergodic_pow_foelner (diagKoopman μ₂ hmp₂) hΨ hd f
  have h_proj : (invSubmodule (diagKoopman μ₂ hmp₂)).starProjection f = 0 := by
    rw [starProjection_diagKoopman_eq_const h_erg hmp₂ f, hf0]
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 μ₂ (0 : ℂ), Lp.coeFn_zero ℂ 2 μ₂] with p hp1 hp2
    rw [hp1, hp2, Function.const_apply, Pi.zero_apply]
  rwa [h_proj] at h_mean

private lemma condExp_norm_le_of_bdd {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [StandardBorelSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (Y : SubSigma α) {f : α → ℂ} (hf_meas : Measurable f)
    {C : ℝ} (hC : ∀ d, ‖f d‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖μ[f | Y.toMeasurableSpace] x‖ ≤ C := by
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all μ hC)
  have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient hf_int
  filter_upwards [hcond] with x hx
  rw [hx]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h_le : ∫ y, ‖f y‖ ∂(ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace x) ≤
      ∫ _ : α, C ∂(ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace x) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const C)
      (ae_of_all _ hC)
  refine h_le.trans_eq ?_
  rw [integral_const, smul_eq_mul, Measure.real_def,
    measure_univ (μ := ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace x),
    ENNReal.toReal_one, one_mul]

lemma integral_condExp_mul_star_eq_integral_relProd {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D) {f₁ f₂ : D → ℂ} (hf₁_meas : Measurable f₁)
    (hf₁_bdd : ∃ C : ℝ, ∀ d, ‖f₁ d‖ ≤ C) (hf₂_meas : Measurable f₂)
    (hf₂_bdd : ∃ C : ℝ, ∀ d, ‖f₂ d‖ ≤ C) :
    ∫ x, μ[f₁ | Y.toMeasurableSpace] x * star (μ[f₂ | Y.toMeasurableSpace] x) ∂μ =
      ∫ p : D × D, f₁ p.1 * star (f₂ p.2) ∂(relProdMeasure μ Y) := by
  obtain ⟨C₁, hC₁⟩ := hf₁_bdd
  obtain ⟨C₂, hC₂⟩ := hf₂_bdd
  have hf₁_int : Integrable f₁ μ :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable C₁ (ae_of_all μ hC₁)
  have hf₂_int : Integrable f₂ μ :=
    Integrable.of_bound hf₂_meas.aestronglyMeasurable C₂ (ae_of_all μ hC₂)
  have hcond₂_bdd := condExp_norm_le_of_bdd μ Y hf₂_meas hC₂
  have hprod_meas : Measurable (fun p : D × D => f₁ p.1 * star (f₂ p.2)) :=
    (hf₁_meas.comp measurable_fst).mul
      (continuous_star.measurable.comp (hf₂_meas.comp measurable_snd))
  have hprod_int : Integrable (fun p : D × D => f₁ p.1 * star (f₂ p.2)) (relProdMeasure μ Y) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (|C₁| * |C₂|) (ae_of_all _ fun p =>
      ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul ((hC₁ p.1).trans (le_abs_self C₁)) ((hC₂ p.2).trans (le_abs_self C₂))
      (norm_nonneg _) (abs_nonneg C₁)
  have h_comp : ∫ p : D × D, f₁ p.1 * star (f₂ p.2) ∂(relProdMeasure μ Y) =
      ∫ x, f₁ x * star (μ[f₂ | Y.toMeasurableSpace] x) ∂μ := by
    rw [relProdMeasure, Measure.integral_compProd hprod_int]
    have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient hf₂_int
    refine integral_congr_ae ?_
    filter_upwards [hcond] with x hx
    simp only [ProbabilityTheory.Kernel.comap_apply, id_eq]
    have h_conj : ∫ a, star (f₂ a) ∂(ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace x) =
        star (∫ a, f₂ a ∂(ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace x)) :=
      integral_conj
    rw [integral_const_mul, h_conj, ← hx]
  rw [h_comp]
  have h_fx_meas : AEStronglyMeasurable (fun x => f₁ x * star (μ[f₂ | Y.toMeasurableSpace] x)) μ :=
    hf₁_meas.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable
        ((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
          Y.le_ambient).aestronglyMeasurable)
  have h_fx_int : Integrable (f₁ * fun x => star (μ[f₂ | Y.toMeasurableSpace] x)) μ := by
    refine Integrable.of_bound h_fx_meas (|C₁| * |C₂|) ?_
    filter_upwards [hcond₂_bdd] with x hx
    rw [Pi.mul_apply, norm_mul, norm_star]
    exact mul_le_mul ((hC₁ x).trans (le_abs_self C₁)) (hx.trans (le_abs_self C₂))
      (norm_nonneg _) (abs_nonneg C₁)
  have h_star_sm : StronglyMeasurable[Y.toMeasurableSpace]
      (fun x => star (μ[f₂ | Y.toMeasurableSpace] x)) :=
    continuous_star.comp_stronglyMeasurable
      (stronglyMeasurable_condExp (m := Y.toMeasurableSpace))
  have h_cmul := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    h_star_sm.aestronglyMeasurable h_fx_int hf₁_int
  calc ∫ x, μ[f₁ | Y.toMeasurableSpace] x * star (μ[f₂ | Y.toMeasurableSpace] x) ∂μ
      = ∫ x, μ[fun y => f₁ y * star (μ[f₂ | Y.toMeasurableSpace] y) |
          Y.toMeasurableSpace] x ∂μ := integral_congr_ae h_cmul.symm
    _ = ∫ x, f₁ x * star (μ[f₂ | Y.toMeasurableSpace] x) ∂μ := integral_condExp Y.le_ambient

lemma l2_norm_sq_condExp_eq_integral_relProd {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D) {f : D → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ d, ‖f d‖ ≤ C) :
    ∫ x, ‖μ[f | Y.toMeasurableSpace] x‖ ^ 2 ∂μ =
      (∫ p : D × D, f p.1 * star (f p.2) ∂(relProdMeasure μ Y)).re := by
  rw [← integral_condExp_mul_star_eq_integral_relProd Y hf_meas hf_bdd hf_meas hf_bdd]
  obtain ⟨C, hC⟩ := hf_bdd
  have h_bdd := condExp_norm_le_of_bdd μ Y hf_meas hC
  have h_int : Integrable (fun x => μ[f | Y.toMeasurableSpace] x *
      star (μ[f | Y.toMeasurableSpace] x)) μ := by
    refine Integrable.of_bound
      (((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
        Y.le_ambient).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable
          ((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
            Y.le_ambient).aestronglyMeasurable))
      (|C| * |C|) ?_
    filter_upwards [h_bdd] with x hx
    rw [norm_mul, norm_star]
    exact mul_le_mul (hx.trans (le_abs_self C)) (hx.trans (le_abs_self C))
      (norm_nonneg _) (abs_nonneg C)
  have h_re : (∫ x, μ[f | Y.toMeasurableSpace] x * star (μ[f | Y.toMeasurableSpace] x) ∂μ).re =
      ∫ x, (μ[f | Y.toMeasurableSpace] x * star (μ[f | Y.toMeasurableSpace] x)).re ∂μ :=
    (integral_re h_int).symm
  rw [h_re]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h_mul : (μ[f | Y.toMeasurableSpace] x * star (μ[f | Y.toMeasurableSpace] x)).re =
      ‖μ[f | Y.toMeasurableSpace] x‖ ^ 2 := by
    change (μ[f | Y.toMeasurableSpace] x * starRingEnd ℂ (μ[f | Y.toMeasurableSpace] x)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact h_mul.symm

lemma condExp_two_func_tendsto_zero {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y))
    {Ψ : ℕ → Finset KAlg} (hΨ : IsFoelner Ψ) {d : ℤ} (hd : d ≠ 0)
    {v w : D → ℂ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C)
    (hw_meas : Measurable w) (hw_bdd : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C)
    (hw0 : μ[w | Y.toMeasurableSpace] =ᵐ[μ] 0) :
    Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ x, ‖μ[fun y => v y * w ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let μ₂ := relProdMeasure μ Y
  have hmp₂ : ∀ u : KAlg, MeasurePreserving (diagSmul u) μ₂ μ₂ :=
    relProdMeasure_diagSmul_measurePreserving Y hmp hmY_inv
  obtain ⟨Cv, hCv⟩ := hv_bdd
  obtain ⟨Cw, hCw⟩ := hw_bdd
  let V : D × D → ℂ := fun p => v p.1 * star (v p.2)
  let V_conj : D × D → ℂ := fun p => star (V p)
  let W : D × D → ℂ := fun p => w p.1 * star (w p.2)
  have hV_meas : Measurable V :=
    (hv_meas.comp measurable_fst).mul
      (continuous_star.measurable.comp (hv_meas.comp measurable_snd))
  have hVc_meas : Measurable V_conj := continuous_star.measurable.comp hV_meas
  have hW_meas : Measurable W :=
    (hw_meas.comp measurable_fst).mul
      (continuous_star.measurable.comp (hw_meas.comp measurable_snd))
  have hVc_mem : MemLp V_conj 2 μ₂ :=
    MemLp.of_bound hVc_meas.aestronglyMeasurable (|Cv| * |Cv|) (ae_of_all _ fun p => by
      simp only [V_conj, V, norm_star, norm_mul]
      exact mul_le_mul ((hCv p.1).trans (le_abs_self Cv)) ((hCv p.2).trans (le_abs_self Cv))
        (norm_nonneg _) (abs_nonneg Cv))
  have hW_mem : MemLp W 2 μ₂ :=
    MemLp.of_bound hW_meas.aestronglyMeasurable (|Cw| * |Cw|) (ae_of_all _ fun p => by
      simp only [W, norm_mul, norm_star]
      exact mul_le_mul ((hCw p.1).trans (le_abs_self Cw)) ((hCw p.2).trans (le_abs_self Cw))
        (norm_nonneg _) (abs_nonneg Cw))
  let VLp : Lp ℂ 2 μ₂ := hVc_mem.toLp V_conj
  let WLp : Lp ℂ 2 μ₂ := hW_mem.toLp W
  have hVLp_ae : (VLp : D × D → ℂ) =ᵐ[μ₂] V_conj := MemLp.coeFn_toLp hVc_mem
  have hWLp_ae : (WLp : D × D → ℂ) =ᵐ[μ₂] W := MemLp.coeFn_toLp hW_mem
  have hW0 : ∫ p, (WLp : D × D → ℂ) p ∂μ₂ = 0 := by
    rw [integral_congr_ae hWLp_ae]
    change ∫ p : D × D, w p.1 * star (w p.2) ∂(relProdMeasure μ Y) = 0
    rw [← integral_condExp_mul_star_eq_integral_relProd Y hw_meas ⟨Cw, hCw⟩ hw_meas ⟨Cw, hCw⟩]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hw0] with x hx
    simp [hx]
  have h_mean := diagKoopman_pow_tendsto_zero_foelner h_erg hmp₂ hΨ hd hW0
  have h_inner_tend : Tendsto (fun N => ‖⟪VLp, avgOp (powHom (diagKoopman μ₂ hmp₂) d) (Ψ N)
      WLp⟫_ℂ‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := ‖VLp‖)).mul h_mean.norm)
      (fun _ => norm_nonneg _) (fun N => norm_inner_le_norm _ _)
  have h_eq : ∀ N, ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ x, ‖μ[fun y => v y * w ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ =
      (⟪VLp, avgOp (powHom (diagKoopman μ₂ hmp₂) d) (Ψ N) WLp⟫_ℂ).re := by
    intro N
    simp only [avgOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, powHom, diagKoopman]
    change _ = (⟪VLp, (((Ψ N).card : ℂ)⁻¹ •
      ∑ u ∈ Ψ N, (diagKoopmanOp μ₂ hmp₂ (u ^ d) WLp))⟫_ℂ).re
    rw [inner_smul_right, inner_sum]
    have h_card_re : (((((Ψ N).card : ℂ)⁻¹) *
        ∑ u ∈ Ψ N, ⟪VLp, diagKoopmanOp μ₂ hmp₂ (u ^ d) WLp⟫_ℂ)).re =
        ((Ψ N).card : ℝ)⁻¹ *
          ∑ u ∈ Ψ N, (⟪VLp, diagKoopmanOp μ₂ hmp₂ (u ^ d) WLp⟫_ℂ).re := by
      have h_inv_eq : (((Ψ N).card : ℂ)⁻¹) = (((((Ψ N).card : ℝ)⁻¹ : ℝ) : ℂ)) := by
        simp
      rw [h_inv_eq, Complex.re_ofReal_mul, Complex.re_sum]
    rw [h_card_re]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have h_fu_meas : Measurable (fun y => v y * w ((u ^ d)⁻¹ • y)) :=
      hv_meas.mul (hw_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
    have h_fu_bdd : ∃ C : ℝ, ∀ y, ‖v y * w ((u ^ d)⁻¹ • y)‖ ≤ C :=
      ⟨|Cv| * |Cw|, fun y => by
        rw [norm_mul]
        exact mul_le_mul ((hCv y).trans (le_abs_self Cv))
          ((hCw _).trans (le_abs_self Cw)) (norm_nonneg _) (abs_nonneg Cv)⟩
    rw [l2_norm_sq_condExp_eq_integral_relProd Y h_fu_meas h_fu_bdd]
    congr 1
    rw [L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    have h_op_ae := diagKoopmanOp_ae μ₂ hmp₂ (u ^ d) WLp
    have h_w_shift := (hmp₂ (u ^ d)⁻¹).quasiMeasurePreserving.ae hWLp_ae
    filter_upwards [hVLp_ae, h_op_ae, h_w_shift] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3]
    simp only [RCLike.inner_apply, V_conj, V, W, diagSmul, starRingEnd_apply, star_star, star_mul']
    ring
  simp_rw [h_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using h_inner_tend.neg) h_inner_tend
    (fun N => ?_) (fun N => Complex.re_le_norm _)
  linarith [(by simpa using Complex.re_le_norm (-⟪VLp, avgOp (powHom (diagKoopman μ₂ hmp₂) d) (Ψ N)
    WLp⟫_ℂ) : -(⟪VLp, avgOp (powHom (diagKoopman μ₂ hmp₂) d) (Ψ N) WLp⟫_ℂ).re ≤
    ‖⟪VLp, avgOp (powHom (diagKoopman μ₂ hmp₂) d) (Ψ N) WLp⟫_ℂ‖)]

lemma condExp_two_func_prod_tendsto_zero {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y))
    {Ψ : ℕ → Finset KAlg} (hΨ : IsFoelner Ψ) {d : ℤ} (hd : d ≠ 0)
    {v w : D → ℂ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C)
    (hw_meas : Measurable w) (hw_bdd : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C) :
    Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ x, ‖μ[fun y => v y * w ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] x -
        μ[v | Y.toMeasurableSpace] x *
          μ[w | Y.toMeasurableSpace] ((u ^ d)⁻¹ • x)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨Cv, hCv⟩ := hv_bdd
  obtain ⟨Cw, hCw⟩ := hw_bdd
  have hv_int : Integrable v μ :=
    Integrable.of_bound hv_meas.aestronglyMeasurable Cv (ae_of_all μ hCv)
  have hw_int : Integrable w μ :=
    Integrable.of_bound hw_meas.aestronglyMeasurable Cw (ae_of_all μ hCw)
  -- Truncate `μ[w | Y]` at `|Cw|` so it is everywhere bounded, agreeing a.e. with `μ[w | Y]`.
  have hcw_bdd := condExp_norm_le_of_bdd μ Y hw_meas hCw
  let cond_w : D → ℂ := fun x =>
    if ‖μ[w | Y.toMeasurableSpace] x‖ ≤ |Cw| then μ[w | Y.toMeasurableSpace] x else 0
  have hcw_meas_Y : StronglyMeasurable[Y.toMeasurableSpace] cond_w := by
    have hsm := stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ) (f := w)
    refine StronglyMeasurable.ite ?_ hsm stronglyMeasurable_const
    exact (hsm.norm.measurable) measurableSet_Iic
  have hcw_meas : Measurable cond_w := hcw_meas_Y.measurable.mono Y.le_ambient le_rfl
  have hcw_ae : cond_w =ᵐ[μ] μ[w | Y.toMeasurableSpace] := by
    filter_upwards [hcw_bdd] with x hx
    simp [cond_w, hx.trans (le_abs_self Cw)]
  let w₀ : D → ℂ := fun x => w x - cond_w x
  have hw₀_meas : Measurable w₀ := hw_meas.sub hcw_meas
  have hw₀_bdd : ∃ C : ℝ, ∀ x, ‖w₀ x‖ ≤ C := ⟨|Cw| + |Cw|, fun x => by
    have h1 : ‖cond_w x‖ ≤ |Cw| := by
      by_cases h : ‖μ[w | Y.toMeasurableSpace] x‖ ≤ |Cw| <;> simp [cond_w, h]
    exact (norm_sub_le _ _).trans (add_le_add ((hCw x).trans (le_abs_self Cw)) h1)⟩
  have hw₀_cond : μ[w₀ | Y.toMeasurableSpace] =ᵐ[μ] 0 := by
    have hcw_int : Integrable cond_w μ := integrable_condExp.congr hcw_ae.symm
    have hsub := condExp_sub (m := Y.toMeasurableSpace) hw_int hcw_int
    have h_cw_cond : μ[cond_w | Y.toMeasurableSpace] =ᵐ[μ] cond_w :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable Y.le_ambient hcw_meas_Y hcw_int)
    filter_upwards [hsub, h_cw_cond, hcw_ae] with x hx1 hx2 hx3
    rw [Pi.zero_apply]
    change μ[w - cond_w | Y.toMeasurableSpace] x = 0
    rw [hx1, Pi.sub_apply, hx2, hx3, sub_self]
  have h_tend := condExp_two_func_tendsto_zero Y hmp hmY_inv h_erg hΨ hd hv_meas ⟨Cv, hCv⟩
    hw₀_meas hw₀_bdd hw₀_cond
  refine h_tend.congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  refine integral_congr_ae ?_
  have h_split : (fun y => v y * w ((u ^ d)⁻¹ • y)) =
      (fun y => v y * w₀ ((u ^ d)⁻¹ • y) + v y * cond_w ((u ^ d)⁻¹ • y)) := by
    ext y; simp only [w₀]; ring
  have h_int1 : Integrable (fun y => v y * w₀ ((u ^ d)⁻¹ • y)) μ := by
    obtain ⟨C0, hC0⟩ := hw₀_bdd
    refine Integrable.of_bound
      (hv_meas.aestronglyMeasurable.mul
        (hw₀_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable).aestronglyMeasurable)
      (|Cv| * |C0|) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul ((hCv y).trans (le_abs_self Cv)) ((hC0 _).trans (le_abs_self C0))
      (norm_nonneg _) (abs_nonneg Cv)
  have h_int2 : Integrable (v * fun y => cond_w ((u ^ d)⁻¹ • y)) μ := by
    refine Integrable.of_bound
      (hv_meas.aestronglyMeasurable.mul
        (hcw_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable).aestronglyMeasurable)
      (|Cv| * |Cw|) (ae_of_all _ fun y => ?_)
    have h1 : ‖cond_w ((u ^ d)⁻¹ • y)‖ ≤ |Cw| := by
      by_cases h : ‖μ[w | Y.toMeasurableSpace] ((u ^ d)⁻¹ • y)‖ ≤ |Cw| <;> simp [cond_w, h]
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul ((hCv y).trans (le_abs_self Cv)) h1 (norm_nonneg _) (abs_nonneg Cv)
  have h_add := condExp_add (m := Y.toMeasurableSpace) h_int1 h_int2
  have h_cw_sm_Y : StronglyMeasurable[Y.toMeasurableSpace] (fun y => cond_w ((u ^ d)⁻¹ • y)) :=
    hcw_meas_Y.comp_measurable (hmY_inv (u ^ d)⁻¹)
  have h_cmul := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    h_cw_sm_Y.aestronglyMeasurable h_int2 hv_int
  have h_shift := (hmp (u ^ d)⁻¹).quasiMeasurePreserving.ae hcw_ae
  filter_upwards [h_add, h_cmul, h_shift] with x hx_add hx_mul hx_shift
  have hx_eq : μ[fun y => v y * w ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] x =
      μ[fun y => v y * w₀ ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] x +
        μ[v | Y.toMeasurableSpace] x * cond_w ((u ^ d)⁻¹ • x) := by
    have hx_mul' : μ[v * fun y => cond_w ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] x =
        μ[v | Y.toMeasurableSpace] x * cond_w ((u ^ d)⁻¹ • x) := hx_mul
    rw [h_split]
    change μ[(fun y => v y * w₀ ((u ^ d)⁻¹ • y)) +
        (v * fun y => cond_w ((u ^ d)⁻¹ • y)) | Y.toMeasurableSpace] x = _
    rw [hx_add, Pi.add_apply, hx_mul']
  rw [hx_eq, hx_shift]
  ring_nf

lemma relProdMeasure_map_fst {μ : Measure D} [IsProbabilityMeasure μ] (Y : SubSigma D) :
    (relProdMeasure μ Y).map Prod.fst = μ := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_fst hs]
  have hpre : (Prod.fst : D × D → D) ⁻¹' s = s ×ˢ Set.univ := by ext p; simp
  rw [hpre, relProdMeasure, Measure.compProd_apply (hs.prod MeasurableSet.univ)]
  have h_eq : (fun x =>
      ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
        ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x)
        (Prod.mk x ⁻¹' (s ×ˢ Set.univ))) = s.indicator (fun _ => (1 : ENNReal)) := by
    ext x
    by_cases hx : x ∈ s
    · have hmk : (Prod.mk x : D → D × D) ⁻¹' (s ×ˢ (Set.univ : Set D)) = Set.univ := by
        ext y; simp [hx]
      simp [hx, hmk, ProbabilityTheory.Kernel.comap_apply, measure_univ]
    · have hmk : (Prod.mk x : D → D × D) ⁻¹' (s ×ˢ (Set.univ : Set D)) = ∅ := by
        ext y; simp [hx]
      simp [hx, hmk]
  rw [h_eq, lintegral_indicator hs]
  simp

lemma relProdMeasure_map_snd {μ : Measure D} [IsProbabilityMeasure μ] (Y : SubSigma D) :
    (relProdMeasure μ Y).map Prod.snd = μ := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_snd hs]
  have hpre : (Prod.snd : D × D → D) ⁻¹' s = Set.univ ×ˢ s := by ext p; simp
  rw [hpre]
  have h_toReal : (relProdMeasure μ Y (Set.univ ×ˢ s)).toReal = (μ s).toReal := by
    rw [relProdMeasure, Measure.compProd_apply (MeasurableSet.univ.prod hs)]
    have h_bdd : ∀ x,
        ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
          ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x)
          (Prod.mk x ⁻¹' (Set.univ ×ˢ s)) < ⊤ := fun _ => measure_lt_top _ _
    have h_ae_meas : AEMeasurable (fun x =>
        ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
          ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x)
          (Prod.mk x ⁻¹' (Set.univ ×ˢ s))) μ := by
      have h_eq : (fun x =>
          ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
            ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x)
            (Prod.mk x ⁻¹' (Set.univ ×ˢ s))) =
          fun x => ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
            ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x) s := by
        ext x
        have hmk : (Prod.mk x : D → D × D) ⁻¹' ((Set.univ : Set D) ×ˢ s) = s := by ext y; simp
        rw [hmk]
      rw [h_eq]
      exact (Kernel.measurable_coe _ hs).aemeasurable
    rw [← integral_toReal h_ae_meas (ae_of_all μ h_bdd)]
    have hs_int : Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hs
    have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient hs_int
    have h_congr : (fun x =>
        (((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
          ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x)
          (Prod.mk x ⁻¹' (Set.univ ×ˢ s))).toReal) =ᵐ[μ]
        μ[s.indicator fun _ => (1 : ℝ) | Y.toMeasurableSpace] := by
      filter_upwards [hcond] with x hx
      have hmk : Prod.mk x ⁻¹' (Set.univ ×ˢ s) = s := by ext y; simp
      rw [hmk, ProbabilityTheory.Kernel.comap_apply, id_eq, hx, integral_indicator hs]
      simp [Measure.real_def]
    rw [integral_congr_ae h_congr, integral_condExp Y.le_ambient, integral_indicator hs]
    simp [Measure.real_def]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_toReal

lemma condExp_relProd_tensor {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D) {a₁ a₂ : D → ℂ}
    (ha₁_meas : Measurable a₁) (ha₁_bdd : ∃ C : ℝ, ∀ d, ‖a₁ d‖ ≤ C)
    (ha₂_meas : Measurable a₂) (ha₂_bdd : ∃ C : ℝ, ∀ d, ‖a₂ d‖ ≤ C) :
    (relProdMeasure μ Y)[fun p : D × D => a₁ p.1 * a₂ p.2 |
      Y.toMeasurableSpace.prod Y.toMeasurableSpace] =ᵐ[relProdMeasure μ Y]
      fun p : D × D => μ[a₁ | Y.toMeasurableSpace] p.1 * μ[a₂ | Y.toMeasurableSpace] p.2 := by
  let μ₂ := relProdMeasure μ Y
  let Y₂ : SubSigma (D × D) :=
    ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
      sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
        (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
  obtain ⟨C₁, hC₁⟩ := ha₁_bdd
  obtain ⟨C₂, hC₂⟩ := ha₂_bdd
  have ha₁_int : Integrable a₁ μ :=
    Integrable.of_bound ha₁_meas.aestronglyMeasurable C₁ (ae_of_all μ hC₁)
  have ha₂_int : Integrable a₂ μ :=
    Integrable.of_bound ha₂_meas.aestronglyMeasurable C₂ (ae_of_all μ hC₂)
  have hprod_meas : Measurable (fun p : D × D => a₁ p.1 * a₂ p.2) :=
    (ha₁_meas.comp measurable_fst).mul (ha₂_meas.comp measurable_snd)
  have hprod_int : Integrable (fun p : D × D => a₁ p.1 * a₂ p.2) μ₂ := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (|C₁| * |C₂|) (ae_of_all _ fun p =>
      ?_)
    rw [norm_mul]
    exact mul_le_mul ((hC₁ p.1).trans (le_abs_self C₁)) ((hC₂ p.2).trans (le_abs_self C₂))
      (norm_nonneg _) (abs_nonneg C₁)
  let g : D × D → ℂ := fun p => μ[a₁ | Y.toMeasurableSpace] p.1 * μ[a₂ | Y.toMeasurableSpace] p.2
  have hg_sm_Y₂ : StronglyMeasurable[Y₂.toMeasurableSpace] g :=
    ((stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ)
      (f := a₁)).comp_measurable (@measurable_fst D D Y.toMeasurableSpace Y.toMeasurableSpace)).mul
      ((stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ)
        (f := a₂)).comp_measurable (@measurable_snd D D Y.toMeasurableSpace Y.toMeasurableSpace))
  have hg_bdd : ∀ᵐ p ∂μ₂, ‖g p‖ ≤ |C₁| * |C₂| := by
    have h1 := (MeasurePreserving.quasiMeasurePreserving
      ⟨measurable_fst, relProdMeasure_map_fst Y⟩).ae (condExp_norm_le_of_bdd μ Y ha₁_meas hC₁)
    have h2 := (MeasurePreserving.quasiMeasurePreserving
      ⟨measurable_snd, relProdMeasure_map_snd Y⟩).ae (condExp_norm_le_of_bdd μ Y ha₂_meas hC₂)
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [g, norm_mul]
    exact mul_le_mul (hp1.trans (le_abs_self C₁)) (hp2.trans (le_abs_self C₂))
      (norm_nonneg _) (abs_nonneg C₁)
  have hg_int : Integrable g μ₂ :=
    Integrable.of_bound (hg_sm_Y₂.mono Y₂.le_ambient).aestronglyMeasurable (|C₁| * |C₂|) hg_bdd
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq Y₂.le_ambient hprod_int
    (fun s _ _ => hg_int.integrableOn) ?_ (hg_sm_Y₂.aestronglyMeasurable)
  intro s hs _
  have h_rect : ∀ (A B : Set D), MeasurableSet[Y.toMeasurableSpace] A →
      MeasurableSet[Y.toMeasurableSpace] B →
      ∫ p in A ×ˢ B, g p ∂μ₂ = ∫ p in A ×ˢ B, a₁ p.1 * a₂ p.2 ∂μ₂ := by
    intro A B hA hB
    have hA₀ : MeasurableSet A := Y.le_ambient _ hA
    have hB₀ : MeasurableSet B := Y.le_ambient _ hB
    have hAB₀ : MeasurableSet (A ×ˢ B) := hA₀.prod hB₀
    rw [← integral_indicator hAB₀, ← integral_indicator hAB₀]
    have h_lhs : ∫ p, (A ×ˢ B).indicator g p ∂μ₂ =
        ∫ x, A.indicator (μ[a₁ | Y.toMeasurableSpace]) x *
          B.indicator (μ[a₂ | Y.toMeasurableSpace]) x ∂μ := by
      have h_int_ind : Integrable ((A ×ˢ B).indicator g) μ₂ := hg_int.indicator hAB₀
      rw [show μ₂ = relProdMeasure μ Y from rfl, relProdMeasure,
        Measure.integral_compProd h_int_ind]
      have h_B_int : Integrable (B.indicator (μ[a₂ | Y.toMeasurableSpace])) μ :=
        integrable_condExp.indicator hB₀
      have h_B_sm : StronglyMeasurable[Y.toMeasurableSpace]
          (B.indicator (μ[a₂ | Y.toMeasurableSpace])) :=
        (stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).indicator hB
      have h_B_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient h_B_int
      have h_B_self : μ[B.indicator (μ[a₂ | Y.toMeasurableSpace]) | Y.toMeasurableSpace] =ᵐ[μ]
          B.indicator (μ[a₂ | Y.toMeasurableSpace]) :=
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable Y.le_ambient h_B_sm h_B_int)
      refine integral_congr_ae ?_
      filter_upwards [h_B_cond, h_B_self] with x hx1 hx2
      simp only [ProbabilityTheory.Kernel.comap_apply, id_eq]
      by_cases hxA : x ∈ A
      · have h_ind_eq : (fun y => (A ×ˢ B).indicator g (x, y)) =
            fun y => μ[a₁ |
              Y.toMeasurableSpace] x * B.indicator (μ[a₂ | Y.toMeasurableSpace]) y := by
          ext y
          by_cases hyB : y ∈ B <;> simp [g, hxA, hyB]
        rw [h_ind_eq, integral_const_mul, ← hx1, hx2]
        simp [hxA]
      · have h_ind_eq : (fun y => (A ×ˢ B).indicator g (x, y)) = 0 := by
          ext y; simp [hxA]
        rw [h_ind_eq]
        simp [hxA]
    have h_rhs : ∫ p, (A ×ˢ B).indicator (fun p : D × D => a₁ p.1 * a₂ p.2) p ∂μ₂ =
        ∫ x, A.indicator (μ[a₁ | Y.toMeasurableSpace]) x *
          B.indicator (μ[a₂ | Y.toMeasurableSpace]) x ∂μ := by
      have h_int_ind : Integrable ((A ×ˢ B).indicator (fun p : D × D => a₁ p.1 * a₂ p.2)) μ₂ :=
        hprod_int.indicator hAB₀
      rw [show μ₂ = relProdMeasure μ Y from rfl, relProdMeasure,
        Measure.integral_compProd h_int_ind]
      have h_Ba₂_int : Integrable (B.indicator a₂) μ := ha₂_int.indicator hB₀
      have h_Ba₂_cond :=
        ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le_ambient h_Ba₂_int
      have h_Ba₂_ind := condExp_indicator (m := Y.toMeasurableSpace) ha₂_int hB
      have h_step1 : ∫ x, (∫ y, (A ×ˢ B).indicator (fun p : D × D => a₁ p.1 * a₂ p.2) (x, y) ∂
          ((ProbabilityTheory.condExpKernel μ Y.toMeasurableSpace).comap id
            ((@measurable_id D Y.toMeasurableSpace).mono Y.le_ambient le_rfl) x)) ∂μ =
          ∫ x, (A.indicator a₁) x * B.indicator (μ[a₂ | Y.toMeasurableSpace]) x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h_Ba₂_cond, h_Ba₂_ind] with x hx1 hx2
        simp only [ProbabilityTheory.Kernel.comap_apply, id_eq]
        by_cases hxA : x ∈ A
        · have h_ind_eq : (fun y => (A ×ˢ B).indicator (fun p : D × D => a₁ p.1 * a₂ p.2) (x, y)) =
              fun y => a₁ x * B.indicator a₂ y := by
            ext y
            by_cases hyB : y ∈ B <;> simp [hxA, hyB]
          rw [h_ind_eq, integral_const_mul, ← hx1, hx2]
          simp [hxA]
        · have h_ind_eq : (fun y => (A ×ˢ B).indicator (fun p : D × D => a₁ p.1 * a₂ p.2) (x, y)) =
              0 := by
            ext y; simp [hxA]
          rw [h_ind_eq]
          simp [hxA]
      rw [h_step1]
      have h_B_sm : StronglyMeasurable[Y.toMeasurableSpace]
          (B.indicator (μ[a₂ | Y.toMeasurableSpace])) :=
        (stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).indicator hB
      have h_Aa₁_int : Integrable (A.indicator a₁) μ := ha₁_int.indicator hA₀
      have h_prod_x_int : Integrable (A.indicator a₁ * B.indicator (μ[a₂ |
          Y.toMeasurableSpace])) μ := by
        have h2_bdd := condExp_norm_le_of_bdd μ Y ha₂_meas hC₂
        refine Integrable.of_bound
          (h_Aa₁_int.aestronglyMeasurable.mul
            (h_B_sm.mono Y.le_ambient).aestronglyMeasurable) (|C₁| * |C₂|) ?_
        filter_upwards [h2_bdd] with x hx
        rw [Pi.mul_apply, norm_mul]
        have h1x : ‖A.indicator a₁ x‖ ≤ |C₁| := by
          by_cases h : x ∈ A <;> simp [h, (hC₁ x).trans (le_abs_self C₁)]
        have h2x : ‖B.indicator (μ[a₂ | Y.toMeasurableSpace]) x‖ ≤ |C₂| := by
          by_cases h : x ∈ B <;> simp [h, hx.trans (le_abs_self C₂)]
        exact mul_le_mul h1x h2x (norm_nonneg _) (abs_nonneg C₁)
      have h_cmul := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
        h_B_sm.aestronglyMeasurable h_prod_x_int h_Aa₁_int
      have h_Aa₁_ind := condExp_indicator (m := Y.toMeasurableSpace) ha₁_int hA
      calc ∫ x, (A.indicator a₁) x * B.indicator (μ[a₂ | Y.toMeasurableSpace]) x ∂μ
          = ∫ x, μ[A.indicator a₁ * B.indicator (μ[a₂ | Y.toMeasurableSpace]) |
              Y.toMeasurableSpace] x ∂μ := (integral_condExp Y.le_ambient).symm
        _ = ∫ x, (μ[A.indicator a₁ | Y.toMeasurableSpace]) x *
              B.indicator (μ[a₂ | Y.toMeasurableSpace]) x ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [h_cmul] with x hx
            exact hx
        _ = ∫ x, A.indicator (μ[a₁ | Y.toMeasurableSpace]) x *
              B.indicator (μ[a₂ | Y.toMeasurableSpace]) x ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [h_Aa₁_ind] with x hx
            rw [hx]
    rw [h_lhs, h_rhs]
  induction s, hs using MeasurableSpace.induction_on_inter
      (@generateFrom_prod D D Y.toMeasurableSpace Y.toMeasurableSpace).symm
      (@isPiSystem_prod D D Y.toMeasurableSpace Y.toMeasurableSpace) with
  | empty => simp
  | basic t ht =>
    rcases ht with ⟨A, hA, B, hB, rfl⟩
    exact h_rect A B hA hB
  | compl t ht ih =>
    have ht₀ : MeasurableSet t := Y₂.le_ambient _ ht
    have h_univ := h_rect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    rw [Set.univ_prod_univ] at h_univ
    have h1 := integral_add_compl ht₀ hg_int
    have h2 := integral_add_compl ht₀ hprod_int
    rw [setIntegral_univ, setIntegral_univ] at h_univ
    have iht := ih (measure_lt_top _ _)
    calc ∫ x in tᶜ, g x ∂μ₂
        = ∫ x, g x ∂μ₂ - ∫ x in t, g x ∂μ₂ := eq_sub_of_add_eq' h1
      _ = ∫ x, a₁ x.1 * a₂ x.2 ∂μ₂ - ∫ x in t, a₁ x.1 * a₂ x.2 ∂μ₂ := by rw [h_univ, iht]
      _ = ∫ x in tᶜ, a₁ x.1 * a₂ x.2 ∂μ₂ := (eq_sub_of_add_eq' h2).symm
  | iUnion f hf_disj hf_meas ih =>
    rw [integral_iUnion (fun n => Y₂.le_ambient _ (hf_meas n)) hf_disj hg_int.integrableOn,
      integral_iUnion (fun n => Y₂.le_ambient _ (hf_meas n)) hf_disj hprod_int.integrableOn]
    exact tsum_congr (fun n => ih n (measure_lt_top _ _))

private lemma list_sum_mul_eq (l₁ l₂ : List (C(D, ℂ) × C(D, ℂ))) (p : D × D) :
    (l₁.map fun ab => ab.1 p.1 * ab.2 p.2).sum *
      (l₂.map fun ab => ab.1 p.1 * ab.2 p.2).sum =
      ((l₁.flatMap fun ab₁ => l₂.map fun ab₂ => (ab₁.1 * ab₂.1, ab₁.2 * ab₂.2)).map
        fun ab => ab.1 p.1 * ab.2 p.2).sum := by
  induction l₁ with
  | nil => simp
  | cons ab₁ tl₁ ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, add_mul, ih]
    congr 1
    clear ih
    induction l₂ with
    | nil => simp
    | cons ab₂ tl₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add, ContinuousMap.mul_apply]
      rw [← ih₂]
      ring

private lemma list_sum_star_eq (l : List (C(D, ℂ) × C(D, ℂ))) (p : D × D) :
    star (l.map fun ab => ab.1 p.1 * ab.2 p.2).sum =
      ((l.map fun ab => (star ab.1, star ab.2)).map fun ab => ab.1 p.1 * ab.2 p.2).sum := by
  induction l with
  | nil => simp
  | cons ab tl ih =>
    simp only [List.map_cons, List.sum_cons, star_add, star_mul', ContinuousMap.star_apply, ih]

noncomputable def prodStarSubalgebra : StarSubalgebra ℂ C(D × D, ℂ) where
  carrier := {f : C(D × D, ℂ) |
    ∃ l : List (C(D, ℂ) × C(D, ℂ)), ∀ p : D × D, f p = (l.map fun ab => ab.1 p.1 * ab.2 p.2).sum}
  zero_mem' := ⟨[], by simp⟩
  one_mem' := ⟨[(1, 1)], by simp⟩
  add_mem' := by
    rintro _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
    refine ⟨l₁ ++ l₂, fun p => ?_⟩
    simp [hl₁ p, hl₂ p]
  mul_mem' := by
    rintro _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
    refine ⟨l₁.flatMap (fun ab₁ => l₂.map (fun ab₂ => (ab₁.1 * ab₂.1, ab₁.2 * ab₂.2))),
      fun p => ?_⟩
    simp only [ContinuousMap.mul_apply, hl₁ p, hl₂ p]
    exact list_sum_mul_eq l₁ l₂ p
  algebraMap_mem' c := by
    refine ⟨[(ContinuousMap.const D c, 1)], fun p => by simp⟩
  star_mem' := by
    rintro _ ⟨l, hl⟩
    refine ⟨l.map (fun ab => (star ab.1, star ab.2)), fun p => ?_⟩
    simp only [ContinuousMap.star_apply, hl p]
    exact list_sum_star_eq l p

lemma prodStarSubalgebra_topologicalClosure_eq_top :
    prodStarSubalgebra.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    prodStarSubalgebra fun p q hpq => ?_
  by_cases h1 : p.1 ≠ q.1
  · obtain ⟨_, ⟨a, ha, rfl⟩, hapq⟩ := psiStarSubalgebra_separatesPoints h1
    refine ⟨fun r => a r.1,
      ⟨⟨fun r => a r.1, a.continuous.comp continuous_fst⟩, ⟨[(a, 1)], fun r => by simp⟩, rfl⟩,
      hapq⟩
  · have h2 : p.2 ≠ q.2 := by
      intro h2; apply hpq; exact Prod.ext (not_not.mp h1) h2
    obtain ⟨_, ⟨b, hb, rfl⟩, hbpq⟩ := psiStarSubalgebra_separatesPoints h2
    refine ⟨fun r => b r.2,
      ⟨⟨fun r => b r.2, b.continuous.comp continuous_snd⟩, ⟨[(1, b)], fun r => by simp⟩, rfl⟩,
      hbpq⟩

private lemma lp_norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (F : Lp ℂ 2 ν) :
    ‖F‖ ^ 2 = ∫ x, ‖(F : α → ℂ) x‖ ^ 2 ∂ν := by
  have h1 : ((‖F‖ ^ 2 : ℝ) : ℂ) = ⟪F, F⟫_ℂ := by
    push_cast
    exact (inner_self_eq_norm_sq_to_K F).symm
  rw [L2.inner_def (𝕜 := ℂ)] at h1
  have h_ae : (fun x => ⟪(F : α → ℂ) x, (F : α → ℂ) x⟫_ℂ) =ᵐ[ν]
      fun x => ((‖(F : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    refine ae_of_all ν fun x => ?_
    dsimp only
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_congr_ae h_ae] at h1
  have h_ofReal : ∫ x, ((‖(F : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂ν =
      ((∫ x, ‖(F : α → ℂ) x‖ ^ 2 ∂ν : ℝ) : ℂ) := integral_ofReal
  rw [h_ofReal] at h1
  exact Complex.ofReal_inj.mp h1

private lemma condExp_l2_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] (Y : SubSigma α) {F : α → ℂ} (hF_meas : Measurable F)
    (hF_bdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) :
    ∫ x, ‖ν[F | Y.toMeasurableSpace] x‖ ^ 2 ∂ν ≤ ∫ x, ‖F x‖ ^ 2 ∂ν := by
  obtain ⟨C, hC⟩ := hF_bdd
  have hF_mem : MemLp F 2 ν := MemLp.of_bound hF_meas.aestronglyMeasurable C (ae_of_all ν hC)
  have h_elp : eLpNorm (ν[F | Y.toMeasurableSpace]) 2 ν ≤ eLpNorm F 2 ν :=
    eLpNorm_condExp_le_eLpNorm F (by norm_num : (1 : ENNReal) ≤ 2)
  have hCF_mem' : MemLp (ν[F | Y.toMeasurableSpace]) 2 ν :=
    lt_of_le_of_lt h_elp hF_mem.eLpNorm_lt_top
  have hF_lp_norm : ‖hF_mem.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂ν := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hF_mem] with x hx; rw [hx])
  have hCF_lp_norm : ‖hCF_mem'.toLp (ν[F | Y.toMeasurableSpace])‖ ^ 2 =
      ∫ x, ‖ν[F | Y.toMeasurableSpace] x‖ ^ 2 ∂ν := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hCF_mem'] with x hx; rw [hx])
  rw [← hCF_lp_norm, ← hF_lp_norm]
  have h_le : ‖hCF_mem'.toLp (ν[F | Y.toMeasurableSpace])‖ ≤ ‖hF_mem.toLp F‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hF_mem.eLpNorm_ne_top h_elp
  exact pow_le_pow_left₀ (norm_nonneg _) h_le 2

private lemma memLp_dense_prodStarSubalgebra {μ₂ : Measure (D × D)} [IsProbabilityMeasure μ₂]
    {F : D × D → ℂ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, ‖F p‖ ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : List (C(D, ℂ) × C(D, ℂ)),
      ∫ p, ‖F p - (l.map fun ab => ab.1 p.1 * ab.2 p.2).sum‖ ^ 2 ∂μ₂ < δ ^ 2 := by
  obtain ⟨C, hC⟩ := hF_bdd
  have hF_mem : MemLp F 2 μ₂ := MemLp.of_bound hF_meas.aestronglyMeasurable C (ae_of_all μ₂ hC)
  let FLp : Lp ℂ 2 μ₂ := hF_mem.toLp F
  have h_bcf_dense := Lp.boundedContinuousFunction_dense ℂ μ₂ (p := 2) (by norm_num)
  rw [Metric.dense_iff] at h_bcf_dense
  obtain ⟨g_lp, hg_dist, hg_mem⟩ := h_bcf_dense FLp (δ / 2) (half_pos hδ)
  obtain ⟨g_bcf, hg_bcf⟩ := hg_mem
  let g : C(D × D, ℂ) := g_bcf.toContinuousMap
  have hg_eq : g_lp = ContinuousMap.toLp 2 μ₂ ℂ g := Subtype.ext hg_bcf.symm
  have h_mem_clos : g ∈ prodStarSubalgebra.topologicalClosure := by
    rw [prodStarSubalgebra_topologicalClosure_eq_top]; trivial
  change g ∈ closure (prodStarSubalgebra : Set C(D × D, ℂ)) at h_mem_clos
  obtain ⟨f, hf_mem, hfg_dist⟩ := Metric.mem_closure_iff.mp h_mem_clos (δ / 2) (half_pos hδ)
  obtain ⟨l, hl⟩ := hf_mem
  refine ⟨l, ?_⟩
  have hf_lp_dist : ‖ContinuousMap.toLp 2 μ₂ ℂ g - ContinuousMap.toLp 2 μ₂ ℂ f‖ < δ / 2 := by
    have h_le : ‖ContinuousMap.toLp 2 μ₂ ℂ g - ContinuousMap.toLp 2 μ₂ ℂ f‖ ≤ dist g f := by
      have hsq : ‖ContinuousMap.toLp 2 μ₂ ℂ g - ContinuousMap.toLp 2 μ₂ ℂ f‖ ^ 2 ≤
          dist g f ^ 2 := by
        rw [lp_norm_sq_eq_integral_norm_sq]
        have h_ae : (fun p => ‖((ContinuousMap.toLp 2 μ₂ ℂ g - ContinuousMap.toLp 2 μ₂ ℂ f :
            Lp ℂ 2 μ₂) : D × D → ℂ) p‖ ^ 2) =ᵐ[μ₂] fun p => ‖g p - f p‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ₂ ℂ g)
            (ContinuousMap.toLp 2 μ₂ ℂ f),
            (ContinuousMap.coeFn_toLp μ₂ g :
              (ContinuousMap.toLp 2 μ₂ ℂ g : D × D → ℂ) =ᵐ[μ₂] g),
            (ContinuousMap.coeFn_toLp μ₂ f :
              (ContinuousMap.toLp 2 μ₂ ℂ f : D × D → ℂ) =ᵐ[μ₂] f)] with p hp1 hp2 hp3
          rw [hp1, Pi.sub_apply, hp2, hp3]
        rw [integral_congr_ae h_ae]
        have h_le_int : ∫ p, ‖g p - f p‖ ^ 2 ∂μ₂ ≤ ∫ _ : D × D, dist g f ^ 2 ∂μ₂ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
            (ae_of_all _ fun p => ?_)
          rw [dist_eq_norm]
          exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (g - f) p) 2
        refine h_le_int.trans_eq ?_
        simp [Measure.real_def]
      nlinarith [norm_nonneg (ContinuousMap.toLp 2 μ₂ ℂ g - ContinuousMap.toLp 2 μ₂ ℂ f),
        dist_nonneg (x := g) (y := f)]
    exact h_le.trans_lt hfg_dist
  have h_tot : ‖FLp - ContinuousMap.toLp 2 μ₂ ℂ f‖ < δ := by
    calc ‖FLp - ContinuousMap.toLp 2 μ₂ ℂ f‖
        ≤ ‖FLp - g_lp‖ + ‖g_lp - ContinuousMap.toLp 2 μ₂ ℂ f‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = dist g_lp FLp + ‖ContinuousMap.toLp 2 μ₂ ℂ g - ContinuousMap.toLp 2 μ₂ ℂ f‖ := by
          rw [hg_eq, dist_comm, dist_eq_norm]
      _ < δ / 2 + δ / 2 := add_lt_add hg_dist hf_lp_dist
      _ = δ := add_halves δ
  have h_norm_sq : ∫ p, ‖F p - (l.map fun ab => ab.1 p.1 * ab.2 p.2).sum‖ ^ 2 ∂μ₂ =
      ‖FLp - ContinuousMap.toLp 2 μ₂ ℂ f‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub FLp (ContinuousMap.toLp 2 μ₂ ℂ f),
      MemLp.coeFn_toLp hF_mem,
      (ContinuousMap.coeFn_toLp μ₂ f :
        (ContinuousMap.toLp 2 μ₂ ℂ f : D × D → ℂ) =ᵐ[μ₂] f)] with p hp1 hp2 hp3
    rw [hp1, Pi.sub_apply, hp2, hp3, hl p]
  rw [h_norm_sq]
  exact sq_lt_sq' (by linarith [norm_nonneg (FLp - ContinuousMap.toLp 2 μ₂ ℂ f)]) h_tot

private lemma condExp_relProd_tensor_two_func_tendsto_zero {μ : Measure D}
    [IsProbabilityMeasure μ] (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y))
    {Ψ : ℕ → Finset KAlg} (hΨ : IsFoelner Ψ) {d : ℤ} (hd : d ≠ 0)
    {a b c d' : D → ℂ}
    (ha_meas : Measurable a) (ha_bdd : ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C)
    (hb_meas : Measurable b) (hb_bdd : ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C)
    (hc_meas : Measurable c) (hc_bdd : ∃ C : ℝ, ∀ x, ‖c x‖ ≤ C)
    (hd_meas : Measurable d') (hd_bdd : ∃ C : ℝ, ∀ x, ‖d' x‖ ≤ C)
    (h_zero : μ[c | Y.toMeasurableSpace] =ᵐ[μ] 0 ∨ μ[d' | Y.toMeasurableSpace] =ᵐ[μ] 0) :
    Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ p, ‖(relProdMeasure μ Y)[
        fun q => (a q.1 * b q.2) * (c ((u ^ d)⁻¹ • q.1) * d' ((u ^ d)⁻¹ • q.2)) |
        Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂(relProdMeasure μ Y))
      atTop (𝓝 0) := by
  let μ₂ := relProdMeasure μ Y
  obtain ⟨Ca, hCa⟩ := ha_bdd
  obtain ⟨Cb, hCb⟩ := hb_bdd
  obtain ⟨Cc, hCc⟩ := hc_bdd
  obtain ⟨Cd, hCd⟩ := hd_bdd
  have h_le_point : ∀ u : KAlg,
      ∫ p, ‖μ₂[fun q => (a q.1 * b q.2) * (c ((u ^ d)⁻¹ • q.1) * d' ((u ^ d)⁻¹ • q.2)) |
        Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
      ∫ p, ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) | Y.toMeasurableSpace] p.1 *
        μ[fun y => b y * d' ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] p.2‖ ^ 2 ∂μ₂ := by
    intro u
    have ha₁_meas : Measurable (fun x => a x * c ((u ^ d)⁻¹ • x)) :=
      ha_meas.mul (hc_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
    have ha₁_bdd : ∃ C : ℝ, ∀ x, ‖a x * c ((u ^ d)⁻¹ • x)‖ ≤ C :=
      ⟨|Ca| * |Cc|, fun x => by
        rw [norm_mul]
        exact mul_le_mul ((hCa x).trans (le_abs_self Ca)) ((hCc _).trans (le_abs_self Cc))
          (norm_nonneg _) (abs_nonneg Ca)⟩
    have ha₂_meas : Measurable (fun y => b y * d' ((u ^ d)⁻¹ • y)) :=
      hb_meas.mul (hd_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
    have ha₂_bdd : ∃ C : ℝ, ∀ y, ‖b y * d' ((u ^ d)⁻¹ • y)‖ ≤ C :=
      ⟨|Cb| * |Cd|, fun y => by
        rw [norm_mul]
        exact mul_le_mul ((hCb y).trans (le_abs_self Cb)) ((hCd _).trans (le_abs_self Cd))
          (norm_nonneg _) (abs_nonneg Cb)⟩
    have h_ten := condExp_relProd_tensor (μ := μ) Y ha₁_meas ha₁_bdd ha₂_meas ha₂_bdd
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [h_ten] with p hp
    have h_eq_fun : (fun q : D × D => (a q.1 * b q.2) *
        (c ((u ^ d)⁻¹ • q.1) * d' ((u ^ d)⁻¹ • q.2))) =
        fun q => (a q.1 * c ((u ^ d)⁻¹ • q.1)) * (b q.2 * d' ((u ^ d)⁻¹ • q.2)) := by
      ext q; ring
    rw [h_eq_fun, hp]
  rcases h_zero with hc0 | hd0
  · have h_bound : ∀ u : KAlg,
        ∫ p, ‖μ₂[fun q => (a q.1 * b q.2) * (c ((u ^ d)⁻¹ • q.1) * d' ((u ^ d)⁻¹ • q.2)) |
          Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        (|Cb| * |Cd|) ^ 2 *
          ∫ x, ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ := by
      intro u
      refine (h_le_point u).trans ?_
      have h_snd_bdd : ∀ᵐ p ∂μ₂,
          ‖μ[fun y => b y * d' ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] p.2‖ ≤ |Cb| * |Cd| := by
        have h2_meas : Measurable (fun y => b y * d' ((u ^ d)⁻¹ • y)) :=
          hb_meas.mul (hd_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
        have h2 := condExp_norm_le_of_bdd μ Y h2_meas (C := |Cb| * |Cd|) (fun y => by
          rw [norm_mul]
          exact mul_le_mul ((hCb y).trans (le_abs_self Cb)) ((hCd _).trans (le_abs_self Cd))
            (norm_nonneg _) (abs_nonneg Cb))
        exact (MeasurePreserving.quasiMeasurePreserving
          ⟨measurable_snd, relProdMeasure_map_snd Y⟩).ae h2
      have h_fst_int : Integrable (fun x =>
          ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) | Y.toMeasurableSpace] x‖ ^ 2) μ := by
        have h1_meas : Measurable (fun x => a x * c ((u ^ d)⁻¹ • x)) :=
          ha_meas.mul (hc_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
        have h1_bdd := condExp_norm_le_of_bdd μ Y h1_meas (C := |Ca| * |Cc|) (fun x => by
          rw [norm_mul]
          exact mul_le_mul ((hCa x).trans (le_abs_self Ca)) ((hCc _).trans (le_abs_self Cc))
            (norm_nonneg _) (abs_nonneg Ca))
        refine Integrable.of_bound
          ((((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
            Y.le_ambient).aestronglyMeasurable.norm).pow 2) ((|Ca| * |Cc|) ^ 2) ?_
        filter_upwards [h1_bdd] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      have h_int_fst : ∫ p, ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) |
          Y.toMeasurableSpace] p.1‖ ^ 2 ∂μ₂ =
          ∫ x, ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ := by
        have h_aesm : AEStronglyMeasurable
            (fun x => ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) | Y.toMeasurableSpace] x‖ ^ 2)
            (Measure.map Prod.fst μ₂) := by
          rw [relProdMeasure_map_fst]
          exact h_fst_int.aestronglyMeasurable
        rw [← integral_map measurable_fst.aemeasurable h_aesm, relProdMeasure_map_fst]
      rw [← h_int_fst, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (Integrable.const_mul ?_ _) ?_
      · exact (MeasurePreserving.integrable_comp_of_integrable
          ⟨measurable_fst, relProdMeasure_map_fst Y⟩ h_fst_int)
      · filter_upwards [h_snd_bdd] with p hp
        rw [norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _)
    have h_tend := condExp_two_func_tendsto_zero Y hmp hmY_inv h_erg hΨ hd ha_meas ⟨Ca, hCa⟩
      hc_meas ⟨Cc, hCc⟩ hc0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h_tend.const_mul ((|Cb| * |Cd|) ^ 2))
      (fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun u _ =>
        integral_nonneg fun _ => sq_nonneg _))
      (fun N => ?_)
    rw [mul_left_comm ((|Cb| * |Cd|) ^ 2) ((Ψ N).card : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => h_bound u
  · have h_bound : ∀ u : KAlg,
        ∫ p, ‖μ₂[fun q => (a q.1 * b q.2) * (c ((u ^ d)⁻¹ • q.1) * d' ((u ^ d)⁻¹ • q.2)) |
          Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        (|Ca| * |Cc|) ^ 2 *
          ∫ y, ‖μ[fun y => b y * d' ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] y‖ ^ 2 ∂μ := by
      intro u
      refine (h_le_point u).trans ?_
      have h_fst_bdd : ∀ᵐ p ∂μ₂,
          ‖μ[fun x => a x * c ((u ^ d)⁻¹ • x) | Y.toMeasurableSpace] p.1‖ ≤ |Ca| * |Cc| := by
        have h1_meas : Measurable (fun x => a x * c ((u ^ d)⁻¹ • x)) :=
          ha_meas.mul (hc_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
        have h1 := condExp_norm_le_of_bdd μ Y h1_meas (C := |Ca| * |Cc|) (fun x => by
          rw [norm_mul]
          exact mul_le_mul ((hCa x).trans (le_abs_self Ca)) ((hCc _).trans (le_abs_self Cc))
            (norm_nonneg _) (abs_nonneg Ca))
        exact (MeasurePreserving.quasiMeasurePreserving
          ⟨measurable_fst, relProdMeasure_map_fst Y⟩).ae h1
      have h_snd_int : Integrable (fun y =>
          ‖μ[fun y => b y * d' ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] y‖ ^ 2) μ := by
        have h2_meas : Measurable (fun y => b y * d' ((u ^ d)⁻¹ • y)) :=
          hb_meas.mul (hd_meas.comp (continuous_smul_D (u ^ d)⁻¹).measurable)
        have h2_bdd := condExp_norm_le_of_bdd μ Y h2_meas (C := |Cb| * |Cd|) (fun y => by
          rw [norm_mul]
          exact mul_le_mul ((hCb y).trans (le_abs_self Cb)) ((hCd _).trans (le_abs_self Cd))
            (norm_nonneg _) (abs_nonneg Cb))
        refine Integrable.of_bound
          ((((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
            Y.le_ambient).aestronglyMeasurable.norm).pow 2) ((|Cb| * |Cd|) ^ 2) ?_
        filter_upwards [h2_bdd] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hy 2
      have h_int_snd : ∫ p, ‖μ[fun y => b y * d' ((u ^ d)⁻¹ • y) |
          Y.toMeasurableSpace] p.2‖ ^ 2 ∂μ₂ =
          ∫ y, ‖μ[fun y => b y * d' ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] y‖ ^ 2 ∂μ := by
        have h_aesm : AEStronglyMeasurable
            (fun y => ‖μ[fun y => b y * d' ((u ^ d)⁻¹ • y) | Y.toMeasurableSpace] y‖ ^ 2)
            (Measure.map Prod.snd μ₂) := by
          rw [relProdMeasure_map_snd]
          exact h_snd_int.aestronglyMeasurable
        rw [← integral_map measurable_snd.aemeasurable h_aesm, relProdMeasure_map_snd]
      rw [← h_int_snd, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (Integrable.const_mul ?_ _) ?_
      · exact (MeasurePreserving.integrable_comp_of_integrable
          ⟨measurable_snd, relProdMeasure_map_snd Y⟩ h_snd_int)
      · filter_upwards [h_fst_bdd] with p hp
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _)
    have h_tend := condExp_two_func_tendsto_zero Y hmp hmY_inv h_erg hΨ hd hb_meas ⟨Cb, hCb⟩
      hd_meas ⟨Cd, hCd⟩ hd0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h_tend.const_mul ((|Ca| * |Cc|) ^ 2))
      (fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun u _ =>
        integral_nonneg fun _ => sq_nonneg _))
      (fun N => ?_)
    rw [mul_left_comm ((|Ca| * |Cc|) ^ 2) ((Ψ N).card : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => h_bound u

private noncomputable def condTrunc (μ : Measure D) (Y : SubSigma D) (f : C(D, ℂ)) (x : D) : ℂ :=
  if ‖μ[f | Y.toMeasurableSpace] x‖ ≤ ‖f‖ then μ[f | Y.toMeasurableSpace] x else 0

private lemma condTrunc_stronglyMeasurable (μ : Measure D) (Y : SubSigma D) (f : C(D, ℂ)) :
    StronglyMeasurable[Y.toMeasurableSpace] (condTrunc μ Y f) := by
  have hsm := stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ) (f := (f : D → ℂ))
  refine StronglyMeasurable.ite ?_ hsm stronglyMeasurable_const
  exact hsm.norm.measurable measurableSet_Iic

private lemma condTrunc_norm_le (μ : Measure D) (Y : SubSigma D) (f : C(D, ℂ)) (x : D) :
    ‖condTrunc μ Y f x‖ ≤ ‖f‖ := by
  by_cases h : ‖μ[f | Y.toMeasurableSpace] x‖ ≤ ‖f‖
  · simp [condTrunc, h]
  · simp [condTrunc, h, norm_nonneg]

private lemma condTrunc_ae_eq (μ : Measure D) [IsProbabilityMeasure μ] (Y : SubSigma D)
    (f : C(D, ℂ)) :
    condTrunc μ Y f =ᵐ[μ] μ[f | Y.toMeasurableSpace] := by
  have hbdd := condExp_norm_le_of_bdd μ Y f.continuous.measurable (C := ‖f‖)
    (fun x => ContinuousMap.norm_coe_le_norm f x)
  filter_upwards [hbdd] with x hx
  simp [condTrunc, hx]

private noncomputable def listProdTerm₁ (μ : Measure D) (Y : SubSigma D) (d : ℤ)
    (p : (C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))) (u : KAlg) (q : D × D) : ℂ :=
  (p.1.1 q.1 * p.1.2 q.2) *
    (p.2.1 ((u ^ d)⁻¹ • q.1) *
      (p.2.2 ((u ^ d)⁻¹ • q.2) - condTrunc μ Y p.2.2 ((u ^ d)⁻¹ • q.2)))

private noncomputable def listProdTerm₂ (μ : Measure D) (Y : SubSigma D) (d : ℤ)
    (p : (C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))) (u : KAlg) (q : D × D) : ℂ :=
  (p.1.1 q.1 * p.1.2 q.2) *
    ((p.2.1 ((u ^ d)⁻¹ • q.1) - condTrunc μ Y p.2.1 ((u ^ d)⁻¹ • q.1)) *
      condTrunc μ Y p.2.2 ((u ^ d)⁻¹ • q.2))

private lemma list_sum_sq_le_length_mul_sum_sq (L : List ℂ) :
    ‖L.sum‖ ^ 2 ≤ (L.length : ℝ) * (L.map fun z => ‖z‖ ^ 2).sum := by
  induction L with
  | nil => simp
  | cons z tl ihL =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
    rcases Nat.eq_zero_or_pos tl.length with h0 | hpos
    · have htl : tl = [] := List.eq_nil_of_length_eq_zero h0
      subst htl; simp
    · have hk : (0 : ℝ) < tl.length := Nat.cast_pos.mpr hpos
      have htri : ‖z + tl.sum‖ ≤ ‖z‖ + ‖tl.sum‖ := norm_add_le z tl.sum
      have hsq1 : (‖z‖ + ‖tl.sum‖) ^ 2 ≤
          (1 + (tl.length : ℝ)) * (‖z‖ ^ 2 + (tl.length : ℝ)⁻¹ * ‖tl.sum‖ ^ 2) := by
        have h_diff : (1 + (tl.length : ℝ)) * (‖z‖ ^ 2 + (tl.length : ℝ)⁻¹ * ‖tl.sum‖ ^ 2) -
            (‖z‖ + ‖tl.sum‖) ^ 2 =
            ((tl.length : ℝ) * ‖z‖ - ‖tl.sum‖) ^ 2 / (tl.length : ℝ) := by
          field_simp; ring
        nlinarith [div_nonneg (sq_nonneg ((tl.length : ℝ) * ‖z‖ - ‖tl.sum‖)) hk.le]
      have hsq2 : ‖z‖ ^ 2 + (tl.length : ℝ)⁻¹ * ‖tl.sum‖ ^ 2 ≤
          ‖z‖ ^ 2 + (tl.map fun w => ‖w‖ ^ 2).sum := by
        gcongr
        exact (inv_mul_le_iff₀ hk).mpr ihL
      calc ‖z + tl.sum‖ ^ 2 ≤ (‖z‖ + ‖tl.sum‖) ^ 2 := by gcongr
        _ ≤ (1 + (tl.length : ℝ)) * (‖z‖ ^ 2 + (tl.length : ℝ)⁻¹ * ‖tl.sum‖ ^ 2) := hsq1
        _ ≤ (tl.length + 1 : ℝ) * (‖z‖ ^ 2 + (tl.map fun w => ‖w‖ ^ 2).sum) := by
            rw [add_comm 1 (tl.length : ℝ)]
            exact mul_le_mul_of_nonneg_left hsq2 (by positivity)

private lemma condExp_relProd_list_prod_tendsto_zero {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y))
    {Ψ : ℕ → Finset KAlg} (hΨ : IsFoelner Ψ) {d : ℤ} (hd : d ≠ 0)
    (lV lW : List (C(D, ℂ) × C(D, ℂ))) :
    let V_app : D × D → ℂ := fun q => (lV.map fun ab => ab.1 q.1 * ab.2 q.2).sum
    let W_0 : D × D → ℂ := fun q =>
      (lW.map fun cd => cd.1 q.1 * cd.2 q.2 - condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum
    Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ p, ‖(relProdMeasure μ Y)[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
        Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂(relProdMeasure μ Y))
      atTop (𝓝 0) := by
  intro V_app W_0
  let μ₂ := relProdMeasure μ Y
  let Y₂ : SubSigma (D × D) :=
    ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
      sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
        (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
  let term₁ := listProdTerm₁ μ Y d
  let term₂ := listProdTerm₂ μ Y d
  have h_term_int : ∀ (p : (C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))) (u : KAlg),
      Integrable (term₁ p u) μ₂ ∧ Integrable (term₂ p u) μ₂ := by
    rintro ⟨⟨a, b⟩, ⟨c, d'⟩⟩ u
    have ha_m : Measurable (a : D → ℂ) := a.continuous.measurable
    have hb_m : Measurable (b : D → ℂ) := b.continuous.measurable
    have hc_m : Measurable (c : D → ℂ) := c.continuous.measurable
    have hd_m : Measurable (d' : D → ℂ) := d'.continuous.measurable
    have hcc_m : Measurable (condTrunc μ Y c) :=
      (condTrunc_stronglyMeasurable μ Y c).measurable.mono Y.le_ambient le_rfl
    have hcd_m : Measurable (condTrunc μ Y d') :=
      (condTrunc_stronglyMeasurable μ Y d').measurable.mono Y.le_ambient le_rfl
    refine ⟨?_, ?_⟩
    · refine Integrable.of_bound
        (((ha_m.comp measurable_fst).mul (hb_m.comp measurable_snd)).mul
          ((hc_m.comp ((continuous_smul_D (u ^ d)⁻¹).measurable.comp measurable_fst)).mul
            ((hd_m.sub hcd_m).comp
              ((continuous_smul_D (u ^ d)⁻¹).measurable.comp measurable_snd)))).aestronglyMeasurable
        (‖a‖ * ‖b‖ * (‖c‖ * (‖d'‖ + ‖d'‖))) (ae_of_all _ fun q => ?_)
      simp only [term₁, listProdTerm₁, norm_mul]
      gcongr
      · exact ContinuousMap.norm_coe_le_norm a q.1
      · exact ContinuousMap.norm_coe_le_norm b q.2
      · exact ContinuousMap.norm_coe_le_norm c _
      · exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm d' _)
          (condTrunc_norm_le μ Y d' _))
    · refine Integrable.of_bound
        (((ha_m.comp measurable_fst).mul (hb_m.comp measurable_snd)).mul
          (((hc_m.sub hcc_m).comp
            ((continuous_smul_D (u ^ d)⁻¹).measurable.comp measurable_fst)).mul
            (hcd_m.comp
              ((continuous_smul_D (u ^ d)⁻¹).measurable.comp measurable_snd)))).aestronglyMeasurable
        (‖a‖ * ‖b‖ * ((‖c‖ + ‖c‖) * ‖d'‖)) (ae_of_all _ fun q => ?_)
      simp only [term₂, listProdTerm₂, norm_mul]
      gcongr
      · exact ContinuousMap.norm_coe_le_norm a q.1
      · exact ContinuousMap.norm_coe_le_norm b q.2
      · exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm c _)
          (condTrunc_norm_le μ Y c _))
      · exact condTrunc_norm_le μ Y d' _
  let pairs := lV.flatMap fun ab => lW.map fun cd => (ab, cd)
  have h_decomp : ∀ (u : KAlg) (q : D × D),
      V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) =
        (pairs.map fun p => term₁ p u q + term₂ p u q).sum := by
    intro u q
    simp only [V_app, W_0, pairs]
    induction lV with
    | nil => simp
    | cons ab tlV ihV =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        add_mul, ihV]
      congr 1
      clear ihV
      induction lW with
      | nil => simp
      | cons cd tlW ihW =>
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, mul_add,
          diagSmul] at ihW ⊢
        rw [← ihW]
        simp only [term₁, term₂, listProdTerm₁, listProdTerm₂]
        ring
  have h_ae_cond : ∀ (u : KAlg),
      μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] =ᵐ[μ₂]
        fun q => (pairs.map fun p =>
          μ₂[term₁ p u | Y₂.toMeasurableSpace] q + μ₂[term₂ p u | Y₂.toMeasurableSpace] q).sum := by
    intro u
    have h_eq_fun : (fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q)) =
        (pairs.map fun p => term₁ p u + term₂ p u).sum := by
      ext q
      rw [h_decomp u q]
      clear h_decomp
      induction pairs with
      | nil => simp
      | cons p tl ih => simp [ih]
    rw [h_eq_fun]
    have h_sum : ∀ l : List ((C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))),
        μ₂[(l.map fun p => term₁ p u + term₂ p u).sum | Y₂.toMeasurableSpace] =ᵐ[μ₂]
          fun q => (l.map fun p =>
            μ₂[term₁ p u | Y₂.toMeasurableSpace] q +
              μ₂[term₂ p u | Y₂.toMeasurableSpace] q).sum := by
      intro l
      induction l with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact Filter.EventuallyEq.of_eq condExp_zero
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h_int_tl : Integrable (tl.map fun p => term₁ p u + term₂ p u).sum μ₂ := by
          clear ih
          induction tl with
          | nil => simp only [List.map_nil, List.sum_nil]; exact integrable_zero _ _ _
          | cons q t ih2 =>
            simp only [List.map_cons, List.sum_cons]
            exact ((h_term_int q u).1.add (h_term_int q u).2).add ih2
        have h_add := condExp_add (m := Y₂.toMeasurableSpace)
          ((h_term_int p u).1.add (h_term_int p u).2) h_int_tl
        have h_add2 := condExp_add (m := Y₂.toMeasurableSpace)
          (h_term_int p u).1 (h_term_int p u).2
        filter_upwards [h_add, h_add2, ih] with q hq1 hq2 hq3
        rw [hq1, Pi.add_apply, hq2, Pi.add_apply, hq3]
    exact h_sum pairs
  have h_term₁_tend : ∀ p ∈ pairs, Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂) atTop (𝓝 0) := by
    rintro ⟨⟨a, b⟩, ⟨c, d'⟩⟩ _
    have h0 : μ[fun x => d' x - condTrunc μ Y d' x | Y.toMeasurableSpace] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (μ := μ) (m := Y.toMeasurableSpace)
        (Integrable.of_bound d'.continuous.measurable.aestronglyMeasurable ‖d'‖
          (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm d' x))
        (Integrable.of_bound
          ((condTrunc_stronglyMeasurable μ Y d').measurable.mono Y.le_ambient
            le_rfl).aestronglyMeasurable ‖d'‖ (ae_of_all _ (condTrunc_norm_le μ Y d')))
      have h_self : μ[condTrunc μ Y d' | Y.toMeasurableSpace] =ᵐ[μ] condTrunc μ Y d' :=
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable Y.le_ambient
          (condTrunc_stronglyMeasurable μ Y d')
          (Integrable.of_bound
            ((condTrunc_stronglyMeasurable μ Y d').measurable.mono Y.le_ambient
              le_rfl).aestronglyMeasurable ‖d'‖ (ae_of_all _ (condTrunc_norm_le μ Y d'))))
      filter_upwards [hsub, h_self, condTrunc_ae_eq μ Y d'] with x hx1 hx2 hx3
      change μ[(d' : D → ℂ) - condTrunc μ Y d' | Y.toMeasurableSpace] x = 0
      rw [hx1, Pi.sub_apply, hx2, hx3, sub_self]
    have h_res := condExp_relProd_tensor_two_func_tendsto_zero (μ := μ) Y hmp hmY_inv h_erg hΨ hd
      a.continuous.measurable ⟨‖a‖, fun x => ContinuousMap.norm_coe_le_norm a x⟩
      b.continuous.measurable ⟨‖b‖, fun x => ContinuousMap.norm_coe_le_norm b x⟩
      c.continuous.measurable ⟨‖c‖, fun x => ContinuousMap.norm_coe_le_norm c x⟩
      (d'.continuous.measurable.sub ((condTrunc_stronglyMeasurable μ Y d').measurable.mono
        Y.le_ambient le_rfl))
      ⟨‖d'‖ + ‖d'‖, fun x => (norm_sub_le _ _).trans
        (add_le_add (ContinuousMap.norm_coe_le_norm d' x) (condTrunc_norm_le μ Y d' x))⟩
      (Or.inr h0)
    exact h_res
  have h_term₂_tend : ∀ p ∈ pairs, Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂) atTop (𝓝 0) := by
    rintro ⟨⟨a, b⟩, ⟨c, d'⟩⟩ _
    have h0 : μ[fun x => c x - condTrunc μ Y c x | Y.toMeasurableSpace] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (μ := μ) (m := Y.toMeasurableSpace)
        (Integrable.of_bound c.continuous.measurable.aestronglyMeasurable ‖c‖
          (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm c x))
        (Integrable.of_bound
          ((condTrunc_stronglyMeasurable μ Y c).measurable.mono Y.le_ambient
            le_rfl).aestronglyMeasurable ‖c‖ (ae_of_all _ (condTrunc_norm_le μ Y c)))
      have h_self : μ[condTrunc μ Y c | Y.toMeasurableSpace] =ᵐ[μ] condTrunc μ Y c :=
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable Y.le_ambient
          (condTrunc_stronglyMeasurable μ Y c)
          (Integrable.of_bound
            ((condTrunc_stronglyMeasurable μ Y c).measurable.mono Y.le_ambient
              le_rfl).aestronglyMeasurable ‖c‖ (ae_of_all _ (condTrunc_norm_le μ Y c))))
      filter_upwards [hsub, h_self, condTrunc_ae_eq μ Y c] with x hx1 hx2 hx3
      change μ[(c : D → ℂ) - condTrunc μ Y c | Y.toMeasurableSpace] x = 0
      rw [hx1, Pi.sub_apply, hx2, hx3, sub_self]
    have h_res := condExp_relProd_tensor_two_func_tendsto_zero (μ := μ) Y hmp hmY_inv h_erg hΨ hd
      a.continuous.measurable ⟨‖a‖, fun x => ContinuousMap.norm_coe_le_norm a x⟩
      b.continuous.measurable ⟨‖b‖, fun x => ContinuousMap.norm_coe_le_norm b x⟩
      (c.continuous.measurable.sub ((condTrunc_stronglyMeasurable μ Y c).measurable.mono
        Y.le_ambient le_rfl))
      ⟨‖c‖ + ‖c‖, fun x => (norm_sub_le _ _).trans
        (add_le_add (ContinuousMap.norm_coe_le_norm c x) (condTrunc_norm_le μ Y c x))⟩
      ((condTrunc_stronglyMeasurable μ Y d').measurable.mono Y.le_ambient le_rfl)
      ⟨‖d'‖, condTrunc_norm_le μ Y d'⟩
      (Or.inl h0)
    exact h_res
  have h_sum_sq_bound : ∀ (u : KAlg) (q : D × D),
      ‖(pairs.map fun p =>
        μ₂[term₁ p u | Y₂.toMeasurableSpace] q + μ₂[term₂ p u | Y₂.toMeasurableSpace] q).sum‖ ^ 2 ≤
        (2 * (pairs.length : ℝ)) * (pairs.map fun p =>
          ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
            ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2).sum := by
    intro u q
    have hL := list_sum_sq_le_length_mul_sum_sq (pairs.map fun p =>
      μ₂[term₁ p u | Y₂.toMeasurableSpace] q + μ₂[term₂ p u | Y₂.toMeasurableSpace] q)
    simp only [List.length_map, List.map_map, Function.comp_def] at hL
    refine hL.trans ?_
    have h_sum_le : (pairs.map fun x =>
        ‖μ₂[term₁ x u | Y₂.toMeasurableSpace] q + μ₂[term₂ x u | Y₂.toMeasurableSpace] q‖ ^ 2).sum ≤
        2 * (pairs.map fun x =>
          ‖μ₂[term₁ x u | Y₂.toMeasurableSpace] q‖ ^ 2 +
            ‖μ₂[term₂ x u | Y₂.toMeasurableSpace] q‖ ^ 2).sum := by
      clear hL
      induction pairs with
      | nil => simp
      | cons p tl ihp =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have htri : ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q +
            μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ≤
            2 * ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
              2 * ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 := by
          have h1 : ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q +
              μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ≤
              (‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ +
                ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
          nlinarith [sq_nonneg (‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ -
            ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖)]
        exact add_le_add htri ihp
    calc (pairs.length : ℝ) * (pairs.map fun x =>
          ‖μ₂[term₁ x u | Y₂.toMeasurableSpace] q +
            μ₂[term₂ x u | Y₂.toMeasurableSpace] q‖ ^ 2).sum
        ≤ (pairs.length : ℝ) * (2 * (pairs.map fun x =>
            ‖μ₂[term₁ x u | Y₂.toMeasurableSpace] q‖ ^ 2 +
              ‖μ₂[term₂ x u | Y₂.toMeasurableSpace] q‖ ^ 2).sum) :=
          mul_le_mul_of_nonneg_left h_sum_le (Nat.cast_nonneg _)
      _ = (2 * (pairs.length : ℝ)) * (pairs.map fun p =>
            ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
              ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2).sum := by ring
  have h_tot_tend : Tendsto (fun N => (2 * (pairs.length : ℝ)) *
      (pairs.map fun p =>
        ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂ +
        ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂).sum)
      atTop (𝓝 0) := by
    have h_list : ∀ ps : List ((C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))),
        (∀ p ∈ ps, Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
          ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂) atTop (𝓝 0)) →
        (∀ p ∈ ps, Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
          ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂) atTop (𝓝 0)) →
        Tendsto (fun N => (ps.map fun p =>
          ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂ +
          ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₂ p u |
            Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂).sum)
          atTop (𝓝 0) := by
      intro ps ht1 ht2
      induction ps with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := ht1 p List.mem_cons_self
        have h2 := ht2 p List.mem_cons_self
        have h3 := ih (fun q hq => ht1 q (List.mem_cons_of_mem _ hq))
          (fun q hq => ht2 q (List.mem_cons_of_mem _ hq))
        simpa using (h1.add h2).add h3
    simpa using (h_list pairs h_term₁_tend h_term₂_tend).const_mul (2 * (pairs.length : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tot_tend
    (fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun u _ =>
      integral_nonneg fun _ => sq_nonneg _)) (fun N => ?_)
  have h_u_le : ∀ u : KAlg,
      ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        (2 * (pairs.length : ℝ)) * (pairs.map fun p =>
          ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂ +
            ∫ q, ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂).sum := by
    intro u
    have h_int_congr :
        (∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
          Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂) =
        ∫ q, ‖(pairs.map fun p =>
          μ₂[term₁ p u | Y₂.toMeasurableSpace] q +
            μ₂[term₂ p u | Y₂.toMeasurableSpace] q).sum‖ ^ 2 ∂μ₂ :=
      integral_congr_ae (by filter_upwards [h_ae_cond u] with q hq; rw [hq])
    rw [h_int_congr]
    have h_int_term : ∀ p ∈ pairs,
        Integrable (fun q => ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
          ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2) μ₂ := by
      rintro ⟨⟨a, b⟩, ⟨c, d'⟩⟩ _
      have h1_int := (integrable_condExp (m := Y₂.toMeasurableSpace) (μ := μ₂)
        (f := term₁ (⟨a, b⟩, ⟨c, d'⟩) u))
      have h1_bdd : ∀ᵐ q ∂μ₂, ‖μ₂[term₁ (⟨a, b⟩, ⟨c, d'⟩) u | Y₂.toMeasurableSpace] q‖ ≤
          ‖a‖ * ‖b‖ * (‖c‖ * (‖d'‖ + ‖d'‖)) := by
        have h_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y₂.le_ambient
          (h_term_int (⟨a, b⟩, ⟨c, d'⟩) u).1
        filter_upwards [h_cond] with q hq
        rw [hq]
        refine (norm_integral_le_integral_norm _).trans ?_
        have h_le : ∫ y, ‖term₁ (⟨a, b⟩, ⟨c, d'⟩) u y‖ ∂
            (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) ≤
            ∫ _ : D × D, ‖a‖ * ‖b‖ * (‖c‖ * (‖d'‖ + ‖d'‖)) ∂
              (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun y => ?_)
          simp only [term₁, listProdTerm₁, norm_mul]
          gcongr
          · exact ContinuousMap.norm_coe_le_norm a y.1
          · exact ContinuousMap.norm_coe_le_norm b y.2
          · exact ContinuousMap.norm_coe_le_norm c _
          · exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm d' _)
              (condTrunc_norm_le μ Y d' _))
        refine h_le.trans_eq ?_
        rw [integral_const, smul_eq_mul, Measure.real_def,
          measure_univ (μ := ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q),
          ENNReal.toReal_one, one_mul]
      have h2_bdd : ∀ᵐ q ∂μ₂, ‖μ₂[term₂ (⟨a, b⟩, ⟨c, d'⟩) u | Y₂.toMeasurableSpace] q‖ ≤
          ‖a‖ * ‖b‖ * ((‖c‖ + ‖c‖) * ‖d'‖) := by
        have h_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y₂.le_ambient
          (h_term_int (⟨a, b⟩, ⟨c, d'⟩) u).2
        filter_upwards [h_cond] with q hq
        rw [hq]
        refine (norm_integral_le_integral_norm _).trans ?_
        have h_le : ∫ y, ‖term₂ (⟨a, b⟩, ⟨c, d'⟩) u y‖ ∂
            (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) ≤
            ∫ _ : D × D, ‖a‖ * ‖b‖ * ((‖c‖ + ‖c‖) * ‖d'‖) ∂
              (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun y => ?_)
          simp only [term₂, listProdTerm₂, norm_mul]
          gcongr
          · exact ContinuousMap.norm_coe_le_norm a y.1
          · exact ContinuousMap.norm_coe_le_norm b y.2
          · exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm c _)
              (condTrunc_norm_le μ Y c _))
          · exact condTrunc_norm_le μ Y d' _
        refine h_le.trans_eq ?_
        rw [integral_const, smul_eq_mul, Measure.real_def,
          measure_univ (μ := ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q),
          ENNReal.toReal_one, one_mul]
      have h1_sq : Integrable (fun q => ‖μ₂[term₁ (⟨a, b⟩, ⟨c, d'⟩) u |
          Y₂.toMeasurableSpace] q‖ ^ 2)
          μ₂ := by
        refine Integrable.of_bound
          ((((stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).mono
            Y₂.le_ambient).aestronglyMeasurable.norm).pow 2)
          ((‖a‖ * ‖b‖ * (‖c‖ * (‖d'‖ + ‖d'‖))) ^ 2) ?_
        filter_upwards [h1_bdd] with q hq
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hq 2
      have h2_sq : Integrable (fun q => ‖μ₂[term₂ (⟨a, b⟩, ⟨c, d'⟩) u |
          Y₂.toMeasurableSpace] q‖ ^ 2)
          μ₂ := by
        refine Integrable.of_bound
          ((((stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).mono
            Y₂.le_ambient).aestronglyMeasurable.norm).pow 2)
          ((‖a‖ * ‖b‖ * ((‖c‖ + ‖c‖) * ‖d'‖)) ^ 2) ?_
        filter_upwards [h2_bdd] with q hq
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hq 2
      exact h1_sq.add h2_sq
    have h_int_sum : Integrable (fun q => (2 * (pairs.length : ℝ)) * (pairs.map fun p =>
        ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
          ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2).sum) μ₂ := by
      refine Integrable.const_mul ?_ _
      have h_aux : ∀ ps : List ((C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))),
          (∀ p ∈ ps, Integrable (fun q => ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
            ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2) μ₂) →
          Integrable (fun q => (ps.map fun p =>
            ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
              ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2).sum) μ₂ := by
        intro ps hps
        induction ps with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (hps p List.mem_cons_self).add
            (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))
      exact h_aux pairs h_int_term
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) h_int_sum
      (ae_of_all _ fun q => h_sum_sq_bound u q)).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    have h_sum_eq : ∀ ps : List ((C(D, ℂ) × C(D, ℂ)) × (C(D, ℂ) × C(D, ℂ))),
        (∀ p ∈ ps, Integrable (fun q => ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
          ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2) μ₂) →
        ∫ q, (ps.map fun p => ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
          ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2).sum ∂μ₂ =
        (ps.map fun p => ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂ +
          ∫ q, ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂).sum := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h_int12 := hps p List.mem_cons_self
        have h_tl : Integrable (fun q => (tl.map fun p =>
            ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 +
              ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2).sum) μ₂ := by
          clear ih h_int12
          have hps_tl : ∀ q ∈ tl, Integrable (fun a =>
              ‖μ₂[term₁ q u | Y₂.toMeasurableSpace] a‖ ^ 2 +
                ‖μ₂[term₂ q u | Y₂.toMeasurableSpace] a‖ ^ 2) μ₂ :=
            fun q hq => hps q (List.mem_cons_of_mem _ hq)
          clear hps
          induction tl with
          | nil => simp
          | cons q t ih2 =>
            simp only [List.map_cons, List.sum_cons]
            exact (hps_tl q List.mem_cons_self).add
              (ih2 fun r hr => hps_tl r (List.mem_cons_of_mem _ hr))
        rw [integral_add h_int12 h_tl, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
        congr 1
        rcases p with ⟨⟨a, b⟩, ⟨c, d'⟩⟩
        exact integral_add
          (Integrable.of_bound ((((stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).mono
            Y₂.le_ambient).aestronglyMeasurable.norm).pow 2)
            ((‖a‖ * ‖b‖ * (‖c‖ * (‖d'‖ + ‖d'‖))) ^ 2) (by
              have h_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y₂.le_ambient
                (h_term_int (⟨a, b⟩, ⟨c, d'⟩) u).1
              filter_upwards [h_cond] with q hq
              rw [Real.norm_of_nonneg (sq_nonneg _), hq]
              refine pow_le_pow_left₀ (norm_nonneg _)
                ((norm_integral_le_integral_norm _).trans ?_) 2
              have h_le : ∫ y, ‖term₁ (⟨a, b⟩, ⟨c, d'⟩) u y‖ ∂
                  (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) ≤
                  ∫ _ : D × D, ‖a‖ * ‖b‖ * (‖c‖ * (‖d'‖ + ‖d'‖)) ∂
                    (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  (integrable_const _) (ae_of_all _ fun y => ?_)
                simp only [term₁, listProdTerm₁, norm_mul]
                gcongr
                · exact ContinuousMap.norm_coe_le_norm a y.1
                · exact ContinuousMap.norm_coe_le_norm b y.2
                · exact ContinuousMap.norm_coe_le_norm c _
                · exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm d' _)
                    (condTrunc_norm_le μ Y d' _))
              refine h_le.trans_eq ?_
              rw [integral_const, smul_eq_mul, Measure.real_def,
                measure_univ (μ := ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q),
                ENNReal.toReal_one, one_mul]))
          (Integrable.of_bound ((((stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).mono
            Y₂.le_ambient).aestronglyMeasurable.norm).pow 2)
            ((‖a‖ * ‖b‖ * ((‖c‖ + ‖c‖) * ‖d'‖)) ^ 2) (by
              have h_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y₂.le_ambient
                (h_term_int (⟨a, b⟩, ⟨c, d'⟩) u).2
              filter_upwards [h_cond] with q hq
              rw [Real.norm_of_nonneg (sq_nonneg _), hq]
              refine pow_le_pow_left₀ (norm_nonneg _)
                ((norm_integral_le_integral_norm _).trans ?_) 2
              have h_le : ∫ y, ‖term₂ (⟨a, b⟩, ⟨c, d'⟩) u y‖ ∂
                  (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) ≤
                  ∫ _ : D × D, ‖a‖ * ‖b‖ * ((‖c‖ + ‖c‖) * ‖d'‖) ∂
                    (ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q) := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  (integrable_const _) (ae_of_all _ fun y => ?_)
                simp only [term₂, listProdTerm₂, norm_mul]
                gcongr
                · exact ContinuousMap.norm_coe_le_norm a y.1
                · exact ContinuousMap.norm_coe_le_norm b y.2
                · exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm c _)
                    (condTrunc_norm_le μ Y c _))
                · exact condTrunc_norm_le μ Y d' _
              refine h_le.trans_eq ?_
              rw [integral_const, smul_eq_mul, Measure.real_def,
                measure_univ (μ := ProbabilityTheory.condExpKernel μ₂ Y₂.toMeasurableSpace q),
                ENNReal.toReal_one, one_mul]))
    exact h_sum_eq pairs h_int_term
  calc ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
        ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂
      ≤ ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, (2 * (pairs.length : ℝ)) * (pairs.map fun p =>
          ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂ +
            ∫ q, ‖μ₂[term₂ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂).sum := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h_u_le u)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (2 * (pairs.length : ℝ)) * (pairs.map fun p =>
          ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₁ p u | Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂ +
          ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∫ q, ‖μ₂[term₂ p u |
            Y₂.toMeasurableSpace] q‖ ^ 2 ∂μ₂).sum := by
        rw [← Finset.mul_sum, mul_left_comm ((Ψ N).card : ℝ)⁻¹ (2 * (pairs.length : ℝ))]
        congr 1
        clear h_u_le h_tot_tend h_sum_sq_bound h_ae_cond h_decomp
        induction pairs with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
          rw [← ih]

private lemma condExp_relProd_two_func_tendsto_zero {μ : Measure D}
    [IsProbabilityMeasure μ] (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y))
    {Ψ : ℕ → Finset KAlg} (hΨ : IsFoelner Ψ) {d : ℤ} (hd : d ≠ 0)
    {V W : D × D → ℂ}
    (hV_meas : Measurable V) (hV_bdd : ∃ C : ℝ, ∀ p, ‖V p‖ ≤ C)
    (hW_meas : Measurable W) (hW_bdd : ∃ C : ℝ, ∀ p, ‖W p‖ ≤ C)
    (hW_zero : (relProdMeasure μ Y)[W | Y.toMeasurableSpace.prod Y.toMeasurableSpace] =ᵐ[
      relProdMeasure μ Y] 0) :
    Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ *
      ∑ u ∈ Ψ N, ∫ p, ‖(relProdMeasure μ Y)[fun q => V q * W (diagSmul (u ^ d)⁻¹ q) |
        Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂(relProdMeasure μ Y))
      atTop (𝓝 0) := by
  let μ₂ := relProdMeasure μ Y
  let Y₂ : SubSigma (D × D) :=
    ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
      sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
        (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨CW, hCW⟩ := hW_bdd
  let CW' : ℝ := max |CW| 1
  have hCW'_pos : 0 < CW' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW_le : ∀ p, ‖W p‖ ≤ CW' := fun p =>
    (hCW p).trans ((le_abs_self CW).trans (le_max_left _ _))
  let δ₁ : ℝ := Real.sqrt (ε / (12 * CW' ^ 2))
  have hδ₁_pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨lV, hlV⟩ := memLp_dense_prodStarSubalgebra (μ₂ := μ₂) hV_meas hV_bdd hδ₁_pos
  let V_app : D × D → ℂ := fun q => (lV.map fun ab => ab.1 q.1 * ab.2 q.2).sum
  let CV' : ℝ := max (lV.map fun ab => ‖ab.1‖ * ‖ab.2‖).sum 1
  have hCV'_pos : 0 < CV' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV_app_meas : Measurable V_app := by
    have h_aux : ∀ l : List (C(D, ℂ) × C(D, ℂ)),
        Measurable (fun q : D × D => (l.map fun ab => ab.1 q.1 * ab.2 q.2).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons ab tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ((ab.1.continuous.measurable.comp measurable_fst).mul
          (ab.2.continuous.measurable.comp measurable_snd)).add ih
    exact h_aux lV
  have hV_app_le : ∀ q, ‖V_app q‖ ≤ CV' := by
    intro q
    refine le_trans ?_ (le_max_left _ _)
    have h_aux : ∀ l : List (C(D, ℂ) × C(D, ℂ)),
        ‖(l.map fun ab => ab.1 q.1 * ab.2 q.2).sum‖ ≤ (l.map fun ab => ‖ab.1‖ * ‖ab.2‖).sum := by
      intro l
      induction l with
      | nil => simp
      | cons ab tl ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm ab.1 q.1)
          (ContinuousMap.norm_coe_le_norm ab.2 q.2) (norm_nonneg _) (norm_nonneg _)
    exact h_aux lV
  let δ₂ : ℝ := Real.sqrt (ε / (48 * CV' ^ 2))
  have hδ₂_pos : 0 < δ₂ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨lW, hlW⟩ := memLp_dense_prodStarSubalgebra (μ₂ := μ₂) hW_meas ⟨CW', hW_le⟩ hδ₂_pos
  let W_app : D × D → ℂ := fun q => (lW.map fun cd => cd.1 q.1 * cd.2 q.2).sum
  let W_0 : D × D → ℂ := fun q =>
    (lW.map fun cd => cd.1 q.1 * cd.2 q.2 - condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum
  have hW_app_meas : Measurable W_app := by
    have h_aux : ∀ l : List (C(D, ℂ) × C(D, ℂ)),
        Measurable (fun q : D × D => (l.map fun cd => cd.1 q.1 * cd.2 q.2).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons cd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ((cd.1.continuous.measurable.comp measurable_fst).mul
          (cd.2.continuous.measurable.comp measurable_snd)).add ih
    exact h_aux lW
  have hW_app_bdd : ∃ C : ℝ, ∀ q, ‖W_app q‖ ≤ C := by
    refine ⟨(lW.map fun cd => ‖cd.1‖ * ‖cd.2‖).sum, fun q => ?_⟩
    have h_aux : ∀ l : List (C(D, ℂ) × C(D, ℂ)),
        ‖(l.map fun cd => cd.1 q.1 * cd.2 q.2).sum‖ ≤ (l.map fun cd => ‖cd.1‖ * ‖cd.2‖).sum := by
      intro l
      induction l with
      | nil => simp
      | cons cd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm cd.1 q.1)
          (ContinuousMap.norm_coe_le_norm cd.2 q.2) (norm_nonneg _) (norm_nonneg _)
    exact h_aux lW
  have hW_0_meas : Measurable W_0 := by
    have h_aux : ∀ l : List (C(D, ℂ) × C(D, ℂ)),
        Measurable (fun q : D × D =>
          (l.map fun cd => cd.1 q.1 * cd.2 q.2 -
            condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons cd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := (cd.1.continuous.measurable.comp measurable_fst).mul
          (cd.2.continuous.measurable.comp measurable_snd)
        have h2 := (((condTrunc_stronglyMeasurable μ Y cd.1).measurable.mono Y.le_ambient
          le_rfl).comp measurable_fst).mul
          (((condTrunc_stronglyMeasurable μ Y cd.2).measurable.mono Y.le_ambient
            le_rfl).comp measurable_snd)
        exact (h1.sub h2).add ih
    exact h_aux lW
  have hW_0_bdd : ∃ C : ℝ, ∀ q, ‖W_0 q‖ ≤ C := by
    refine ⟨(lW.map fun cd => 2 * (‖cd.1‖ * ‖cd.2‖)).sum, fun q => ?_⟩
    have h_aux : ∀ l : List (C(D, ℂ) × C(D, ℂ)),
        ‖(l.map fun cd => cd.1 q.1 * cd.2 q.2 -
          condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum‖ ≤
          (l.map fun cd => 2 * (‖cd.1‖ * ‖cd.2‖)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons cd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul]
        exact add_le_add
          (mul_le_mul (ContinuousMap.norm_coe_le_norm cd.1 q.1)
            (ContinuousMap.norm_coe_le_norm cd.2 q.2) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (condTrunc_norm_le μ Y cd.1 q.1)
            (condTrunc_norm_le μ Y cd.2 q.2) (norm_nonneg _) (norm_nonneg _))
    exact h_aux lW
  have h_cond_W_app : μ₂[W_app | Y₂.toMeasurableSpace] =ᵐ[μ₂] fun q => W_app q - W_0 q := by
    have h_aux : ∀ ls : List (C(D, ℂ) × C(D, ℂ)),
        μ₂[fun q : D × D => (ls.map fun cd => cd.1 q.1 * cd.2 q.2).sum |
          Y₂.toMeasurableSpace] =ᵐ[μ₂] fun q =>
          (ls.map fun cd => condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum := by
      intro ls
      induction ls with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        change μ₂[0 | Y₂.toMeasurableSpace] =ᵐ[μ₂] 0
        rw [condExp_zero]
      | cons cd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h_cd_int : Integrable (fun q : D × D => cd.1 q.1 * cd.2 q.2) μ₂ :=
          Integrable.of_bound ((cd.1.continuous.measurable.comp measurable_fst).mul
            (cd.2.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
            (‖cd.1‖ * ‖cd.2‖) (ae_of_all _ fun q => by
              rw [norm_mul]
              exact mul_le_mul (ContinuousMap.norm_coe_le_norm cd.1 q.1)
                (ContinuousMap.norm_coe_le_norm cd.2 q.2) (norm_nonneg _) (norm_nonneg _))
        have h_tl_int : Integrable (fun q : D × D => (tl.map fun cd => cd.1 q.1 * cd.2 q.2).sum)
            μ₂ := by
          clear ih
          induction tl with
          | nil => simp
          | cons cd' t ih2 =>
            simp only [List.map_cons, List.sum_cons]
            exact (Integrable.of_bound ((cd'.1.continuous.measurable.comp measurable_fst).mul
              (cd'.2.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
              (‖cd'.1‖ * ‖cd'.2‖) (ae_of_all _ fun q => by
                rw [Pi.mul_apply, norm_mul]
                exact mul_le_mul (ContinuousMap.norm_coe_le_norm cd'.1 q.1)
                  (ContinuousMap.norm_coe_le_norm cd'.2 q.2) (norm_nonneg _)
                    (norm_nonneg _))).add ih2
        have h_add := condExp_add (m := Y₂.toMeasurableSpace) h_cd_int h_tl_int
        have h_ten := condExp_relProd_tensor (μ := μ) Y cd.1.continuous.measurable
          ⟨‖cd.1‖, ContinuousMap.norm_coe_le_norm cd.1⟩ cd.2.continuous.measurable
          ⟨‖cd.2‖, ContinuousMap.norm_coe_le_norm cd.2⟩
        have h_c1 : (fun q : D × D => μ[cd.1 | Y.toMeasurableSpace] q.1) =ᵐ[μ₂]
            fun q => condTrunc μ Y cd.1 q.1 :=
          (MeasurePreserving.quasiMeasurePreserving
            ⟨measurable_fst, relProdMeasure_map_fst Y⟩).ae (condTrunc_ae_eq μ Y cd.1).symm
        have h_c2 : (fun q : D × D => μ[cd.2 | Y.toMeasurableSpace] q.2) =ᵐ[μ₂]
            fun q => condTrunc μ Y cd.2 q.2 :=
          (MeasurePreserving.quasiMeasurePreserving
            ⟨measurable_snd, relProdMeasure_map_snd Y⟩).ae (condTrunc_ae_eq μ Y cd.2).symm
        filter_upwards [h_add, h_ten, h_c1, h_c2, ih] with q hq1 hq2 hq3 hq4 hq5
        change μ₂[(fun q => cd.1 q.1 * cd.2 q.2) +
            (fun q => (tl.map fun cd => cd.1 q.1 * cd.2 q.2).sum) | Y₂.toMeasurableSpace] q =
          condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2 +
            (tl.map fun cd => condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum
        rw [hq1, Pi.add_apply, hq2, hq3, hq4, hq5]
    filter_upwards [h_aux lW] with q hq
    rw [hq]
    dsimp only [W_app, W_0]
    have h_alg : ∀ ls : List (C(D, ℂ) × C(D, ℂ)),
        (ls.map fun cd => condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum =
          (ls.map fun cd => cd.1 q.1 * cd.2 q.2).sum -
          (ls.map fun cd => cd.1 q.1 * cd.2 q.2 -
            condTrunc μ Y cd.1 q.1 * condTrunc μ Y cd.2 q.2).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons cd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
    exact h_alg lW
  have hW_0_sq : ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂ < 4 * δ₂ ^ 2 := by
    have h_ae_diff : (fun p => ‖W p - W_0 p‖ ^ 2) =ᵐ[μ₂]
        fun p => ‖(W p - W_app p) + μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 := by
      have h_sub := condExp_sub (μ := μ₂) (m := Y₂.toMeasurableSpace)
        (Integrable.of_bound hW_app_meas.aestronglyMeasurable _
          (ae_of_all _ hW_app_bdd.choose_spec))
        (Integrable.of_bound hW_meas.aestronglyMeasurable CW' (ae_of_all _ hW_le))
      filter_upwards [h_cond_W_app, hW_zero, h_sub] with p hp1 hp2 hp3
      have hp2' : μ₂[W | Y₂.toMeasurableSpace] p = 0 := hp2
      change ‖W p - W_0 p‖ ^ 2 =
        ‖(W p - W_app p) + μ₂[W_app - W | Y₂.toMeasurableSpace] p‖ ^ 2
      rw [hp3, Pi.sub_apply, hp1, hp2', sub_zero]
      ring_nf
    rw [integral_congr_ae h_ae_diff]
    have h_int_ww : Integrable (fun p => ‖W p - W_app p‖ ^ 2) μ₂ := by
      obtain ⟨CWapp, hCWapp⟩ := hW_app_bdd
      refine Integrable.of_bound ((hW_meas.sub hW_app_meas).aestronglyMeasurable.norm.pow 2)
        ((CW' + CWapp) ^ 2) (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hW_le p) (hCWapp p))) 2
    have h_int_cw : Integrable (fun p => ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2)
        μ₂ := by
      obtain ⟨CWapp, hCWapp⟩ := hW_app_bdd
      have h_bdd := condExp_norm_le_of_bdd μ₂ Y₂ (hW_app_meas.sub hW_meas) (C := CWapp + CW')
        (fun p => (norm_sub_le _ _).trans (add_le_add (hCWapp p) (hW_le p)))
      refine Integrable.of_bound
        ((((stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).mono
          Y₂.le_ambient).aestronglyMeasurable.norm).pow 2) ((CWapp + CW') ^ 2) ?_
      filter_upwards [h_bdd] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    have h_tri : ∫ p, ‖(W p - W_app p) +
        μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        ∫ p, 2 * ‖W p - W_app p‖ ^ 2 +
          2 * ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((h_int_ww.const_mul 2).add (h_int_cw.const_mul 2)) (ae_of_all _ fun p => ?_)
      have h1 : ‖(W p - W_app p) + μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ≤
          (‖W p - W_app p‖ + ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖W p - W_app p‖ -
        ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖)]
    have h_c_le : ∫ p, ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        ∫ p, ‖W p - W_app p‖ ^ 2 ∂μ₂ := by
      refine (condExp_l2_sq_le Y₂ (hW_app_meas.sub hW_meas)
        ⟨hW_app_bdd.choose + CW', fun p =>
          (norm_sub_le _ _).trans (add_le_add (hW_app_bdd.choose_spec p) (hW_le p))⟩).trans_eq ?_
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [Pi.sub_apply, norm_sub_rev]
    calc ∫ p, ‖(W p - W_app p) + μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂
        ≤ ∫ p, 2 * ‖W p - W_app p‖ ^ 2 +
            2 * ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ := h_tri
      _ = 2 * ∫ p, ‖W p - W_app p‖ ^ 2 ∂μ₂ +
            2 * ∫ p, ‖μ₂[fun q => W_app q - W q | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ := by
          rw [integral_add (h_int_ww.const_mul 2) (h_int_cw.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * ∫ p, ‖W p - W_app p‖ ^ 2 ∂μ₂ + 2 * ∫ p, ‖W p - W_app p‖ ^ 2 ∂μ₂ := by
          gcongr
      _ = 4 * ∫ p, ‖W p - W_app p‖ ^ 2 ∂μ₂ := by ring
      _ < 4 * δ₂ ^ 2 := by gcongr
  have h_list_tend := condExp_relProd_list_prod_tendsto_zero Y hmp hmY_inv h_erg hΨ hd lV lW
  rw [Metric.tendsto_atTop] at h_list_tend
  obtain ⟨N₀, hN₀⟩ := h_list_tend (ε / 6) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h_u_bound : ∀ u : KAlg,
      ∫ p, ‖μ₂[fun q => V q * W (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        3 * (CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂) +
        3 * (CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂) +
        3 * ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
          Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ := by
    intro u
    have hsm : Measurable (diagSmul (u ^ d)⁻¹) :=
      (continuous_smul_D (u ^ d)⁻¹).measurable.prodMap (continuous_smul_D (u ^ d)⁻¹).measurable
    have hf1_m : Measurable (fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q)) :=
      (hV_meas.sub hV_app_meas).mul (hW_meas.comp hsm)
    have hf2_m : Measurable (fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) -
        W_0 (diagSmul (u ^ d)⁻¹ q))) :=
      hV_app_meas.mul ((hW_meas.sub hW_0_meas).comp hsm)
    have hf3_m : Measurable (fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q)) :=
      hV_app_meas.mul (hW_0_meas.comp hsm)
    obtain ⟨CV, hCV⟩ := hV_bdd
    obtain ⟨CW0, hCW0⟩ := hW_0_bdd
    have hf1_bdd : ∃ C : ℝ, ∀ q, ‖(V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q)‖ ≤ C :=
      ⟨(|CV| + CV') * CW', fun q => by
        rw [norm_mul]
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add ((hCV q).trans (le_abs_self CV))
          (hV_app_le q))) (hW_le _) (norm_nonneg _) (by positivity)⟩
    have hf2_bdd : ∃ C : ℝ, ∀ q, ‖V_app q * (W (diagSmul (u ^ d)⁻¹ q) -
        W_0 (diagSmul (u ^ d)⁻¹ q))‖ ≤ C :=
      ⟨CV' * (CW' + |CW0|), fun q => by
        rw [norm_mul]
        exact mul_le_mul (hV_app_le q) ((norm_sub_le _ _).trans (add_le_add (hW_le _)
          ((hCW0 _).trans (le_abs_self CW0)))) (norm_nonneg _) hCV'_pos.le⟩
    have hf3_bdd : ∃ C : ℝ, ∀ q, ‖V_app q * W_0 (diagSmul (u ^ d)⁻¹ q)‖ ≤ C :=
      ⟨CV' * |CW0|, fun q => by
        rw [norm_mul]
        exact mul_le_mul (hV_app_le q) ((hCW0 _).trans (le_abs_self CW0))
          (norm_nonneg _) hCV'_pos.le⟩
    have hf1_int : Integrable (fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q)) μ₂ :=
      Integrable.of_bound hf1_m.aestronglyMeasurable _ (ae_of_all μ₂ hf1_bdd.choose_spec)
    have hf2_int : Integrable (fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) -
        W_0 (diagSmul (u ^ d)⁻¹ q))) μ₂ :=
      Integrable.of_bound hf2_m.aestronglyMeasurable _ (ae_of_all μ₂ hf2_bdd.choose_spec)
    have hf3_int : Integrable (fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q)) μ₂ :=
      Integrable.of_bound hf3_m.aestronglyMeasurable _ (ae_of_all μ₂ hf3_bdd.choose_spec)
    have h_eq_fn : (fun q => V q * W (diagSmul (u ^ d)⁻¹ q)) =
        (fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q)) +
        ((fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q))) +
          (fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q))) := by
      ext q; simp only [Pi.add_apply]; ring
    have h_c123 := condExp_add (m := Y₂.toMeasurableSpace) hf1_int (hf2_int.add hf3_int)
    have h_c23 := condExp_add (m := Y₂.toMeasurableSpace) hf2_int hf3_int
    have h_ae_eq : (fun p => ‖μ₂[fun q => V q * W (diagSmul (u ^ d)⁻¹ q) |
        Y₂.toMeasurableSpace] p‖ ^ 2) =ᵐ[μ₂] fun p =>
        ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p +
          μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
            Y₂.toMeasurableSpace] p +
          μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 := by
      filter_upwards [h_c123, h_c23] with p hp1 hp2
      rw [h_eq_fn, hp1, Pi.add_apply, hp2, Pi.add_apply, add_assoc]
    have h_sq_int : ∀ {F : D × D → ℂ} (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ q, ‖F q‖ ≤ C),
        Integrable (fun p => ‖μ₂[F | Y₂.toMeasurableSpace] p‖ ^ 2) μ₂ := by
      intro F hFm ⟨CF, hCF⟩
      have hb := condExp_norm_le_of_bdd μ₂ Y₂ hFm (C := CF) hCF
      refine Integrable.of_bound
        ((((stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).mono
          Y₂.le_ambient).aestronglyMeasurable.norm).pow 2) (CF ^ 2) ?_
      filter_upwards [hb] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hi1 := h_sq_int hf1_m hf1_bdd
    have hi2 := h_sq_int hf2_m hf2_bdd
    have hi3 := h_sq_int hf3_m hf3_bdd
    rw [integral_congr_ae h_ae_eq]
    have h_step1 : ∫ p, ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
          Y₂.toMeasurableSpace] p +
          μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
            Y₂.toMeasurableSpace] p +
          μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        3 * ∫ p, ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
            Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ +
        3 * ∫ p, ‖μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
            Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ +
        3 * ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
            Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ := by
      have h_le_int : ∫ p, ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
            Y₂.toMeasurableSpace] p +
            μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
              Y₂.toMeasurableSpace] p +
            μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
          ∫ p, 3 * ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
              Y₂.toMeasurableSpace] p‖ ^ 2 +
            3 * ‖μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
              Y₂.toMeasurableSpace] p‖ ^ 2 +
            3 * ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
              Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (((hi1.const_mul 3).add (hi2.const_mul 3)).add (hi3.const_mul 3))
          (ae_of_all _ fun p => ?_)
        have h_sq : ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
              Y₂.toMeasurableSpace] p +
              μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
                Y₂.toMeasurableSpace] p +
              μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
                Y₂.toMeasurableSpace] p‖ ^ 2 ≤
            (‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ +
              ‖μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
                Y₂.toMeasurableSpace] p‖ +
              ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) 2
        nlinarith [sq_nonneg (‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
            Y₂.toMeasurableSpace] p‖ -
          ‖μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) - W_0 (diagSmul (u ^ d)⁻¹ q)) |
            Y₂.toMeasurableSpace] p‖),
          sq_nonneg (‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
            Y₂.toMeasurableSpace] p‖ -
          ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖),
          sq_nonneg (‖μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) -
              W_0 (diagSmul (u ^ d)⁻¹ q)) | Y₂.toMeasurableSpace] p‖ -
            ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖)]
      refine h_le_int.trans_eq ?_
      have h_add₁ := integral_add ((hi1.const_mul 3).add (hi2.const_mul 3)) (hi3.const_mul 3)
      have h_add₂ := integral_add (hi1.const_mul 3) (hi2.const_mul 3)
      simp only [Pi.add_apply] at h_add₁ h_add₂
      rw [h_add₁, h_add₂, integral_const_mul, integral_const_mul, integral_const_mul]
    refine h_step1.trans ?_
    have h_b1 : ∫ p, ‖μ₂[fun q => (V q - V_app q) * W (diagSmul (u ^ d)⁻¹ q) |
          Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤ CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂ := by
      refine (condExp_l2_sq_le Y₂ hf1_m hf1_bdd).trans ?_
      have h_int_v : Integrable (fun p => ‖V p - V_app p‖ ^ 2) μ₂ := by
        refine Integrable.of_bound ((hV_meas.sub hV_app_meas).aestronglyMeasurable.norm.pow 2)
          ((|CV| + CV') ^ 2) (ae_of_all _ fun p => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add ((hCV p).trans (le_abs_self CV)) (hV_app_le p))) 2
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (h_int_v.const_mul _)
        (ae_of_all _ fun p => ?_)
      dsimp only
      rw [norm_mul, mul_pow, mul_comm (CW' ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW_le _) 2) (sq_nonneg _)
    have h_b2 : ∫ p, ‖μ₂[fun q => V_app q * (W (diagSmul (u ^ d)⁻¹ q) -
          W_0 (diagSmul (u ^ d)⁻¹ q)) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
        CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂ := by
      refine (condExp_l2_sq_le Y₂ hf2_m hf2_bdd).trans ?_
      have h_int_w : Integrable (fun p => ‖W (diagSmul (u ^ d)⁻¹ p) -
          W_0 (diagSmul (u ^ d)⁻¹ p)‖ ^ 2) μ₂ := by
        refine Integrable.of_bound
          (((hW_meas.sub hW_0_meas).comp hsm).aestronglyMeasurable.norm.pow 2)
          ((CW' + |CW0|) ^ 2) (ae_of_all _ fun p => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hW_le _) ((hCW0 _).trans (le_abs_self CW0)))) 2
      have h_le_shift : ∫ p, ‖V_app p * (W (diagSmul (u ^ d)⁻¹ p) -
            W_0 (diagSmul (u ^ d)⁻¹ p))‖ ^ 2 ∂μ₂ ≤
          CV' ^ 2 * ∫ p, ‖W (diagSmul (u ^ d)⁻¹ p) - W_0 (diagSmul (u ^ d)⁻¹ p)‖ ^ 2 ∂μ₂ := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (h_int_w.const_mul _)
          (ae_of_all _ fun p => ?_)
        dsimp only
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hV_app_le p) 2)
          (sq_nonneg _)
      refine h_le_shift.trans_eq ?_
      congr 1
      have hmp2 := relProdMeasure_diagSmul_measurePreserving Y hmp hmY_inv (u ^ d)⁻¹
      have h_int_map := integral_map (μ := relProdMeasure μ Y)
        (measurable_diagSmul (u ^ d)⁻¹).aemeasurable
        (f := fun p => ‖W p - W_0 p‖ ^ 2)
        ((hW_meas.sub hW_0_meas).norm.pow_const 2).aestronglyMeasurable
      change ∫ p, ‖W (diagSmul (u ^ d)⁻¹ p) - W_0 (diagSmul (u ^ d)⁻¹ p)‖ ^ 2
          ∂(relProdMeasure μ Y) =
        ∫ p, ‖W p - W_0 p‖ ^ 2 ∂(relProdMeasure μ Y)
      rw [← h_int_map, hmp2.map_eq]
    gcongr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))]
  have hN_list := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))] at hN_list
  have h_avg_le : ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
        ∫ p, ‖μ₂[fun q => V q * W (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ ≤
      3 * (CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂) +
      3 * (CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂) +
      3 * (((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
        ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
          Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂) := by
    have h_card_pos : (0 : ℝ) < (Ψ N).card := Nat.cast_pos.mpr (hΨ.nonempty N).card_pos
    calc ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
          ∫ p, ‖μ₂[fun q => V q * W (diagSmul (u ^ d)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂
        ≤ ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
            (3 * (CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂) +
            3 * (CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂) +
            3 * ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
              Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h_u_bound u) (by positivity)
      _ = 3 * (CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂) +
          3 * (CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂) +
          3 * (((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
            ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
              Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add,
            ← mul_assoc ((Ψ N).card : ℝ)⁻¹, inv_mul_cancel₀ h_card_pos.ne', one_mul,
            ← mul_assoc ((Ψ N).card : ℝ)⁻¹ ((Ψ N).card : ℝ),
            inv_mul_cancel₀ h_card_pos.ne', one_mul, ← Finset.mul_sum]
          ring
  have h_t1 : 3 * (CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂) < ε / 4 := by
    have h1 : 3 * (CW' ^ 2 * ∫ p, ‖V p - V_app p‖ ^ 2 ∂μ₂) < 3 * (CW' ^ 2 * δ₁ ^ 2) := by
      gcongr
    have h2 : 3 * (CW' ^ 2 * δ₁ ^ 2) = ε / 4 := by
      dsimp only [δ₁]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      ring
    linarith
  have h_t2 : 3 * (CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂) < ε / 4 := by
    have h1 : 3 * (CV' ^ 2 * ∫ p, ‖W p - W_0 p‖ ^ 2 ∂μ₂) < 3 * (CV' ^ 2 * (4 * δ₂ ^ 2)) := by
      gcongr
    have h2 : 3 * (CV' ^ 2 * (4 * δ₂ ^ 2)) = ε / 4 := by
      dsimp only [δ₂]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      ring
    linarith
  have h_t3 : 3 * (((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N,
      ∫ p, ‖μ₂[fun q => V_app q * W_0 (diagSmul (u ^ d)⁻¹ q) |
        Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂) < ε / 2 := by
    linarith
  linarith

/-! ### Part 4D: Van der Corput and Conditional Multiple Averages (Lemma 3.3) -/

private lemma finset_sum_sub_smul_norm_le {H : Type*} [NormedAddCommGroup H]
    (Φ : Finset KAlg) (h : KAlg) (f : KAlg → H) (hf_bdd : ∀ u, ‖f u‖ ≤ 1) :
    ‖∑ u ∈ Φ, f u - ∑ u ∈ Φ, f (h * u)‖ ≤ (((h • Φ) ∆ Φ).card : ℝ) := by
  have h_img : ∑ u ∈ Φ, f (h * u) = ∑ v ∈ h • Φ, f v := by
    rw [Finset.smul_finset_def]
    symm
    exact Finset.sum_image (fun x _ y _ hxy => mul_left_cancel hxy)
  rw [h_img]
  have h_split₁ : ∑ u ∈ Φ, f u = ∑ u ∈ (h • Φ) ∩ Φ, f u + ∑ u ∈ Φ \ (h • Φ), f u := by
    rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact disjoint_inf_sdiff)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_split₂ : ∑ v ∈ h • Φ, f v = ∑ v ∈ (h • Φ) ∩ Φ, f v + ∑ v ∈ (h • Φ) \ Φ, f v := by
    rw [← Finset.sum_union disjoint_inf_sdiff]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [h_split₁, h_split₂]
  have h_sub_eq : (∑ u ∈ (h • Φ) ∩ Φ, f u + ∑ u ∈ Φ \ (h • Φ), f u) -
      (∑ v ∈ (h • Φ) ∩ Φ, f v + ∑ v ∈ (h • Φ) \ Φ, f v) =
      ∑ u ∈ Φ \ (h • Φ), f u - ∑ v ∈ (h • Φ) \ Φ, f v := by
    abel
  rw [h_sub_eq]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ u ∈ Φ \ (h • Φ), f u‖ ≤ ((Φ \ (h • Φ)).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ Φ \ (h • Φ), ‖f u‖ ≤ ∑ _ ∈ Φ \ (h • Φ), (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => hf_bdd u
      _ = ((Φ \ (h • Φ)).card : ℝ) := by simp
  have h2 : ‖∑ v ∈ (h • Φ) \ Φ, f v‖ ≤ (((h • Φ) \ Φ).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ (h • Φ) \ Φ, ‖f v‖ ≤ ∑ _ ∈ (h • Φ) \ Φ, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ => hf_bdd v
      _ = (((h • Φ) \ Φ).card : ℝ) := by simp
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Nat.cast_add, add_comm]
  congr 1
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

private lemma van_der_corput_KAlg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : ℕ → Finset KAlg} (hΦ : IsFoelner Φ)
    {f : KAlg → H} (hf_bdd : ∀ u, ‖f u‖ ≤ 1)
    {a : KAlg → ℝ} (ha_nn : ∀ h, 0 ≤ a h)
    (ha_tend : ∀ {Ψ : ℕ → Finset KAlg}, IsFoelner Ψ →
      Tendsto (fun N => ((Ψ N).card : ℝ)⁻¹ * ∑ h ∈ Ψ N, a h) atTop (𝓝 0))
    (h_inner : ∀ (h : KAlg) {Ψ : ℕ → Finset KAlg}, IsFoelner Ψ → ∀ ε > 0,
      ∀ᶠ N in atTop, ‖((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ⟪f (h * u), f u⟫_ℂ‖ ≤ a h + ε) :
    Tendsto (fun N => ‖((Φ N).card : ℝ)⁻¹ • ∑ u ∈ Φ N, f u‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose M so that the double average of a(h₁ * h₂⁻¹) over Φ M is < ε / 8
  have h_max_ex : ∀ M : ℕ, ∃ h₂ ∈ Φ M, ∀ h ∈ Φ M,
      ∑ h₁ ∈ Φ M, a (h₁ * h⁻¹) ≤ ∑ h₁ ∈ Φ M, a (h₁ * h₂⁻¹) :=
    fun M => Finset.exists_max_image (Φ M) (fun h₂ => ∑ h₁ ∈ Φ M, a (h₁ * h₂⁻¹)) (hΦ.nonempty M)
  choose h₂_max hh₂_mem hh₂_max using h_max_ex
  let ΨM : ℕ → Finset KAlg := fun M => (h₂_max M)⁻¹ • Φ M
  have hΨM : IsFoelner ΨM := isFoelner_smul hΦ (fun M => (h₂_max M)⁻¹)
  have h_tend_max := ha_tend hΨM
  rw [Metric.tendsto_atTop] at h_tend_max
  obtain ⟨M, hM⟩ := h_tend_max (ε / 8) (by positivity)
  have hM0 := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => ha_nn _))] at hM0
  have h_card_ΨM : (ΨM M).card = (Φ M).card := by
    dsimp only [ΨM]
    exact Finset.card_smul_finset _ _
  have h_sum_ΨM : ∑ h ∈ ΨM M, a h = ∑ h₁ ∈ Φ M, a (h₁ * (h₂_max M)⁻¹) := by
    dsimp only [ΨM]
    rw [Finset.smul_finset_def, Finset.sum_image
      (fun x _ y _ hxy => by simpa [smul_eq_mul] using hxy)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [h_card_ΨM, h_sum_ΨM] at hM0
  let S : Finset KAlg := Φ M
  have hS_ne : S.Nonempty := hΦ.nonempty M
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have h_double_a : ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S, a (h₁ * h₂⁻¹) < ε / 8 := by
    have h_le : ∑ h₁ ∈ S, ∑ h₂ ∈ S, a (h₁ * h₂⁻¹) ≤
        S.card * ∑ h₁ ∈ S, a (h₁ * (h₂_max M)⁻¹) := by
      rw [Finset.sum_comm]
      calc ∑ h₂ ∈ S, ∑ h₁ ∈ S, a (h₁ * h₂⁻¹)
          ≤ ∑ _h₂ ∈ S, ∑ h₁ ∈ S, a (h₁ * (h₂_max M)⁻¹) :=
            Finset.sum_le_sum fun h₂ hh₂ => hh₂_max M h₂ hh₂
        _ = S.card * ∑ h₁ ∈ S, a (h₁ * (h₂_max M)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S, a (h₁ * h₂⁻¹)
        ≤ ((S.card : ℝ)⁻¹) ^ 2 * (S.card * ∑ h₁ ∈ S, a (h₁ * (h₂_max M)⁻¹)) :=
          mul_le_mul_of_nonneg_left h_le (sq_nonneg _)
      _ = (S.card : ℝ)⁻¹ * ∑ h₁ ∈ S, a (h₁ * (h₂_max M)⁻¹) := by
          field_simp
      _ < ε / 8 := hM0
  -- Step 2: Shift difference A N - B N → 0
  let A : ℕ → H := fun N => ((Φ N).card : ℝ)⁻¹ • ∑ u ∈ Φ N, f u
  let B : ℕ → H := fun N => ((Φ N).card : ℝ)⁻¹ • ∑ u ∈ Φ N, ((S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u))
  have h_diff_tend : ∀ᶠ N in atTop, ‖A N - B N‖ ^ 2 < ε / 8 := by
    have h_each : ∀ h ∈ S, ∀ᶠ N in atTop,
        ((Φ N).card : ℝ)⁻¹ * (((h • Φ N) ∆ Φ N).card : ℝ) < Real.sqrt (ε / 8) := by
      intro h _
      have hf := hΦ.foelner h
      rw [Metric.tendsto_atTop] at hf
      obtain ⟨N₁, hN₁⟩ := hf (Real.sqrt (ε / 8)) (Real.sqrt_pos.mpr (by positivity))
      refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
      have h_nonneg : 0 ≤ (((h • Φ N) ∆ Φ N).card : ℝ) / ((Φ N).card : ℝ) := by positivity
      have h1 := hN₁ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg, div_eq_inv_mul] at h1
      exact h1
    have h_all : ∀ᶠ N in atTop, ∀ h ∈ S,
        ((Φ N).card : ℝ)⁻¹ * (((h • Φ N) ∆ Φ N).card : ℝ) < Real.sqrt (ε / 8) := by
      have h_aux : ∀ T : Finset KAlg,
          (∀ h ∈ T, ∀ᶠ N in atTop,
            ((Φ N).card : ℝ)⁻¹ * (((h • Φ N) ∆ Φ N).card : ℝ) < Real.sqrt (ε / 8)) →
          ∀ᶠ N in atTop, ∀ h ∈ T,
            ((Φ N).card : ℝ)⁻¹ * (((h • Φ N) ∆ Φ N).card : ℝ) < Real.sqrt (ε / 8) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s _ ih =>
          refine ((hT a (Finset.mem_insert_self _ _)).and
            (ih fun h hh => hT h (Finset.mem_insert_of_mem hh))).mono fun N hN h hh => ?_
          rcases Finset.mem_insert.mp hh with rfl | hs
          · exact hN.1
          · exact hN.2 h hs
      exact h_aux S h_each
    refine h_all.mono fun N hN => ?_
    have h_eq : A N - B N = (S.card : ℝ)⁻¹ • ∑ h ∈ S,
        (((Φ N).card : ℝ)⁻¹ • (∑ u ∈ Φ N, f u - ∑ u ∈ Φ N, f (h * u))) := by
      dsimp only [A, B]
      have h_B : ∑ u ∈ Φ N, ((S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)) =
          (S.card : ℝ)⁻¹ • ∑ h ∈ S, ∑ u ∈ Φ N, f (h * u) := by
        rw [Finset.smul_sum]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
      have h_A : ∑ u ∈ Φ N, f u = (S.card : ℝ)⁻¹ • ∑ _h ∈ S, ∑ u ∈ Φ N, f u := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ S.card, smul_smul,
          inv_mul_cancel₀ hS_pos.ne', one_smul]
      rw [h_B]
      conv_lhs => rw [h_A]
      rw [← smul_sub, ← smul_sub, smul_comm ((Φ N).card : ℝ)⁻¹ (S.card : ℝ)⁻¹,
        ← Finset.sum_sub_distrib, Finset.smul_sum]
    rw [h_eq]
    have h_norm : ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S,
        (((Φ N).card : ℝ)⁻¹ • (∑ u ∈ Φ N, f u - ∑ u ∈ Φ N, f (h * u)))‖ < Real.sqrt (ε / 8) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hS_pos.le)).trans_lt ?_
      have h_sum_lt : ∑ h ∈ S, ‖((Φ N).card : ℝ)⁻¹ • (∑ u ∈ Φ N, f u - ∑ u ∈ Φ N, f (h * u))‖ <
          (S.card : ℝ) * Real.sqrt (ε / 8) := by
        calc ∑ h ∈ S, ‖((Φ N).card : ℝ)⁻¹ • (∑ u ∈ Φ N, f u - ∑ u ∈ Φ N, f (h * u))‖
            ≤ ∑ h ∈ S, ((Φ N).card : ℝ)⁻¹ * (((h • Φ N) ∆ Φ N).card : ℝ) := by
              refine Finset.sum_le_sum fun h _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              exact mul_le_mul_of_nonneg_left (finset_sum_sub_smul_norm_le (Φ N) h f hf_bdd)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ < ∑ _h ∈ S, Real.sqrt (ε / 8) := Finset.sum_lt_sum_of_nonempty hS_ne hN
          _ = (S.card : ℝ) * Real.sqrt (ε / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (S.card : ℝ)⁻¹ * ∑ h ∈ S, ‖((Φ N).card : ℝ)⁻¹ • (∑ u ∈ Φ N, f u - ∑ u ∈ Φ N, f (h * u))‖
          < (S.card : ℝ)⁻¹ * ((S.card : ℝ) * Real.sqrt (ε / 8)) :=
            mul_lt_mul_of_pos_left h_sum_lt (inv_pos.mpr hS_pos)
        _ = Real.sqrt (ε / 8) := by field_simp
    have h_sq := pow_lt_pow_left₀ h_norm (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h_sq
  -- Step 3: Bound ‖B N‖^2 < ε / 4 using h_inner
  have h_B_tend : ∀ᶠ N in atTop, ‖B N‖ ^ 2 < ε / 4 := by
    have h_each : ∀ p ∈ S ×ˢ S, ∀ᶠ N in atTop,
        ‖((p.2 • Φ N).card : ℝ)⁻¹ *
          ∑ v ∈ p.2 • Φ N, ⟪f ((p.1 * p.2⁻¹) * v), f v⟫_ℂ‖ ≤ a (p.1 * p.2⁻¹) + ε / 8 := by
      intro p _
      have hΨp : IsFoelner (fun N => p.2 • Φ N) := isFoelner_smul hΦ (fun _ => p.2)
      exact h_inner (p.1 * p.2⁻¹) hΨp (ε / 8) (by positivity)
    have h_all : ∀ᶠ N in atTop, ∀ p ∈ S ×ˢ S,
        ‖((p.2 • Φ N).card : ℝ)⁻¹ *
          ∑ v ∈ p.2 • Φ N, ⟪f ((p.1 * p.2⁻¹) * v), f v⟫_ℂ‖ ≤ a (p.1 * p.2⁻¹) + ε / 8 := by
      have h_aux : ∀ T : Finset (KAlg × KAlg),
          (∀ p ∈ T, ∀ᶠ N in atTop,
            ‖((p.2 • Φ N).card : ℝ)⁻¹ *
              ∑ v ∈ p.2 • Φ N, ⟪f ((p.1 * p.2⁻¹) * v), f v⟫_ℂ‖ ≤ a (p.1 * p.2⁻¹) + ε / 8) →
          ∀ᶠ N in atTop, ∀ p ∈ T,
            ‖((p.2 • Φ N).card : ℝ)⁻¹ *
              ∑ v ∈ p.2 • Φ N, ⟪f ((p.1 * p.2⁻¹) * v), f v⟫_ℂ‖ ≤ a (p.1 * p.2⁻¹) + ε / 8 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert p s _ ih =>
          refine ((hT p (Finset.mem_insert_self _ _)).and
            (ih fun q hq => hT q (Finset.mem_insert_of_mem hq))).mono
            fun N hN q hq => ?_
          rcases Finset.mem_insert.mp hq with rfl | hs
          · exact hN.1
          · exact hN.2 q hs
      exact h_aux (S ×ˢ S) h_each
    refine h_all.mono fun N hN => ?_
    have hΦ_pos : (0 : ℝ) < (Φ N).card := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
    have h_B_sq : ‖B N‖ ^ 2 ≤ ((Φ N).card : ℝ)⁻¹ *
        ∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 := by
      dsimp only [B]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΦ_pos.le), mul_pow]
      have h_cs : ‖∑ u ∈ Φ N, (S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 ≤
          ((Φ N).card : ℝ) * ∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 := by
        calc ‖∑ u ∈ Φ N, (S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2
            ≤ (∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ ((Φ N).card : ℝ) * ∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
      calc ((Φ N).card : ℝ)⁻¹ ^ 2 * ‖∑ u ∈ Φ N, (S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2
          ≤ ((Φ N).card : ℝ)⁻¹ ^ 2 *
              (((Φ N).card : ℝ) * ∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_cs (sq_nonneg _)
        _ = ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 := by
            field_simp
    have h_expand : ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 =
        ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S,
          (((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re) := by
      have h_u : ∀ u : KAlg, ‖(S.card : ℝ)⁻¹ • ∑ h ∈ S, f (h * u)‖ ^ 2 =
          ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S, (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re := by
        intro u
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), mul_pow,
          norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [inner_sum, map_sum]
        rfl
      simp_rw [h_u]
      rw [← Finset.mul_sum, mul_left_comm ((Φ N).card : ℝ)⁻¹ ((S.card : ℝ)⁻¹ ^ 2)]
      have h_lhs1 : ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ∑ h₁ ∈ S, ∑ h₂ ∈ S,
            (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re =
          ∑ h₁ ∈ S, ∑ h₂ ∈ S, ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
            (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [h_lhs1]
    have h_term_le : ∀ h₁ ∈ S, ∀ h₂ ∈ S,
        ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re ≤
          a (h₁ * h₂⁻¹) + ε / 8 := by
      intro h₁ hh₁ h₂ hh₂
      have h_eq_c : (((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re) =
          ((((h₂ • Φ N).card : ℝ)⁻¹ : ℝ) *
            ∑ v ∈ h₂ • Φ N, ⟪f ((h₁ * h₂⁻¹) * v), f v⟫_ℂ).re := by
        have h_card : (h₂ • Φ N).card = (Φ N).card := Finset.card_smul_finset _ _
        have h_sum : ∑ v ∈ h₂ • Φ N, ⟪f ((h₁ * h₂⁻¹) * v), f v⟫_ℂ =
            ∑ u ∈ Φ N, ⟪f (h₁ * u), f (h₂ * u)⟫_ℂ := by
          rw [Finset.smul_finset_def, Finset.sum_image
            (fun x _ y _ hxy => by simpa [smul_eq_mul] using hxy)]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [smul_eq_mul, mul_assoc, inv_mul_cancel_left]
        rw [h_card, h_sum]
        simp only [Complex.re_ofReal_mul, Complex.re_sum]
      rw [h_eq_c]
      exact (Complex.re_le_norm _).trans (hN (h₁, h₂) (Finset.mem_product.mpr ⟨hh₁, hh₂⟩))
    calc ‖B N‖ ^ 2
        ≤ ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S,
            (((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, (⟪f (h₁ * u), f (h₂ * u)⟫_ℂ).re) :=
          h_B_sq.trans_eq h_expand
      _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S, (a (h₁ * h₂⁻¹) + ε / 8) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ hh₁ =>
            Finset.sum_le_sum fun h₂ hh₂ => h_term_le h₁ hh₁ h₂ hh₂) (sq_nonneg _)
      _ = ((S.card : ℝ)⁻¹) ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S, a (h₁ * h₂⁻¹) + ε / 8 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [mul_add]
          congr 1
          field_simp
      _ < ε / 8 + ε / 8 := add_lt_add_of_lt_of_le h_double_a le_rfl
      _ = ε / 4 := by ring
  -- Combine Steps 2 and 3
  have h_comb := h_diff_tend.and h_B_tend
  rw [Filter.eventually_atTop] at h_comb
  obtain ⟨N₀, hN₀⟩ := h_comb
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  have h_tri : ‖A N‖ ^ 2 ≤ 2 * ‖A N - B N‖ ^ 2 + 2 * ‖B N‖ ^ 2 := by
    have hn : ‖A N‖ ^ 2 ≤ (‖A N - B N‖ + ‖B N‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le (A N - B N) (B N)) 2
    nlinarith [sq_nonneg (‖A N - B N‖ - ‖B N‖)]
  change ‖A N‖ ^ 2 < ε
  linarith

private lemma fin_prod_sub_eq_sum_telescope {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (a b : Fin m → R),
      ∏ i : Fin m, a i - ∏ i : Fin m, b i =
        ∑ i : Fin m, (∏ j : Fin m, if j < i then b j else if j = i then a i - b i else a j) := by
  intro m a b
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have h_split : (∏ i : Fin m, a i.castSucc) * a (Fin.last m) -
        (∏ i : Fin m, b i.castSucc) * b (Fin.last m) =
        (∏ i : Fin m, a i.castSucc - ∏ i : Fin m, b i.castSucc) * a (Fin.last m) +
        (∏ i : Fin m, b i.castSucc) * (a (Fin.last m) - b (Fin.last m)) := by ring
    rw [h_split, ih (fun i => a i.castSucc) (fun i => b i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_castSucc]
      have h_last : ¬ (Fin.last m < i.castSucc) ∧ Fin.last m ≠ i.castSucc :=
        ⟨not_lt.mpr (Fin.le_last _), (Fin.castSucc_lt_last i).ne'⟩
      simp only [h_last.1, ↓reduceIte, h_last.2]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      have h_last_self : ¬ (Fin.last m < Fin.last m) := lt_irrefl _
      simp only [h_last_self, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.castSucc_lt_last]

private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg_int : Integrable g μ) (hg_nn : ∀ p, 0 ≤ g p)
    (hg_sq : Integrable (fun p => g p ^ 2) μ) :
    ∫ p, g p ∂μ ≤ Real.sqrt (∫ p, g p ^ 2 ∂μ) := by
  have h_var : 0 ≤ ∫ p, (g p - ∫ q, g q ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h_exp : ∫ p, (g p - ∫ q, g q ∂μ) ^ 2 ∂μ =
      ∫ p, g p ^ 2 ∂μ - (∫ q, g q ∂μ) ^ 2 := by
    let f1 : α → ℝ := fun p => g p ^ 2
    let f2 : α → ℝ := fun p => (2 * ∫ q, g q ∂μ) * g p
    let f3 : α → ℝ := fun _ => (∫ q, g q ∂μ) ^ 2
    have h1 : ∫ p, (g p - ∫ q, g q ∂μ) ^ 2 ∂μ = ∫ p, (f1 - f2) p + f3 p ∂μ :=
      integral_congr_ae (ae_of_all _ fun p => by
        simp only [f1, f2, f3, Pi.sub_apply]
        ring)
    have h_sub_int : Integrable (f1 - f2) μ := hg_sq.sub (hg_int.const_mul _)
    have h_sub_eq : ∫ p, (f1 - f2) p ∂μ = ∫ p, f1 p ∂μ - ∫ p, f2 p ∂μ :=
      integral_sub hg_sq (hg_int.const_mul _)
    rw [h1, integral_add h_sub_int (integrable_const _), h_sub_eq,
      integral_const_mul, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  rw [h_exp] at h_var
  have h_sq : (∫ p, g p ∂μ) ^ 2 ≤ ∫ p, g p ^ 2 ∂μ := by linarith
  calc ∫ p, g p ∂μ = Real.sqrt ((∫ p, g p ∂μ) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg hg_nn)).symm
    _ ≤ Real.sqrt (∫ p, g p ^ 2 ∂μ) := Real.sqrt_le_sqrt h_sq

private lemma van_der_corput_relProd_inner {μ : Measure D} [IsProbabilityMeasure μ] (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (k : ℕ)
    (h_ih : ∀ {Ψ : ℕ → Finset KAlg}, IsFoelner Ψ →
      ∀ (n : Fin (k + 1) → ℤ), (∀ j, n j ≠ 0) → Function.Injective n →
      ∀ (F : Fin (k + 1) → D × D → ℂ), (∀ j, Measurable (F j)) → (∀ j p, ‖F j p‖ ≤ 1) →
      ∀ (j₀ : Fin (k + 1)),
        (relProdMeasure μ Y)[F j₀ | Y.toMeasurableSpace.prod Y.toMeasurableSpace] =ᵐ[
          relProdMeasure μ Y] 0 →
      Tendsto (fun N => ∫ p, ‖((Ψ N).card : ℝ)⁻¹ *
        ∑ u ∈ Ψ N, ∏ j : Fin (k + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖ ^ 2 ∂(relProdMeasure μ Y))
        atTop (𝓝 0))
    (n : Fin (k + 2) → ℤ) (_hn_ne : ∀ j, n j ≠ 0) (hn_inj : Function.Injective n)
    (F : Fin (k + 2) → D × D → ℂ) (hF_meas : ∀ j, Measurable (F j))
    (hF_bdd : ∀ j p, ‖F j p‖ ≤ 1)
    (j₀ j₁ : Fin (k + 2)) (_hj₁ : j₀ ≠ j₁) (i₀ : Fin (k + 1)) (hi₀ : j₁.succAbove i₀ = j₀)
    (h_f_mem : ∀ u : KAlg,
      MemLp (fun p => ∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p)) 2 (relProdMeasure μ Y))
    (h : KAlg) {Ψ' : ℕ → Finset KAlg} (hΨ' : IsFoelner Ψ') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop,
      ‖((Ψ' N).card : ℝ)⁻¹ *
        ∑ u ∈ Ψ' N, ⟪(h_f_mem (h * u)).toLp _, (h_f_mem u).toLp _⟫_ℂ‖ ≤
        Real.sqrt (∫ p, ‖(relProdMeasure μ Y)[fun q =>
          star (F j₀ q) * F j₀ (diagSmul (h ^ n j₀)⁻¹ q) |
            Y.toMeasurableSpace.prod Y.toMeasurableSpace] p‖ ^ 2 ∂(relProdMeasure μ Y)) + ε := by
  let μ₂ := relProdMeasure μ Y
  let Y₂ : SubSigma (D × D) :=
    ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
      sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
        (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
  have hmp₂ := relProdMeasure_diagSmul_measurePreserving Y hmp hmY_inv
  let f : KAlg → Lp ℂ 2 μ₂ := fun u => (h_f_mem u).toLp _
  let a_h : ℝ := Real.sqrt (∫ p, ‖μ₂[fun q =>
    star (F j₀ q) * F j₀ (diagSmul (h ^ n j₀)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂)
  have ha_nn : 0 ≤ a_h := Real.sqrt_nonneg _
  let B : Fin (k + 2) → D × D → ℂ := fun j q =>
    star (F j q) * F j (diagSmul (h ^ n j)⁻¹ q)
  have hB_meas : ∀ j, Measurable (B j) := fun j =>
    (continuous_star.measurable.comp (hF_meas j)).mul
      ((hF_meas j).comp (measurable_diagSmul _))
  have hB_bdd : ∀ j q, ‖B j q‖ ≤ 1 := fun j q => by
    dsimp only [B]
    rw [norm_mul, norm_star]
    exact (mul_le_mul (hF_bdd j q) (hF_bdd j _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let m : Fin (k + 1) → ℤ := fun i => n (j₁.succAbove i) - n j₁
  have hm_ne : ∀ i, m i ≠ 0 := fun i hi =>
    (Fin.succAbove_ne j₁ i) (hn_inj (sub_eq_zero.mp hi))
  have hm_inj : Function.Injective m := fun i₁ i₂ hi =>
    Fin.succAbove_right_injective (hn_inj (sub_left_inj.mp hi))
  let C_fn : Fin (k + 1) → D × D → ℂ := fun i =>
    μ₂[B (j₁.succAbove i) | Y₂.toMeasurableSpace]
  have hC_meas : ∀ i, Measurable (C_fn i) := fun i =>
    (stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)).measurable.mono Y₂.le_ambient le_rfl
  have hC_bdd : ∀ i, ∀ᵐ p ∂μ₂, ‖C_fn i p‖ ≤ 1 := fun i =>
    condExp_norm_le_of_bdd μ₂ Y₂ (hB_meas (j₁.succAbove i)) (hB_bdd (j₁.succAbove i))
  let C_tr : Fin (k + 1) → D × D → ℂ := fun i p =>
    if ‖C_fn i p‖ ≤ 1 then C_fn i p else 0
  have hC_tr_meas : ∀ i, Measurable (C_tr i) := fun i =>
    Measurable.ite (measurableSet_le (hC_meas i).norm measurable_const)
      (hC_meas i) measurable_const
  have hC_tr_bdd : ∀ i p, ‖C_tr i p‖ ≤ 1 := fun i p => by
    dsimp only [C_tr]
    split_ifs with h1
    · exact h1
    · simp
  have hC_tr_ae : ∀ i, C_tr i =ᵐ[μ₂] C_fn i := fun i => by
    filter_upwards [hC_bdd i] with p hp
    simp [C_tr, hp]
  let R_tr : Fin (k + 1) → D × D → ℂ := fun i p =>
    B (j₁.succAbove i) p - C_tr i p
  have hR_tr_meas : ∀ i, Measurable (R_tr i) := fun i =>
    (hB_meas (j₁.succAbove i)).sub (hC_tr_meas i)
  have hR_tr_bdd : ∀ i p, ‖R_tr i p‖ ≤ 2 := fun i p =>
    (norm_sub_le _ _).trans (by linarith [hB_bdd (j₁.succAbove i) p, hC_tr_bdd i p])
  have hR_tr_zero : ∀ i, μ₂[R_tr i | Y₂.toMeasurableSpace] =ᵐ[μ₂] 0 := by
    intro i
    have hB_int : Integrable (B (j₁.succAbove i)) μ₂ :=
      Integrable.of_bound (hB_meas (j₁.succAbove i)).aestronglyMeasurable 1
        (ae_of_all μ₂ (hB_bdd (j₁.succAbove i)))
    have hC_int : Integrable (C_tr i) μ₂ :=
      Integrable.of_bound (hC_tr_meas i).aestronglyMeasurable 1
        (ae_of_all μ₂ (hC_tr_bdd i))
    have h_sub := condExp_sub (μ := μ₂) (m := Y₂.toMeasurableSpace) hB_int hC_int
    have h_c_eq : μ₂[C_tr i | Y₂.toMeasurableSpace] =ᵐ[μ₂] C_fn i := by
      have h1 := condExp_congr_ae (hC_tr_ae i) (m := Y₂.toMeasurableSpace) (μ := μ₂)
      have h2 : μ₂[C_fn i | Y₂.toMeasurableSpace] =ᵐ[μ₂] C_fn i := by
        rw [condExp_of_stronglyMeasurable Y₂.le_ambient
          (stronglyMeasurable_condExp (m := Y₂.toMeasurableSpace)) integrable_condExp]
      exact h1.trans h2
    filter_upwards [h_sub, h_c_eq] with p hp1 hp2
    change μ₂[B (j₁.succAbove i) - C_tr i | Y₂.toMeasurableSpace] p = 0
    rw [hp1, Pi.sub_apply, hp2, sub_self]
  have h_tele_tend : ∀ t : Fin (k + 1),
      Tendsto (fun N => ∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
        ∏ i : Fin (k + 1), (if i < t then C_tr i else if i = t then R_tr t else
          B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ^ 2 ∂μ₂) atTop (𝓝 0) := by
    intro t
    let G : Fin (k + 1) → D × D → ℂ := fun i =>
      ((2 : ℝ)⁻¹ : ℂ) • (if i < t then C_tr i else if i = t then R_tr t else
        B (j₁.succAbove i))
    have hG_meas : ∀ i, Measurable (G i) := fun i => by
      dsimp only [G]
      split_ifs
      · exact (hC_tr_meas i).const_smul _
      · exact (hR_tr_meas t).const_smul _
      · exact (hB_meas (j₁.succAbove i)).const_smul _
    have hG_bdd : ∀ i p, ‖G i p‖ ≤ 1 := fun i p => by
      dsimp only [G]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      split_ifs
      · linarith [hC_tr_bdd i p]
      · linarith [hR_tr_bdd t p]
      · linarith [hB_bdd (j₁.succAbove i) p]
    have hG_zero : μ₂[G t | Y₂.toMeasurableSpace] =ᵐ[μ₂] 0 := by
      have h_eq : G t = ((2 : ℝ)⁻¹ : ℂ) • R_tr t := by
        dsimp only [G]
        simp
      have h_cs := condExp_smul (μ := μ₂) (m := Y₂.toMeasurableSpace) ((2 : ℝ)⁻¹ : ℂ) (R_tr t)
      rw [h_eq]
      filter_upwards [h_cs, hR_tr_zero t] with p hp1 hp2
      rw [hp1, Pi.smul_apply, hp2, Pi.zero_apply, smul_zero]
    have h_ih_t := h_ih hΨ' m hm_ne hm_inj G hG_meas hG_bdd t hG_zero
    have h_scale := h_ih_t.const_mul ((2 ^ (k + 1) : ℝ) ^ 2)
    simp only [mul_zero] at h_scale
    refine h_scale.congr fun N => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h_prod_eq : ∀ u : KAlg,
        ∏ i : Fin (k + 1), (if i < t then C_tr i else if i = t then R_tr t else
          B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p) =
        ((2 ^ (k + 1) : ℝ) : ℂ) * ∏ i : Fin (k + 1), G i (diagSmul (u ^ m i)⁻¹ p) := by
      intro u
      dsimp only [G]
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have h_inv : ((2 : ℂ) ^ (k + 1)) * ((2 : ℂ)⁻¹ ^ (k + 1)) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      push_cast
      rw [← mul_assoc, h_inv, one_mul]
    simp_rw [h_prod_eq, ← Finset.mul_sum]
    rw [← mul_pow]
    conv_lhs =>
      rw [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1)),
        ← Complex.norm_real, ← norm_mul]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (mul_left_comm _ _ _)
  have h_all_tele : ∀ᶠ N in atTop,
      ∑ t : Fin (k + 1), Real.sqrt (∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
        ∏ i : Fin (k + 1), (if i < t then C_tr i else if i = t then R_tr t else
          B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ^ 2 ∂μ₂) ≤ ε := by
    have h_each : ∀ t ∈ (Finset.univ : Finset (Fin (k + 1))), ∀ᶠ N in atTop,
        Real.sqrt (∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
          ∏ i : Fin (k + 1), (if i < t then C_tr i else if i = t then R_tr t else
            B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ^ 2 ∂μ₂) ≤
          ε / (k + 1) := by
      intro t _
      have ht := (h_tele_tend t).sqrt
      simp only [Real.sqrt_zero] at ht
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨N₀, hN₀⟩ := ht (ε / (k + 1)) (by positivity)
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
      have h1 := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      exact h1.le
    have h_aux : ∀ T : Finset (Fin (k + 1)),
        (∀ t ∈ T, ∀ᶠ N in atTop,
          Real.sqrt (∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
            ∏ i : Fin (k + 1), (if i < t then C_tr i else if i = t then R_tr t else
              B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ^ 2 ∂μ₂) ≤
            ε / (k + 1)) →
        ∀ᶠ N in atTop, ∀ t ∈ T,
          Real.sqrt (∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
            ∏ i : Fin (k + 1), (if i < t then C_tr i else if i = t then R_tr t else
              B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ^ 2 ∂μ₂) ≤
            ε / (k + 1) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert t s _ ih_t =>
        refine ((hT t (Finset.mem_insert_self _ _)).and
          (ih_t fun t' ht' => hT t' (Finset.mem_insert_of_mem ht'))).mono
          fun N hN t' ht' => ?_
        rcases Finset.mem_insert.mp ht' with rfl | hs
        · exact hN.1
        · exact hN.2 t' hs
    refine (h_aux Finset.univ h_each).mono fun N hN => ?_
    calc ∑ t : Fin (k + 1), Real.sqrt _
        ≤ ∑ _t : Fin (k + 1), (ε / (k + 1)) :=
          Finset.sum_le_sum fun t ht => hN t ht
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  refine h_all_tele.mono fun N hN => ?_
  have h_inner_eq : ∀ u : KAlg,
      ⟪f u, f (h * u)⟫_ℂ = ∫ p, B j₁ p * ∏ i : Fin (k + 1),
        B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) ∂μ₂ := by
    intro u
    rw [L2.inner_def (𝕜 := ℂ)]
    have h_ae : (fun p => ⟪(f u : D × D → ℂ) p, (f (h * u) : D × D → ℂ) p⟫_ℂ) =ᵐ[μ₂]
        fun p => ∏ j : Fin (k + 2), B j (diagSmul (u ^ n j)⁻¹ p) := by
      filter_upwards [MemLp.coeFn_toLp (h_f_mem u),
        MemLp.coeFn_toLp (h_f_mem (h * u))] with p hp1 hp2
      rw [RCLike.inner_apply, hp1, hp2, ← Complex.star_def, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [B]
      rw [mul_comm (F j (diagSmul ((h * u) ^ n j)⁻¹ p)), mul_zpow, mul_inv,
        ← diagSmul_mul]
    rw [integral_congr_ae h_ae]
    have h_shift := hmp₂ (u ^ n j₁)
    have h_int_B : Integrable (fun p => ∏ j : Fin (k + 2), B j (diagSmul (u ^ n j)⁻¹ p)) μ₂ := by
      refine Integrable.of_bound (Finset.measurable_prod Finset.univ fun j _ =>
        (hB_meas j).comp (measurable_diagSmul _)).aestronglyMeasurable 1
        (ae_of_all _ fun p => ?_)
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hB_bdd j _
    have h_int_B_map : AEStronglyMeasurable
        (fun p => ∏ j : Fin (k + 2), B j (diagSmul (u ^ n j)⁻¹ p))
        (Measure.map (diagSmul (u ^ n j₁)) μ₂) := by
      rw [h_shift.map_eq]
      exact h_int_B.aestronglyMeasurable
    have h_map := integral_map (μ := μ₂) (measurable_diagSmul (u ^ n j₁)).aemeasurable
      (f := fun p => ∏ j : Fin (k + 2), B j (diagSmul (u ^ n j)⁻¹ p))
      h_int_B_map
    rw [h_shift.map_eq] at h_map
    rw [h_map]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    beta_reduce
    rw [Fin.prod_univ_succAbove _ j₁]
    congr 1
    · rw [← diagSmul_mul, inv_mul_cancel, diagSmul_one]
    · refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [m]
      rw [← diagSmul_mul, zpow_sub, mul_inv_rev, inv_inv, mul_comm]
  have h_conj_norm : ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ⟪f (h * u), f u⟫_ℂ‖ =
      ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ⟪f u, f (h * u)⟫_ℂ‖ := by
    have h_star : ((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ⟪f (h * u), f u⟫_ℂ =
        star (((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ⟪f u, f (h * u)⟫_ℂ) := by
      rw [Complex.star_def, map_mul, map_sum, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      exact (inner_conj_symm (f (h * u)) (f u)).symm
    rw [h_star, norm_star]
  rw [h_conj_norm]
  simp_rw [h_inner_eq]
  have h_int_sum : ∑ u ∈ Ψ' N, ∫ p, B j₁ p * ∏ i : Fin (k + 1),
        B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) ∂μ₂ =
      ∫ p, B j₁ p * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
        B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) ∂μ₂ := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [Finset.mul_sum]
    · intro u _
      exact Integrable.of_bound ((hB_meas j₁).mul (Finset.measurable_prod Finset.univ
        fun i _ => (hB_meas (j₁.succAbove i)).comp (measurable_diagSmul _))).aestronglyMeasurable
        1 (ae_of_all _ fun p => by
          rw [norm_mul, norm_prod]
          exact (mul_le_mul (hB_bdd j₁ p)
            (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hB_bdd _ _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [h_int_sum, ← integral_const_mul]
  let S_C : D × D → ℂ := fun p => ((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
    ∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p)
  let S_err : D × D → ℂ := fun p => ((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N,
    (∏ i : Fin (k + 1), B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) -
     ∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p))
  have h_split_int : ∫ p, ((Ψ' N).card : ℝ)⁻¹ * (B j₁ p * ∑ u ∈ Ψ' N,
        ∏ i : Fin (k + 1), B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p)) ∂μ₂ =
      ∫ p, B j₁ p * S_C p ∂μ₂ + ∫ p, B j₁ p * S_err p ∂μ₂ := by
    have h_eq_p : ∀ p, ((Ψ' N).card : ℝ)⁻¹ * (B j₁ p * ∑ u ∈ Ψ' N,
        ∏ i : Fin (k + 1), B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p)) =
        B j₁ p * S_C p + B j₁ p * S_err p := by
      intro p
      dsimp only [S_C, S_err]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
      simp_rw [add_sub_cancel]
      ring
    simp_rw [h_eq_p]
    refine integral_add ?_ ?_
    · exact Integrable.of_bound ((hB_meas j₁).mul (Measurable.const_mul
        (Finset.measurable_sum _ fun u _ => Finset.measurable_prod _ fun i _ =>
          (hC_tr_meas i).comp (measurable_diagSmul _)) _)).aestronglyMeasurable
        1 (ae_of_all _ fun p => by
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hB_bdd j₁ p)).trans ?_
          dsimp only [S_C]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          have h_pos : (0 : ℝ) < (Ψ' N).card := Nat.cast_pos.mpr (hΨ'.nonempty N).card_pos
          refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
            (inv_nonneg.mpr h_pos.le)).trans_eq (inv_mul_cancel₀ h_pos.ne')
          calc ∑ u ∈ Ψ' N, ‖∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p)‖
              ≤ ∑ _u ∈ Ψ' N, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
                rw [norm_prod]
                exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hC_tr_bdd i _
            _ = (Ψ' N).card := by simp)
    · exact Integrable.of_bound ((hB_meas j₁).mul (Measurable.const_mul
        (Finset.measurable_sum _ fun u _ =>
          (Finset.measurable_prod _ fun i _ =>
            (hB_meas (j₁.succAbove i)).comp (measurable_diagSmul _)).sub
          (Finset.measurable_prod _ fun i _ =>
            (hC_tr_meas i).comp (measurable_diagSmul _))) _)).aestronglyMeasurable
        2 (ae_of_all _ fun p => by
          rw [norm_mul]
          have h_pos : (0 : ℝ) < (Ψ' N).card := Nat.cast_pos.mpr (hΨ'.nonempty N).card_pos
          have hS : ‖S_err p‖ ≤ 2 := by
            dsimp only [S_err]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
            have h_sum_le : ‖∑ u ∈ Ψ' N,
                (∏ i : Fin (k + 1), B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) -
                 ∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p))‖ ≤
                ((Ψ' N).card : ℝ) * 2 := by
              refine (norm_sum_le _ _).trans ?_
              calc ∑ u ∈ Ψ' N, ‖∏ i : Fin (k + 1), B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) -
                    ∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p)‖
                  ≤ ∑ _u ∈ Ψ' N, (2 : ℝ) := Finset.sum_le_sum fun u _ => by
                    refine (norm_sub_le _ _).trans ?_
                    rw [norm_prod, norm_prod]
                    have h1 : ∏ i : Fin (k + 1), ‖B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p)‖ ≤
                        1 :=
                      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hB_bdd _ _
                    have h2 : ∏ i : Fin (k + 1), ‖C_tr i (diagSmul (u ^ m i)⁻¹ p)‖ ≤ 1 :=
                      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hC_tr_bdd i _
                    linarith
                _ = ((Ψ' N).card : ℝ) * 2 := by simp
            calc ((Ψ' N).card : ℝ)⁻¹ * ‖∑ u ∈ Ψ' N, _‖
                ≤ ((Ψ' N).card : ℝ)⁻¹ * (((Ψ' N).card : ℝ) * 2) :=
                  mul_le_mul_of_nonneg_left h_sum_le (inv_nonneg.mpr h_pos.le)
              _ = 2 := by field_simp
          calc ‖B j₁ p‖ * ‖S_err p‖ ≤ 1 * 2 :=
                mul_le_mul (hB_bdd j₁ p) hS (norm_nonneg _) zero_le_one
            _ = 2 := one_mul 2)
  rw [h_split_int]
  have h_SC_bound : ‖∫ p, B j₁ p * S_C p ∂μ₂‖ ≤ a_h := by
    have h_pos : (0 : ℝ) < (Ψ' N).card := Nat.cast_pos.mpr (hΨ'.nonempty N).card_pos
    have h_int_SC : Integrable (fun p => ‖S_C p‖) μ₂ := by
      refine Integrable.of_bound (Measurable.const_mul (Finset.measurable_sum _ fun u _ =>
        Finset.measurable_prod _ fun i _ =>
          (hC_tr_meas i).comp (measurable_diagSmul _)) _).aestronglyMeasurable.norm
        1 (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [S_C]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
        (inv_nonneg.mpr h_pos.le)).trans_eq (inv_mul_cancel₀ h_pos.ne')
      calc ∑ u ∈ Ψ' N, ‖∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p)‖
          ≤ ∑ _u ∈ Ψ' N, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hC_tr_bdd i _
        _ = (Ψ' N).card := by simp
    have h1 : ‖∫ p, B j₁ p * S_C p ∂μ₂‖ ≤ ∫ p, ‖S_C p‖ ∂μ₂ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) h_int_SC
        (ae_of_all _ fun p => ?_)
      dsimp only
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB_bdd j₁ p)
    have h2 : ∫ p, ‖S_C p‖ ∂μ₂ ≤ ∫ p, ‖C_tr i₀ p‖ ∂μ₂ := by
      have h_pt : ∀ p, ‖S_C p‖ ≤ ((Ψ' N).card : ℝ)⁻¹ *
          ∑ u ∈ Ψ' N, ‖C_tr i₀ (diagSmul (u ^ m i₀)⁻¹ p)‖ := by
        intro p
        dsimp only [S_C]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
          (inv_nonneg.mpr h_pos.le)
        refine Finset.sum_le_sum fun u _ => ?_
        rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hC_tr_bdd i _)
      have h_int_rhs : Integrable (fun p => ((Ψ' N).card : ℝ)⁻¹ *
          ∑ u ∈ Ψ' N, ‖C_tr i₀ (diagSmul (u ^ m i₀)⁻¹ p)‖) μ₂ := by
        refine Integrable.const_mul (integrable_finsetSum _ fun u _ => ?_) _
        exact Integrable.of_bound
          ((hC_tr_meas i₀).comp (measurable_diagSmul _)).aestronglyMeasurable.norm
          1 (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hC_tr_bdd i₀ _)
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) h_int_rhs
        (ae_of_all _ h_pt)).trans_eq ?_
      rw [integral_const_mul]
      have h_sum_int : ∫ p, ∑ u ∈ Ψ' N, ‖C_tr i₀ (diagSmul (u ^ m i₀)⁻¹ p)‖ ∂μ₂ =
          ∑ u ∈ Ψ' N, ∫ p, ‖C_tr i₀ (diagSmul (u ^ m i₀)⁻¹ p)‖ ∂μ₂ :=
        integral_finsetSum _ (fun u _ =>
          Integrable.of_bound ((hC_tr_meas i₀).comp
            (measurable_diagSmul _)).aestronglyMeasurable.norm 1
            (ae_of_all _ fun p => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hC_tr_bdd i₀ _))
      rw [h_sum_int]
      have h_shift_i₀ : ∀ u : KAlg,
          ∫ p, ‖C_tr i₀ (diagSmul (u ^ m i₀)⁻¹ p)‖ ∂μ₂ = ∫ p, ‖C_tr i₀ p‖ ∂μ₂ := by
        intro u
        have hmp_u := hmp₂ (u ^ m i₀)⁻¹
        have h_im := integral_map (μ := μ₂) (measurable_diagSmul (u ^ m i₀)⁻¹).aemeasurable
          (f := fun p => ‖C_tr i₀ p‖) (hC_tr_meas i₀).aestronglyMeasurable.norm
        rw [hmp_u.map_eq] at h_im
        exact h_im.symm
      simp_rw [h_shift_i₀, Finset.sum_const, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ h_pos.ne']
    have h3 : ∫ p, ‖C_tr i₀ p‖ ∂μ₂ ≤ Real.sqrt (∫ p, ‖C_tr i₀ p‖ ^ 2 ∂μ₂) :=
      integral_le_sqrt_integral_sq
        (Integrable.of_bound (hC_tr_meas i₀).aestronglyMeasurable.norm 1
          (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hC_tr_bdd i₀ p))
        (fun _ => norm_nonneg _)
        (Integrable.of_bound ((hC_tr_meas i₀).norm.pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) (hC_tr_bdd i₀ p) 2
            simpa using hsq))
    have h4 : ∫ p, ‖C_tr i₀ p‖ ^ 2 ∂μ₂ = a_h ^ 2 := by
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      refine integral_congr_ae ?_
      filter_upwards [hC_tr_ae i₀] with p hp
      dsimp only [C_fn, B] at hp
      rw [hp, hi₀]
    calc ‖∫ p, B j₁ p * S_C p ∂μ₂‖
        ≤ ∫ p, ‖C_tr i₀ p‖ ∂μ₂ := h1.trans h2
      _ ≤ Real.sqrt (∫ p, ‖C_tr i₀ p‖ ^ 2 ∂μ₂) := h3
      _ = a_h := by rw [h4, Real.sqrt_sq ha_nn]
  have h_err_bound : ‖∫ p, B j₁ p * S_err p ∂μ₂‖ ≤ ε := by
    have h_pos : (0 : ℝ) < (Ψ' N).card := Nat.cast_pos.mpr (hΨ'.nonempty N).card_pos
    have h_tele_p : ∀ p : D × D, S_err p = ∑ t : Fin (k + 1),
        (((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
          (if i < t then C_tr i else if i = t then R_tr t else
            B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)) := by
      intro p
      dsimp only [S_err]
      have h_u : ∀ u : KAlg,
          (∏ i : Fin (k + 1), B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p) -
           ∏ i : Fin (k + 1), C_tr i (diagSmul (u ^ m i)⁻¹ p)) =
          ∑ t : Fin (k + 1), ∏ i : Fin (k + 1),
            (if i < t then C_tr i else if i = t then R_tr t else
              B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p) := by
        intro u
        rw [fin_prod_sub_eq_sum_telescope (k + 1)
          (fun i => B (j₁.succAbove i) (diagSmul (u ^ m i)⁻¹ p))
          (fun i => C_tr i (diagSmul (u ^ m i)⁻¹ p))]
        refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
        split_ifs with h1 h2
        · rfl
        · subst h2; rfl
        · rfl
      simp_rw [h_u]
      rw [Finset.sum_comm, Finset.mul_sum]
    have h_int_tele : ∀ t : Fin (k + 1),
        Integrable (fun p => ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
          (if i < t then C_tr i else if i = t then R_tr t else
            B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖) μ₂ := by
      intro t
      refine Integrable.of_bound (Measurable.const_mul (Finset.measurable_sum _ fun u _ =>
        Finset.measurable_prod _ fun i _ => by
          split_ifs
          · exact (hC_tr_meas i).comp (measurable_diagSmul _)
          · exact (hR_tr_meas t).comp (measurable_diagSmul _)
          · exact (hB_meas (j₁.succAbove i)).comp (measurable_diagSmul _))
        _).aestronglyMeasurable.norm 2 (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
        (inv_nonneg.mpr h_pos.le)).trans_eq (inv_mul_cancel_left₀ h_pos.ne' 2)
      calc ∑ u ∈ Ψ' N, ‖∏ i : Fin (k + 1), _‖
          ≤ ∑ _u ∈ Ψ' N, (2 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [norm_prod]
            have h_le_t : ∀ i : Fin (k + 1),
                ‖(if i < t then C_tr i else if i = t then R_tr t else
                  B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ≤
                  if i = t then (2 : ℝ) else 1 := fun i => by
              by_cases hi : i = t
              · subst hi; simp; exact hR_tr_bdd i _
              · simp only [hi, ↓reduceIte]
                split_ifs
                · exact hC_tr_bdd i _
                · exact hB_bdd _ _
            refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun i _ => h_le_t i)).trans ?_
            rw [Finset.prod_ite_eq']
            simp
        _ = ((Ψ' N).card : ℝ) * 2 := by simp
    have h1 : ‖∫ p, B j₁ p * S_err p ∂μ₂‖ ≤ ∑ t : Fin (k + 1),
        ∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
          (if i < t then C_tr i else if i = t then R_tr t else
            B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ∂μ₂ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_finsetSum _ (fun t _ => h_int_tele t)]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_finsetSum _ fun t _ => h_int_tele t) (ae_of_all _ fun p => ?_)
      dsimp only
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hB_bdd j₁ p)).trans ?_
      rw [h_tele_p p]
      exact norm_sum_le _ _
    have h2 : ∀ t : Fin (k + 1),
        ∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
          (if i < t then C_tr i else if i = t then R_tr t else
            B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ∂μ₂ ≤
        Real.sqrt (∫ p, ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
          (if i < t then C_tr i else if i = t then R_tr t else
            B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ^ 2 ∂μ₂) := by
      intro t
      refine integral_le_sqrt_integral_sq (h_int_tele t) (fun _ => norm_nonneg _) ?_
      exact Integrable.of_bound ((h_int_tele t).aestronglyMeasurable.pow 2) 4
        (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h_b : ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ∏ i : Fin (k + 1),
              (if i < t then C_tr i else if i = t then R_tr t else
                B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ≤ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
            refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
              (inv_nonneg.mpr h_pos.le)).trans_eq (inv_mul_cancel_left₀ h_pos.ne' 2)
            calc ∑ u ∈ Ψ' N, ‖∏ i : Fin (k + 1), _‖
                ≤ ∑ _u ∈ Ψ' N, (2 : ℝ) := Finset.sum_le_sum fun u _ => by
                  rw [norm_prod]
                  have h_le_t : ∀ i : Fin (k + 1),
                      ‖(if i < t then C_tr i else if i = t then R_tr t else
                        B (j₁.succAbove i)) (diagSmul (u ^ m i)⁻¹ p)‖ ≤
                        if i = t then (2 : ℝ) else 1 := fun i => by
                    by_cases hi : i = t
                    · subst hi; simp; exact hR_tr_bdd i _
                    · simp only [hi, ↓reduceIte]
                      split_ifs
                      · exact hC_tr_bdd i _
                      · exact hB_bdd _ _
                  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                    (fun i _ => h_le_t i)).trans ?_
                  rw [Finset.prod_ite_eq']
                  simp
              _ = ((Ψ' N).card : ℝ) * 2 := by simp
          exact (pow_le_pow_left₀ (norm_nonneg _) h_b 2).trans (by norm_num))
    exact h1.trans ((Finset.sum_le_sum fun t _ => h2 t).trans hN)
  exact (norm_add_le _ _).trans (add_le_add h_SC_bound h_err_bound)

private lemma van_der_corput_relProd {μ : Measure D} [IsProbabilityMeasure μ] (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y)) :
    ∀ (l : ℕ) {Ψ : ℕ → Finset KAlg}, IsFoelner Ψ →
      ∀ (n : Fin l → ℤ), (∀ j, n j ≠ 0) → Function.Injective n →
      ∀ (F : Fin l → D × D → ℂ), (∀ j, Measurable (F j)) → (∀ j p, ‖F j p‖ ≤ 1) →
      ∀ (j₀ : Fin l),
        (relProdMeasure μ Y)[F j₀ | Y.toMeasurableSpace.prod Y.toMeasurableSpace] =ᵐ[
          relProdMeasure μ Y] 0 →
      Tendsto (fun N => ∫ p, ‖((Ψ N).card : ℝ)⁻¹ *
        ∑ u ∈ Ψ N, ∏ j : Fin l, F j (diagSmul (u ^ n j)⁻¹ p)‖ ^ 2 ∂(relProdMeasure μ Y))
        atTop (𝓝 0) := by
  intro l
  induction l with
  | zero =>
    intro Ψ _ n _ _ F _ _ j₀ _
    exact Fin.elim0 j₀
  | succ l ih =>
    cases l with
    | zero =>
      -- l = 1
      intro Ψ hΨ n hn_ne _ F hF_meas hF_bdd j₀ hF_zero
      have hj₀ : j₀ = 0 := Fin.ext (Nat.lt_one_iff.mp j₀.isLt)
      subst hj₀
      let μ₂ := relProdMeasure μ Y
      let Y₂ : SubSigma (D × D) :=
        ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
          sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
            (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
      have hmp₂ := relProdMeasure_diagSmul_measurePreserving Y hmp hmY_inv
      have hF0_mem : MemLp (F 0) 2 μ₂ :=
        MemLp.of_bound (hF_meas 0).aestronglyMeasurable 1 (ae_of_all μ₂ (hF_bdd 0))
      let F0_lp : Lp ℂ 2 μ₂ := hF0_mem.toLp (F 0)
      have h_int0 : ∫ p, (F0_lp : D × D → ℂ) p ∂μ₂ = 0 := by
        calc ∫ p, (F0_lp : D × D → ℂ) p ∂μ₂
            = ∫ p, F 0 p ∂μ₂ := integral_congr_ae (MemLp.coeFn_toLp hF0_mem)
          _ = ∫ p, μ₂[F 0 | Y₂.toMeasurableSpace] p ∂μ₂ :=
              (integral_condExp Y₂.le_ambient).symm
          _ = ∫ _ : D × D, (0 : ℂ) ∂μ₂ := integral_congr_ae hF_zero
          _ = 0 := integral_zero _ _
      have h_mean := diagKoopman_pow_tendsto_zero_foelner h_erg hmp₂ hΨ (hn_ne 0) h_int0
      have h_norm_tend : Tendsto (fun N =>
          ‖avgOp (powHom (diagKoopman μ₂ hmp₂) (n 0)) (Ψ N) F0_lp‖ ^ 2) atTop (𝓝 0) := by
        simpa using (h_mean.norm.pow 2)
      refine h_norm_tend.congr fun N => ?_
      rw [lp_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      have h_avg_ae : ((avgOp (powHom (diagKoopman μ₂ hmp₂) (n 0)) (Ψ N) F0_lp :
          Lp ℂ 2 μ₂) : D × D → ℂ) =ᵐ[μ₂] fun p =>
          ((Ψ N).card : ℝ)⁻¹ * ∑ u ∈ Ψ N, ∏ j : Fin 1, F j (diagSmul (u ^ n j)⁻¹ p) := by
        have h_term : ∀ u : KAlg,
            ((powHom (diagKoopman μ₂ hmp₂) (n 0) u F0_lp : Lp ℂ 2 μ₂) : D × D → ℂ) =ᵐ[μ₂]
            fun p => F 0 (diagSmul (u ^ n 0)⁻¹ p) := by
          intro u
          have h1 := diagKoopmanOp_ae μ₂ hmp₂ (u ^ n 0) F0_lp
          have h2 := ((hmp₂ (u ^ n 0)⁻¹).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hF0_mem))
          filter_upwards [h1, h2] with p hp1 hp2
          change ((diagKoopmanOp μ₂ hmp₂ (u ^ n 0) F0_lp : Lp ℂ 2 μ₂) : D × D → ℂ) p = _
          rw [hp1, hp2]
        have h_sum_ae : ∀ S : Finset KAlg,
            ((∑ u ∈ S, powHom (diagKoopman μ₂ hmp₂) (n 0) u F0_lp : Lp ℂ 2 μ₂) :
              D × D → ℂ) =ᵐ[μ₂]
            fun p => ∑ u ∈ S, F 0 (diagSmul (u ^ n 0)⁻¹ p) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact Lp.coeFn_zero ℂ 2 μ₂
          | insert u s hus ih_s =>
            simp only [Finset.sum_insert hus]
            filter_upwards [Lp.coeFn_add (powHom (diagKoopman μ₂ hmp₂) (n 0) u F0_lp)
              (∑ v ∈ s, powHom (diagKoopman μ₂ hmp₂) (n 0) v F0_lp), h_term u, ih_s]
              with p hp1 hp2 hp3
            rw [hp1, Pi.add_apply, hp2, hp3]
        have h_smul := Lp.coeFn_smul (((Ψ N).card : ℂ)⁻¹)
          (∑ u ∈ Ψ N, powHom (diagKoopman μ₂ hmp₂) (n 0) u F0_lp)
        have h_avg_lp : (avgOp (powHom (diagKoopman μ₂ hmp₂) (n 0)) (Ψ N)) F0_lp =
            ((Ψ N).card : ℂ)⁻¹ • ∑ u ∈ Ψ N, powHom (diagKoopman μ₂ hmp₂) (n 0) u F0_lp :=
          avgOp_apply _ _ _
        refine (Filter.EventuallyEq.of_eq (congrArg
          (fun x : Lp ℂ 2 μ₂ => (x : D × D → ℂ)) h_avg_lp)).trans ?_
        filter_upwards [h_smul, h_sum_ae (Ψ N)] with p hp1 hp2
        rw [hp1, Pi.smul_apply, hp2, smul_eq_mul]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fin.prod_univ_one]
      filter_upwards [h_avg_ae] with p hp
      congr 2
    | succ k =>
      -- l = k + 2 ≥ 2
      intro Ψ hΨ n hn_ne hn_inj F hF_meas hF_bdd j₀ hF_zero
      let μ₂ := relProdMeasure μ Y
      let Y₂ : SubSigma (D × D) :=
        ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
          sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
            (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
      let j₁ : Fin (k + 2) := if j₀ = 0 then 1 else 0
      have hj₁ : j₀ ≠ j₁ := by
        dsimp only [j₁]
        by_cases h0 : j₀ = 0
        · simp [h0]
        · simp [h0]
      obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hj₁
      have h_f_meas : ∀ u : KAlg,
          Measurable (fun p => ∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p)) := by
        intro u
        exact Finset.measurable_prod Finset.univ fun j _ =>
          (hF_meas j).comp (measurable_diagSmul _)
      have h_f_bdd : ∀ u p, ‖∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p)‖ ≤ 1 := by
        intro u p
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hF_bdd j _
      have h_f_mem : ∀ u : KAlg,
          MemLp (fun p => ∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p)) 2 μ₂ :=
        fun u => MemLp.of_bound (h_f_meas u).aestronglyMeasurable 1 (ae_of_all μ₂ (h_f_bdd u))
      let f : KAlg → Lp ℂ 2 μ₂ := fun u => (h_f_mem u).toLp _
      have hf_bdd : ∀ u : KAlg, ‖f u‖ ≤ 1 := by
        intro u
        have h_sq : ‖f u‖ ^ 2 ≤ 1 := by
          rw [lp_norm_sq_eq_integral_norm_sq]
          have h_ae : (fun p => ‖(f u : D × D → ℂ) p‖ ^ 2) =ᵐ[μ₂]
              fun p => ‖∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p)‖ ^ 2 := by
            filter_upwards [MemLp.coeFn_toLp (h_f_mem u)] with p hp
            rw [hp]
          rw [integral_congr_ae h_ae]
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const 1)
            (ae_of_all _ fun p => ?_)).trans_eq (by simp [Measure.real_def])
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (h_f_bdd u p) 2
          simpa using h1
        nlinarith [norm_nonneg (f u)]
      let a : KAlg → ℝ := fun h => Real.sqrt (∫ p, ‖μ₂[fun q =>
        star (F j₀ q) * F j₀ (diagSmul (h ^ n j₀)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂)
      have ha_nn : ∀ h, 0 ≤ a h := fun _ => Real.sqrt_nonneg _
      have ha_tend : ∀ {Ψ' : ℕ → Finset KAlg}, IsFoelner Ψ' →
          Tendsto (fun N => ((Ψ' N).card : ℝ)⁻¹ * ∑ h ∈ Ψ' N, a h) atTop (𝓝 0) := by
        intro Ψ' hΨ'
        have ha2_tend := condExp_relProd_two_func_tendsto_zero Y hmp hmY_inv h_erg hΨ' (hn_ne j₀)
          (continuous_star.measurable.comp (hF_meas j₀))
          ⟨1, fun p => by dsimp only [Function.comp_apply]; rw [norm_star]; exact hF_bdd j₀ p⟩
          (hF_meas j₀) ⟨1, hF_bdd j₀⟩ hF_zero
        have h_sq_le : ∀ N, (((Ψ' N).card : ℝ)⁻¹ * ∑ h ∈ Ψ' N, a h) ^ 2 ≤
            ((Ψ' N).card : ℝ)⁻¹ * ∑ h ∈ Ψ' N, (a h) ^ 2 := by
          intro N
          have h_pos : (0 : ℝ) < (Ψ' N).card := Nat.cast_pos.mpr (hΨ'.nonempty N).card_pos
          rw [mul_pow]
          have h_cs : (∑ h ∈ Ψ' N, a h) ^ 2 ≤ ((Ψ' N).card : ℝ) * ∑ h ∈ Ψ' N, (a h) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
          calc ((Ψ' N).card : ℝ)⁻¹ ^ 2 * (∑ h ∈ Ψ' N, a h) ^ 2
              ≤ ((Ψ' N).card : ℝ)⁻¹ ^ 2 * (((Ψ' N).card : ℝ) * ∑ h ∈ Ψ' N, (a h) ^ 2) :=
                mul_le_mul_of_nonneg_left h_cs (sq_nonneg _)
            _ = ((Ψ' N).card : ℝ)⁻¹ * ∑ h ∈ Ψ' N, (a h) ^ 2 := by field_simp
        have ha2_eq : ∀ h : KAlg, (a h) ^ 2 = ∫ p, ‖μ₂[fun q =>
            star (F j₀ q) * F j₀ (diagSmul (h ^ n j₀)⁻¹ q) | Y₂.toMeasurableSpace] p‖ ^ 2 ∂μ₂ :=
          fun h => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
        simp_rw [ha2_eq] at h_sq_le
        have h_sq_tend : Tendsto (fun N => (((Ψ' N).card : ℝ)⁻¹ * ∑ h ∈ Ψ' N, a h) ^ 2)
            atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha2_tend
            (fun _ => sq_nonneg _) h_sq_le
        have h_sqrt := h_sq_tend.sqrt
        simp only [Real.sqrt_zero] at h_sqrt
        refine h_sqrt.congr fun N => ?_
        exact Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => ha_nn _))
      have h_inner : ∀ (h : KAlg) {Ψ' : ℕ → Finset KAlg}, IsFoelner Ψ' → ∀ ε > 0,
          ∀ᶠ N in atTop,
            ‖((Ψ' N).card : ℝ)⁻¹ * ∑ u ∈ Ψ' N, ⟪f (h * u), f u⟫_ℂ‖ ≤ a h + ε :=
        fun h _Ψ' hΨ' _ε hε =>
          van_der_corput_relProd_inner Y hmp hmY_inv k ih n hn_ne hn_inj F hF_meas hF_bdd
            j₀ j₁ hj₁ i₀ hi₀ h_f_mem h hΨ' hε
      have h_vdc := van_der_corput_KAlg hΨ hf_bdd ha_nn ha_tend h_inner
      refine h_vdc.congr fun N => ?_
      rw [lp_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      have h_avg_ae : ((((Ψ N).card : ℝ)⁻¹ • ∑ u ∈ Ψ N, f u : Lp ℂ 2 μ₂) : D × D → ℂ) =ᵐ[μ₂]
          fun p => ((Ψ N).card : ℝ)⁻¹ *
            ∑ u ∈ Ψ N, ∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p) := by
        have h_sum_ae : ∀ S : Finset KAlg,
            ((∑ u ∈ S, f u : Lp ℂ 2 μ₂) : D × D → ℂ) =ᵐ[μ₂]
            fun p => ∑ u ∈ S, ∏ j : Fin (k + 2), F j (diagSmul (u ^ n j)⁻¹ p) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact Lp.coeFn_zero ℂ 2 μ₂
          | insert u s hus ih_s =>
            simp only [Finset.sum_insert hus]
            filter_upwards [Lp.coeFn_add (f u) (∑ v ∈ s, f v),
              MemLp.coeFn_toLp (h_f_mem u), ih_s] with p hp1 hp2 hp3
            rw [hp1, Pi.add_apply, hp2, hp3]
        have h_smul := Lp.coeFn_smul (((Ψ N).card : ℝ)⁻¹) (∑ u ∈ Ψ N, f u)
        filter_upwards [h_smul, h_sum_ae (Ψ N)] with p hp1 hp2
        rw [hp1, Pi.smul_apply, hp2, Complex.real_smul]
      filter_upwards [h_avg_ae] with p hp
      congr 2

theorem condExp_mult_avg_tendsto_zero {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : SubSigma D)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D => u • d) μ μ)
    (hmY_inv : ∀ u : KAlg, @Measurable D D Y.toMeasurableSpace Y.toMeasurableSpace
      (fun d : D => u • d))
    (h_erg : IsDiagKAlgErgodic (relProdMeasure μ Y))
    {Φ : ℕ → Finset KAlg} (hΦ : IsFoelner Φ)
    (l : ℕ) (n : Fin l → ℤ) (hn_ne : ∀ j, n j ≠ 0) (hn_inj : Function.Injective n)
    (v : Fin l → D → ℂ) (hv_meas : ∀ j, Measurable (v j))
    (hv_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖v j x‖ ≤ C) :
    Tendsto (fun N => ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
      ∫ x, ‖μ[fun y => ∏ j : Fin l, v j ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x -
        ∏ j : Fin l, μ[v j | Y.toMeasurableSpace] ((u ^ n j)⁻¹ • x)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  cases l with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h_one : μ[fun _ : D => (1 : ℂ) | Y.toMeasurableSpace] =ᵐ[μ] fun _ => (1 : ℂ) := by
      have h_sm : StronglyMeasurable[Y.toMeasurableSpace] (fun _ : D => (1 : ℂ)) :=
        stronglyMeasurable_const
      rw [condExp_of_stronglyMeasurable Y.le_ambient h_sm (integrable_const _)]
    have h_zero : ∀ N, ((Φ N).card : ℝ)⁻¹ * ∑ _u ∈ Φ N,
        ∫ x, ‖μ[fun _ : D => (1 : ℂ) | Y.toMeasurableSpace] x - 1‖ ^ 2 ∂μ = 0 := by
      intro N
      have h_int : ∫ x, ‖μ[fun _ : D => (1 : ℂ) | Y.toMeasurableSpace] x - 1‖ ^ 2 ∂μ = 0 := by
        have h_ae0 : (fun x => ‖μ[fun _ : D => (1 : ℂ) | Y.toMeasurableSpace] x - 1‖ ^ 2) =ᵐ[μ]
            fun _ => (0 : ℝ) := by
          filter_upwards [h_one] with x hx
          rw [hx, sub_self, norm_zero, sq, mul_zero]
        rw [integral_congr_ae h_ae0, integral_zero]
      simp [h_int]
    simp_rw [h_zero]
    exact tendsto_const_nhds
  | succ l =>
    let μ₂ := relProdMeasure μ Y
    let Y₂ : SubSigma (D × D) :=
      ⟨Y.toMeasurableSpace.prod Y.toMeasurableSpace,
        sup_le (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_left)
          (le_trans (MeasurableSpace.comap_mono Y.le_ambient) le_sup_right)⟩
    let c : Fin (l + 1) → D → ℂ := fun j => μ[v j | Y.toMeasurableSpace]
    have hc_meas : ∀ j, Measurable (c j) := fun j =>
      (stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).measurable.mono Y.le_ambient le_rfl
    have hc_bdd : ∀ j, ∀ᵐ x ∂μ, ‖c j x‖ ≤ (hv_bdd j).choose := fun j =>
      condExp_norm_le_of_bdd μ Y (hv_meas j) (hv_bdd j).choose_spec
    -- Truncate c j to norm ≤ C_j everywhere
    let c_tr : Fin (l + 1) → D → ℂ := fun j x =>
      if ‖c j x‖ ≤ (hv_bdd j).choose then c j x else 0
    have hc_tr_meas : ∀ j, Measurable (c_tr j) := fun j =>
      Measurable.ite (measurableSet_le (hc_meas j).norm measurable_const)
        (hc_meas j) measurable_const
    have hc_tr_bdd : ∀ j x, ‖c_tr j x‖ ≤ max |(hv_bdd j).choose| 1 := fun j x => by
      dsimp only [c_tr]
      split_ifs with h1
      · exact h1.trans ((le_abs_self _).trans (le_max_left _ _))
      · simp
    have hc_tr_ae : ∀ j, c_tr j =ᵐ[μ] c j := fun j => by
      filter_upwards [hc_bdd j] with x hx
      simp [c_tr, hx]
    let w : Fin (l + 1) → D → ℂ := fun j x => v j x - c_tr j x
    have hw_meas : ∀ j, Measurable (w j) := fun j => (hv_meas j).sub (hc_tr_meas j)
    have hw_bdd_explicit : ∀ j x, ‖w j x‖ ≤ |(hv_bdd j).choose| + max |(hv_bdd j).choose| 1 :=
      fun j x => (norm_sub_le _ _).trans (add_le_add ((hv_bdd j).choose_spec x |>.trans
        (le_abs_self _)) (hc_tr_bdd j x))
    have hw_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖w j x‖ ≤ C := fun j => ⟨_, hw_bdd_explicit j⟩
    have hw_zero : ∀ j, μ[w j | Y.toMeasurableSpace] =ᵐ[μ] 0 := fun j => by
      have hv_int : Integrable (v j) μ :=
        Integrable.of_bound (hv_meas j).aestronglyMeasurable _ (ae_of_all μ (hv_bdd j).choose_spec)
      have hc_int : Integrable (c_tr j) μ :=
        Integrable.of_bound (hc_tr_meas j).aestronglyMeasurable _ (ae_of_all μ (hc_tr_bdd j))
      have h_sub := condExp_sub (μ := μ) (m := Y.toMeasurableSpace) hv_int hc_int
      have h_c : μ[c_tr j | Y.toMeasurableSpace] =ᵐ[μ] c j := by
        have h1 := condExp_congr_ae (hc_tr_ae j) (m := Y.toMeasurableSpace) (μ := μ)
        have h2 : μ[c j | Y.toMeasurableSpace] =ᵐ[μ] c j := by
          rw [condExp_of_stronglyMeasurable Y.le_ambient
            (stronglyMeasurable_condExp (m := Y.toMeasurableSpace)) integrable_condExp]
        exact h1.trans h2
      filter_upwards [h_sub, h_c] with x hx1 hx2
      change μ[v j - c_tr j | Y.toMeasurableSpace] x = 0
      rw [hx1, Pi.sub_apply, hx2, sub_self]
    -- Each telescoping term tends to 0 by van_der_corput_relProd
    have h_term_tend : ∀ j₀ : Fin (l + 1),
        Tendsto (fun N => ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
          ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1), (if j < j₀ then c_tr j else if j = j₀ then w j₀
            else v j) ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ)
          atTop (𝓝 0) := by
      intro j₀
      let G : Fin (l + 1) → D → ℂ := fun j =>
        if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j
      have hG_meas : ∀ j, Measurable (G j) := fun j => by
        dsimp only [G]
        split_ifs
        · exact hc_tr_meas j
        · exact hw_meas j₀
        · exact hv_meas j
      have hG_bdd : ∀ j, ∃ C : ℝ, ∀ x, ‖G j x‖ ≤ C := fun j => by
        dsimp only [G]
        split_ifs
        · exact ⟨_, hc_tr_bdd j⟩
        · exact hw_bdd j₀
        · exact hv_bdd j
      have hG_zero : μ[G j₀ | Y.toMeasurableSpace] =ᵐ[μ] 0 := by
        have h_eq : G j₀ = w j₀ := by dsimp only [G]; simp
        rw [h_eq]
        exact hw_zero j₀
      let Cj : Fin (l + 1) → ℝ := fun j => max |(hG_bdd j).choose| 1
      have hCj_pos : ∀ j, 0 < Cj j := fun j => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let F : Fin (l + 1) → D × D → ℂ := fun j p =>
        ((Cj j) ^ 2 : ℝ)⁻¹ * (G j p.1 * star (G j p.2))
      have hF_meas : ∀ j, Measurable (F j) := fun j =>
        Measurable.const_mul ((hG_meas j |>.comp measurable_fst).mul
          (continuous_star.measurable.comp ((hG_meas j).comp measurable_snd))) _
      have hF_bdd : ∀ j p, ‖F j p‖ ≤ 1 := fun j p => by
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
          norm_mul, norm_star]
        have h1 : ‖G j p.1‖ ≤ Cj j := ((hG_bdd j).choose_spec p.1).trans
          ((le_abs_self _).trans (le_max_left _ _))
        have h2 : ‖G j p.2‖ ≤ Cj j := ((hG_bdd j).choose_spec p.2).trans
          ((le_abs_self _).trans (le_max_left _ _))
        calc (Cj j ^ 2)⁻¹ * (‖G j p.1‖ * ‖G j p.2‖)
            ≤ (Cj j ^ 2)⁻¹ * (Cj j * Cj j) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (hCj_pos j).le)
                (inv_nonneg.mpr (sq_nonneg _))
          _ = 1 := by
              rw [← sq]
              exact inv_mul_cancel₀ (pow_ne_zero 2 (hCj_pos j).ne')
      have hF_zero : μ₂[F j₀ | Y₂.toMeasurableSpace] =ᵐ[μ₂] 0 := by
        have h_ten := condExp_relProd_tensor (μ := μ) Y (hG_meas j₀) (hG_bdd j₀)
          (continuous_star.measurable.comp (hG_meas j₀))
          ⟨(hG_bdd j₀).choose, fun x => by
            dsimp only [Function.comp_apply]
            rw [norm_star]
            exact (hG_bdd j₀).choose_spec x⟩
        have h_c1 : (fun p : D × D => μ[G j₀ | Y.toMeasurableSpace] p.1) =ᵐ[μ₂] 0 :=
          (MeasurePreserving.quasiMeasurePreserving
            ⟨measurable_fst, relProdMeasure_map_fst Y⟩).ae hG_zero
        have h_sm : F j₀ = (((Cj j₀ ^ 2 : ℝ)⁻¹ : ℝ)) •
            fun p : D × D => G j₀ p.1 * star (G j₀ p.2) := by
          ext p
          dsimp only [F]
          rw [Pi.smul_apply, Complex.real_smul]
        have h_cs := condExp_smul (μ := μ₂) (m := Y₂.toMeasurableSpace)
          ((Cj j₀ ^ 2 : ℝ)⁻¹ : ℝ) (fun p : D × D => G j₀ p.1 * star (G j₀ p.2))
        rw [h_sm]
        filter_upwards [h_cs, h_ten, h_c1] with p hp0 hp1 hp2
        dsimp only [Function.comp_apply] at hp1
        rw [hp0, Pi.smul_apply, hp1, hp2, Pi.zero_apply, zero_mul, smul_zero]
      have h_vdc := van_der_corput_relProd Y hmp hmY_inv h_erg (l + 1) hΦ n hn_ne hn_inj
        F hF_meas hF_bdd j₀ hF_zero
      have h_scale_sq : ∏ j : Fin (l + 1), Cj j ^ 2 > 0 :=
        Finset.prod_pos fun j _ => sq_pos_of_pos (hCj_pos j)
      have h_ub_tend : Tendsto (fun N => (∏ j : Fin (l + 1), Cj j ^ 2) *
          Real.sqrt (∫ p, ‖((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
            ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖ ^ 2 ∂μ₂)) atTop (𝓝 0) := by
        have h1 := (h_vdc.sqrt).const_mul (∏ j : Fin (l + 1), Cj j ^ 2)
        simpa using h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ub_tend
        (fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) (fun N => ?_)
      have h_u_eq : ∀ u : KAlg,
          ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1), G j ((u ^ n j)⁻¹ • y) |
            Y.toMeasurableSpace] x‖ ^ 2 ∂μ =
          (∏ j : Fin (l + 1), Cj j ^ 2) *
            (∫ p, ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p) ∂μ₂).re := by
        intro u
        have h_prod_m : Measurable (fun y => ∏ j : Fin (l + 1), G j ((u ^ n j)⁻¹ • y)) :=
          Finset.measurable_prod _ fun j _ =>
            (hG_meas j).comp (continuous_smul_D (u ^ n j)⁻¹).measurable
        have h_prod_b : ∃ C : ℝ, ∀ y, ‖∏ j : Fin (l + 1), G j ((u ^ n j)⁻¹ • y)‖ ≤ C := by
          refine ⟨∏ j : Fin (l + 1), Cj j, fun y => ?_⟩
          rw [norm_prod]
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
            ((hG_bdd j).choose_spec _).trans ((le_abs_self _).trans (le_max_left _ _))
        rw [l2_norm_sq_condExp_eq_integral_relProd Y h_prod_m h_prod_b]
        have h_fn : (fun p : D × D => (∏ j : Fin (l + 1), G j ((u ^ n j)⁻¹ • p.1)) *
              star (∏ j : Fin (l + 1), G j ((u ^ n j)⁻¹ • p.2))) =
            fun p => ((∏ j : Fin (l + 1), Cj j ^ 2 : ℝ) : ℂ) *
              ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p) := by
          ext p
          rw [star_prod, ← Finset.prod_mul_distrib]
          have h_F : ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p) =
              ((∏ j : Fin (l + 1), (Cj j ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
              ∏ j : Fin (l + 1), G j ((u ^ n j)⁻¹ • p.1) * star (G j ((u ^ n j)⁻¹ • p.2)) := by
            dsimp only [F]
            rw [Finset.prod_mul_distrib]
            congr 1
            push_cast
            rfl
          rw [h_F, ← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
          have h_inv : ∏ j : Fin (l + 1), Cj j ^ 2 * (Cj j ^ 2)⁻¹ = 1 :=
            Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (pow_ne_zero 2 (hCj_pos j).ne')
          rw [h_inv, Complex.ofReal_one, one_mul]
        rw [h_fn, integral_const_mul, Complex.re_ofReal_mul]
      have h_u_eq' : ∀ u : KAlg,
          ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
            ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ =
          (∏ j : Fin (l + 1), Cj j ^ 2) *
            (∫ p, ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p) ∂μ₂).re := h_u_eq
      simp_rw [h_u_eq', ← Finset.mul_sum]
      rw [mul_left_comm ((Φ N).card : ℝ)⁻¹ (∏ j : Fin (l + 1), Cj j ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ h_scale_sq.le
      have h_int_F : ∀ u : KAlg,
          Integrable (fun p => ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)) μ₂ := by
        intro u
        refine Integrable.of_bound (Finset.measurable_prod _ fun j _ =>
          (hF_meas j).comp (measurable_diagSmul _)).aestronglyMeasurable 1
          (ae_of_all _ fun p => ?_)
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hF_bdd j _
      have h_avg_int : ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
            (∫ p, ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p) ∂μ₂).re =
          (∫ p, ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
            ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p) ∂μ₂).re := by
        rw [← Complex.re_sum, ← Complex.re_ofReal_mul,
          ← integral_finsetSum _ (fun u _ => h_int_F u),
          ← integral_const_mul]
      rw [h_avg_int]
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      have h_g_int : Integrable (fun p => ‖((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
          ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖) μ₂ := by
        refine Integrable.of_bound (Measurable.const_mul (Finset.measurable_sum _ fun u _ =>
          Finset.measurable_prod _ fun j _ => (hF_meas j).comp (measurable_diagSmul _))
          _).aestronglyMeasurable.norm 1 (ae_of_all _ fun p => ?_)
        have h_pos : (0 : ℝ) < (Φ N).card := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
          (inv_nonneg.mpr h_pos.le)).trans_eq (inv_mul_cancel₀ h_pos.ne')
        calc ∑ u ∈ Φ N, ‖∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖
            ≤ ∑ _u ∈ Φ N, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
              rw [norm_prod]
              exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hF_bdd j _
          _ = (Φ N).card := by simp
      have h_g_sq : Integrable (fun p => ‖((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
          ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖ ^ 2) μ₂ :=
        Integrable.of_bound (h_g_int.aestronglyMeasurable.pow 2) 1 (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h_pos : (0 : ℝ) < (Φ N).card := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
          have h_b : ‖((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
              ∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
            refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
              (inv_nonneg.mpr h_pos.le)).trans_eq (inv_mul_cancel₀ h_pos.ne')
            calc ∑ u ∈ Φ N, ‖∏ j : Fin (l + 1), F j (diagSmul (u ^ n j)⁻¹ p)‖
                ≤ ∑ _u ∈ Φ N, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
                  rw [norm_prod]
                  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hF_bdd j _
              _ = (Φ N).card := by simp
          have h_sq := pow_le_pow_left₀ (norm_nonneg _) h_b 2
          simpa using h_sq)
      exact integral_le_sqrt_integral_sq h_g_int (fun _ => norm_nonneg _) h_g_sq
    -- Combine telescoping terms
    have h_sum_tend : Tendsto (fun N => ((l + 1 : ℕ) : ℝ) * ∑ j₀ : Fin (l + 1),
        ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1),
          (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
          ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => ∑ j₀ : Fin (l + 1), ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
          ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
            ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (l + 1))) fun j₀ _ =>
          h_term_tend j₀
      simpa using h1.const_mul ((l + 1 : ℕ) : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum_tend
      (fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) (fun N => ?_)
    have hc_tr_sm : ∀ j, StronglyMeasurable[Y.toMeasurableSpace] (c_tr j) := by
      intro j
      have hsm := stronglyMeasurable_condExp (m := Y.toMeasurableSpace) (μ := μ) (f := v j)
      refine StronglyMeasurable.ite ?_ hsm stronglyMeasurable_const
      exact hsm.norm.measurable measurableSet_Iic
    have h_u_le : ∀ u : KAlg,
        ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x -
          ∏ j : Fin (l + 1), c j ((u ^ n j)⁻¹ • x)‖ ^ 2 ∂μ ≤
        ((l + 1 : ℕ) : ℝ) * ∑ j₀ : Fin (l + 1),
          ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
            ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ := by
      intro u
      have h_prod_c_sm : StronglyMeasurable[Y.toMeasurableSpace]
          (fun y => ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y)) :=
        Finset.stronglyMeasurable_fun_prod _ fun j _ =>
          (hc_tr_sm j).comp_measurable (hmY_inv (u ^ n j)⁻¹)
      have h_prod_c_bdd : ∃ C : ℝ, ∀ y, ‖∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y)‖ ≤ C := by
        refine ⟨∏ j : Fin (l + 1), max |(hv_bdd j).choose| 1, fun y => ?_⟩
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hc_tr_bdd j _
      have h_prod_c_int : Integrable (fun y => ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y)) μ :=
        Integrable.of_bound (h_prod_c_sm.mono Y.le_ambient).aestronglyMeasurable _
          (ae_of_all μ h_prod_c_bdd.choose_spec)
      have h_cond_c : μ[fun y => ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y) |
          Y.toMeasurableSpace] =ᵐ[μ] fun x => ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • x) := by
        rw [condExp_of_stronglyMeasurable Y.le_ambient h_prod_c_sm h_prod_c_int]
      have h_prod_v_int : Integrable (fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y)) μ :=
        Integrable.of_bound (Finset.measurable_prod _ fun j _ =>
          (hv_meas j).comp (continuous_smul_D (u ^ n j)⁻¹).measurable).aestronglyMeasurable
          (∏ j : Fin (l + 1), max |(hv_bdd j).choose| 1) (ae_of_all μ fun y => by
            rw [norm_prod]
            exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
              ((hv_bdd j).choose_spec _).trans ((le_abs_self _).trans (le_max_left _ _)))
      have h_sub_cond := condExp_sub (μ := μ) (m := Y.toMeasurableSpace) h_prod_v_int h_prod_c_int
      have h_ae_c : (fun x => ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • x)) =ᵐ[μ]
          fun x => ∏ j : Fin (l + 1), c j ((u ^ n j)⁻¹ • x) := by
        have h_each : ∀ j : Fin (l + 1), (fun x => c_tr j ((u ^ n j)⁻¹ • x)) =ᵐ[μ]
            fun x => c j ((u ^ n j)⁻¹ • x) := fun j =>
          (hmp (u ^ n j)⁻¹).quasiMeasurePreserving.ae (hc_tr_ae j)
        have h_all : ∀ᵐ x ∂μ, ∀ j : Fin (l + 1),
            c_tr j ((u ^ n j)⁻¹ • x) = c j ((u ^ n j)⁻¹ • x) :=
          ae_all_iff.mpr h_each
        filter_upwards [h_all] with x hx
        exact Finset.prod_congr rfl fun j _ => hx j
      have h_tele_int : ∀ j₀ : Fin (l + 1), Integrable (fun y => ∏ j : Fin (l + 1),
          (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j) ((u ^ n j)⁻¹ • y)) μ := by
        intro j₀
        refine Integrable.of_bound (Finset.measurable_prod _ fun j _ => by
          split_ifs
          · exact (hc_tr_meas j).comp (continuous_smul_D (u ^ n j)⁻¹).measurable
          · exact (hw_meas j₀).comp (continuous_smul_D (u ^ n j)⁻¹).measurable
          · exact (hv_meas j).comp (continuous_smul_D (u ^ n j)⁻¹).measurable).aestronglyMeasurable
          (∏ j : Fin (l + 1), (|(hv_bdd j).choose| + max |(hv_bdd j).choose| 1))
          (ae_of_all μ fun y => ?_)
        rw [norm_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        split_ifs with h1 h2
        · exact (hc_tr_bdd j _).trans (le_add_of_nonneg_left (abs_nonneg _))
        · rw [h2]; exact hw_bdd_explicit j₀ _
        · exact ((hv_bdd j).choose_spec _).trans ((le_abs_self _).trans
            (le_add_of_nonneg_right (by positivity)))
      have h_tele_sum := condExp_finsetSum (μ := μ) (m := Y.toMeasurableSpace)
        (s := Finset.univ) (fun j₀ _ => h_tele_int j₀)
      have h_eq_fn : (fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y) -
          ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y)) =
          ∑ j₀ : Fin (l + 1), fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j) ((u ^ n j)⁻¹ • y) := by
        ext y
        rw [Finset.sum_apply, fin_prod_sub_eq_sum_telescope (l + 1)
          (fun j => v j ((u ^ n j)⁻¹ • y)) (fun j => c_tr j ((u ^ n j)⁻¹ • y))]
        refine Finset.sum_congr rfl fun j₀ _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs with h1 h2
        · rfl
        · subst h2; rfl
        · rfl
      have h_ae_norm : (fun x => ‖μ[fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y) |
            Y.toMeasurableSpace] x - ∏ j : Fin (l + 1), c j ((u ^ n j)⁻¹ • x)‖ ^ 2) =ᵐ[μ]
          fun x => ‖∑ j₀ : Fin (l + 1), μ[fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
            ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 := by
        filter_upwards [h_sub_cond, h_cond_c, h_ae_c, h_tele_sum] with x hx1 hx2 hx3 hx4
        rw [← hx3, ← hx2]
        have h_sub_x : μ[fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y) |
              Y.toMeasurableSpace] x -
            μ[fun y => ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x =
            μ[fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y) -
              ∏ j : Fin (l + 1), c_tr j ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x :=
          hx1.symm
        rw [h_sub_x, h_eq_fn, hx4, Finset.sum_apply]
      rw [integral_congr_ae h_ae_norm]
      have h_int_sq : ∀ j₀ : Fin (l + 1), Integrable (fun x => ‖μ[fun y => ∏ j : Fin (l + 1),
          (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
          ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2) μ := by
        intro j₀
        let C := ∏ j : Fin (l + 1), (|(hv_bdd j).choose| + max |(hv_bdd j).choose| 1)
        have hm : Measurable (fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j) ((u ^ n j)⁻¹ • y)) :=
          Finset.measurable_prod _ fun j _ => by
            split_ifs
            · exact (hc_tr_meas j).comp (continuous_smul_D (u ^ n j)⁻¹).measurable
            · exact (hw_meas j₀).comp (continuous_smul_D (u ^ n j)⁻¹).measurable
            · exact (hv_meas j).comp (continuous_smul_D (u ^ n j)⁻¹).measurable
        have hb := condExp_norm_le_of_bdd μ Y hm (C := C) (fun y => by
          rw [norm_prod]
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
          split_ifs with h1 h2
          · exact (hc_tr_bdd j _).trans (le_add_of_nonneg_left (abs_nonneg _))
          · rw [h2]; exact hw_bdd_explicit j₀ _
          · exact ((hv_bdd j).choose_spec _).trans ((le_abs_self _).trans
              (le_add_of_nonneg_right (by positivity))))
        refine Integrable.of_bound
          ((((stronglyMeasurable_condExp (m := Y.toMeasurableSpace)).mono
            Y.le_ambient).aestronglyMeasurable.norm).pow 2) (C ^ 2) ?_
        filter_upwards [hb] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      have h_pt_le : ∀ x : D,
          ‖∑ j₀ : Fin (l + 1), μ[fun y => ∏ j : Fin (l + 1),
            (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
            ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ≤
          ((l + 1 : ℕ) : ℝ) * ∑ j₀ : Fin (l + 1),
            ‖μ[fun y => ∏ j : Fin (l + 1),
              (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
              ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 := by
        intro x
        calc ‖∑ j₀ : Fin (l + 1), _‖ ^ 2
            ≤ (∑ j₀ : Fin (l + 1), ‖_‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ ((Finset.univ : Finset (Fin (l + 1))).card : ℝ) * ∑ j₀ : Fin (l + 1), ‖_‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ = ((l + 1 : ℕ) : ℝ) * ∑ j₀ : Fin (l + 1), ‖_‖ ^ 2 := by simp
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((integrable_finsetSum _ fun j₀ _ => h_int_sq j₀).const_mul _)
        (ae_of_all _ h_pt_le)).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum _ (fun j₀ _ => h_int_sq j₀)]
    calc ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
          ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1), v j ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x -
            ∏ j : Fin (l + 1), c j ((u ^ n j)⁻¹ • x)‖ ^ 2 ∂μ
        ≤ ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N, ((l + 1 : ℕ) : ℝ) * ∑ j₀ : Fin (l + 1),
            ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1),
              (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
              ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h_u_le u)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((l + 1 : ℕ) : ℝ) * ∑ j₀ : Fin (l + 1), ((Φ N).card : ℝ)⁻¹ * ∑ u ∈ Φ N,
            ∫ x, ‖μ[fun y => ∏ j : Fin (l + 1),
              (if j < j₀ then c_tr j else if j = j₀ then w j₀ else v j)
              ((u ^ n j)⁻¹ • y) | Y.toMeasurableSpace] x‖ ^ 2 ∂μ := by
          rw [← Finset.mul_sum, mul_left_comm ((Φ N).card : ℝ)⁻¹ ((l + 1 : ℕ) : ℝ)]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]

end ConditionalMultipleAverages

end Erdos706.Ws38.CondAvg
