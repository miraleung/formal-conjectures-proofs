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
public import Erdos1062.Ws43.Erdos1062Grid
public import Erdos1062.Ws43.Erdos1062Rotation
public import Erdos1062.Ws43.Erdos1062Subspace

/-!
# Bridge 1 for Erdős Problem 1062: Grid, Rotation, and Subspace Integration

This file bridges the three formalization modules for Erdős Problem 1062:
- `Erdos1062Grid`: the limiting density constant `Erdos1062Grid.c`
- `Erdos1062Rotation`: the rotation constant `Erdos1062.c_const` and Corollary 6.5
- `Erdos1062Subspace`: `Corollary65Conclusion` and the conditional irrationality theorem

We prove:
1. `c_eq_c_const`: `Erdos1062Grid.c = Erdos1062.c_const`.
2. `corollary65_of_rotation`: `Erdos1062.Corollary65Conclusion Erdos1062Grid.c`.
3. `irrational_c_of_subspace`: `ThreePlaceSubspaceHypothesis → Irrational Erdos1062Grid.c`.
-/

@[expose] public section


open Filter
open scoped Topology BigOperators

namespace Erdos1062Bridge1

private lemma phi_eq_cast (t : ℝ) : Erdos1062Grid.φ t = (Erdos1062.phi t : ℝ) := by
  unfold Erdos1062Grid.φ Erdos1062.phi
  push_cast
  split_ifs <;> ring

private lemma psi_eq_cast (s : ℝ) : Erdos1062Grid.ψ s = (Erdos1062.psi s : ℝ) := by
  unfold Erdos1062Grid.ψ Erdos1062.psi
  push_cast
  split_ifs <;> ring

private lemma mantissa_three_pow_four (k : ℕ) :
    Erdos1062Grid.mantissa 3 ((4 : ℝ) ^ k) =
      (3 : ℝ) ^ Int.fract ((k : ℝ) * Erdos1062.alpha) := by
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt Erdos1062.log_three_pos
  have hlogb : Real.logb 3 ((4 : ℝ) ^ k) = (k : ℝ) * Erdos1062.alpha := by
    rw [Real.logb, Real.log_pow, Erdos1062.alpha, mul_div_assoc]
  have hpow4 : (4 : ℝ) ^ k = (3 : ℝ) ^ ((k : ℝ) * Erdos1062.alpha) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Erdos1062.alpha]
    have hmul : Real.log 3 * ((k : ℝ) * (Real.log 4 / Real.log 3)) =
        Real.log ((4 : ℝ) ^ k) := by
      rw [Real.log_pow]
      field_simp [hlog3_ne]
    rw [hmul, Real.exp_log (by positivity)]
  unfold Erdos1062Grid.mantissa
  rw [hlogb, hpow4, ← Real.rpow_intCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
  rfl

private lemma mantissa_four_pow_three (k : ℕ) :
    Erdos1062Grid.mantissa 4 ((3 : ℝ) ^ k) =
      (4 : ℝ) ^ Int.fract ((k : ℝ) / Erdos1062.alpha) := by
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt Erdos1062.log_three_pos
  have hlog4_ne : Real.log 4 ≠ 0 := ne_of_gt Erdos1062.log_four_pos
  have hlogb : Real.logb 4 ((3 : ℝ) ^ k) = (k : ℝ) / Erdos1062.alpha := by
    rw [Real.logb, Real.log_pow, Erdos1062.alpha]
    field_simp [hlog3_ne, hlog4_ne]
  have hpow3 : (3 : ℝ) ^ k = (4 : ℝ) ^ ((k : ℝ) / Erdos1062.alpha) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Erdos1062.alpha]
    have hmul : Real.log 4 * ((k : ℝ) / (Real.log 4 / Real.log 3)) =
        Real.log ((3 : ℝ) ^ k) := by
      rw [Real.log_pow]
      field_simp [hlog3_ne, hlog4_ne]
    rw [hmul, Real.exp_log (by positivity)]
  unfold Erdos1062Grid.mantissa
  rw [hlogb, hpow3, ← Real.rpow_intCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 4)]
  rfl

/-- The limiting density constant `Erdos1062Grid.c` coincides with `Erdos1062.c_const`. -/
theorem c_eq_c_const : Erdos1062Grid.c = Erdos1062.c_const := by
  unfold Erdos1062Grid.c Erdos1062.c_const Erdos1062.sigma4 Erdos1062.sigma3
  have h4 : (∑' k : ℕ, Erdos1062Grid.φ (Erdos1062Grid.mantissa 3 ((4 : ℝ) ^ k)) *
        (4 : ℝ) ^ (-(k : ℤ))) =
      ∑' k : ℕ, (Erdos1062.phiSeq k : ℝ) / (4 : ℝ) ^ k := by
    refine tsum_congr fun k => ?_
    rw [mantissa_three_pow_four k, phi_eq_cast, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    simp only [Erdos1062.phiSeq, Erdos1062.phiTilde, Int.cast_natCast]
  have h3 : (∑' k : ℕ, Erdos1062Grid.ψ (Erdos1062Grid.mantissa 4 ((3 : ℝ) ^ k)) *
        (3 : ℝ) ^ (-(k : ℤ))) =
      ∑' k : ℕ, (Erdos1062.psiSeq k : ℝ) / (3 : ℝ) ^ k := by
    refine tsum_congr fun k => ?_
    rw [mantissa_four_pow_three k, psi_eq_cast, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    simp only [Erdos1062.psiSeq, Erdos1062.psiTilde, Int.cast_natCast]
  rw [h4, h3]

private lemma ratHeight_le_of_int_clearing {m : ℕ} (x : Fin (m + 1) → ℚ)
    (D : ℕ) (hD_pos : 0 < D) (y : Fin (m + 1) → ℤ) (hy : ∀ i, (D : ℚ) * x i = (y i : ℚ))
    (B : ℝ) (hB1 : 1 ≤ B) (hbound : ∀ i, (D : ℝ) * |(x i : ℝ)| ≤ B) :
    Erdos1062.ratHeight x ≤ B := by
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  rw [← Erdos1062.ratHeight_smul (D : ℚ) hD0 x]
  have hfun : (fun i => (D : ℚ) * x i) = (fun i => (y i : ℚ)) := funext hy
  rw [hfun]
  dsimp only [Erdos1062.ratHeight]
  simp only [Rat.den_intCast, Finset.prod_const_one, Nat.cast_one, mul_one, Rat.num_intCast]
  split_ifs with hg
  · exact hB1
  · have hg_pos : 0 < Finset.univ.gcd (fun i => (y i).natAbs) := Nat.pos_of_ne_zero hg
    have hg_ge1 : (1 : ℝ) ≤ (Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) := by
      exact_mod_cast hg_pos
    have hdiv : ((Finset.univ.sup (fun i => (y i).natAbs) : ℕ) : ℝ) /
        ((Finset.univ.gcd (fun i => (y i).natAbs) : ℕ) : ℝ) ≤
        ((Finset.univ.sup (fun i => (y i).natAbs) : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hg_ge1
    refine le_trans hdiv ?_
    obtain ⟨i0, _, hi0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => (y i).natAbs)
    rw [hi0]
    have hy_real : (y i0 : ℝ) = (D : ℝ) * (x i0 : ℝ) := by
      have hq := congrArg (Rat.cast : ℚ → ℝ) (hy i0)
      simpa using hq.symm
    have habs : ((y i0).natAbs : ℝ) = (D : ℝ) * |(x i0 : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, hy_real, abs_mul,
        abs_of_pos (Nat.cast_pos.mpr hD_pos)]
    rw [habs]
    exact hbound i0

/-- Corollary 6.5 (from `Erdos1062Rotation`) implies `Corollary65Conclusion Erdos1062Grid.c`. -/
theorem corollary65_of_rotation : Erdos1062.Corollary65Conclusion Erdos1062Grid.c := by
  intro c_q hc L0
  have hc' : (c_q : ℝ) = Erdos1062.c_const := hc.trans c_eq_c_const
  obtain ⟨δ0, hδ0_pos, hcor65⟩ := Erdos1062.corollary_6_5 c_q hc'
  obtain ⟨δL, hδL_pos, hL_ge⟩ := Erdos1062.exists_delta_of_L_ge L0
  set δ := min δ0 δL
  have hδ_pos : 0 < δ := lt_min hδ0_pos hδL_pos
  obtain ⟨n, hn⟩ :=
    (Erdos1062.Bracket.seq_delta_tendsto.eventually (Iio_mem_nhds hδ_pos)).exists
  set b := Erdos1062.Bracket.seq n
  have hb_δ0 : b.delta < δ0 := lt_of_lt_of_le hn (min_le_left _ _)
  have hb_δL : b.delta < δL := lt_of_lt_of_le hn (min_le_right _ _)
  have hL0 : L0 ≤ b.L := hL_ge b hb_δL
  obtain ⟨T, m, u, d, hT_lo, _hT_hi, hm_le, hu_unit_lo, hd_mem, hE_pos, hE_ub,
    D, hD_pos, hDN, hDu, hDN_ub, hDu_ub⟩ := hcor65 b hb_δ0
  have hT_nonneg : 0 ≤ T := by linarith [b.L_pos, hT_lo]
  have hcast : ((∑ j : Fin m, d j * u j - (Erdos1062.N_val b : ℚ) : ℚ) : ℝ) =
      ∑ i, (d i : ℝ) * (u i : ℝ) - (Erdos1062.N_val b : ℝ) := by
    push_cast
    rfl
  rw [hcast] at hE_pos hE_ub
  refine ⟨b.L, T, m, u, d, Erdos1062.N_val b, hL0, hT_nonneg, hm_le, ?_, ?_, ?_, ?_,
    hE_pos, hE_ub, ?_⟩
  · intro i
    have hpos : (0 : ℝ) < (u i : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (hu_unit_lo i).2
    exact Rat.cast_pos.mp hpos
  · intro i
    rcases (hu_unit_lo i).1 with ⟨a, c, hac⟩
    exact ⟨a, c, hac⟩
  · intro i
    exact (hu_unit_lo i).2
  · intro i
    have hi := hd_mem i
    simpa using hi
  · rcases hDN with ⟨nZ, hnZ⟩
    choose uZ huZ using hDu
    refine ratHeight_le_of_int_clearing (Fin.cons (Erdos1062.N_val b : ℚ) u) D hD_pos
      (Fin.cons nZ uZ) ?_ (Real.exp (27 * b.L))
      (Real.one_le_exp (by linarith [b.L_pos])) ?_
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hnZ
      · intro j
        simpa using huZ j
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hDN_ub
      · intro j
        simpa using hDu_ub j

/-- Conditional irrationality of `Erdos1062Grid.c` assuming the three-place Subspace Theorem. -/
theorem irrational_c_of_subspace (hSub : Erdos1062.ThreePlaceSubspaceHypothesis) :
    Irrational Erdos1062Grid.c :=
  Erdos1062.irrational_of_corollary_6_5_and_rigidity hSub Erdos1062Grid.c corollary65_of_rotation

end Erdos1062Bridge1
