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
public import Erdos390.Upper
public import Erdos390.Stage4TopPeel
public import Erdos390.Stage4Prep
public import Erdos390.Stage4Stride

/-!
# Stage 4.2 End-to-End Packing Glue (`Erdos390Stage4PackGlue`)

Assembles `Erdos390Upper.Stage42PackProp` from:
1. `Erdos390Stage4TopPeel.stage4_top_shell_peel_eventually` (exact peeling of the clipped top shell
   `microShell Y` with zero remainder),
2. `Stage4TinyProp` (exact contract of `Erdos390Stage4Tiny`: packing `[29, Z_cut]` into seeds `u : Fin M' → ℕ`
   plus round-2 cleanup `T_round2`),
3. `Stage4ShellsProp` (exact contract of `Erdos390Stage4Shells`: continuous micro-shell tuple
   decomposition on `[A, B]` with `1 ≤ m ≤ 4` and `W t ≤ 20000 * T0^{-m}`),
4. `Erdos390Stage4Prep` (`strictShellCutoff`, `splitPoolTwoWay`, `eventually_microPrimes_inv_sum_bounds`,
   `eventually_microShell_profile_from_prime_bounds`),
5. `Erdos390Stage4Stride` (`master_realize_U1_seeded`, `drop_single_prime_remainders_multi`).
-/

@[expose] public section

open scoped Nat
open Finset Filter Asymptotics Topology Erdos390Stage4Stride Erdos390Stage4Prep

namespace Erdos390Stage4PackGlue

/-! ### Section 1: Public Contracts (`Stage4ShellsProp`, `Stage4TinyProp`) -/

/-- Exact combinatorial micro-shell decomposition contract of `Erdos390Stage4Shells`. -/
def Stage4ShellsProp : Prop :=
  ∃ T_min : ℕ, ∀ (T0 T A B k_split : ℕ) (R : ℕ → ℝ),
    T_min ≤ T0 →
    75 * T0 ≤ 100 * T → T ≤ T0 + 13 →
    6 * T0 / 100 - 2 ≤ A → A ≤ 6 * T0 / 100 + 2 →
    65 * T0 / 100 - 2 ≤ B → B ≤ 65 * T0 / 100 + 2 →
    35 * T0 / 100 - 2 ≤ k_split → k_split ≤ 35 * T0 / 100 + 2 →
    (∀ k, A ≤ k → k < k_split →
      let b : ℝ := (k : ℝ) / (T0 : ℝ)
      |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ)) →
    (∀ k, k_split ≤ k → k ≤ k_split + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ)) →
    (∀ k, k_split + 7 < k → k ≤ B →
      |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) →
    ∃ (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ),
      (∀ t ∈ Ω, 1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
        (∀ s ∈ t.1, A ≤ s ∧ s < t.2) ∧
        A ≤ t.2 ∧ t.2 ≤ B ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T) ∧
      (∀ t ∈ Ω, 0 ≤ W t ∧ W t ≤ 20000 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ Finset.Icc A B,
        (∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W t) = R k) ∧
      (∀ j ∈ Finset.Icc A B, (∃ t ∈ Ω, t.2 = j) →
        (1 / 1000 : ℝ) * R j ≤ ∑ t ∈ Ω.filter (fun t => t.2 = j), W t)

/-- Exact `[29, Z_cut]` packing and round-2 cleanup contract of `Erdos390Stage4Tiny`. -/
def Stage4TinyProp : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3201 →
    let t : ℕ → ℕ := fun n => Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U : ℕ → Finset ℕ := fun n => Erdos390SmoothU.smoothU n (t n) (2 * Erdos390UpperMid.M_cut)
    ∀ᶠ n : ℕ in Filter.atTop,
      let Y := Erdos390UpperMid.Y n
      ∀ (Z_cut Y_eff M : ℕ),
        ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ Z_cut → Z_cut ≤ 2 * ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ →
        Y / 2 ≤ Y_eff → Y_eff ≤ Y →
        (445 / 1000 : ℝ) * (t n : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ (90 / 100 : ℝ) * (t n : ℝ) →
        ∀ (e : ℕ → ℕ),
          (∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
            e p ≤ (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization p) →
          (∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff →
            ⌊(1 / 5 : ℝ) * (t n : ℝ) / (p : ℝ)⌋₊ ≤ e p) →
          (∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y_eff →
            ⌊(97 / 100 : ℝ) * (t n : ℝ) / (p : ℝ)⌋₊ ≤ e p ∧
            (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) + 2) →
          ∃ (M' : ℕ) (u : Fin M' → ℕ) (T_round2 : Finset ℕ) (e' : ℕ → ℕ),
            T_round2 ⊆ Finset.Ioc n (2 * n) ∧
            (∀ b ∈ T_round2, ∀ p, p.Prime → p ∣ b → 29 ≤ p ∧ p ≤ Y_eff) ∧
            M' + T_round2.card = M ∧
            (T_round2.card : ℝ) ≤ (1 / 1000 : ℝ) * (t n : ℝ) ∧
            (∀ b ∈ T_round2, ∀ i : Fin M', ∀ m : ℕ,
              (∀ p, p.Prime → p ∣ m → Z_cut < p) → b ≠ u i * m) ∧
            (∀ i : Fin M', 1 ≤ u i ∧ u i ≤ ⌊(n : ℝ) ^ (25 / 100 : ℝ)⌋₊ ∧
              ∀ p, p.Prime → p ∣ u i → 29 ≤ p ∧ p ≤ Z_cut) ∧
            (∀ x, 1 ≤ x →
              ((Finset.univ.filter fun i : Fin M' => u i = x).card : ℝ) ≤
                (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t n : ℝ) / (x : ℝ) + 2) ∧
            (∀ p, p.Prime → Z_cut < p → p ≤ Y_eff → e' p ≤ e p) ∧
            (∀ p, p.Prime → Z_cut < p → p ≤ 2 * (n / Y) → e' p = e p) ∧
            (∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y_eff →
              ((e p - e' p : ℕ) : ℝ) ≤ (2 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ)) ∧
            (∏ b ∈ T_round2, b) * (∏ i : Fin M', u i) *
              (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) =
              ∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e p

/-! ### Section 2: Shell Geometry, Cutoffs, and Log-Weight Bounds -/

private lemma T0_real_bounds_glue {n : ℕ} (hn : 2 ≤ n) :
    20 * Real.log (n : ℝ) / Real.log 2 ≤ (T0 n : ℝ) ∧
    (T0 n : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hn0 : n ^ 20 ≠ 0 := by positivity
  have h1 : (2 : ℝ) ^ Nat.log 2 (n ^ 20) ≤ (n : ℝ) ^ (20 : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn0
  have h2 : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Nat.log 2 (n ^ 20) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
  have hT0_eq : T0 n = Nat.log 2 (n ^ 20) + 1 := rfl
  have hlog1 : ((Nat.log 2 (n ^ 20) : ℕ) : ℝ) * Real.log 2 ≤ 20 * Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using this
  have hlog2 : 20 * Real.log (n : ℝ) < (((Nat.log 2 (n ^ 20) + 1 : ℕ) : ℝ)) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) h2
    simpa [Real.log_pow] using this
  rw [hT0_eq]
  constructor
  · rw [div_le_iff₀ hlog2_pos]; linarith only [hlog2]
  · have hcast : ((Nat.log 2 (n ^ 20) + 1 : ℕ) : ℝ) = (Nat.log 2 (n ^ 20) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hdiv : (Nat.log 2 (n ^ 20) : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog1
    linarith only [hdiv]

private lemma microShell_le_quarter_T0 {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hu : u ≤ ⌊(n : ℝ) ^ (25 / 100 : ℝ)⌋₊) : microShell u ≤ T0 n / 4 := by
  have huR : (u : ℝ) ≤ (n : ℝ) ^ (25 / 100 : ℝ) :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
  have hpow4 : (u : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
    calc (u : ℝ) ^ (4 : ℕ)
        ≤ ((n : ℝ) ^ (25 / 100 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg u) huR 4
      _ = (n : ℝ) ^ ((25 / 100 : ℝ) * (4 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      _ = (n : ℝ) := by norm_num
  have hu4 : u ^ 4 ≤ n := by exact_mod_cast hpow4
  have h1 : 2 ^ microShell u ≤ u ^ 20 := Nat.pow_log_le_self 2 (by positivity)
  have h2 : 2 ^ (4 * microShell u) ≤ n ^ 20 := by
    calc 2 ^ (4 * microShell u) = (2 ^ microShell u) ^ 4 := by rw [mul_comm, pow_mul]
      _ ≤ (u ^ 20) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = (u ^ 4) ^ 20 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ n ^ 20 := Nat.pow_le_pow_left hu4 20
  have h3 : n ^ 20 < 2 ^ T0 n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
  have hlt : 4 * microShell u < T0 n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2 h3)
  omega

private lemma log_div_log_two_approx {x : ℕ} (hx : 1 ≤ x) :
    (microShell x : ℝ) ≤ (20 / Real.log 2) * Real.log (x : ℝ) ∧
    (20 / Real.log 2) * Real.log (x : ℝ) ≤ (microShell x : ℝ) + 1 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hb := microShell_real_bounds hx rfl
  have h1 : Real.log ((2 : ℝ) ^ ((microShell x : ℝ) / 20)) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by positivity) hb.1
  have h2 : Real.log (x : ℝ) < Real.log ((2 : ℝ) ^ (((microShell x : ℝ) + 1) / 20)) :=
    Real.log_lt_log (by exact_mod_cast hx) hb.2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1 h2
  constructor
  · have hmul : (microShell x : ℝ) * Real.log 2 ≤ 20 * Real.log (x : ℝ) := by linarith only [h1]
    have hdiv := (le_div_iff₀ hlog2).mpr hmul
    linarith only [hdiv, show 20 * Real.log (x : ℝ) / Real.log 2 = (20 / Real.log 2) * Real.log (x : ℝ) by ring]
  · have hmul : 20 * Real.log (x : ℝ) ≤ ((microShell x : ℝ) + 1) * Real.log 2 := by linarith only [h2]
    have hdiv := (div_le_iff₀ hlog2).mpr hmul
    linarith only [hdiv, show 20 * Real.log (x : ℝ) / Real.log 2 = (20 / Real.log 2) * Real.log (x : ℝ) by ring]

private lemma strictShellCutoff_iff_lt {x j : ℕ} (hx : 1 ≤ x) :
    x ≤ strictShellCutoff j ↔ microShell x < j := by
  constructor
  · intro hle
    by_contra hge
    push Not at hge
    have h1 : (2 : ℝ) ^ ((j : ℝ) / 20) ≤ (x : ℝ) := by
      have hxb := (microShell_real_bounds hx rfl).1
      have hpow : (2 : ℝ) ^ ((j : ℝ) / 20) ≤ (2 : ℝ) ^ ((microShell x : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) (by norm_num))
      exact hpow.trans hxb
    have hceil : ⌈(2 : ℝ) ^ ((j : ℝ) / 20)⌉₊ ≤ x := Nat.ceil_le.mpr h1
    have hpos : 0 < ⌈(2 : ℝ) ^ ((j : ℝ) / 20)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    unfold strictShellCutoff at hle
    omega
  · exact strictShellCutoff_ge_of_microShell_lt hx

/-- Elementary Chebyshev/primorial bound: `∑_{p ∈ [29, Z] prime} log p / (p - 1) ≤ (29/7) * (log Z + 2)`. -/
private lemma sum_prime_log_div_sub_one_le (Z : ℕ) (hZ : 29 ≤ Z) :
    ∑ p ∈ (Finset.Icc 29 Z).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      (29 / 7 : ℝ) * (Real.log (Z : ℝ) + 2) := by
  let K := Nat.log 2 Z
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdyad : ∀ k : ℕ,
      ∑ p ∈ ((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), Real.log (p : ℝ) / (p : ℝ) ≤
        4 * Real.log (2 : ℝ) := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpt : ∀ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (2 : ℝ) ^ k := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hgt : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp'.1).1.le
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp'.2.one_lt.le)) h2k_pos hgt
    have hsum1 : ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) / (2 : ℝ) ^ k := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hpt
    have hsub : (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime ⊆
        (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hp'.1).2; omega), hp'.2⟩
    have hsum2 : ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    have hprim : ∑ p ∈ (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
        ((2 ^ (k + 1) : ℕ) : ℝ) * (2 * Real.log (2 : ℝ)) := by
      have hprod_ne : ∀ p ∈ (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime, (p : ℝ) ≠ 0 :=
        fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
      rw [← Real.log_prod hprod_ne]
      have hcast_prod : (∏ p ∈ (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime, (p : ℝ)) =
          ((primorial (2 ^ (k + 1)) : ℕ) : ℝ) := by
        unfold primorial
        push_cast
        rfl
      rw [hcast_prod]
      have hle4 : ((primorial (2 ^ (k + 1)) : ℕ) : ℝ) ≤ ((4 : ℝ) ^ (2 ^ (k + 1))) := by
        exact_mod_cast primorial_le_four_pow (2 ^ (k + 1))
      have hprim_pos : (0 : ℝ) < ((primorial (2 ^ (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast primorial_pos (2 ^ (k + 1))
      have hlog4 := Real.log_le_log hprim_pos hle4
      rw [Real.log_pow] at hlog4
      have h4eq : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      rw [h4eq] at hlog4
      exact hlog4
    calc ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ (((2 ^ (k + 1) : ℕ) : ℝ) * (2 * Real.log (2 : ℝ))) / (2 : ℝ) ^ k :=
          hsum1.trans (div_le_div_of_nonneg_right (hsum2.trans hprim) h2k_pos.le)
      _ = 4 * Real.log (2 : ℝ) := by
          push_cast; rw [pow_succ]; field_simp [h2k_pos.ne']; ring
  have hcov : (Finset.Icc 29 Z).filter Nat.Prime ⊆
      (Finset.range (K + 1)).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_lo := (Finset.mem_Icc.mp hp'.1).1
    have hp_hi := (Finset.mem_Icc.mp hp'.1).2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (p - 1), ?_, ?_⟩
    · rw [Finset.mem_range]
      have : Nat.log 2 (p - 1) ≤ K := Nat.log_mono_right (by omega)
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp'.2⟩
      · have h1 := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
        omega
      · have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
        omega
  have hsum_p : ∑ p ∈ (Finset.Icc 29 Z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) * (4 * Real.log (2 : ℝ)) := by
    calc ∑ p ∈ (Finset.Icc 29 Z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (K + 1)).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
            Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun p hp _ => by
            rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpk⟩
            have hpr := (Finset.mem_filter.mp hpk).2
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg p)
      _ = ∑ k ∈ Finset.range (K + 1),
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_biUnion ?_
          intro k1 _ k2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
          have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
            omega
          · have hpow : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
            omega
      _ ≤ ∑ _k ∈ Finset.range (K + 1), (4 * Real.log (2 : ℝ)) :=
          Finset.sum_le_sum fun k _ => hdyad k
      _ = ((K + 1 : ℕ) : ℝ) * (4 * Real.log (2 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKlog : (K : ℝ) * Real.log 2 ≤ Real.log (Z : ℝ) := by
    have h1 : (2 : ℝ) ^ K ≤ (Z : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using h2
  have hsub1 : ∑ p ∈ (Finset.Icc 29 Z).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      (29 / 28 : ℝ) * ∑ p ∈ (Finset.Icc 29 Z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hp29 : (29 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp'.1).1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hp29])
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp29]
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp29]
    rw [show (29 / 28 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) = Real.log (p : ℝ) * (29 / (28 * (p : ℝ))) by ring,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hlogp_nn
    rw [inv_eq_one_div, div_le_div_iff₀ hpm1_pos (by positivity)]
    linarith only [hp29]
  have hlog2_lt1 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hK1 : ((K + 1 : ℕ) : ℝ) * (4 * Real.log (2 : ℝ)) ≤ 4 * (Real.log (Z : ℝ) + 2) := by
    push_cast
    linarith only [hKlog, hlog2_lt1]
  have h297 : (29 / 28 : ℝ) * (4 * (Real.log (Z : ℝ) + 2)) = (29 / 7 : ℝ) * (Real.log (Z : ℝ) + 2) := by ring
  linarith only [hsub1, hsum_p, hK1, h297]

/-! ### Section 3: Deterministic 3-Step Exact Rounding (`uShells` and `S_up` Exact, `S_lo` Bounded) -/

/-- Exact tuple-shell incidence coefficient (`midShells.count s + (if finShell = s then 1 else 0)`). -/
def tupleCoeff (τ : TupleSpec) (s : ℕ) : ℕ :=
  τ.midShells.count s + if τ.finShell = s then 1 else 0

/-- 3-step deterministic integer rounding achieving **exact `0` remainder** on both `uShells` and
`S_up`, while leaving a controlled nonnegative remainder `≤ L_slack + 5 * Γ.card + 3 * K_res` on
every lower shell `s ∈ S_lo`. -/
theorem round_uShell_and_upper_exact
    (Γ : Finset TupleSpec) (uShells S_lo S_up : Finset ℕ)
    (U_cnt E_tgt : ℕ → ℕ) (w : TupleSpec → ℝ)
    (s0_star : ℕ) (low_rep up_rep : ℕ → TupleSpec) (K_res L_slack : ℕ)
    (hdisj : Disjoint S_lo S_up)
    (hs0_star : s0_star ∈ uShells)
    (_hΓ_u : ∀ τ ∈ Γ, τ.uShell ∈ uShells)
    (hΓ_len : ∀ τ ∈ Γ, τ.midShells.length ≤ 4)
    (hw_nn : ∀ τ ∈ Γ, 0 ≤ w τ)
    (hlow_mem : ∀ s0 ∈ uShells, low_rep s0 ∈ Γ)
    (hlow_u : ∀ s0 ∈ uShells, (low_rep s0).uShell = s0)
    (hlow_fin : ∀ s0 ∈ uShells, (low_rep s0).finShell ∈ S_lo)
    (hlow_up0 : ∀ s0 ∈ uShells, ∀ s ∈ S_up, tupleCoeff (low_rep s0) s = 0)
    (hlow_lo3 : ∀ s0 ∈ uShells, ∀ s ∈ S_lo, tupleCoeff (low_rep s0) s ≤ 3)
    (hup_mem : ∀ s ∈ S_up, up_rep s ∈ Γ)
    (hup_u : ∀ s ∈ S_up, (up_rep s).uShell = s0_star)
    (hup_fin : ∀ s ∈ S_up, (up_rep s).finShell = s)
    (hup_up : ∀ s ∈ S_up, ∀ s' ∈ S_up, tupleCoeff (up_rep s) s' = if s' = s then 1 else 0)
    (hup_lo2 : ∀ s ∈ S_up, ∀ s' ∈ S_lo, tupleCoeff (up_rep s) s' ≤ 2)
    (hw_u : ∀ s0 ∈ uShells, ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), w τ = (U_cnt s0 : ℝ))
    (hw_up : ∀ s ∈ S_up, ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ = (E_tgt s : ℝ))
    (hw_lo : ∀ s ∈ S_lo, ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ + (L_slack : ℝ) = (E_tgt s : ℝ))
    (hK_le : K_res ≤ ⌊w (low_rep s0_star)⌋₊)
    (hK_ge : 5 * S_up.card * Γ.card ≤ K_res)
    (hL_ge : 10 * S_up.card * Γ.card + 3 * uShells.card * Γ.card ≤ L_slack) :
    ∃ x : TupleSpec → ℕ,
      (∀ s0 ∈ uShells, ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), x τ = U_cnt s0) ∧
      (∀ s ∈ S_up, ∑ τ ∈ Γ, tupleCoeff τ s * x τ = E_tgt s) ∧
      (∀ s ∈ S_lo, ∑ τ ∈ Γ, tupleCoeff τ s * x τ ≤ E_tgt s ∧
        E_tgt s - ∑ τ ∈ Γ, tupleCoeff τ s * x τ ≤ L_slack + 5 * Γ.card + 3 * K_res) ∧
      (∀ τ ∈ Γ, τ ≠ low_rep s0_star → ⌊w τ⌋₊ ≤ x τ) ∧
      ⌊w (low_rep s0_star)⌋₊ - K_res ≤ x (low_rep s0_star) ∧
      (∀ τ ∈ Γ, x τ ≤ ⌊w τ⌋₊ +
        (if (∃ s ∈ S_up, τ = up_rep s) ∨ (∃ s0 ∈ uShells, τ = low_rep s0) then 5 * Γ.card else 0)) := by
  classical
  let x₀ : TupleSpec → ℕ := fun τ => ⌊w τ⌋₊
  have hcoeff_le5 : ∀ τ ∈ Γ, ∀ s, tupleCoeff τ s ≤ 5 := by
    intro τ hτ s
    have h1 : τ.midShells.count s ≤ τ.midShells.length := List.count_le_length
    have h2 := hΓ_len τ hτ
    dsimp only [tupleCoeff]
    split_ifs <;> omega
  -- Step 1: Upper-shell deficits `defic_up s`
  have hup_le : ∀ s ∈ S_up, ∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ ≤ E_tgt s := by
    intro s hs
    have hR : ((∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ : ℕ) : ℝ) ≤ (E_tgt s : ℝ) := by
      rw [← hw_up s hs, Nat.cast_sum]
      refine Finset.sum_le_sum fun τ hτ => ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (hw_nn τ hτ)) (Nat.cast_nonneg _)
    exact_mod_cast hR
  let defic_up : ℕ → ℕ := fun s => E_tgt s - ∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ
  have hdefic_up_le : ∀ s ∈ S_up, defic_up s ≤ 5 * Γ.card := by
    intro s hs
    have hsumR : (E_tgt s : ℝ) - ((∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ : ℕ) : ℝ) ≤ (5 * Γ.card : ℝ) := by
      rw [← hw_up s hs, Nat.cast_sum, ← Finset.sum_sub_distrib]
      calc ∑ τ ∈ Γ, ((tupleCoeff τ s : ℝ) * w τ - ((tupleCoeff τ s * x₀ τ : ℕ) : ℝ))
          ≤ ∑ _τ ∈ Γ, (5 : ℝ) := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            rw [Nat.cast_mul]
            have hfrac : w τ - (x₀ τ : ℝ) ≤ 1 := by
              have := Nat.lt_floor_add_one (w τ)
              dsimp only [x₀]; linarith
            have hc5 : (tupleCoeff τ s : ℝ) ≤ 5 := by exact_mod_cast hcoeff_le5 τ hτ s
            have hdiff_nn : 0 ≤ w τ - (x₀ τ : ℝ) := by
              have := Nat.floor_le (hw_nn τ hτ); dsimp only [x₀]; linarith
            nlinarith only [hfrac, hc5, hdiff_nn]
        _ = (Γ.card : ℝ) * 5 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 5 * (Γ.card : ℝ) := by ring
    have hR : (defic_up s : ℝ) ≤ ((5 * Γ.card : ℕ) : ℝ) := by
      dsimp only [defic_up]
      rw [Nat.cast_sub (hup_le s hs), Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hsumR]
    exact_mod_cast hR
  let D_up : ℕ := ∑ s ∈ S_up, defic_up s
  have hDup_le_K : D_up ≤ K_res := by
    have h1 : D_up ≤ ∑ _s ∈ S_up, (5 * Γ.card) := Finset.sum_le_sum hdefic_up_le
    rw [Finset.sum_const, smul_eq_mul] at h1
    calc D_up ≤ S_up.card * (5 * Γ.card) := h1
      _ = 5 * S_up.card * Γ.card := by ring
      _ ≤ K_res := hK_ge
  have hDup_le_x0 : D_up ≤ x₀ (low_rep s0_star) := hDup_le_K.trans hK_le
  -- Step 2: `uShell` deficits `u_defic s0`
  have hu_le : ∀ s0 ∈ uShells, ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), x₀ τ ≤ U_cnt s0 := by
    intro s0 hs0
    have hR : ((∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), x₀ τ : ℕ) : ℝ) ≤ (U_cnt s0 : ℝ) := by
      rw [← hw_u s0 hs0, Nat.cast_sum]
      exact Finset.sum_le_sum fun τ hτ => Nat.floor_le (hw_nn τ (Finset.mem_filter.mp hτ).1)
    exact_mod_cast hR
  let u_defic : ℕ → ℕ := fun s0 => U_cnt s0 - ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), x₀ τ
  have hudefic_le : ∀ s0 ∈ uShells, u_defic s0 ≤ Γ.card := by
    intro s0 hs0
    have hR : (u_defic s0 : ℝ) ≤ (Γ.card : ℝ) := by
      dsimp only [u_defic]
      rw [Nat.cast_sub (hu_le s0 hs0), ← hw_u s0 hs0, Nat.cast_sum, ← Finset.sum_sub_distrib]
      calc ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), (w τ - (x₀ τ : ℝ))
          ≤ ∑ _τ ∈ Γ.filter (fun τ => τ.uShell = s0), (1 : ℝ) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            have := Nat.lt_floor_add_one (w τ); dsimp only [x₀]; linarith
        _ = ((Γ.filter (fun τ => τ.uShell = s0)).card : ℝ) := by simp
        _ ≤ (Γ.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast hR
  -- Step 3: Lower-shell floor bounds
  have hlo_bounds : ∀ s ∈ S_lo,
      ∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ + L_slack ≤ E_tgt s ∧
      E_tgt s ≤ ∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ + L_slack + 5 * Γ.card := by
    intro s hs
    have h1 : ((∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ + L_slack : ℕ) : ℝ) ≤ (E_tgt s : ℝ) := by
      rw [← hw_lo s hs, Nat.cast_add, Nat.cast_sum]
      have hsum : ∑ τ ∈ Γ, ((tupleCoeff τ s * x₀ τ : ℕ) : ℝ) ≤ ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (hw_nn τ hτ)) (Nat.cast_nonneg _)
      linarith only [hsum]
    have h2 : (E_tgt s : ℝ) ≤ ((∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ + L_slack + 5 * Γ.card : ℕ) : ℝ) := by
      rw [← hw_lo s hs]
      push_cast
      have hdiff : ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ -
          ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * (x₀ τ : ℝ) ≤ 5 * (Γ.card : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ τ ∈ Γ, ((tupleCoeff τ s : ℝ) * w τ - (tupleCoeff τ s : ℝ) * (x₀ τ : ℝ))
            ≤ ∑ _τ ∈ Γ, (5 : ℝ) := by
              refine Finset.sum_le_sum fun τ hτ => ?_
              have hfrac : w τ - (x₀ τ : ℝ) ≤ 1 := by
                have := Nat.lt_floor_add_one (w τ); dsimp only [x₀]; linarith
              have hc5 : (tupleCoeff τ s : ℝ) ≤ 5 := by exact_mod_cast hcoeff_le5 τ hτ s
              have hdiff_nn : 0 ≤ w τ - (x₀ τ : ℝ) := by
                have := Nat.floor_le (hw_nn τ hτ); dsimp only [x₀]; linarith
              nlinarith only [hfrac, hc5, hdiff_nn]
          _ = 5 * (Γ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      linarith only [hdiff]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- Pairwise disjointness & injectivity of `low_rep` and `up_rep`
  have hlow_ne_up : ∀ s0 ∈ uShells, ∀ s ∈ S_up, low_rep s0 ≠ up_rep s := by
    intro s0 hs0 s hs heq
    have h1 := hlow_fin s0 hs0
    rw [heq, hup_fin s hs] at h1
    exact Finset.disjoint_left.mp hdisj h1 hs
  have hlow_inj : ∀ s1 ∈ uShells, ∀ s2 ∈ uShells, low_rep s1 = low_rep s2 → s1 = s2 := by
    intro s1 hs1 s2 hs2 heq
    rw [← hlow_u s1 hs1, heq, hlow_u s2 hs2]
  have hup_inj : ∀ s1 ∈ S_up, ∀ s2 ∈ S_up, up_rep s1 = up_rep s2 → s1 = s2 := by
    intro s1 hs1 s2 hs2 heq
    rw [← hup_fin s1 hs1, heq, hup_fin s2 hs2]
  -- Define the adjusted count `x τ`
  let addUp : TupleSpec → ℕ := fun τ => ∑ s ∈ S_up, if τ = up_rep s then defic_up s else 0
  let addLow : TupleSpec → ℕ := fun τ => ∑ s0 ∈ uShells, if τ = low_rep s0 then u_defic s0 else 0
  let x : TupleSpec → ℕ := fun τ =>
    (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ) + addUp τ + addLow τ
  -- Helper evaluation lemmas for `addUp` and `addLow`
  have haddUp_sum : ∀ (f : TupleSpec → ℕ),
      ∑ τ ∈ Γ, f τ * addUp τ = ∑ s ∈ S_up, f (up_rep s) * defic_up s := by
    intro f
    simp only [addUp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hpt : ∀ τ ∈ Γ, f τ * (if τ = up_rep s then defic_up s else 0) =
        if τ = up_rep s then f (up_rep s) * defic_up s else 0 := by
      intro τ _; split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' Γ (up_rep s), ite_eq_left (hup_mem s hs)]
  have haddLow_sum : ∀ (f : TupleSpec → ℕ),
      ∑ τ ∈ Γ, f τ * addLow τ = ∑ s0 ∈ uShells, f (low_rep s0) * u_defic s0 := by
    intro f
    simp only [addLow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s0 hs0 => ?_
    have hpt : ∀ τ ∈ Γ, f τ * (if τ = low_rep s0 then u_defic s0 else 0) =
        if τ = low_rep s0 then f (low_rep s0) * u_defic s0 else 0 := by
      intro τ _; split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' Γ (low_rep s0), ite_eq_left (hlow_mem s0 hs0)]
  have hx_base_sum : ∀ (f : TupleSpec → ℕ),
      (∑ τ ∈ Γ, f τ * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ)) +
        f (low_rep s0_star) * D_up =
      ∑ τ ∈ Γ, f τ * x₀ τ := by
    intro f
    have hmem := hlow_mem s0_star hs0_star
    have hsplit : ∀ g : TupleSpec → ℕ, ∑ τ ∈ Γ, g τ = g (low_rep s0_star) + ∑ τ ∈ Γ.erase (low_rep s0_star), g τ :=
      fun g => (Finset.add_sum_erase Γ g hmem).symm
    rw [hsplit (fun τ => f τ * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ)),
      hsplit (fun τ => f τ * x₀ τ)]
    simp only [ite_true]
    have herase : ∑ τ ∈ Γ.erase (low_rep s0_star),
          f τ * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ) =
        ∑ τ ∈ Γ.erase (low_rep s0_star), f τ * x₀ τ := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hτ)]
    rw [herase]
    have hmul : f (low_rep s0_star) * (x₀ (low_rep s0_star) - D_up) + f (low_rep s0_star) * D_up =
        f (low_rep s0_star) * x₀ (low_rep s0_star) := by
      rw [← mul_add, Nat.sub_add_cancel hDup_le_x0]
    omega
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Exact `uShells` balance
    intro s0 hs0
    let ind : TupleSpec → ℕ := fun τ => if τ.uShell = s0 then 1 else 0
    have hfilt : ∀ g : TupleSpec → ℕ,
        ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), g τ = ∑ τ ∈ Γ, ind τ * g τ := by
      intro g
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => by dsimp only [ind]; split_ifs <;> simp
    rw [hfilt x]
    have hdecomp : ∑ τ ∈ Γ, ind τ * x τ =
        (∑ τ ∈ Γ, ind τ * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ)) +
        (∑ τ ∈ Γ, ind τ * addUp τ) + (∑ τ ∈ Γ, ind τ * addLow τ) := by
      dsimp only [x]
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hdecomp, haddUp_sum ind, haddLow_sum ind]
    have haddUp_val : ∑ s ∈ S_up, ind (up_rep s) * defic_up s =
        ind (low_rep s0_star) * D_up := by
      dsimp only [D_up]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [ind, hup_u s hs, hlow_u s0_star hs0_star]
    have haddLow_val : ∑ s1 ∈ uShells, ind (low_rep s1) * u_defic s1 = u_defic s0 := by
      have hpt : ∀ s1 ∈ uShells, ind (low_rep s1) * u_defic s1 =
          if s1 = s0 then u_defic s0 else 0 := by
        intro s1 hs1
        simp only [ind, hlow_u s1 hs1]
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' uShells s0, ite_eq_left hs0]
    rw [haddUp_val, haddLow_val, hx_base_sum ind, ← hfilt x₀]
    dsimp only [u_defic]
    exact Nat.add_sub_of_le (hu_le s0 hs0)
  · -- 2. Exact `S_up` balance
    intro s hs
    have hdecomp : ∑ τ ∈ Γ, tupleCoeff τ s * x τ =
        (∑ τ ∈ Γ, tupleCoeff τ s * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ)) +
        (∑ τ ∈ Γ, tupleCoeff τ s * addUp τ) + (∑ τ ∈ Γ, tupleCoeff τ s * addLow τ) := by
      dsimp only [x]
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hdecomp, haddUp_sum (fun τ => tupleCoeff τ s), haddLow_sum (fun τ => tupleCoeff τ s)]
    have hlow0 : ∑ s0 ∈ uShells, tupleCoeff (low_rep s0) s * u_defic s0 = 0 :=
      Finset.sum_eq_zero fun s0 hs0 => by rw [hlow_up0 s0 hs0 s hs, zero_mul]
    have hup1 : ∑ s' ∈ S_up, tupleCoeff (up_rep s') s * defic_up s' = defic_up s := by
      have hpt : ∀ s' ∈ S_up, tupleCoeff (up_rep s') s * defic_up s' =
          if s' = s then defic_up s else 0 := by
        intro s' hs'
        rw [hup_up s' hs' s hs]
        by_cases heq : s' = s
        · subst heq; simp
        · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, zero_mul]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' S_up s, ite_eq_left hs]
    have hbase := hx_base_sum (fun τ => tupleCoeff τ s)
    rw [hlow_up0 s0_star hs0_star s hs, zero_mul, add_zero] at hbase
    rw [hlow0, hup1, hbase, add_zero]
    dsimp only [defic_up]
    exact Nat.add_sub_of_le (hup_le s hs)
  · -- 3. Lower-shell no-overshoot and bounded remainder
    intro s hs
    have hdecomp : ∑ τ ∈ Γ, tupleCoeff τ s * x τ =
        (∑ τ ∈ Γ, tupleCoeff τ s * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ)) +
        (∑ τ ∈ Γ, tupleCoeff τ s * addUp τ) + (∑ τ ∈ Γ, tupleCoeff τ s * addLow τ) := by
      dsimp only [x]
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hdecomp, haddUp_sum (fun τ => tupleCoeff τ s), haddLow_sum (fun τ => tupleCoeff τ s)]
    have hbase := hx_base_sum (fun τ => tupleCoeff τ s)
    have hbase_le : ∑ τ ∈ Γ, tupleCoeff τ s * (if τ = low_rep s0_star then x₀ τ - D_up else x₀ τ) ≤
        ∑ τ ∈ Γ, tupleCoeff τ s * x₀ τ := by omega
    have hup_bd : ∑ s' ∈ S_up, tupleCoeff (up_rep s') s * defic_up s' ≤ 10 * S_up.card * Γ.card := by
      calc ∑ s' ∈ S_up, tupleCoeff (up_rep s') s * defic_up s'
          ≤ ∑ _s' ∈ S_up, (2 * (5 * Γ.card)) := Finset.sum_le_sum fun s' hs' =>
              Nat.mul_le_mul (hup_lo2 s' hs' s hs) (hdefic_up_le s' hs')
        _ = S_up.card * (2 * (5 * Γ.card)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 10 * S_up.card * Γ.card := by ring
    have hlow_bd : ∑ s0 ∈ uShells, tupleCoeff (low_rep s0) s * u_defic s0 ≤ 3 * uShells.card * Γ.card := by
      calc ∑ s0 ∈ uShells, tupleCoeff (low_rep s0) s * u_defic s0
          ≤ ∑ _s0 ∈ uShells, (3 * Γ.card) := Finset.sum_le_sum fun s0 hs0 =>
              Nat.mul_le_mul (hlow_lo3 s0 hs0 s hs) (hudefic_le s0 hs0)
        _ = uShells.card * (3 * Γ.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * uShells.card * Γ.card := by ring
    have hsub_bd : tupleCoeff (low_rep s0_star) s * D_up ≤ 3 * K_res :=
      Nat.mul_le_mul (hlow_lo3 s0_star hs0_star s hs) hDup_le_K
    have ⟨hlo1, hlo2⟩ := hlo_bounds s hs
    constructor <;> omega
  · -- 4. Per-tuple lower bound for `τ ≠ low_rep s0_star`
    intro τ _ hne
    dsimp only [x, x₀]
    rw [ite_eq_right hne]
    omega
  · -- 4b. Lower bound for `low_rep s0_star`
    dsimp only [x, x₀]
    rw [ite_eq_left rfl]
    omega
  · -- 5. Per-tuple upper bound `x τ ≤ ⌊w τ⌋₊ + 5 * Γ.card`
    intro τ _
    have hup_at : addUp τ ≤ 5 * Γ.card := by
      by_cases hex : ∃ s ∈ S_up, τ = up_rep s
      · obtain ⟨s, hs, rfl⟩ := hex
        have hpt : ∀ s' ∈ S_up, (if up_rep s = up_rep s' then defic_up s' else 0) =
            if s' = s then defic_up s else 0 := by
          intro s' hs'
          by_cases h : s' = s
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (fun heq => h (hup_inj s hs s' hs' heq).symm)]
        dsimp only [addUp]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' S_up s, ite_eq_left hs]
        exact hdefic_up_le s hs
      · push Not at hex
        have h0 : addUp τ = 0 := Finset.sum_eq_zero fun s hs => ite_eq_right (hex s hs)
        omega
    have hlow_at : addLow τ ≤ Γ.card := by
      by_cases hex : ∃ s0 ∈ uShells, τ = low_rep s0
      · obtain ⟨s0, hs0, rfl⟩ := hex
        have hpt : ∀ s1 ∈ uShells, (if low_rep s0 = low_rep s1 then u_defic s1 else 0) =
            if s1 = s0 then u_defic s0 else 0 := by
          intro s1 hs1
          by_cases h : s1 = s0
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (fun heq => h (hlow_inj s0 hs0 s1 hs1 heq).symm)]
        dsimp only [addLow]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' uShells s0, ite_eq_left hs0]
        exact hudefic_le s0 hs0
      · push Not at hex
        have h0 : addLow τ = 0 := Finset.sum_eq_zero fun s0 hs0 => ite_eq_right (hex s0 hs0)
        omega
    have hmut : addUp τ = 0 ∨ addLow τ = 0 := by
      by_cases hex : ∃ s ∈ S_up, τ = up_rep s
      · right
        obtain ⟨s, hs, rfl⟩ := hex
        exact Finset.sum_eq_zero fun s0 hs0 => ite_eq_right (hlow_ne_up s0 hs0 s hs).symm
      · left
        push Not at hex
        exact Finset.sum_eq_zero fun s hs => ite_eq_right (hex s hs)
    dsimp only [x, x₀]
    by_cases hrep : (∃ s ∈ S_up, τ = up_rep s) ∨ (∃ s0 ∈ uShells, τ = low_rep s0)
    · rw [ite_eq_left hrep]
      split_ifs <;> rcases hmut with h1 | h2 <;> omega
    · rw [ite_eq_right hrep]
      push Not at hrep
      have h1 : addUp τ = 0 := Finset.sum_eq_zero fun s hs => ite_eq_right (hrep.1 s hs)
      have h2 : addLow τ = 0 := Finset.sum_eq_zero fun s0 hs0 => ite_eq_right (hrep.2 s0 hs0)
      split_ifs <;> omega

/-! ### Section 4: Bootstrap Pairs, Rare-Seed Spread, Distance-2 Mixing, and Hall Check -/

/-- Distance-2 convex mixing: for any `x ∈ [T0 + 1, T0 + 11]`, returns integers `a, b` with
`T0 ≤ a`, `b ≤ T0 + 13`, `b = a + 2`, and `θ ∈ [1/4, 3/4]` satisfying `(1 - θ) * a + θ * b = x`. -/
private lemma mix_two_step_bounds {T0 : ℕ} {x : ℝ}
    (hx_lo : (T0 : ℝ) + 1 ≤ x) (hx_hi : x ≤ (T0 : ℝ) + 11) :
    ∃ (a b : ℕ) (θ : ℝ),
      T0 ≤ a ∧ b ≤ T0 + 13 ∧ b = a + 2 ∧
      (1 / 4 : ℝ) ≤ θ ∧ θ ≤ (3 / 4 : ℝ) ∧
      (1 - θ) * (a : ℝ) + θ * (b : ℝ) = x := by
  let k := ⌊x⌋₊
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith only [hx_lo, Nat.cast_nonneg (α := ℝ) T0])
  have hk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_ge_T0 : T0 + 1 ≤ k := by
    have hR : ((T0 + 1 : ℕ) : ℝ) ≤ x := by push_cast; linarith only [hx_lo]
    exact Nat.le_floor hR
  have hk_le_T0 : k ≤ T0 + 11 := by
    have hR : (k : ℝ) ≤ ((T0 + 11 : ℕ) : ℝ) := by push_cast; linarith only [hk_le, hx_hi]
    exact_mod_cast hR
  by_cases hhalf : x - (k : ℝ) ≤ 1 / 2
  · refine ⟨k - 1, k + 1, (x - ((k - 1 : ℕ) : ℝ)) / 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hc]; linarith only [hk_le]
    · have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hc]; linarith only [hhalf]
    · have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hc2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hc1, hc2]; ring
  · push Not at hhalf
    refine ⟨k, k + 2, (x - (k : ℝ)) / 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · linarith only [hhalf]
    · linarith only [hk_lt]
    · have hc2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      rw [hc2]; ring

/-- Explicit Band-1 pair set `{a₁ | A ≤ a₁ ∧ a₁ ≤ S / 2 ∧ S - a₁ < k_split}` for bootstrapping
finishing shells `j ∈ [k_split, 52 * T0 / 100]` and rare seeds `j ∈ [52 * T0 / 100, 58 * T0 / 100]`. -/
def midPairSet (A k_split S : ℕ) : Finset ℕ :=
  (Finset.Icc A (S / 2)).filter (fun a₁ => S - a₁ < k_split)

private lemma midPairSet_spec {A k_split S a₁ : ℕ} (ha : a₁ ∈ midPairSet A k_split S) :
    A ≤ a₁ ∧ a₁ ≤ S - a₁ ∧ S - a₁ < k_split ∧ a₁ + (S - a₁) = S := by
  rcases Finset.mem_filter.mp ha with ⟨hIcc, hlt⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨hlo, hhi⟩
  refine ⟨hlo, by omega, hlt, by omega⟩

private lemma midPairSet_card_ge {T0 A k_split S : ℕ}
    (hT0 : 4000 ≤ T0)
    (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hk_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hS_lo : 17 * T0 / 100 ≤ S) (hS_hi : S ≤ 65 * T0 / 100 + 10) :
    T0 / 50 ≤ (midPairSet A k_split S).card := by
  let lo := max A (S + 1 - k_split)
  have hsub : Finset.Icc lo (S / 2) ⊆ midPairSet A k_split S := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans h1, h2⟩, ?_⟩
    have hge : S + 1 - k_split ≤ a := (le_max_right _ _).trans h1
    omega
  have hcard : (Finset.Icc lo (S / 2)).card ≤ (midPairSet A k_split S).card :=
    Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hgap : T0 / 50 ≤ S / 2 + 1 - lo := by
    dsimp only [lo]
    by_cases h : A ≤ S + 1 - k_split
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (le_of_not_ge h)]; omega
  exact hgap.trans hcard

/-- Count of `a₁ ∈ midPairSet A k_split S` with `[a₁, S - a₁].count k > 0` weighted by `count` is `≤ 2`. -/
private lemma sum_midPairSet_count_le_two (A k_split S k : ℕ) :
    ∑ a₁ ∈ midPairSet A k_split S, ([a₁, S - a₁] : List ℕ).count k ≤ 2 := by
  have hpt : ∀ a₁ ∈ midPairSet A k_split S,
      ([a₁, S - a₁] : List ℕ).count k =
        (if a₁ = k then 1 else 0) + (if S - a₁ = k then 1 else 0) := by
    intro a₁ _
    rw [List.count_cons, List.count_cons, List.count_nil]
    simp only [beq_iff_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have h1 : ∑ a₁ ∈ midPairSet A k_split S, (if a₁ = k then 1 else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> omega
  have h2 : ∑ a₁ ∈ midPairSet A k_split S, (if S - a₁ = k then 1 else 0) ≤ 1 := by
    have hsub : (midPairSet A k_split S).filter (fun a₁ => S - a₁ = k) ⊆ {S - k} := by
      intro a₁ ha₁
      rcases Finset.mem_filter.mp ha₁ with ⟨hm, heq⟩
      have hspec := midPairSet_spec hm
      simp only [Finset.mem_singleton]
      omega
    rw [← Finset.card_filter]
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Standalone Hall-condition verifier for `master_realize_U1_seeded`: given proportional finishing
pool slicing (`finPool j q ≤ 48 * N_fin * e_q / E_j + 4`), `N_fin ≥ c_fin * t / T0^2`,
`B_fin ≤ C_B * (log n)^{-24/100} * t`, and `E_err ≤ C_E * T0^8`, verifies `hHall` cleanly. -/
private lemma verify_hHall_shell {n t T0 j q a N_fin E_j e_q fin_q : ℕ}
    {B_fin E_err K_const C_B C_E : ℝ}
    (hn : 1000 ≤ n) (hT0_pos : 0 < T0)
    (ht_pos : (0 : ℝ) < (t : ℝ))
    (hK_nn : 0 ≤ K_const) (hCB_pos : 0 < C_B) (hCE_pos : 0 < C_E)
    (hB_nn : 0 ≤ B_fin) (hE_nn : 0 ≤ E_err)
    (hfin_le : (fin_q : ℝ) ≤ 48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ) + 4)
    (hEj_ge : (1 / 10 : ℝ) * (t : ℝ) / (j : ℝ) ≤ (E_j : ℝ))
    (heq_le : (e_q : ℝ) ≤ 2 * (t : ℝ) / (q : ℝ))
    (hB_le : B_fin ≤ C_B * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ))
    (hE_le : E_err ≤ C_E * (T0 : ℝ) ^ (8 : ℕ))
    (hj_pos : 0 < j) (hj_le : j ≤ T0)
    (hq_pos : 0 < q) (hq_ge : (n : ℝ) ^ (24 / 100 : ℝ) ≤ (q : ℝ)) (hq_le : (q : ℝ) ≤ (n : ℝ) ^ (65 / 100 : ℝ))
    (ha_pos : 0 < a) (haq_ge : (n : ℝ) ≤ (a : ℝ) * (q : ℝ))
    (htj_le : (t : ℝ) * (T0 : ℝ) ≤ 6 * (n : ℝ))
    (hN_ge : (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 : ℝ) ^ (2 : ℕ)) ≤ (N_fin : ℝ))
    -- 4 tiny asymptotic conditions (proved once in `eventually_packglue_env`)
    (h_t1 : K_const * C_B * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) ≤ 1 / 4)
    (h_t2 : K_const * C_E * 960 * ((T0 : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ)) ≤ 1 / 4)
    (h_t3 : K_const * 5 * C_B * ((T0 : ℝ) ^ (2 : ℕ)) ≤
      (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ))
    (h_t4 : K_const * 5 * C_E * ((T0 : ℝ) ^ (10 : ℕ)) ≤
      (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (t : ℝ)) :
    (K_const * (B_fin / (a : ℝ) + E_err)) * ((fin_q : ℝ) + 1) ≤ (N_fin : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0R_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr hT0_pos
  have hjR_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hEj_pos : (0 : ℝ) < (E_j : ℝ) := lt_of_lt_of_le (by positivity) hEj_ge
  have hN_nn : (0 : ℝ) ≤ (N_fin : ℝ) := Nat.cast_nonneg N_fin
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hn_pos).mpr h1
  have hrpow_le1 : (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog_ge1 (by norm_num)
  have hrat_eq : (e_q : ℝ) / (E_j : ℝ) ≤ 20 * (j : ℝ) / (q : ℝ) := by
    have h1 : (e_q : ℝ) / (E_j : ℝ) ≤ (2 * (t : ℝ) / (q : ℝ)) / ((1 / 10 : ℝ) * (t : ℝ) / (j : ℝ)) :=
      div_le_div₀ (by positivity) heq_le (by positivity) hEj_ge
    have h2 : (2 * (t : ℝ) / (q : ℝ)) / ((1 / 10 : ℝ) * (t : ℝ) / (j : ℝ)) = 20 * (j : ℝ) / (q : ℝ) := by
      field_simp [ht_pos.ne', hqR_pos.ne', hjR_pos.ne']; ring
    linarith only [h1, h2]
  have ha_ge : (n : ℝ) ^ (35 / 100 : ℝ) ≤ (a : ℝ) := by
    have hpow_mul : (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (65 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : (n : ℝ) ^ (35 / 100 : ℝ) * (q : ℝ) ≤ (a : ℝ) * (q : ℝ) := by
      calc (n : ℝ) ^ (35 / 100 : ℝ) * (q : ℝ)
          ≤ (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (65 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = (n : ℝ) := hpow_mul
        _ ≤ (a : ℝ) * (q : ℝ) := haq_ge
    exact le_of_mul_le_mul_right h1 hqR_pos
  -- Term 1: `K_const * (B_fin / a) * (48 * N_fin * e_q / E_j) ≤ (1/4) * N_fin`
  have hterm1 : K_const * (B_fin / (a : ℝ)) * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ)) ≤
      (1 / 4 : ℝ) * (N_fin : ℝ) := by
    have hj_leR : (j : ℝ) ≤ (T0 : ℝ) := Nat.cast_le.mpr hj_le
    have h1 : (B_fin / (a : ℝ)) * (48 * (e_q : ℝ) / (E_j : ℝ)) ≤
        C_B * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) := by
      have hmul : (B_fin / (a : ℝ)) * (48 * ((e_q : ℝ) / (E_j : ℝ))) ≤
          ((C_B * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ)) / (a : ℝ)) *
            (48 * (20 * (j : ℝ) / (q : ℝ))) :=
        mul_le_mul (div_le_div_of_nonneg_right hB_le haR_pos.le)
          (mul_le_mul_of_nonneg_left hrat_eq (by norm_num)) (by positivity) (by positivity)
      have hrew1 : (B_fin / (a : ℝ)) * (48 * (e_q : ℝ) / (E_j : ℝ)) =
          (B_fin / (a : ℝ)) * (48 * ((e_q : ℝ) / (E_j : ℝ))) := by ring
      have hrew2 : ((C_B * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ)) / (a : ℝ)) *
            (48 * (20 * (j : ℝ) / (q : ℝ))) =
          C_B * 960 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (((t : ℝ) * (j : ℝ)) / ((a : ℝ) * (q : ℝ))) := by
        ring
      have htj_div : ((t : ℝ) * (j : ℝ)) / ((a : ℝ) * (q : ℝ)) ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        have htj : (t : ℝ) * (j : ℝ) ≤ 6 * (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hj_leR ht_pos.le).trans htj_le
        linarith only [htj, haq_ge]
      have hnn : 0 ≤ C_B * 960 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) := by positivity
      calc (B_fin / (a : ℝ)) * (48 * (e_q : ℝ) / (E_j : ℝ))
          ≤ C_B * 960 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (((t : ℝ) * (j : ℝ)) / ((a : ℝ) * (q : ℝ))) := by
            linarith only [hmul, hrew1, hrew2]
        _ ≤ C_B * 960 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * 6 :=
            mul_le_mul_of_nonneg_left htj_div hnn
        _ = C_B * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) := by ring
    have hrew : K_const * (B_fin / (a : ℝ)) * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ)) =
        (K_const * ((B_fin / (a : ℝ)) * (48 * (e_q : ℝ) / (E_j : ℝ)))) * (N_fin : ℝ) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ hN_nn
    calc K_const * ((B_fin / (a : ℝ)) * (48 * (e_q : ℝ) / (E_j : ℝ)))
        ≤ K_const * (C_B * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hK_nn
      _ = K_const * C_B * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) := by ring
      _ ≤ 1 / 4 := h_t1
  -- Term 2: `K_const * E_err * (48 * N_fin * e_q / E_j) ≤ (1/4) * N_fin`
  have hterm2 : K_const * E_err * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ)) ≤
      (1 / 4 : ℝ) * (N_fin : ℝ) := by
    have hj_leR : (j : ℝ) ≤ (T0 : ℝ) := Nat.cast_le.mpr hj_le
    have h1 : E_err * (48 * (e_q : ℝ) / (E_j : ℝ)) ≤
        C_E * 960 * ((T0 : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ)) := by
      have hmul : E_err * (48 * ((e_q : ℝ) / (E_j : ℝ))) ≤
          (C_E * (T0 : ℝ) ^ (8 : ℕ)) * (48 * (20 * (T0 : ℝ) / ((n : ℝ) ^ (24 / 100 : ℝ)))) :=
        mul_le_mul hE_le
          (mul_le_mul_of_nonneg_left (hrat_eq.trans (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hj_leR (by norm_num)) (by positivity) hq_ge)) (by norm_num))
          (by positivity) (by positivity)
      have hrew1 : E_err * (48 * (e_q : ℝ) / (E_j : ℝ)) = E_err * (48 * ((e_q : ℝ) / (E_j : ℝ))) := by ring
      have hrew2 : (C_E * (T0 : ℝ) ^ (8 : ℕ)) * (48 * (20 * (T0 : ℝ) / ((n : ℝ) ^ (24 / 100 : ℝ)))) =
          C_E * 960 * ((T0 : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ)) := by ring
      linarith only [hmul, hrew1, hrew2]
    have hrew : K_const * E_err * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ)) =
        (K_const * (E_err * (48 * (e_q : ℝ) / (E_j : ℝ)))) * (N_fin : ℝ) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ hN_nn
    calc K_const * (E_err * (48 * (e_q : ℝ) / (E_j : ℝ)))
        ≤ K_const * (C_E * 960 * ((T0 : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hK_nn
      _ = K_const * C_E * 960 * ((T0 : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ)) := by ring
      _ ≤ 1 / 4 := h_t2
  -- Term 3: `K_const * (B_fin / a) * 5 ≤ (1/4) * N_fin`
  have hterm3 : K_const * (B_fin / (a : ℝ)) * 5 ≤ (1 / 4 : ℝ) * (N_fin : ℝ) := by
    have hB_t : B_fin ≤ C_B * (t : ℝ) := by
      calc B_fin ≤ C_B * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) := hB_le
        _ ≤ C_B * 1 * (t : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le1 hCB_pos.le) ht_pos.le
        _ = C_B * (t : ℝ) := by ring
    have h1 : K_const * (B_fin / (a : ℝ)) * 5 ≤
        K_const * 5 * C_B * (t : ℝ) / ((n : ℝ) ^ (35 / 100 : ℝ)) := by
      have hdiv : B_fin / (a : ℝ) ≤ (C_B * (t : ℝ)) / ((n : ℝ) ^ (35 / 100 : ℝ)) :=
        div_le_div₀ (by positivity) hB_t (by positivity) ha_ge
      have := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ K_const * 5)
      linarith only [this, show K_const * (B_fin / (a : ℝ)) * 5 = (K_const * 5) * (B_fin / (a : ℝ)) by ring,
        show (K_const * 5) * ((C_B * (t : ℝ)) / ((n : ℝ) ^ (35 / 100 : ℝ))) =
          K_const * 5 * C_B * (t : ℝ) / ((n : ℝ) ^ (35 / 100 : ℝ)) by ring]
    have h2 : K_const * 5 * C_B * (t : ℝ) / ((n : ℝ) ^ (35 / 100 : ℝ)) ≤
        (1 / 4 : ℝ) * ((1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 : ℝ) ^ (2 : ℕ))) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h_t3 (by positivity : (0 : ℝ) ≤ (t : ℝ) / ((T0 : ℝ) ^ (2 : ℕ)))
      have hT0ne : (T0 : ℝ) ≠ 0 := hT0R_pos.ne'
      have hL : K_const * 5 * C_B * (T0 : ℝ) ^ (2 : ℕ) * ((t : ℝ) / (T0 : ℝ) ^ (2 : ℕ)) =
          K_const * 5 * C_B * (t : ℝ) := by field_simp [hT0ne]
      have hR : (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ) * ((t : ℝ) / (T0 : ℝ) ^ (2 : ℕ)) =
          (1 / 4 : ℝ) * ((1 / 100000000000 : ℝ) * (t : ℝ) / (T0 : ℝ) ^ (2 : ℕ)) * (n : ℝ) ^ (35 / 100 : ℝ) := by ring
      linarith only [hmul, hL, hR]
    linarith only [h1, h2, hN_ge]
  -- Term 4: `K_const * E_err * 5 ≤ (1/4) * N_fin`
  have hterm4 : K_const * E_err * 5 ≤ (1 / 4 : ℝ) * (N_fin : ℝ) := by
    have h1 : K_const * E_err * 5 ≤ K_const * 5 * C_E * (T0 : ℝ) ^ (8 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hE_le (by positivity : (0 : ℝ) ≤ K_const * 5)
      linarith only [this, show K_const * E_err * 5 = (K_const * 5) * E_err by ring,
        show (K_const * 5) * (C_E * (T0 : ℝ) ^ (8 : ℕ)) = K_const * 5 * C_E * (T0 : ℝ) ^ (8 : ℕ) by ring]
    have h2 : K_const * 5 * C_E * (T0 : ℝ) ^ (8 : ℕ) ≤
        (1 / 4 : ℝ) * ((1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 : ℝ) ^ (2 : ℕ))) := by
      have hT2_pos : (0 : ℝ) < (T0 : ℝ) ^ (2 : ℕ) := by positivity
      rw [show (1 / 4 : ℝ) * ((1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 : ℝ) ^ (2 : ℕ))) =
          ((1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (t : ℝ)) / ((T0 : ℝ) ^ (2 : ℕ)) by ring,
        le_div_iff₀ hT2_pos]
      have hpow : K_const * 5 * C_E * (T0 : ℝ) ^ (8 : ℕ) * (T0 : ℝ) ^ (2 : ℕ) =
          K_const * 5 * C_E * (T0 : ℝ) ^ (10 : ℕ) := by ring
      linarith only [h_t4, hpow]
    linarith only [h1, h2, hN_ge]
  have hfin1 : (fin_q : ℝ) + 1 ≤ 48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ) + 5 := by
    linarith only [hfin_le]
  have hLHS_nn : 0 ≤ K_const * (B_fin / (a : ℝ) + E_err) := by positivity
  calc (K_const * (B_fin / (a : ℝ) + E_err)) * ((fin_q : ℝ) + 1)
      ≤ (K_const * (B_fin / (a : ℝ) + E_err)) * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ) + 5) :=
        mul_le_mul_of_nonneg_left hfin1 hLHS_nn
    _ = K_const * (B_fin / (a : ℝ)) * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ)) +
        K_const * E_err * (48 * (N_fin : ℝ) * (e_q : ℝ) / (E_j : ℝ)) +
        K_const * (B_fin / (a : ℝ)) * 5 +
        K_const * E_err * 5 := by ring
    _ ≤ (N_fin : ℝ) := by linarith only [hterm1, hterm2, hterm3, hterm4]

/-! ### Section 5: Band-1 `5/1000` Re-Aggregation, Harmonic Log Bound, and Log-Weight Bounds -/

/-- Elementary telescoping harmonic bound: `∑_{s ∈ [A, B]} 1/s ≤ log B - log (A - 1)`. -/
private lemma sum_inv_Icc_le_log {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ s ∈ Finset.Icc A B, (1 / (s : ℝ)) ≤ Real.log (B : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) := by
  have hpt : ∀ s ∈ Finset.Icc A B,
      (1 / (s : ℝ)) ≤ Real.log (s : ℝ) - Real.log ((s - 1 : ℕ) : ℝ) := by
    intro s hs
    have hs2 : 2 ≤ s := hA.trans (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hsm1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - 1 by omega)
    have hrat_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) / (s : ℝ) := div_pos hsm1_pos hs_pos
    have hlog := Real.log_le_sub_one_of_pos hrat_pos
    rw [Real.log_div hsm1_pos.ne' hs_pos.ne'] at hlog
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at hlog ⊢
    have hrew : ((s : ℝ) - 1) / (s : ℝ) - 1 = -(1 / (s : ℝ)) := by field_simp [hs_pos.ne']; ring
    linarith only [hlog, hrew]
  calc ∑ s ∈ Finset.Icc A B, (1 / (s : ℝ))
      ≤ ∑ s ∈ Finset.Icc A B, (Real.log (s : ℝ) - Real.log ((s - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = Real.log (B : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) := by
        have htel : ∀ k : ℕ,
            ∑ s ∈ Finset.Icc A (A + k), (Real.log (s : ℝ) - Real.log ((s - 1 : ℕ) : ℝ)) =
              Real.log ((A + k : ℕ) : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) := by
          intro k
          induction k with
          | zero => simp
          | succ m ih =>
            have hIcc : Finset.Icc A (A + (m + 1)) = insert (A + (m + 1)) (Finset.Icc A (A + m)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
            have hsub : A + (m + 1) - 1 = A + m := by omega
            rw [hsub]; ring
        have hB : B = A + (B - A) := by omega
        rw [hB, htel (B - A)]

/-- Sharp Band-1 re-aggregation at `5 / 1000` (leaving `1 / 1000` slack for bootstrap & rounding
so `Stage4ShellsProp` keeps its exact `6 / 1000` Band-1 bound). -/
private lemma band1_reagg_five_thousandths {n Y k_split t s : ℕ} {e : ℕ → ℕ}
    (hn : 1000 ≤ n) (hT0_big : 100000 ≤ T0 n)
    (hk_hi : k_split ≤ 35 * T0 n / 100 + 2)
    (hZ4_le : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ strictShellCutoff (6 * T0 n / 100 + 1))
    (hs_lo : 6 * T0 n / 100 < s) (hs_hi : s < k_split)
    (hs_inv : (997 / 1000 : ℝ) / (s : ℝ) ≤ ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ∧
      ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) / (s : ℝ))
    (ht_pos : (0 : ℝ) < (t : ℝ))
    (hcard_err : (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) ≤ (1 / 10000 : ℝ))
    (hk_eq : k_split = microShell (n / Y))
    (he1 : ∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ n / Y →
      (1 - (1053 / 1000 : ℝ) * (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
          ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
      (e p : ℝ) ≤ ((1001 / 1000 : ℝ) - (949 / 1000 : ℝ) *
          (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
          ((t : ℝ) / (p : ℝ)) + 2) :
    let b : ℝ := (s : ℝ) / (T0 n : ℝ)
    |(s : ℝ) * ((∑ p ∈ microPrimes s, (e p : ℝ)) / (t : ℝ)) - (1 - b / (1 - b))| ≤
      (55 / 1000 : ℝ) * (b / (1 - b)) + (5 / 1000 : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hT0_pos : (0 : ℝ) < (T0 n : ℝ) := by exact_mod_cast (show 0 < T0 n by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have ⟨hT0_lo, hT0_hi⟩ := T0_real_bounds_glue (show 2 ≤ n by omega)
  have hlogn_lo : (((T0 n : ℝ) - 1) / 20) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h2 : (T0 n : ℝ) - 1 ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by linarith only [hT0_hi]
    have := (le_div_iff₀ hlog2_pos).mp h2
    linarith only [this]
  have hlogn_hi : Real.log (n : ℝ) ≤ ((T0 n : ℝ) / 20) * Real.log 2 := by
    have := (div_le_iff₀ hlog2_pos).mp hT0_lo
    linarith only [this]
  set b : ℝ := (s : ℝ) / (T0 n : ℝ)
  have hb_nn : 0 ≤ b := by positivity
  have hs_le36 : (s : ℝ) ≤ (36 / 100 : ℝ) * (T0 n : ℝ) := by
    have hnat : 100 * s ≤ 36 * T0 n := by omega
    have hR : (100 : ℝ) * (s : ℝ) ≤ 36 * (T0 n : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hb_le36 : b ≤ 36 / 100 := (div_le_iff₀ hT0_pos).mpr hs_le36
  have h1b_pos : 0 < 1 - b := by linarith only [hb_le36]
  set x : ℝ := b / (1 - b)
  have hx_nn : 0 ≤ x := div_nonneg hb_nn h1b_pos.le
  have hx_le6 : x ≤ 6 / 10 := by
    dsimp only [x]; rw [div_le_iff₀ h1b_pos]; linarith only [hb_le36]
  have hT0m1_big : (99999 : ℝ) ≤ (T0 n : ℝ) - 1 := by
    have : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
    linarith only [this]
  have hT0m1_pos : (0 : ℝ) < (T0 n : ℝ) - 1 := by linarith only [hT0m1_big]
  have hpe : ∀ p ∈ microPrimes s,
      (1 - (1053 / 1000 : ℝ) * (x + 1 / 10000)) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
      (e p : ℝ) ≤ (1001 / 1000 - (949 / 1000 : ℝ) * x) * ((t : ℝ) / (p : ℝ)) + 2 := by
    intro p hp
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    have hp_lo : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p := by
      have hgt : strictShellCutoff (6 * T0 n / 100 + 1) < p := by
        by_contra hle; push Not at hle
        have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle
        omega
      omega
    have hp_hi : p ≤ n / Y :=
      le_of_lt (microShell_lt_imp_lt (by rw [hsh, ← hk_eq]; exact hs_hi))
    have ⟨h1, h2⟩ := he1 p hpr hp_lo hp_hi
    have ⟨hlp_lo, hlp_hi⟩ := log_div_log_two_approx hpr.one_lt.le
    rw [hsh] at hlp_lo hlp_hi
    have hlogp_lo : ((s : ℝ) / 20) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have hrew : (20 / Real.log 2) * Real.log (p : ℝ) = Real.log (p : ℝ) / (Real.log 2 / 20) := by
        field_simp [hlog2_pos.ne']
      rw [hrew, le_div_iff₀ (by positivity)] at hlp_lo
      linarith only [hlp_lo]
    have hlogp_hi : Real.log (p : ℝ) ≤ (((s : ℝ) + 1) / 20) * Real.log 2 := by
      have hrew : (20 / Real.log 2) * Real.log (p : ℝ) = Real.log (p : ℝ) / (Real.log 2 / 20) := by
        field_simp [hlog2_pos.ne']
      rw [hrew, div_le_iff₀ (by positivity)] at hlp_hi
      linarith only [hlp_hi]
    set u := Real.log (p : ℝ) / Real.log (n : ℝ)
    have hb_le_u : b ≤ u := by
      dsimp only [b, u]
      calc (s : ℝ) / (T0 n : ℝ)
          = (((s : ℝ) / 20) * Real.log 2) / (((T0 n : ℝ) / 20) * Real.log 2) := by
            field_simp [hT0_pos.ne', hlog2_pos.ne']
        _ ≤ (((s : ℝ) / 20) * Real.log 2) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogn_pos hlogn_hi
        _ ≤ Real.log (p : ℝ) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlogp_lo hlogn_pos.le
    have hu_le : u ≤ ((s : ℝ) + 1) / ((T0 n : ℝ) - 1) := by
      dsimp only [u]
      calc Real.log (p : ℝ) / Real.log (n : ℝ)
          ≤ ((((s : ℝ) + 1) / 20) * Real.log 2) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlogp_hi hlogn_pos.le
        _ ≤ ((((s : ℝ) + 1) / 20) * Real.log 2) / ((((T0 n : ℝ) - 1) / 20) * Real.log 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogn_lo
        _ = ((s : ℝ) + 1) / ((T0 n : ℝ) - 1) := by field_simp [hT0m1_pos.ne', hlog2_pos.ne']
    have hu_sub_tiny : u - b ≤ (3 / 100000 : ℝ) := by
      have hdiff : ((s : ℝ) + 1) / ((T0 n : ℝ) - 1) - (s : ℝ) / (T0 n : ℝ) =
          ((T0 n : ℝ) + (s : ℝ)) / ((T0 n : ℝ) * ((T0 n : ℝ) - 1)) := by
        field_simp [hT0_pos.ne', hT0m1_pos.ne']; ring
      have hnum : (T0 n : ℝ) + (s : ℝ) ≤ 2 * (T0 n : ℝ) := by linarith only [hs_le36, hT0_pos]
      have hfrac : ((T0 n : ℝ) + (s : ℝ)) / ((T0 n : ℝ) * ((T0 n : ℝ) - 1)) ≤
          2 / ((T0 n : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by positivity) hT0m1_pos]
        nlinarith only [hnum, hT0m1_pos]
      have h299 : 2 / ((T0 n : ℝ) - 1) ≤ 2 / 99999 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT0m1_big
      linarith only [hu_le, hdiff, hfrac, h299]
    have hu_lt37 : u ≤ 37 / 100 := by linarith only [hb_le36, hu_sub_tiny]
    have h1u_pos : 0 < 1 - u := by linarith only [hu_lt37]
    have hratio_eq : Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) = u / (1 - u) := by
      dsimp only [u]
      have hsub_ne : Real.log (n : ℝ) - Real.log (p : ℝ) ≠ 0 := by
        have hlt : Real.log (p : ℝ) < Real.log (n : ℝ) := (div_lt_one hlogn_pos).mp (by linarith only [hu_lt37])
        linarith only [hlt]
      field_simp [hlogn_pos.ne', h1u_pos.ne', hsub_ne]
    have hrat_lo : x ≤ Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) := by
      rw [hratio_eq]; dsimp only [x]
      rw [div_le_div_iff₀ h1b_pos h1u_pos]; nlinarith only [hb_le_u]
    have hrat_hi : Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤ x + 1 / 10000 := by
      rw [hratio_eq]; dsimp only [x]
      have hdiff : u / (1 - u) - b / (1 - b) = (u - b) / ((1 - u) * (1 - b)) := by
        field_simp [h1u_pos.ne', h1b_pos.ne']; ring
      have hden : (36 / 100 : ℝ) ≤ (1 - u) * (1 - b) := by nlinarith only [hu_lt37, hb_le36]
      have hbd : (u - b) / ((1 - u) * (1 - b)) ≤ (3 / 100000 : ℝ) / (36 / 100 : ℝ) :=
        (div_le_div_of_nonneg_right hu_sub_tiny (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
      linarith only [hdiff, hbd]
    have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := div_nonneg ht_pos.le (Nat.cast_nonneg p)
    constructor
    · nlinarith only [h1, hrat_hi, htp_nn]
    · nlinarith only [h2, hrat_lo, htp_nn]
  have hs_inv_lo : (997 / 1000 : ℝ) ≤ (s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hs_inv.1 hs_pos.le
    rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
  have hs_inv_hi : (s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hs_inv.2 hs_pos.le
    rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
  have hsum_inv : ∑ p ∈ microPrimes s, ((t : ℝ) / (p : ℝ)) =
      (t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  set c_lo : ℝ := 1 - (1053 / 1000 : ℝ) * (x + 1 / 10000)
  set c_hi : ℝ := 1001 / 1000 - (949 / 1000 : ℝ) * x
  have hclo_nn : 0 ≤ c_lo := by dsimp only [c_lo]; linarith only [hx_le6]
  have hchi_nn : 0 ≤ c_hi := by dsimp only [c_hi]; linarith only [hx_le6]
  have hR_lo : (997 / 1000 : ℝ) * c_lo - (1 / 10000 : ℝ) ≤
      (s : ℝ) * ((∑ p ∈ microPrimes s, (e p : ℝ)) / (t : ℝ)) := by
    have hsum_lo : c_lo * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
        2 * ((microPrimes s).card : ℝ) ≤ ∑ p ∈ microPrimes s, (e p : ℝ) := by
      calc c_lo * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) - 2 * ((microPrimes s).card : ℝ)
          = ∑ p ∈ microPrimes s, (c_lo * ((t : ℝ) / (p : ℝ)) - 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
        _ ≤ ∑ p ∈ microPrimes s, (e p : ℝ) := Finset.sum_le_sum fun p hp => (hpe p hp).1
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_lo ht_pos.le) hs_pos.le
    have hrew : (s : ℝ) * ((c_lo * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
        2 * ((microPrimes s).card : ℝ)) / (t : ℝ)) =
        c_lo * ((s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
        (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
    nlinarith only [h1, hrew, hs_inv_lo, hclo_nn, hcard_err]
  have hR_hi : (s : ℝ) * ((∑ p ∈ microPrimes s, (e p : ℝ)) / (t : ℝ)) ≤
      (1003 / 1000 : ℝ) * c_hi + (1 / 10000 : ℝ) := by
    have hsum_hi : ∑ p ∈ microPrimes s, (e p : ℝ) ≤
        c_hi * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) + 2 * ((microPrimes s).card : ℝ) := by
      calc ∑ p ∈ microPrimes s, (e p : ℝ)
          ≤ ∑ p ∈ microPrimes s, (c_hi * ((t : ℝ) / (p : ℝ)) + 2) :=
            Finset.sum_le_sum fun p hp => (hpe p hp).2
        _ = c_hi * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) + 2 * ((microPrimes s).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_hi ht_pos.le) hs_pos.le
    have hrew : (s : ℝ) * ((c_hi * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
        2 * ((microPrimes s).card : ℝ)) / (t : ℝ)) =
        c_hi * ((s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
        (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
    nlinarith only [h1, hrew, hs_inv_hi, hchi_nn, hcard_err]
  rw [abs_le]
  dsimp only [c_lo, c_hi] at hR_lo hR_hi
  constructor <;> linarith only [hR_lo, hR_hi, hx_nn]

/-! ### Section 6: Asymptotic Environment, Log-Weight Window, and Post-`Tiny` Target Window -/

/-- Helper: for any `C > 0`, `k : ℕ`, and `s > 0`, eventually `C * (log n)^k ≤ n^s`. -/
private lemma eventually_const_log_pow_le_rpow {C s : ℝ} (hC : 0 < C) (hs : 0 < s) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ s := by
  have hlt : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s < 1 / C := by
    by_cases hk : k = 0
    · subst hk
      have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop)
      simpa using ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < s / (k : ℝ) by positivity)).tendsto_div_nhds_zero
      have hoN : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (s / (k : ℝ))) atTop (𝓝 0) :=
        ho.comp tendsto_natCast_atTop_atTop
      have hpow : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ (s / (k : ℝ))) ^ k) atTop (𝓝 ((0 : ℝ) ^ k)) :=
        hoN.pow k
      rw [zero_pow hk] at hpow
      have hev := hpow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))
      filter_upwards [eventually_ge_atTop 2, hev] with n hn h
      have hrew : (Real.log (n : ℝ) / (n : ℝ) ^ (s / (k : ℝ))) ^ k =
          (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s := by
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (s / (k : ℝ))) k,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 2; field_simp [hk_pos.ne']
      rwa [hrew] at h
  filter_upwards [eventually_ge_atTop 2, hlt] with n hn h
  have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
  have h1 : (Real.log (n : ℝ)) ^ k < (1 / C) * (n : ℝ) ^ s := (div_lt_iff₀ hns_pos).mp h
  have h2 := mul_lt_mul_of_pos_left h1 hC
  have hrew : C * ((1 / C) * (n : ℝ) ^ s) = (n : ℝ) ^ s := by field_simp [hC.ne']
  linarith only [h2, hrew]

/-- Bundled deterministic environment for a single `n`, `t`, and `T_min` inside
`stage42_pack_of_tiny_and_shells`. -/
private structure PackGlueEnv (n t T_min : ℕ) : Prop where
  hn : 10000 ≤ n
  hT0 : max 100000 T_min ≤ T0 n
  hlogn : (10 : ℝ) ≤ Real.log (n : ℝ)
  ht_lo : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ)
  ht_hi : (t : ℝ) ≤ (156 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
  hk_lo : 35 * T0 n / 100 - 2 ≤ microShell (n / Erdos390UpperMid.Y n)
  hk_hi : microShell (n / Erdos390UpperMid.Y n) ≤ 35 * T0 n / 100 + 2
  hB2_sh : microShell ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ ≤
    microShell (n / Erdos390UpperMid.Y n) + 7
  hsY_lo : 65 * T0 n / 100 - 1 ≤ microShell (Erdos390UpperMid.Y n)
  hsY_hi : microShell (Erdos390UpperMid.Y n) ≤ 65 * T0 n / 100
  hZ_lo : ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ strictShellCutoff (6 * T0 n / 100 + 1)
  hZ_hi : strictShellCutoff (6 * T0 n / 100 + 1) ≤ 2 * ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊
  hYeff_lo : Erdos390UpperMid.Y n / 2 ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n))
  hYeff_hi : strictShellCutoff (microShell (Erdos390UpperMid.Y n)) ≤ Erdos390UpperMid.Y n
  hinv : ∀ s, 5 * T0 n / 100 ≤ s → s ≤ 66 * T0 n / 100 →
    (997 / 1000 : ℝ) / (s : ℝ) ≤ ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ∧
    ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) / (s : ℝ)
  hcard_err : ∀ s, 6 * T0 n / 100 + 1 ≤ s → s ≤ microShell (Erdos390UpperMid.Y n) →
    (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) ≤ 1 / 10000
  hZ_ge_band1 : ∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
    ⌊(n : ℝ) ^ (4 / 1000 : ℝ)⌋₊ ≤ p ∧ 29 ≤ p
  hP_le_2div : ∀ p ∈ Erdos390Stage4TopPeel.topPeelP n, p ≤ 2 * (n / Erdos390UpperMid.Y n)
  h2div_gt_B2 : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ < 2 * (n / Erdos390UpperMid.Y n)
  hSlo_le_40 : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
    ∀ p ∈ microPrimes s, p ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊
  hfin_rpow : ∀ s ∈ Finset.Icc (25 * T0 n / 100) (microShell (Erdos390UpperMid.Y n) - 1),
    ∀ p ∈ microPrimes s, (n : ℝ) ^ (24 / 100 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) ^ (65 / 100 : ℝ)
  hmid_small : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1),
    48 * (2 : ℝ) ^ (4 * 1) * (48 * (960 * (T0 n : ℝ))) ≤ ((strictShellCutoff s + 1 : ℕ) : ℝ)
  hrem_card : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max) ≤ (microPrimes s).card
  hS0_card :
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    (Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7)).card *
      (100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max)) ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊
  hZ_log_err : ((strictShellCutoff (6 * T0 n / 100 + 1) : ℝ) + 1) * Real.log ((2 * n + t : ℕ) : ℝ) ≤
    (1 / 10000 : ℝ) * (t : ℝ) * Real.log (n : ℝ)
  hlogZ_le : Real.log ((strictShellCutoff (6 * T0 n / 100 + 1) : ℝ)) + 2 ≤
    (61 / 1000 : ℝ) * Real.log (n : ℝ)
  htop_log_err : Real.log ((2 * n : ℕ) : ℝ) / (T0 n : ℝ) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ)
  hL_slack_err :
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    (T0 n : ℝ) * ((100 * T0 n * Γ_max : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ)
  hK_res_err :
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    ((10 * T0 n * Γ_max : ℕ) : ℝ) + 1 ≤ (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))
  hG_max_err :
    let Γ_max : ℕ := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    (Γ_max : ℝ) ≤ (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))
  hU_thresh_err :
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    ((100 * Γ_max * (T0 n) ^ 2 : ℕ) : ℝ) ≤ (1 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ)
  he_pos_Y : (10 : ℝ) ≤ (1 / 5 : ℝ) * (t : ℝ) / (Erdos390UpperMid.Y n : ℝ)
  hHall_t1 : (262144 : ℝ) * (10 ^ 36 : ℝ) * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) ≤ 1 / 4
  hHall_t2 : (262144 : ℝ) * (2000000 : ℝ) * 960 * ((T0 n : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ)) ≤ 1 / 4
  hHall_t3 : (262144 : ℝ) * 5 * (10 ^ 36 : ℝ) * ((T0 n : ℝ) ^ (2 : ℕ)) ≤
    (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ)
  hHall_t4 : (262144 : ℝ) * 5 * (2000000 : ℝ) * ((T0 n : ℝ) ^ (10 : ℕ)) ≤
    (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (t : ℝ)
  hseqBeta_le : seqBeta 4 1 196 ≤ (T0 n : ℝ) ^ (8 : ℕ)

/-- Core deterministic bounds shared across the geometric and smallness parts of `PackGlueEnv`. -/
private structure PackGlueCore (n t T_min : ℕ) : Prop where
  hn : 10000 ≤ n
  hT0 : max 100000 T_min ≤ T0 n
  hlogB : max (max (10000 : ℝ) (T_min : ℝ))
    ((262144 * 10 ^ 36 * 5760 * 4 : ℝ) ^ ((100 : ℝ) / 24) + (seqBeta 4 1 196) + 40000) ≤
    Real.log (n : ℝ)
  hlog_ge10000 : (10000 : ℝ) ≤ Real.log (n : ℝ)
  hT0_loR : 28 * Real.log (n : ℝ) ≤ (T0 n : ℝ)
  hT0_hiR : (T0 n : ℝ) ≤ 30 * Real.log (n : ℝ)
  hr06 : (1000 : ℝ) ≤ (n : ℝ) ^ (6 / 100 : ℝ)
  hr05 : (1000 : ℝ) ≤ (n : ℝ) ^ (5 / 100 : ℝ)
  h1 : (10 ^ 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (35 / 100 : ℝ)
  h2 : (10 ^ 30 : ℝ) * (Real.log (n : ℝ)) ^ 9 ≤ (n : ℝ) ^ (24 / 100 : ℝ)
  h3 : (10 ^ 60 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (35 / 100 : ℝ)
  h4 : (10 ^ 50 : ℝ) * (Real.log (n : ℝ)) ^ 12 ≤ (n : ℝ) ^ (90 / 100 : ℝ)
  h5 : (10 ^ 20 : ℝ) * (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) ^ (6 / 100 : ℝ)
  h6 : (10 ^ 25 : ℝ) * (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) ^ (36 / 100 : ℝ)
  ht_lo : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ)
  ht_hi : (t : ℝ) ≤ (156 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
  hk_lo : 35 * T0 n / 100 - 2 ≤ microShell (n / Erdos390UpperMid.Y n)
  hk_hi : microShell (n / Erdos390UpperMid.Y n) ≤ 35 * T0 n / 100 + 2
  hB2_sh : microShell ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ ≤
    microShell (n / Erdos390UpperMid.Y n) + 7
  hsY_lo : 65 * T0 n / 100 - 1 ≤ microShell (Erdos390UpperMid.Y n)
  hsY_hi : microShell (Erdos390UpperMid.Y n) ≤ 65 * T0 n / 100
  hZ_lo : ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ strictShellCutoff (6 * T0 n / 100 + 1)
  hZ_hi : strictShellCutoff (6 * T0 n / 100 + 1) ≤ 2 * ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊
  hZ_le_R : (strictShellCutoff (6 * T0 n / 100 + 1) : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ)
  hYeff_lo : Erdos390UpperMid.Y n / 2 ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n))
  hYeff_hi : strictShellCutoff (microShell (Erdos390UpperMid.Y n)) ≤ Erdos390UpperMid.Y n
  hY_le : (Erdos390UpperMid.Y n : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ)
  hY_pos : 1 ≤ Erdos390UpperMid.Y n
  hnY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 20 : ℝ) ≤ ((n / Erdos390UpperMid.Y n : ℕ) : ℝ)
  hnY_pos : 1 ≤ n / Erdos390UpperMid.Y n
  h2powT0 : (2 : ℝ) ^ (T0 n) ≤ 2 * (n : ℝ) ^ (20 : ℕ)
  hndiv_ge : (n : ℝ) ^ (90 / 100 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ)
  hGmax_le : ((4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10 : ℕ) : ℝ) ≤ 5 * (T0 n : ℝ) ^ (6 : ℕ)
  hinv : ∀ s, 5 * T0 n / 100 ≤ s → s ≤ 66 * T0 n / 100 →
    (997 / 1000 : ℝ) / (s : ℝ) ≤ ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ∧
    ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) / (s : ℝ)

/-- Proves `PackGlueCore` eventually holds. -/
private lemma eventually_packglue_core {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) (T_min : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      PackGlueCore n ⌊(Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)⌋₊ T_min := by
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max (10000 : ℝ) (T_min : ℝ))
        ((262144 * 10 ^ 36 * 5760 * 4 : ℝ) ^ ((100 : ℝ) / 24) + (seqBeta 4 1 196) + 40000) ≤
        Real.log (n : ℝ) :=
    hlog_inf.eventually_ge_atTop _
  have hrpow06 : ∀ᶠ n : ℕ in atTop, (1000 : ℝ) ≤ (n : ℝ) ^ (6 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hrpow05 : ∀ᶠ n : ℕ in atTop, (1000 : ℝ) ≤ (n : ℝ) ^ (5 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hrpow01 : ∀ᶠ n : ℕ in atTop, (1000 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlp1 := eventually_const_log_pow_le_rpow (C := (10 ^ 10 : ℝ)) (s := (35 / 100 : ℝ)) (by positivity) (by norm_num) 2
  have hlp2 := eventually_const_log_pow_le_rpow (C := (10 ^ 30 : ℝ)) (s := (24 / 100 : ℝ)) (by positivity) (by norm_num) 9
  have hlp3 := eventually_const_log_pow_le_rpow (C := (10 ^ 60 : ℝ)) (s := (35 / 100 : ℝ)) (by positivity) (by norm_num) 2
  have hlp4 := eventually_const_log_pow_le_rpow (C := (10 ^ 50 : ℝ)) (s := (90 / 100 : ℝ)) (by positivity) (by norm_num) 12
  have hlp5 := eventually_const_log_pow_le_rpow (C := (10 ^ 20 : ℝ)) (s := (6 / 100 : ℝ)) (by positivity) (by norm_num) 8
  have hlp6 := eventually_const_log_pow_le_rpow (C := (10 ^ 25 : ℝ)) (s := (36 / 100 : ℝ)) (by positivity) (by norm_num) 8
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hrpow06, hrpow05, hrpow01,
    hlp1, hlp2, hlp3, hlp4, hlp5, hlp6,
    eventually_microPrimes_inv_sum_bounds,
    eventually_microShell_Y_cutoffs,
    eventually_microShell_profile_from_prime_bounds] with
    n hn hlogB hr06 hr05 hr01 h1 h2 h3 h4 h5 h6 hinv hYcut hprof
  set t : ℕ := ⌊(Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)⌋₊
  set Y : ℕ := Erdos390UpperMid.Y n
  set A : ℕ := 6 * T0 n / 100 + 1
  set s_Y : ℕ := microShell Y
  set k_split : ℕ := microShell (n / Y)
  set Z_cut : ℕ := strictShellCutoff A
  set Y_eff : ℕ := strictShellCutoff s_Y
  rcases hprof with ⟨hk_lo, hk_hi, hB2_sh, hsY_lo, hsY_hi, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge10000 : (10000 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogB
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge10000]
  have hT0b := T0_real_bounds_glue (show 2 ≤ n by omega)
  have hlog2_lo : (69 / 100 : ℝ) < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log (2 : ℝ) < (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hT0_loR : 28 * Real.log (n : ℝ) ≤ (T0 n : ℝ) := by
    have h1' : 28 * Real.log (n : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2_lo])]; nlinarith only [hlog2_hi, hlog_pos]
    linarith only [h1', hT0b.1]
  have hT0_hiR : (T0 n : ℝ) ≤ 30 * Real.log (n : ℝ) := by
    have h1' : 20 * Real.log (n : ℝ) / Real.log 2 ≤ 29 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hlog2_lo])]; nlinarith only [hlog2_lo, hlog_pos]
    linarith only [h1', hT0b.2, hlog_ge10000]
  have hT0_max : max 100000 T_min ≤ T0 n := by
    have h40 : (40000 : ℝ) ≤ Real.log (n : ℝ) := by
      have := le_trans (le_max_right _ _) hlogB
      have hpos1 : 0 ≤ (262144 * 10 ^ 36 * 5760 * 4 : ℝ) ^ ((100 : ℝ) / 24) := by positivity
      have hpos2 : 0 ≤ seqBeta 4 1 196 := seqBeta_nonneg 4 1 (by norm_num)
      linarith only [this, hpos1, hpos2]
    have hTm : (T_min : ℝ) ≤ Real.log (n : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogB
    have h40' : 100000 ≤ T0 n := by
      have : (100000 : ℝ) ≤ (T0 n : ℝ) := by linarith only [h40, hT0_loR]
      exact_mod_cast this
    have hTm' : T_min ≤ T0 n := by
      have : (T_min : ℝ) ≤ (T0 n : ℝ) := by linarith only [hTm, hT0_loR]
      exact_mod_cast this
    exact max_le h40' hTm'
  have hT0_pos : 0 < T0 n := by omega
  have hC0_lo : (1551 / 10000 : ℝ) ≤ Erdos390UpperMid.C0 := by unfold Erdos390UpperMid.C0; norm_num
  have hC0_hi : Erdos390UpperMid.C0 ≤ (1552 / 10000 : ℝ) := by unfold Erdos390UpperMid.C0; norm_num
  have ht_hi : (t : ℝ) ≤ (156 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hfl : (t : ℝ) ≤ (Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hcoef : Erdos390UpperMid.C0 + ε ≤ 156 / 1000 := by linarith only [hC0_hi, hε1]
    have hdiv_nn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := div_nonneg hn_pos.le hlog_pos.le
    calc (t : ℝ) ≤ (Erdos390UpperMid.C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) := by
            linarith only [hfl, show (Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) =
              (Erdos390UpperMid.C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) by ring]
      _ ≤ (156 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right hcoef hdiv_nn
  have hndiv_ge : (n : ℝ) ^ (90 / 100 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have hpow : (n : ℝ) ^ (90 / 100 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (10 / 100 : ℝ) := by
      have h10 : (n : ℝ) ^ (5 / 100 : ℝ) * (n : ℝ) ^ (5 / 100 : ℝ) = (n : ℝ) ^ (10 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog_lt : Real.log (n : ℝ) ≤ (n : ℝ) ^ (6 / 100 : ℝ) := by
        have hlp : (10 ^ 20 : ℝ) * (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) ^ (6 / 100 : ℝ) := h5
        have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog_ge10000]
        have hle8 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 := by
          calc Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ 8 := pow_le_pow_right₀ hlog1 (by decide)
        linarith only [hlp, hle8, hlog_pos]
      have h6_10 : (n : ℝ) ^ (6 / 100 : ℝ) ≤ (n : ℝ) ^ (10 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      linarith only [hlog_lt, h6_10]
    rw [le_div_iff₀ hlog_pos]
    calc (n : ℝ) ^ (90 / 100 : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ (90 / 100 : ℝ) * (n : ℝ) ^ (10 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (n : ℝ) := hpow
  have hndiv_big : (100000 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have h1' : (100000 : ℝ) ≤ (n : ℝ) ^ (90 / 100 : ℝ) := by
      have : (10 ^ 50 : ℝ) * (Real.log (n : ℝ)) ^ 12 ≤ (n : ℝ) ^ (90 / 100 : ℝ) := h4
      have hlog1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 12 := one_le_pow₀ (by linarith only [hlog_ge10000])
      nlinarith only [this, hlog1]
    linarith only [h1', hndiv_ge]
  have ht_lo : (155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ) := by
    have hfl : (Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) - 1 < (t : ℝ) := by
      have := Nat.lt_floor_add_one ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
      linarith only [this]
    have hrew : (Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ) =
        (Erdos390UpperMid.C0 + ε) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    nlinarith only [hfl, hrew, hC0_lo, hε0, hndiv_big]
  -- `Y` bounds
  have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hY_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) ≤ (Y : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (13 / 20 : ℝ))
    have hbig : (1000 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) :=
      hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    change (n : ℝ) ^ (13 / 20 : ℝ) < (Y : ℝ) + 1 at hlt
    linarith only [hlt, hbig]
  have hY_pos : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by
      have hbig : (1000 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) :=
        hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      linarith only [hY_ge_half, hbig]
    exact_mod_cast this
  -- `Z_cut` bounds
  have hZ_lo : ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ Z_cut := by
    have hZ0_pos : 1 ≤ ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ := Nat.le_floor (by linarith only [hr06])
    have hsh := hYcut.2.2.2.1 ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ hZ0_pos le_rfl
    exact (strictShellCutoff_iff_lt hZ0_pos).mpr (by omega)
  have h2powT0 : (2 : ℝ) ^ (T0 n) ≤ 2 * (n : ℝ) ^ (20 : ℕ) := by
    have hdef : T0 n = Nat.log 2 (n ^ 20) + 1 := rfl
    rw [hdef, pow_succ, mul_comm]
    have hlog : (2 : ℝ) ^ Nat.log 2 (n ^ 20) ≤ (n : ℝ) ^ (20 : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by positivity)
    linarith only [hlog]
  have h2powA_le : (2 : ℝ) ^ ((A : ℝ) / 20) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) := by
    have hA_le : (A : ℝ) / 20 ≤ (3 / 1000 : ℝ) * (T0 n : ℝ) + 1 / 20 := by
      have hnat : 100 * (6 * T0 n / 100) ≤ 6 * T0 n := Nat.mul_div_le _ _
      have hR : (100 : ℝ) * ((6 * T0 n / 100 : ℕ) : ℝ) ≤ 6 * (T0 n : ℝ) := by exact_mod_cast hnat
      have hcast : (A : ℝ) = ((6 * T0 n / 100 : ℕ) : ℝ) + 1 := by dsimp only [A]; push_cast; ring
      linarith only [hR, hcast]
    have h1' : (2 : ℝ) ^ ((A : ℝ) / 20) ≤ (2 : ℝ) ^ ((3 / 1000 : ℝ) * (T0 n : ℝ) + 1 / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hA_le
    rw [Real.rpow_add (by norm_num), mul_comm (3 / 1000 : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast] at h1'
    have h2' : ((2 : ℝ) ^ (T0 n)) ^ (3 / 1000 : ℝ) ≤ (2 * (n : ℝ) ^ (20 : ℕ)) ^ (3 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2powT0 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ) 20,
      ← Real.rpow_mul hn_pos.le] at h2'
    rw [show ((20 : ℕ) : ℝ) * (3 / 1000 : ℝ) = (6 / 100 : ℝ) by norm_num] at h2'
    have h2c : (2 : ℝ) ^ (3 / 1000 : ℝ) * (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 / 2 := by
      rw [← Real.rpow_add (by norm_num)]
      have hle : (2 : ℝ) ^ ((3 / 1000 : ℝ) + 1 / 20) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact hle.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) hsq)
    calc (2 : ℝ) ^ ((A : ℝ) / 20)
        ≤ ((2 : ℝ) ^ (T0 n)) ^ (3 / 1000 : ℝ) * (2 : ℝ) ^ (1 / 20 : ℝ) := h1'
      _ ≤ ((2 : ℝ) ^ (3 / 1000 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ)) * (2 : ℝ) ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = ((2 : ℝ) ^ (3 / 1000 : ℝ) * (2 : ℝ) ^ (1 / 20 : ℝ)) * (n : ℝ) ^ (6 / 100 : ℝ) := by ring
      _ ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h2c (by positivity)
  have hZ_le_R : (Z_cut : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) := by
    have hpos : 1 ≤ ⌈(2 : ℝ) ^ ((A : ℝ) / 20)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((A : ℝ) / 20))
    have hcast : (Z_cut : ℝ) = (⌈(2 : ℝ) ^ ((A : ℝ) / 20)⌉₊ : ℝ) - 1 := by
      dsimp only [Z_cut, strictShellCutoff]; rw [Nat.cast_sub hpos]; simp
    linarith only [hcast, hlt, h2powA_le]
  have hZ_hi : Z_cut ≤ 2 * ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ := by
    have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ (6 / 100 : ℝ))
    have hR : (Z_cut : ℝ) ≤ ((2 * ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
      push_cast; linarith only [hZ_le_R, hfl, hr06]
    exact_mod_cast hR
  -- `Y_eff` bounds
  have hYeff_hi : Y_eff ≤ Y := by
    have hge : (2 : ℝ) ^ ((s_Y : ℝ) / 20) ≤ (Y : ℝ) := (microShell_real_bounds hY_pos rfl).1
    have hceil : ⌈(2 : ℝ) ^ ((s_Y : ℝ) / 20)⌉₊ ≤ Y := Nat.ceil_le.mpr hge
    dsimp only [Y_eff, strictShellCutoff]; omega
  have hYeff_lo : Y / 2 ≤ Y_eff := by
    have hlt := (microShell_real_bounds hY_pos rfl).2
    have hpow : (2 : ℝ) ^ (((s_Y : ℝ) + 1) / 20) = (2 : ℝ) ^ ((s_Y : ℝ) / 20) * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2_20 : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 3 / 2 := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ (2 : ℕ) ≤ (3 / 2 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : (2 : ℝ) ^ ((1 / 20 : ℝ) * 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith only [this]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) hsq
    have hceil : (2 : ℝ) ^ ((s_Y : ℝ) / 20) ≤ (Y_eff : ℝ) + 1 := by
      have h1' : (2 : ℝ) ^ ((s_Y : ℝ) / 20) ≤ (⌈(2 : ℝ) ^ ((s_Y : ℝ) / 20)⌉₊ : ℝ) := Nat.le_ceil _
      have hpos : 1 ≤ ⌈(2 : ℝ) ^ ((s_Y : ℝ) / 20)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hcast : (Y_eff : ℝ) = (⌈(2 : ℝ) ^ ((s_Y : ℝ) / 20)⌉₊ : ℝ) - 1 := by
        dsimp only [Y_eff, strictShellCutoff]; rw [Nat.cast_sub hpos]; simp
      linarith only [h1', hcast]
    have hY_big : (500 : ℝ) ≤ (Y : ℝ) := by
      have hbig : (1000 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) :=
        hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      linarith only [hY_ge_half, hbig]
    have hR : (Y : ℝ) ≤ 2 * (Y_eff : ℝ) := by
      have hnn : 0 ≤ (2 : ℝ) ^ ((s_Y : ℝ) / 20) := by positivity
      nlinarith only [hlt, hpow, h2_20, hceil, hY_big, hnn]
    have hnat : Y ≤ 2 * Y_eff := by exact_mod_cast hR
    omega
  -- `n / Y` bounds
  have hnY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 20 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := by
    have h1' : (n : ℝ) ^ (7 / 20 : ℝ) ≤ (n : ℝ) / (Y : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hY_pos)]
      calc (n : ℝ) ^ (7 / 20 : ℝ) * (Y : ℝ)
          ≤ (n : ℝ) ^ (7 / 20 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hY_le (by positivity)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hlt : (n : ℝ) / (Y : ℝ) < ((n / Y : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hY_pos)]
      have hnat : n < (n / Y + 1) * Y := by
        have := Nat.div_add_mod n Y; have := Nat.mod_lt n hY_pos
        rw [add_mul, one_mul, mul_comm (n / Y)]; omega
      exact_mod_cast hnat
    have hbig : (1000 : ℝ) ≤ (n : ℝ) ^ (7 / 20 : ℝ) :=
      hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    linarith only [h1', hlt, hbig]
  have hnY_pos : 1 ≤ n / Y := by
    have : (1 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := by
      have hbig : (1000 : ℝ) ≤ (n : ℝ) ^ (7 / 20 : ℝ) :=
        hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      linarith only [hnY_ge, hbig]
    exact_mod_cast this
  -- Upper bound on `Γ_max`
  set Γ_max : ℕ := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  have hGmax_le : (Γ_max : ℝ) ≤ 5 * (T0 n : ℝ) ^ (6 : ℕ) := by
    have hT40 : (40000 : ℝ) ≤ (T0 n : ℝ) := by
      have : 40000 ≤ T0 n := by omega
      exact_mod_cast this
    have hT_pos : (0 : ℝ) < (T0 n : ℝ) := by linarith only [hT40]
    have hcast : (Γ_max : ℝ) = 4 * ((T0 n : ℝ) + 1) ^ (6 : ℕ) + 2 * (T0 n : ℝ) + 10 := by
      dsimp only [Γ_max]; push_cast; ring
    have h1' : ((T0 n : ℝ) + 1) ^ (6 : ℕ) ≤ (11 / 10 : ℝ) * (T0 n : ℝ) ^ (6 : ℕ) := by
      have hle : (T0 n : ℝ) + 1 ≤ (101 / 100 : ℝ) * (T0 n : ℝ) := by linarith only [hT40]
      calc ((T0 n : ℝ) + 1) ^ (6 : ℕ)
          ≤ ((101 / 100 : ℝ) * (T0 n : ℝ)) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) hle 6
        _ = (101 / 100 : ℝ) ^ (6 : ℕ) * (T0 n : ℝ) ^ (6 : ℕ) := by ring
        _ ≤ (11 / 10 : ℝ) * (T0 n : ℝ) ^ (6 : ℕ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2' : 2 * (T0 n : ℝ) + 10 ≤ (1 / 10 : ℝ) * (T0 n : ℝ) ^ (6 : ℕ) := by
      have hp5 : (1000 : ℝ) ≤ (T0 n : ℝ) ^ (5 : ℕ) := by
        calc (1000 : ℝ) ≤ (40000 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (T0 n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hT40 5
      nlinarith only [hp5, hT40, show (T0 n : ℝ) ^ (6 : ℕ) = (T0 n : ℝ) * (T0 n : ℝ) ^ (5 : ℕ) by ring]
    linarith only [hcast, h1', h2']
  exact ⟨hn, hT0_max, hlogB, hlog_ge10000, hT0_loR, hT0_hiR, hr06, hr05,
    h1, h2, h3, h4, h5, h6, ht_lo, ht_hi, hk_lo, hk_hi, hB2_sh, hsY_lo, hsY_hi,
    hZ_lo, hZ_hi, hZ_le_R, hYeff_lo, hYeff_hi, hY_le, hY_pos, hnY_ge, hnY_pos,
    h2powT0, hndiv_ge, hGmax_le, hinv⟩

/-- Geometric and cardinality bounds of `PackGlueEnv` derived from `PackGlueCore`. -/
private lemma packglue_geom_of_core {n t T_min : ℕ} (c : PackGlueCore n t T_min) :
    (∀ s, 6 * T0 n / 100 + 1 ≤ s → s ≤ microShell (Erdos390UpperMid.Y n) →
      (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) ≤ 1 / 10000) ∧
    (∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
      ⌊(n : ℝ) ^ (4 / 1000 : ℝ)⌋₊ ≤ p ∧ 29 ≤ p) ∧
    (∀ p ∈ Erdos390Stage4TopPeel.topPeelP n, p ≤ 2 * (n / Erdos390UpperMid.Y n)) ∧
    (⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ < 2 * (n / Erdos390UpperMid.Y n)) ∧
    (∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
      ∀ p ∈ microPrimes s, p ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊) ∧
    (∀ s ∈ Finset.Icc (25 * T0 n / 100) (microShell (Erdos390UpperMid.Y n) - 1),
      ∀ p ∈ microPrimes s, (n : ℝ) ^ (24 / 100 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) ^ (65 / 100 : ℝ)) ∧
    (∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1),
      48 * (2 : ℝ) ^ (4 * 1) * (48 * (960 * (T0 n : ℝ))) ≤ ((strictShellCutoff s + 1 : ℕ) : ℝ)) ∧
    (∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
      let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10;
      100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max) ≤ (microPrimes s).card) ∧
    (let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10;
      (Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7)).card *
        (100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max)) ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊) := by
  set Y : ℕ := Erdos390UpperMid.Y n
  set A : ℕ := 6 * T0 n / 100 + 1
  set s_Y : ℕ := microShell Y
  set k_split : ℕ := microShell (n / Y)
  set Z_cut : ℕ := strictShellCutoff A
  set Γ_max : ℕ := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  have hn : 10000 ≤ n := c.hn
  have hT0_max : max 100000 T_min ≤ T0 n := c.hT0
  have hT0_pos : 0 < T0 n := by omega
  have hlog_ge10000 := c.hlog_ge10000
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge10000]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_hiR := c.hT0_hiR
  have hr06 := c.hr06
  have hr05 := c.hr05
  have h1 := c.h1
  have h5 := c.h5
  have h6 := c.h6
  have ht_lo := c.ht_lo
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := c.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := c.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := c.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := c.hsY_hi
  have hZ_lo : ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ Z_cut := c.hZ_lo
  have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) := c.hY_le
  have hY_pos : 1 ≤ Y := c.hY_pos
  have hnY_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 20 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := c.hnY_ge
  have hnY_pos : 1 ≤ n / Y := c.hnY_pos
  have h2powT0 := c.h2powT0
  have hGmax_le : (Γ_max : ℝ) ≤ 5 * (T0 n : ℝ) ^ (6 : ℕ) := c.hGmax_le
  have hinv := c.hinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hcard_err`
    intro s hs_lo hs_hi
    have hsub : microPrimes s ⊆ Finset.range (2 * Y + 1) := by
      intro p hp
      have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
      have hlt := (microShell_real_bounds hpr.one_lt.le hsh).2
      have hle1 : (2 : ℝ) ^ (((s : ℝ) + 1) / 20) ≤ (2 : ℝ) ^ (((s_Y : ℝ) + 1) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (s : ℝ) ≤ (s_Y : ℝ) := Nat.cast_le.mpr hs_hi; linarith)
      have hle2 : (2 : ℝ) ^ (((s_Y : ℝ) + 1) / 20) ≤ 2 * (Y : ℝ) := by
        have h1' := (microShell_real_bounds hY_pos rfl).1
        have hrew : (2 : ℝ) ^ (((s_Y : ℝ) + 1) / 20) = (2 : ℝ) ^ ((s_Y : ℝ) / 20) * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have h2' : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 20 ≤ 1)
        have hnn : 0 ≤ (2 : ℝ) ^ ((s_Y : ℝ) / 20) := by positivity
        nlinarith only [h1', hrew, h2', hnn]
      have hp_lt : p < 2 * Y + 1 := by
        have : (p : ℝ) < ((2 * Y + 1 : ℕ) : ℝ) := by push_cast; linarith only [hlt, hle1, hle2]
        exact_mod_cast this
      exact Finset.mem_range.mpr hp_lt
    have hcard_le : ((microPrimes s).card : ℝ) ≤ 2 * (n : ℝ) ^ (13 / 20 : ℝ) + 1 := by
      have h1' : (microPrimes s).card ≤ 2 * Y + 1 := (Finset.card_le_card hsub).trans (by simp)
      have hR : ((microPrimes s).card : ℝ) ≤ 2 * (Y : ℝ) + 1 := by exact_mod_cast h1'
      linarith only [hR, hY_le]
    have hcard_le3 : ((microPrimes s).card : ℝ) ≤ 3 * (n : ℝ) ^ (13 / 20 : ℝ) := by
      have hbig : (1000 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) :=
        hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      linarith only [hcard_le, hbig]
    have hs_leT0 : (s : ℝ) ≤ 30 * Real.log (n : ℝ) := by
      have h1' : s ≤ T0 n := by omega
      exact (Nat.cast_le.mpr h1').trans hT0_hiR
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_lo
    rw [div_le_iff₀ ht_pos]
    have hpow_mul : (n : ℝ) ^ (13 / 20 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hnum : (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) ≤
        180 * Real.log (n : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) := by
      have h1' : (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) ≤
          (30 * Real.log (n : ℝ)) * (2 * (3 * (n : ℝ) ^ (13 / 20 : ℝ))) :=
        mul_le_mul hs_leT0 (mul_le_mul_of_nonneg_left hcard_le3 (by norm_num)) (by positivity) (by positivity)
      linarith only [h1']
    have hrhs : (180 * Real.log (n : ℝ)) * (n : ℝ) ^ (13 / 20 : ℝ) ≤
        (1 / 10000 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ))
      rw [show (10 ^ 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (13 / 20 : ℝ) =
          (10 ^ 10 : ℝ) * (Real.log (n : ℝ) * (Real.log (n : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ))) by ring] at hmul
      rw [show (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ) = (n : ℝ) by
        rw [mul_comm, hpow_mul]] at hmul
      rw [show (1 / 10000 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) =
          (155 / 10000000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) by ring, le_div_iff₀ hlog_pos]
      have hnn : 0 ≤ Real.log (n : ℝ) * (Real.log (n : ℝ) * (n : ℝ) ^ (13 / 20 : ℝ)) := by positivity
      nlinarith only [hmul, hnn]
    linarith only [hnum, hrhs, ht_lo]
  · -- `hZ_ge_band1`
    intro p hp hgt
    have hp_ge : ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ p := le_trans hZ_lo (le_of_lt hgt)
    have h4_le_6 : ⌊(n : ℝ) ^ (4 / 1000 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    have h29_le : 29 ≤ ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ := Nat.le_floor (by linarith only [hr06])
    exact ⟨h4_le_6.trans hp_ge, h29_le.trans hp_ge⟩
  · -- `hP_le_2div`
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    have hj_hi : j ≤ k_split + 7 := (Finset.mem_Icc.mp hj).2
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hpj
    have h1' := (microShell_real_bounds hpr.one_lt.le hsh).2
    have h2' : (2 : ℝ) ^ (((j : ℝ) + 1) / 20) ≤ (2 : ℝ) ^ (((k_split : ℝ) + 8) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j : ℝ) ≤ (k_split : ℝ) + 7 := by exact_mod_cast hj_hi
        linarith)
    have h3' : (2 : ℝ) ^ (((k_split : ℝ) + 8) / 20) =
        (2 : ℝ) ^ ((k_split : ℝ) / 20) * (2 : ℝ) ^ ((8 : ℝ) / 20) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h4' : (2 : ℝ) ^ ((k_split : ℝ) / 20) ≤ ((n / Y : ℕ) : ℝ) :=
      (microShell_real_bounds hnY_pos rfl).1
    have h5' : (2 : ℝ) ^ ((8 : ℝ) / 20) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (8 : ℝ) / 20 ≤ 1)
    have hlt : (p : ℝ) < ((2 * (n / Y) : ℕ) : ℝ) := by
      push_cast; nlinarith only [h1', h2', h3', h4', h5', show 0 ≤ (2 : ℝ) ^ ((k_split : ℝ) / 20) by positivity]
    exact le_of_lt (by exact_mod_cast hlt)
  · -- `h2div_gt_B2`
    have h1' : (n : ℝ) / (Y : ℝ) < ((n / Y : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hY_pos)]
      have hnat : n < (n / Y + 1) * Y := by
        have := Nat.div_add_mod n Y; have := Nat.mod_lt n hY_pos
        rw [add_mul, one_mul, mul_comm (n / Y)]; omega
      exact_mod_cast hnat
    have hbig : (500 : ℝ) ≤ ((n / Y : ℕ) : ℝ) := by
      have h0 : (1000 : ℝ) ≤ (n : ℝ) ^ (7 / 20 : ℝ) :=
        hr06.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      linarith only [hnY_ge, h0]
    have hfl : (⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ : ℝ) ≤ (121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ)) :=
      Nat.floor_le (by positivity)
    have hR : (⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ : ℝ) < ((2 * (n / Y) : ℕ) : ℝ) := by
      push_cast; linarith only [hfl, h1', hbig]
    exact_mod_cast hR
  · -- `hSlo_le_40`
    intro s hs p hp
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    have hs_hi : s ≤ 35 * T0 n / 100 + 9 := by have := (Finset.mem_Icc.mp hs).2; omega
    have h1' := (microShell_real_bounds hpr.one_lt.le hsh).2
    have hexp : (((s : ℝ) + 1) / 20) ≤ (35 / 100 : ℝ) * ((T0 n : ℝ) / 20) + 1 / 2 := by
      have hnat : 100 * (35 * T0 n / 100) ≤ 35 * T0 n := Nat.mul_div_le _ _
      have hR : (100 : ℝ) * ((35 * T0 n / 100 : ℕ) : ℝ) ≤ 35 * (T0 n : ℝ) := by exact_mod_cast hnat
      have hsR : (s : ℝ) ≤ ((35 * T0 n / 100 : ℕ) : ℝ) + 9 := by exact_mod_cast hs_hi
      linarith only [hR, hsR]
    have h2' : (2 : ℝ) ^ (((s : ℝ) + 1) / 20) ≤ (2 : ℝ) ^ ((35 / 100 : ℝ) * ((T0 n : ℝ) / 20) + 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [Real.rpow_add (by norm_num),
      show (35 / 100 : ℝ) * ((T0 n : ℝ) / 20) = (T0 n : ℝ) * (35 / 2000 : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast] at h2'
    have h3' : ((2 : ℝ) ^ (T0 n)) ^ (35 / 2000 : ℝ) ≤ (2 * (n : ℝ) ^ (20 : ℕ)) ^ (35 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2powT0 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ) 20,
      ← Real.rpow_mul hn_pos.le] at h3'
    rw [show ((20 : ℕ) : ℝ) * (35 / 2000 : ℝ) = (35 / 100 : ℝ) by norm_num] at h3'
    have h2c : (2 : ℝ) ^ (35 / 2000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 4 := by
      rw [← Real.rpow_add (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (35 / 2000 : ℝ) + 1 / 2 ≤ 2)).trans (by norm_num)
    have hpow40 : 4 * (n : ℝ) ^ (35 / 100 : ℝ) ≤ (n : ℝ) ^ (40 / 100 : ℝ) := by
      have hmul : (n : ℝ) ^ (35 / 100 : ℝ) * (n : ℝ) ^ (5 / 100 : ℝ) = (n : ℝ) ^ (40 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hmul, hr05, show 0 ≤ (n : ℝ) ^ (35 / 100 : ℝ) by positivity]
    have hp_le : (p : ℝ) ≤ (n : ℝ) ^ (40 / 100 : ℝ) := by
      have hnn1 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have hnn2 : 0 ≤ (n : ℝ) ^ (35 / 100 : ℝ) := by positivity
      have hmid : (p : ℝ) ≤ ((2 : ℝ) ^ (35 / 2000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (35 / 100 : ℝ) := by
        calc (p : ℝ) ≤ (2 : ℝ) ^ (((s : ℝ) + 1) / 20) := h1'.le
          _ ≤ ((2 : ℝ) ^ (T0 n)) ^ (35 / 2000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := h2'
          _ ≤ ((2 : ℝ) ^ (35 / 2000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right h3' hnn1
          _ = ((2 : ℝ) ^ (35 / 2000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (35 / 100 : ℝ) := by ring
      nlinarith only [hmid, h2c, hpow40, hnn2]
    exact Nat.le_floor hp_le
  · -- `hfin_rpow`
    intro s hs p hp
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    rcases Finset.mem_Icc.mp hs with ⟨hs_lo, hs_hi⟩
    constructor
    · have h1' := (microShell_real_bounds hpr.one_lt.le hsh).1
      have hT0_pow_gt : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (T0 n) := by
        change (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Nat.log 2 (n ^ 20) + 1)
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
      have hexp : (24 / 100 : ℝ) * (T0 n : ℝ) ≤ (s : ℝ) := by
        have hnat : 24 * T0 n ≤ 100 * (25 * T0 n / 100) := by omega
        have hR : (24 : ℝ) * (T0 n : ℝ) ≤ 100 * ((25 * T0 n / 100 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hsR : ((25 * T0 n / 100 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_lo
        linarith only [hR, hsR]
      have h2' : (2 : ℝ) ^ ((24 / 100 : ℝ) * (T0 n : ℝ) / 20) ≤ (2 : ℝ) ^ ((s : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hexp (by norm_num))
      rw [show (24 / 100 : ℝ) * (T0 n : ℝ) / 20 = (T0 n : ℝ) * (24 / 2000 : ℝ) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast] at h2'
      have h3' : (n : ℝ) ^ (24 / 100 : ℝ) ≤ ((2 : ℝ) ^ (T0 n)) ^ (24 / 2000 : ℝ) := by
        calc (n : ℝ) ^ (24 / 100 : ℝ) = ((n : ℝ) ^ (20 : ℕ)) ^ (24 / 2000 : ℝ) := by
              rw [← Real.rpow_natCast (n : ℝ) 20, ← Real.rpow_mul hn_pos.le]; norm_num
          _ ≤ ((2 : ℝ) ^ (T0 n)) ^ (24 / 2000 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hT0_pow_gt.le (by norm_num)
      exact (h3'.trans h2').trans h1'
    · have hp_lt : p < Y := microShell_lt_imp_lt (by omega)
      rw [show (65 / 100 : ℝ) = 13 / 20 by norm_num]
      exact (Nat.cast_le.mpr hp_lt.le).trans hY_le
  · -- `hmid_small`
    intro s hs
    have hs_lo : A ≤ s := (Finset.mem_Icc.mp hs).1
    have hge_Z : (Z_cut : ℝ) + 1 ≤ ((strictShellCutoff s + 1 : ℕ) : ℝ) := by
      have hpow : (2 : ℝ) ^ ((A : ℝ) / 20) ≤ (2 : ℝ) ^ ((s : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs_lo) (by norm_num))
      have hceil : ⌈(2 : ℝ) ^ ((A : ℝ) / 20)⌉₊ ≤ ⌈(2 : ℝ) ^ ((s : ℝ) / 20)⌉₊ := Nat.ceil_mono hpow
      have hposA : 1 ≤ ⌈(2 : ℝ) ^ ((A : ℝ) / 20)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hposS : 1 ≤ ⌈(2 : ℝ) ^ ((s : ℝ) / 20)⌉₊ := hposA.trans hceil
      have hnat : Z_cut + 1 ≤ strictShellCutoff s + 1 := by
        dsimp only [Z_cut, strictShellCutoff]; omega
      have hcast : ((Z_cut + 1 : ℕ) : ℝ) ≤ ((strictShellCutoff s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa [Nat.cast_add, Nat.cast_one] using hcast
    have hZ_ge : (n : ℝ) ^ (6 / 100 : ℝ) ≤ (Z_cut : ℝ) + 1 := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ (6 / 100 : ℝ))
      have hle : (⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ : ℝ) ≤ (Z_cut : ℝ) := Nat.cast_le.mpr hZ_lo
      linarith only [hfl, hle]
    have hT0_le : 48 * (2 : ℝ) ^ (4 * 1) * (48 * (960 * (T0 n : ℝ))) ≤ (n : ℝ) ^ (6 / 100 : ℝ) := by
      have hlog1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 7 := one_le_pow₀ (by linarith only [hlog_ge10000])
      have h1' : (T0 n : ℝ) ≤ 30 * (Real.log (n : ℝ)) ^ 8 := by
        nlinarith only [hT0_hiR, hlog1, hlog_pos, show (Real.log (n : ℝ)) ^ 8 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 7 by ring]
      nlinarith only [h1', h5]
    exact (hT0_le.trans hZ_ge).trans hge_Z
  · -- `hrem_card`
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs_lo, hs_hi⟩
    have hinv_s := (hinv s (by omega) (by omega)).1
    have hsum_le : ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤
        ((microPrimes s).card : ℝ) / (2 : ℝ) ^ ((s : ℝ) / 20) := by
      calc ∑ p ∈ microPrimes s, (1 / (p : ℝ))
          ≤ ∑ _p ∈ microPrimes s, (1 / (2 : ℝ) ^ ((s : ℝ) / 20)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
            have hge := (microShell_real_bounds hpr.one_lt.le hsh).1
            exact one_div_le_one_div_of_le (by positivity) hge
        _ = ((microPrimes s).card : ℝ) / (2 : ℝ) ^ ((s : ℝ) / 20) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2s_ge : (n : ℝ) ^ (6 / 100 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) / 20) := by
      have hT0_pow_gt : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (T0 n) := by
        change (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Nat.log 2 (n ^ 20) + 1)
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
      have hexp : (6 / 100 : ℝ) * (T0 n : ℝ) ≤ (s : ℝ) := by
        have hnat : 6 * T0 n ≤ 100 * (6 * T0 n / 100 + 1) := by omega
        have hR : (6 : ℝ) * (T0 n : ℝ) ≤ 100 * ((A : ℕ) : ℝ) := by exact_mod_cast hnat
        have hsR : (A : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_lo
        linarith only [hR, hsR]
      calc (n : ℝ) ^ (6 / 100 : ℝ) = ((n : ℝ) ^ (20 : ℕ)) ^ (6 / 2000 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 20, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ ((2 : ℝ) ^ (T0 n)) ^ (6 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) hT0_pow_gt.le (by norm_num)
        _ = (2 : ℝ) ^ ((6 / 100 : ℝ) * (T0 n : ℝ) / 20) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((s : ℝ) / 20) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hexp (by norm_num))
    have hcard_ge : (997 / 1000 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) / (T0 n : ℝ) ≤ ((microPrimes s).card : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
      have hs_leT0 : (s : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by omega)
      have h1' : (997 / 1000 : ℝ) / (T0 n : ℝ) ≤ ((microPrimes s).card : ℝ) / (2 : ℝ) ^ ((s : ℝ) / 20) :=
        (div_le_div_of_nonneg_left (by norm_num) hs_pos hs_leT0).trans (hinv_s.trans hsum_le)
      have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((s : ℝ) / 20))).mp h1'
      have h3' : (997 / 1000 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) / (T0 n : ℝ) ≤
          (997 / 1000 : ℝ) / (T0 n : ℝ) * (2 : ℝ) ^ ((s : ℝ) / 20) := by
        rw [show (997 / 1000 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) / (T0 n : ℝ) =
            (997 / 1000 : ℝ) / (T0 n : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left h2s_ge (by positivity)
      exact h3'.trans h2'
    have hlhs_le : ((100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max) : ℕ) : ℝ) ≤
        (997 / 1000 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) / (T0 n : ℝ) := by
      have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
      rw [le_div_iff₀ hT0R_pos]
      have hcast : ((100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max) : ℕ) : ℝ) =
          (130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ) := by push_cast; ring
      have hT1 : (1 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_pos
      have hpow8 : (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by
        calc (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (8 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hT0_hiR 8
          _ = (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by ring
      have hstep : (130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ) * (T0 n : ℝ) ≤
          675 * (T0 n : ℝ) ^ (8 : ℕ) := by
        have h135 : 130 * (T0 n : ℝ) + 5 ≤ 135 * (T0 n : ℝ) := by linarith only [hT1]
        have hnn : 0 ≤ (Γ_max : ℝ) := Nat.cast_nonneg _
        have hmul : (130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ) ≤ (135 * (T0 n : ℝ)) * (5 * (T0 n : ℝ) ^ (6 : ℕ)) :=
          mul_le_mul h135 hGmax_le hnn (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul hT0R_pos.le
        linarith only [hmul2, show (135 * (T0 n : ℝ)) * (5 * (T0 n : ℝ) ^ (6 : ℕ)) * (T0 n : ℝ) =
          675 * (T0 n : ℝ) ^ (8 : ℕ) by ring]
      rw [hcast]
      have hconst : (675 : ℝ) * (30 : ℝ) ^ (8 : ℕ) ≤ (997 / 1000 : ℝ) * (10 ^ 20 : ℝ) := by norm_num
      have hlog8_nn : 0 ≤ (Real.log (n : ℝ)) ^ (8 : ℕ) := by positivity
      nlinarith only [hstep, hpow8, h5, hconst, hlog8_nn]
    exact_mod_cast (hlhs_le.trans hcard_ge)
  · -- `hS0_card`
    have hcard_le : (Finset.Icc A (k_split + 7)).card ≤ T0 n := by rw [Nat.card_Icc]; omega
    have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
    have hT1 : (1 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_pos
    have hpow8 : (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by
      calc (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (8 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hT0_hiR 8
        _ = (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by ring
    have hR : (((Finset.Icc A (k_split + 7)).card *
        (100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max)) : ℕ) : ℝ) ≤
        (n : ℝ) ^ (36 / 100 : ℝ) := by
      have h1' : (((Finset.Icc A (k_split + 7)).card *
          (100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max)) : ℕ) : ℝ) ≤
          (T0 n : ℝ) * ((130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ)) := by
        push_cast
        have hc : ((Finset.Icc A (k_split + 7)).card : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr hcard_le
        have heq : (100 * (T0 n : ℝ) * (Γ_max : ℝ) + 5 * (Γ_max : ℝ) + 3 * (10 * (T0 n : ℝ) * (Γ_max : ℝ))) =
            (130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      have h135 : 130 * (T0 n : ℝ) + 5 ≤ 135 * (T0 n : ℝ) := by linarith only [hT1]
      have hmul : (130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ) ≤ 675 * (T0 n : ℝ) ^ (7 : ℕ) := by
        have := mul_le_mul h135 hGmax_le (Nat.cast_nonneg _) (by positivity)
        linarith only [this, show (135 * (T0 n : ℝ)) * (5 * (T0 n : ℝ) ^ (6 : ℕ)) = 675 * (T0 n : ℝ) ^ (7 : ℕ) by ring]
      have hstep : (T0 n : ℝ) * ((130 * (T0 n : ℝ) + 5) * (Γ_max : ℝ)) ≤ 675 * (T0 n : ℝ) ^ (8 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hmul hT0R_pos.le
        linarith only [this, show (T0 n : ℝ) * (675 * (T0 n : ℝ) ^ (7 : ℕ)) = 675 * (T0 n : ℝ) ^ (8 : ℕ) by ring]
      have hconst : (675 : ℝ) * (30 : ℝ) ^ (8 : ℕ) ≤ (10 ^ 25 : ℝ) := by norm_num
      have hlog8_nn : 0 ≤ (Real.log (n : ℝ)) ^ (8 : ℕ) := by positivity
      nlinarith only [h1', hstep, hpow8, h6, hconst, hlog8_nn]
    exact Nat.le_floor hR

/-- Smallness and Hall-margin bounds of `PackGlueEnv` derived from `PackGlueCore`. -/
private lemma packglue_small_of_core {n t T_min : ℕ} (c : PackGlueCore n t T_min) :
    (((strictShellCutoff (6 * T0 n / 100 + 1) : ℝ) + 1) * Real.log ((2 * n + t : ℕ) : ℝ) ≤
      (1 / 10000 : ℝ) * (t : ℝ) * Real.log (n : ℝ)) ∧
    (Real.log ((strictShellCutoff (6 * T0 n / 100 + 1) : ℝ)) + 2 ≤
      (61 / 1000 : ℝ) * Real.log (n : ℝ)) ∧
    (Real.log ((2 * n : ℕ) : ℝ) / (T0 n : ℝ) ≤ (1 / 100000 : ℝ) * Real.log (n : ℝ)) ∧
    (let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10;
      (T0 n : ℝ) * ((100 * T0 n * Γ_max : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ)) ∧
    (let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10;
      ((10 * T0 n * Γ_max : ℕ) : ℝ) + 1 ≤ (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) ∧
    (let Γ_max : ℕ := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10;
      (Γ_max : ℝ) ≤ (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) ∧
    (let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10;
      ((100 * Γ_max * (T0 n) ^ 2 : ℕ) : ℝ) ≤ (1 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) ∧
    ((10 : ℝ) ≤ (1 / 5 : ℝ) * (t : ℝ) / (Erdos390UpperMid.Y n : ℝ)) ∧
    ((262144 : ℝ) * (10 ^ 36 : ℝ) * 5760 * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) ≤ 1 / 4) ∧
    ((262144 : ℝ) * (2000000 : ℝ) * 960 * ((T0 n : ℝ) ^ (9 : ℕ)) / ((n : ℝ) ^ (24 / 100 : ℝ)) ≤ 1 / 4) ∧
    ((262144 : ℝ) * 5 * (10 ^ 36 : ℝ) * ((T0 n : ℝ) ^ (2 : ℕ)) ≤
      (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ)) ∧
    ((262144 : ℝ) * 5 * (2000000 : ℝ) * ((T0 n : ℝ) ^ (10 : ℕ)) ≤
      (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (t : ℝ)) ∧
    (seqBeta 4 1 196 ≤ (T0 n : ℝ) ^ (8 : ℕ)) := by
  set Y : ℕ := Erdos390UpperMid.Y n
  set A : ℕ := 6 * T0 n / 100 + 1
  set Z_cut : ℕ := strictShellCutoff A
  set Γ_max : ℕ := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  have hn : 10000 ≤ n := c.hn
  have hT0_max : max 100000 T_min ≤ T0 n := c.hT0
  have hT0_pos : 0 < T0 n := by omega
  have hlogB := c.hlogB
  have hlog_ge10000 := c.hlog_ge10000
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge10000]
  have hlog2_hi : Real.log (2 : ℝ) < (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_loR := c.hT0_loR
  have hT0_hiR := c.hT0_hiR
  have hr06 := c.hr06
  have h1 := c.h1
  have h2 := c.h2
  have h3 := c.h3
  have h4 := c.h4
  have ht_lo := c.ht_lo
  have ht_hi := c.ht_hi
  have hZ_lo : ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ ≤ Z_cut := c.hZ_lo
  have hZ_le_R : (Z_cut : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ) := c.hZ_le_R
  have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) := c.hY_le
  have hY_pos : 1 ≤ Y := c.hY_pos
  have hndiv_ge := c.hndiv_ge
  have hGmax_le : (Γ_max : ℝ) ≤ 5 * (T0 n : ℝ) ^ (6 : ℕ) := c.hGmax_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hZ_log_err`
    have h2nt_le : ((2 * n + t : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have ht_le_n : (t : ℝ) ≤ (n : ℝ) := by
        have hdiv : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le (by linarith only [hlog_ge10000])
        linarith only [ht_hi, hdiv]
      push_cast
      have hn10 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [ht_le_n, hn10]
    have hlog2nt : Real.log ((2 * n + t : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h1' := Real.log_le_log (by exact_mod_cast (show 0 < 2 * n + t by omega)) h2nt_le
      simpa [Real.log_pow] using h1'
    have hZ1_le : (Z_cut : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (6 / 100 : ℝ) := by linarith only [hZ_le_R, hr06]
    have hlhs : ((Z_cut : ℝ) + 1) * Real.log ((2 * n + t : ℕ) : ℝ) ≤
        4 * (n : ℝ) ^ (6 / 100 : ℝ) * Real.log (n : ℝ) := by
      have := mul_le_mul hZ1_le hlog2nt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n + t by omega))) (by positivity)
      linarith only [this]
    have hrhs : 4 * (n : ℝ) ^ (6 / 100 : ℝ) * Real.log (n : ℝ) ≤
        (1 / 10000 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have hrew : (1 / 10000 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * Real.log (n : ℝ) =
          (155 / 10000000 : ℝ) * (n : ℝ) := by field_simp [hlog_pos.ne']; ring
      rw [hrew]
      have hpow : (n : ℝ) ^ (6 / 100 : ℝ) * (n : ℝ) ^ (94 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog_le94 : (10 ^ 10 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (94 / 100 : ℝ) := by
        have h90_94 : (n : ℝ) ^ (90 / 100 : ℝ) ≤ (n : ℝ) ^ (94 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        have hlog11 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 11 := one_le_pow₀ (by linarith only [hlog_ge10000])
        have h1' : (10 ^ 10 : ℝ) * Real.log (n : ℝ) ≤ (10 ^ 50 : ℝ) * (Real.log (n : ℝ)) ^ 12 := by
          nlinarith only [hlog11, hlog_pos, show (Real.log (n : ℝ)) ^ 12 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 11 by ring]
        linarith only [h1', h4, h90_94]
      have hnn : 0 ≤ (n : ℝ) ^ (6 / 100 : ℝ) := by positivity
      nlinarith only [hpow, hlog_le94, hnn]
    have hmul_t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_lo (by norm_num : (0 : ℝ) ≤ 1 / 10000)) hlog_pos.le
    linarith only [hlhs, hrhs, hmul_t]
  · -- `hlogZ_le`
    have hZ_pos : (0 : ℝ) < (Z_cut : ℝ) := by
      have : (1 : ℝ) ≤ (Z_cut : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ (6 / 100 : ℝ))
        have hle : (⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ : ℝ) ≤ (Z_cut : ℝ) := Nat.cast_le.mpr hZ_lo
        linarith only [hfl, hle, hr06]
      linarith only [this]
    have hlogZ : Real.log (Z_cut : ℝ) ≤ Real.log ((3 / 2 : ℝ) * (n : ℝ) ^ (6 / 100 : ℝ)) :=
      Real.log_le_log hZ_pos hZ_le_R
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos] at hlogZ
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith only [this]
    linarith only [hlogZ, hlog32, hlog_ge10000]
  · -- `htop_log_err`
    have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
    rw [div_le_iff₀ hT0R_pos]
    have h2n : Real.log ((2 * n : ℕ) : ℝ) = Real.log (2 : ℝ) + Real.log (n : ℝ) := by
      push_cast; exact Real.log_mul (by norm_num) hn_pos.ne'
    have h1' : Real.log ((2 * n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      linarith only [h2n, hlog2_hi, hlog_ge10000]
    nlinarith only [h1', hT0_loR, hlog_ge10000]
  · -- `hL_slack_err`
    have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
    have hpow8 : (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by
      calc (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 8
        _ = (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by ring
    have hlhs : (T0 n : ℝ) * ((100 * T0 n * Γ_max : ℕ) : ℝ) ≤ 500 * (T0 n : ℝ) ^ (8 : ℕ) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hGmax_le (by positivity : (0 : ℝ) ≤ (T0 n : ℝ) * (100 * (T0 n : ℝ)))
      linarith only [hmul, show (T0 n : ℝ) * (100 * (T0 n : ℝ) * (Γ_max : ℝ)) =
        (T0 n : ℝ) * (100 * (T0 n : ℝ)) * (Γ_max : ℝ) by ring,
        show (T0 n : ℝ) * (100 * (T0 n : ℝ)) * (5 * (T0 n : ℝ) ^ (6 : ℕ)) = 500 * (T0 n : ℝ) ^ (8 : ℕ) by ring]
    have hlog4 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hlog_ge10000])
    have h12 : (Real.log (n : ℝ)) ^ (8 : ℕ) ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) := by
      nlinarith only [hlog4, show 0 ≤ (Real.log (n : ℝ)) ^ (8 : ℕ) by positivity,
        show (Real.log (n : ℝ)) ^ (12 : ℕ) = (Real.log (n : ℝ)) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (4 : ℕ) by ring]
    have ht_ge : (155 / 1000 : ℝ) * (n : ℝ) ^ (90 / 100 : ℝ) ≤ (t : ℝ) := by
      linarith only [ht_lo, mul_le_mul_of_nonneg_left hndiv_ge (by norm_num : (0 : ℝ) ≤ 155 / 1000)]
    have hconst : (500 : ℝ) * (30 : ℝ) ^ (8 : ℕ) ≤ (1 / 100000 : ℝ) * (155 / 1000 : ℝ) * (10 ^ 50 : ℝ) := by norm_num
    nlinarith only [hlhs, hpow8, h12, h4, ht_ge, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) by positivity]
  · -- `hK_res_err`
    have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
    rw [le_div_iff₀ (by positivity)]
    have hT1 : (1 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_pos
    have hlhs : (((10 * T0 n * Γ_max : ℕ) : ℝ) + 1) * (T0 n : ℝ) ^ (3 : ℕ) ≤ 51 * (T0 n : ℝ) ^ (10 : ℕ) := by
      push_cast
      have h1' : 10 * (T0 n : ℝ) * (Γ_max : ℝ) + 1 ≤ 51 * (T0 n : ℝ) ^ (7 : ℕ) := by
        have hp7 : (1 : ℝ) ≤ (T0 n : ℝ) ^ (7 : ℕ) := one_le_pow₀ hT1
        have hmul := mul_le_mul_of_nonneg_left hGmax_le (by positivity : (0 : ℝ) ≤ 10 * (T0 n : ℝ))
        linarith only [hp7, hmul, show 10 * (T0 n : ℝ) * (5 * (T0 n : ℝ) ^ (6 : ℕ)) = 50 * (T0 n : ℝ) ^ (7 : ℕ) by ring]
      have hmul := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ (T0 n : ℝ) ^ (3 : ℕ))
      linarith only [hmul, show 51 * (T0 n : ℝ) ^ (7 : ℕ) * (T0 n : ℝ) ^ (3 : ℕ) = 51 * (T0 n : ℝ) ^ (10 : ℕ) by ring]
    have hpow10 : (T0 n : ℝ) ^ (10 : ℕ) ≤ (30 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) := by
      calc (T0 n : ℝ) ^ (10 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 10
        _ = (30 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) := by ring
    have hlog2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hlog_ge10000])
    have h12 : (Real.log (n : ℝ)) ^ (10 : ℕ) ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) := by
      nlinarith only [hlog2, show 0 ≤ (Real.log (n : ℝ)) ^ (10 : ℕ) by positivity,
        show (Real.log (n : ℝ)) ^ (12 : ℕ) = (Real.log (n : ℝ)) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (2 : ℕ) by ring]
    have ht_ge : (155 / 1000 : ℝ) * (n : ℝ) ^ (90 / 100 : ℝ) ≤ (t : ℝ) := by
      linarith only [ht_lo, mul_le_mul_of_nonneg_left hndiv_ge (by norm_num : (0 : ℝ) ≤ 155 / 1000)]
    have hconst : (51 : ℝ) * (30 : ℝ) ^ (10 : ℕ) ≤ (1 / 100000 : ℝ) * (155 / 1000 : ℝ) * (10 ^ 50 : ℝ) := by norm_num
    nlinarith only [hlhs, hpow10, h12, h4, ht_ge, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) by positivity]
  · -- `hG_max_err`
    have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
    rw [le_div_iff₀ (by positivity)]
    have hlhs : (Γ_max : ℝ) * (T0 n : ℝ) ^ (2 : ℕ) ≤ 5 * (T0 n : ℝ) ^ (8 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right hGmax_le (by positivity : (0 : ℝ) ≤ (T0 n : ℝ) ^ (2 : ℕ))
      linarith only [hmul, show 5 * (T0 n : ℝ) ^ (6 : ℕ) * (T0 n : ℝ) ^ (2 : ℕ) = 5 * (T0 n : ℝ) ^ (8 : ℕ) by ring]
    have hpow8 : (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by
      calc (T0 n : ℝ) ^ (8 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 8
        _ = (30 : ℝ) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (8 : ℕ) := by ring
    have hlog4 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hlog_ge10000])
    have h12 : (Real.log (n : ℝ)) ^ (8 : ℕ) ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) := by
      nlinarith only [hlog4, show 0 ≤ (Real.log (n : ℝ)) ^ (8 : ℕ) by positivity,
        show (Real.log (n : ℝ)) ^ (12 : ℕ) = (Real.log (n : ℝ)) ^ (8 : ℕ) * (Real.log (n : ℝ)) ^ (4 : ℕ) by ring]
    have ht_ge : (155 / 1000 : ℝ) * (n : ℝ) ^ (90 / 100 : ℝ) ≤ (t : ℝ) := by
      linarith only [ht_lo, mul_le_mul_of_nonneg_left hndiv_ge (by norm_num : (0 : ℝ) ≤ 155 / 1000)]
    have hconst : (5 : ℝ) * (30 : ℝ) ^ (8 : ℕ) ≤ (1 / 100000000000 : ℝ) * (155 / 1000 : ℝ) * (10 ^ 50 : ℝ) := by norm_num
    nlinarith only [hlhs, hpow8, h12, h4, ht_ge, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) by positivity]
  · -- `hU_thresh_err`
    have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr hT0_pos
    rw [le_div_iff₀ hT0R_pos]
    have hlhs : ((100 * Γ_max * (T0 n) ^ 2 : ℕ) : ℝ) * (T0 n : ℝ) ≤ 500 * (T0 n : ℝ) ^ (9 : ℕ) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_right hGmax_le (by positivity : (0 : ℝ) ≤ 100 * (T0 n : ℝ) ^ (2 : ℕ) * (T0 n : ℝ))
      linarith only [hmul, show 100 * (Γ_max : ℝ) * (T0 n : ℝ) ^ (2 : ℕ) * (T0 n : ℝ) =
        (Γ_max : ℝ) * (100 * (T0 n : ℝ) ^ (2 : ℕ) * (T0 n : ℝ)) by ring,
        show 5 * (T0 n : ℝ) ^ (6 : ℕ) * (100 * (T0 n : ℝ) ^ (2 : ℕ) * (T0 n : ℝ)) = 500 * (T0 n : ℝ) ^ (9 : ℕ) by ring]
    have hpow9 : (T0 n : ℝ) ^ (9 : ℕ) ≤ (30 : ℝ) ^ (9 : ℕ) * (Real.log (n : ℝ)) ^ (9 : ℕ) := by
      calc (T0 n : ℝ) ^ (9 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (9 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 9
        _ = (30 : ℝ) ^ (9 : ℕ) * (Real.log (n : ℝ)) ^ (9 : ℕ) := by ring
    have hlog3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hlog_ge10000])
    have h12 : (Real.log (n : ℝ)) ^ (9 : ℕ) ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) := by
      nlinarith only [hlog3, show 0 ≤ (Real.log (n : ℝ)) ^ (9 : ℕ) by positivity,
        show (Real.log (n : ℝ)) ^ (12 : ℕ) = (Real.log (n : ℝ)) ^ (9 : ℕ) * (Real.log (n : ℝ)) ^ (3 : ℕ) by ring]
    have ht_ge : (155 / 1000 : ℝ) * (n : ℝ) ^ (90 / 100 : ℝ) ≤ (t : ℝ) := by
      linarith only [ht_lo, mul_le_mul_of_nonneg_left hndiv_ge (by norm_num : (0 : ℝ) ≤ 155 / 1000)]
    have hconst : (500 : ℝ) * (30 : ℝ) ^ (9 : ℕ) ≤ (1 / 1000000 : ℝ) * (155 / 1000 : ℝ) * (10 ^ 50 : ℝ) := by norm_num
    nlinarith only [hlhs, hpow9, h12, h4, ht_ge, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) by positivity]
  · -- `he_pos_Y`
    rw [le_div_iff₀ (Nat.cast_pos.mpr hY_pos)]
    have hpow : (n : ℝ) ^ (13 / 20 : ℝ) * (n : ℝ) ^ (35 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog_ge10000]
    have h1' : (10000 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (35 / 100 : ℝ) := by
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) := by nlinarith only [hlog1]
      nlinarith only [h1, hsq]
    have h2' : 10 * (Y : ℝ) ≤ (1 / 5 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) := by
      rw [show (1 / 5 : ℝ) * ((155 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) =
          (31 / 1000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) by ring, le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ))
      rw [hpow] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hY_le hlog_pos.le
      nlinarith only [hmul, hmul2, show 0 ≤ (n : ℝ) ^ (13 / 20 : ℝ) * Real.log (n : ℝ) by positivity]
    linarith only [h2', ht_lo]
  · -- `hHall_t1`
    set K : ℝ := 262144 * 10 ^ 36 * 5760 * 4
    have hK_pos : 0 < K := by positivity
    have hlog_ge : K ^ ((100 : ℝ) / 24) ≤ Real.log (n : ℝ) := by
      have := le_trans (le_max_right _ _) hlogB
      have hpos2 : 0 ≤ seqBeta 4 1 196 := seqBeta_nonneg 4 1 (by norm_num)
      linarith only [this, hpos2]
    have hpow := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 24 / 100)
    rw [← Real.rpow_mul hK_pos.le] at hpow
    have hexp : ((100 : ℝ) / 24) * (24 / 100 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hpow
    rw [Real.rpow_neg hlog_pos.le]
    have hrp_pos : 0 < (Real.log (n : ℝ)) ^ (24 / 100 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
    rw [show (262144 : ℝ) * (10 ^ 36 : ℝ) * 5760 * ((Real.log (n : ℝ)) ^ (24 / 100 : ℝ))⁻¹ =
        (K / 4) / (Real.log (n : ℝ)) ^ (24 / 100 : ℝ) by dsimp only [K]; ring, div_le_iff₀ hrp_pos]
    linarith only [hpow]
  · -- `hHall_t2`
    rw [div_le_iff₀ (by positivity)]
    have hpow9 : (T0 n : ℝ) ^ (9 : ℕ) ≤ (30 : ℝ) ^ (9 : ℕ) * (Real.log (n : ℝ)) ^ (9 : ℕ) := by
      calc (T0 n : ℝ) ^ (9 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (9 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 9
        _ = (30 : ℝ) ^ (9 : ℕ) * (Real.log (n : ℝ)) ^ (9 : ℕ) := by ring
    have hconst : (262144 : ℝ) * (2000000 : ℝ) * 960 * (30 : ℝ) ^ (9 : ℕ) ≤ (1 / 4 : ℝ) * (10 ^ 30 : ℝ) := by norm_num
    nlinarith only [hpow9, h2, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (9 : ℕ) by positivity]
  · -- `hHall_t3`
    have hpow2 : (T0 n : ℝ) ^ (2 : ℕ) ≤ (30 : ℝ) ^ (2 : ℕ) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
      calc (T0 n : ℝ) ^ (2 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 2
        _ = (30 : ℝ) ^ (2 : ℕ) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by ring
    have hconst : (262144 : ℝ) * 5 * (10 ^ 36 : ℝ) * (30 : ℝ) ^ (2 : ℕ) ≤
        (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (10 ^ 60 : ℝ) := by norm_num
    nlinarith only [hpow2, h3, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) by positivity]
  · -- `hHall_t4`
    have hpow10 : (T0 n : ℝ) ^ (10 : ℕ) ≤ (30 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) := by
      calc (T0 n : ℝ) ^ (10 : ℕ) ≤ (30 * Real.log (n : ℝ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by positivity) hT0_hiR 10
        _ = (30 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) := by ring
    have hlog2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) := one_le_pow₀ (by linarith only [hlog_ge10000])
    have h12 : (Real.log (n : ℝ)) ^ (10 : ℕ) ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) := by
      nlinarith only [hlog2, show 0 ≤ (Real.log (n : ℝ)) ^ (10 : ℕ) by positivity,
        show (Real.log (n : ℝ)) ^ (12 : ℕ) = (Real.log (n : ℝ)) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (2 : ℕ) by ring]
    have ht_ge : (155 / 1000 : ℝ) * (n : ℝ) ^ (90 / 100 : ℝ) ≤ (t : ℝ) := by
      linarith only [ht_lo, mul_le_mul_of_nonneg_left hndiv_ge (by norm_num : (0 : ℝ) ≤ 155 / 1000)]
    have hconst : (262144 : ℝ) * 5 * (2000000 : ℝ) * (30 : ℝ) ^ (10 : ℕ) ≤
        (1 / 4 : ℝ) * (1 / 100000000000 : ℝ) * (155 / 1000 : ℝ) * (10 ^ 50 : ℝ) := by norm_num
    nlinarith only [hpow10, h12, h4, ht_ge, hconst, show 0 ≤ (Real.log (n : ℝ)) ^ (12 : ℕ) by positivity]
  · -- `hseqBeta_le`
    have hle : seqBeta 4 1 196 ≤ Real.log (n : ℝ) := by
      have := le_trans (le_max_right _ _) hlogB
      have hpos1 : 0 ≤ (262144 * 10 ^ 36 * 5760 * 4 : ℝ) ^ ((100 : ℝ) / 24) := by positivity
      linarith only [this, hpos1]
    have h1' : Real.log (n : ℝ) ≤ (T0 n : ℝ) := by linarith only [hT0_loR, hlog_pos]
    have h2' : (T0 n : ℝ) ≤ (T0 n : ℝ) ^ (8 : ℕ) := by
      calc (T0 n : ℝ) = (T0 n : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (T0 n : ℝ) ^ (8 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hT0_pos) (by decide)
    exact (hle.trans h1').trans h2'

/-- Proves `PackGlueEnv` eventually holds for `t n = ⌊(C0 + ε) * n / log n⌋₊` with `0 < ε < 1/3201`. -/
private lemma eventually_packglue_env {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3201) (T_min : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      PackGlueEnv n ⌊(Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)⌋₊ T_min := by
  filter_upwards [eventually_packglue_core hε0 hε1 T_min] with n c
  rcases packglue_geom_of_core c with
    ⟨hcard_err, hZ_ge_band1, hP_le_2div, h2div_gt_B2, hSlo_le_40, hfin_rpow, hmid_small, hrem_card, hS0_card⟩
  rcases packglue_small_of_core c with
    ⟨hZ_log_err, hlogZ_le, htop_log_err, hL_slack_err, hK_res_err, hG_max_err, hU_thresh_err,
      he_pos_Y, hHall_t1, hHall_t2, hHall_t3, hHall_t4, hseqBeta_le⟩
  exact ⟨c.hn, c.hT0, by linarith only [c.hlog_ge10000], c.ht_lo, c.ht_hi, c.hk_lo, c.hk_hi,
    c.hB2_sh, c.hsY_lo, c.hsY_hi, c.hZ_lo, c.hZ_hi, c.hYeff_lo, c.hYeff_hi, c.hinv,
    hcard_err, hZ_ge_band1, hP_le_2div, h2div_gt_B2, hSlo_le_40, hfin_rpow, hmid_small,
    hrem_card, hS0_card, hZ_log_err, hlogZ_le, htop_log_err, hL_slack_err, hK_res_err,
    hG_max_err, hU_thresh_err, he_pos_Y, hHall_t1, hHall_t2, hHall_t3, hHall_t4, hseqBeta_le⟩

/-- Exact prime partition: `(Finset.Ioc (strictShellCutoff A) (strictShellCutoff (B + 1))).filter Nat.Prime`
is the disjoint `biUnion` of `microPrimes s` over `s ∈ Finset.Icc A B`. -/
private lemma primes_Ioc_strictShellCutoff_eq_biUnion {A B : ℕ} (_hA : 1 ≤ A) (_hAB : A ≤ B) :
    (Finset.Ioc (strictShellCutoff A) (strictShellCutoff (B + 1))).filter Nat.Prime =
      (Finset.Icc A B).biUnion microPrimes := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hpr⟩
    have hgeA : A ≤ microShell p := by
      by_contra hlt
      push Not at hlt
      exact absurd ((strictShellCutoff_iff_lt hpr.one_lt.le).mpr hlt) (not_le.mpr hlo)
    have hleB : microShell p ≤ B := by
      have hlt := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hhi
      omega
    exact ⟨microShell p, ⟨hgeA, hleB⟩, mem_microPrimes_iff.mpr ⟨hpr, rfl⟩⟩
  · rintro ⟨s, ⟨hsA, hsB⟩, hpm⟩
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hpm
    refine ⟨⟨?_, ?_⟩, hpr⟩
    · by_contra hle
      push Not at hle
      have hlt := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle
      omega
    · exact (strictShellCutoff_iff_lt hpr.one_lt.le).mpr (by omega)

/-- Log-weight window for `e₁` after top-shell peeling: proves
`M := ⌊W_tot / (T0 n + 9)⌋₊ ∈ [(445/1000) * t, (90/100) * t]`. -/
private lemma logWeight_e1_bounds {n t T_min : ℕ} {e e₁ : ℕ → ℕ} {T_top : Finset ℕ}
    (env : PackGlueEnv n t T_min)
    (he_ub : ∀ p, p.Prime → 29 ≤ p → p ≤ Erdos390UpperMid.Y n →
      e p ≤ (Nat.choose (2 * n) n * ∏ u ∈ Erdos390SmoothU.smoothU n t (2 * Erdos390UpperMid.M_cut), u).factorization p)
    (he_W : (45 / 100 : ℝ) * (t : ℝ) * Real.log (n : ℝ) ≤
      ∑ p ∈ (Finset.Icc 29 (Erdos390UpperMid.Y n)).filter Nat.Prime, (e p : ℝ) * Real.log (p : ℝ))
    (he_band_ub : ∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
      p ≤ Erdos390UpperMid.Y n → (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2)
    (he1_le : ∀ p, e₁ p ≤ e p)
    (hTtop_sub : T_top ⊆ Finset.Ioc n (2 * n))
    (hTtop_sm : ∀ x ∈ T_top, ∀ p, p.Prime → p ∣ x → 29 ≤ p ∧ p ≤ Erdos390UpperMid.Y n)
    (hTtop_Q : ∀ x ∈ T_top, ∃ q ∈ Erdos390Stage4TopPeel.topPeelQ n, q ∣ x)
    (hTtop_fac : ∀ p, p.Prime → 29 ≤ p → p ≤ Erdos390UpperMid.Y n →
      (∏ x ∈ T_top, x).factorization p + (if p ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n)) then e₁ p else 0) = e p) :
    let Y_eff := strictShellCutoff (microShell (Erdos390UpperMid.Y n))
    let W_tot : ℝ := (20 / Real.log (2 : ℝ)) *
      ∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)
    let M : ℕ := ⌊W_tot / ((T0 n + 9 : ℕ) : ℝ)⌋₊
    (445 / 1000 : ℝ) * (t : ℝ) ≤ (M : ℝ) ∧ (M : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set Z_cut := strictShellCutoff A
  set Y_eff := strictShellCutoff s_Y
  set W_tot : ℝ := (20 / Real.log (2 : ℝ)) *
    ∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)
  set M : ℕ := ⌊W_tot / ((T0 n + 9 : ℕ) : ℝ)⌋₊
  have hn : 10000 ≤ n := env.hn
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hT0b := T0_real_bounds_glue (show 2 ≤ n by omega)
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Lower bound on `∑_{[29, Y_eff]} e₁ p * log p` via `∑_{T_top} log x`
  have hTtop_log : ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
      ((∏ x ∈ T_top, x).factorization p : ℝ) * Real.log (p : ℝ) =
      ∑ x ∈ T_top, Real.log (x : ℝ) := by
    have hprod_ne : (∏ x ∈ T_top, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => by
      have := (Finset.mem_Ioc.mp (hTtop_sub hx)).1; omega
    have hsupp_sub : (∏ x ∈ T_top, x).primeFactors ⊆ (Finset.Icc 29 Y).filter Nat.Prime := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨x, hx, hpx⟩ := (hpr.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd
      have hbd := hTtop_sm x hx p hpr hpx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hbd, hpr⟩
    have hfac_prod : ∏ p ∈ (Finset.Icc 29 Y).filter Nat.Prime, p ^ (∏ x ∈ T_top, x).factorization p =
        ∏ x ∈ T_top, x := by
      have h1 := Nat.prod_factorization_pow_eq_self hprod_ne
      rw [Finsupp.prod] at h1
      have h2 : ∏ p ∈ (Finset.Icc 29 Y).filter Nat.Prime, p ^ (∏ x ∈ T_top, x).factorization p =
          ∏ p ∈ (∏ x ∈ T_top, x).factorization.support, p ^ (∏ x ∈ T_top, x).factorization p := by
        refine (Finset.prod_subset (by simpa [Nat.support_factorization] using hsupp_sub) ?_).symm
        intro p _ hpnot
        have h0 : (∏ x ∈ T_top, x).factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
        simp [h0]
      exact h2.trans h1
    have hR : ((∏ p ∈ (Finset.Icc 29 Y).filter Nat.Prime, p ^ (∏ x ∈ T_top, x).factorization p : ℕ) : ℝ) =
        ((∏ x ∈ T_top, x : ℕ) : ℝ) := by exact_mod_cast hfac_prod
    have hlog := congrArg Real.log hR
    rw [Nat.cast_prod, Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero),
      Real.log_prod (fun x hx => Nat.cast_ne_zero.mpr (by
        have := (Finset.mem_Ioc.mp (hTtop_sub hx)).1; omega))] at hlog
    simpa only [Nat.cast_pow, Real.log_pow] using hlog
  have hTtop_card_le : (T_top.card : ℝ) ≤ (3 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
    have hcard_le_sum : T_top.card ≤ ∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, e q := by
      have hmap : ∀ x ∈ T_top, ∃ q ∈ Erdos390Stage4TopPeel.topPeelQ n, q ∣ x := hTtop_Q
      have h1 : T_top.card ≤ ∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, (T_top.filter (fun x => q ∣ x)).card := by
        calc T_top.card = (T_top.filter (fun x => ∃ q ∈ Erdos390Stage4TopPeel.topPeelQ n, q ∣ x)).card := by
              congr 1; ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hx, hmap x hx⟩, fun h => h.1⟩
          _ ≤ ((Erdos390Stage4TopPeel.topPeelQ n).biUnion (fun q => T_top.filter (fun x => q ∣ x))).card := by
              refine Finset.card_le_card fun x hx => ?_
              rcases Finset.mem_filter.mp hx with ⟨hxT, q, hq, hqx⟩
              exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hxT, hqx⟩⟩
          _ ≤ ∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, (T_top.filter (fun x => q ∣ x)).card := Finset.card_biUnion_le
      refine h1.trans (Finset.sum_le_sum fun q hq => ?_)
      have hq_mem := Finset.mem_filter.mp hq
      have ⟨hqpr, hqsh⟩ := mem_microPrimes_iff.mp hq_mem.1
      change microShell q = s_Y at hqsh
      have hq_gtZ : Z_cut < q := by
        by_contra hle; push Not at hle
        have hlt := (strictShellCutoff_iff_lt hqpr.one_lt.le).mp hle
        omega
      have hq29 : 29 ≤ q := (env.hZ_ge_band1 q hqpr hq_gtZ).2
      have hq_not_Yeff : ¬ q ≤ Y_eff := by
        intro hle; have := (strictShellCutoff_iff_lt hqpr.one_lt.le).mp hle; omega
      have hfac_q : (∏ x ∈ T_top, x).factorization q = e q := by
        have := hTtop_fac q hqpr hq29 hq_mem.2
        simpa [hq_not_Yeff] using this
      have hnz : ∀ x ∈ T_top, x ≠ 0 := fun x hx => by
        have := (Finset.mem_Ioc.mp (hTtop_sub hx)).1; omega
      rw [← hfac_q, Nat.factorization_prod_apply hnz]
      calc (T_top.filter (fun x => q ∣ x)).card
          = ∑ _x ∈ T_top.filter (fun x => q ∣ x), 1 := by simp
        _ ≤ ∑ x ∈ T_top.filter (fun x => q ∣ x), x.factorization q := by
            refine Finset.sum_le_sum fun x hx => ?_
            rcases Finset.mem_filter.mp hx with ⟨hxT, hqx⟩
            exact Nat.Prime.factorization_pos_of_dvd hqpr (hnz x hxT) hqx
        _ ≤ ∑ x ∈ T_top, x.factorization q := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hQ_sub : Erdos390Stage4TopPeel.topPeelQ n ⊆ microPrimes s_Y := Finset.filter_subset _ _
    have hsumQ : (∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, (e q : ℝ)) ≤
        (1001 / 1000 : ℝ) * (t : ℝ) * (∑ q ∈ microPrimes s_Y, (1 / (q : ℝ))) +
          2 * ((microPrimes s_Y).card : ℝ) := by
      calc (∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, (e q : ℝ))
          ≤ ∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, ((1001 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) + 2) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqm := Finset.mem_filter.mp hq
            have ⟨hqpr, hqsh⟩ := mem_microPrimes_iff.mp hqm.1
            change microShell q = s_Y at hqsh
            have hq_gtZ : Z_cut < q := by
              by_contra hle; push Not at hle
              have := (strictShellCutoff_iff_lt hqpr.one_lt.le).mp hle
              omega
            exact he_band_ub q hqpr hq_gtZ hqm.2
        _ ≤ ∑ q ∈ microPrimes s_Y, ((1001 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun q _ _ => by positivity
        _ = (1001 / 1000 : ℝ) * (t : ℝ) * (∑ q ∈ microPrimes s_Y, (1 / (q : ℝ))) +
              2 * ((microPrimes s_Y).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun q _ => by ring
            · ring
    have hinv_sY := (env.hinv s_Y (by have := env.hsY_lo; omega) (by have := env.hsY_hi; omega)).2
    have hcerr_sY := env.hcard_err s_Y (by have := env.hsY_lo; omega) le_rfl
    have hsY_ge : (6 / 10 : ℝ) * (T0 n : ℝ) ≤ (s_Y : ℝ) := by
      have h1' : 60 * T0 n ≤ 100 * s_Y := by have := env.hsY_lo; omega
      have hR : (60 : ℝ) * (T0 n : ℝ) ≤ 100 * (s_Y : ℝ) := by exact_mod_cast h1'
      linarith only [hR]
    have hsY_pos : (0 : ℝ) < (s_Y : ℝ) := by linarith only [hsY_ge, hT0R_pos]
    have hinv_T0 : ∑ q ∈ microPrimes s_Y, (1 / (q : ℝ)) ≤ (2 : ℝ) / (T0 n : ℝ) := by
      have h1' : (1003 / 1000 : ℝ) / (s_Y : ℝ) ≤ (2 : ℝ) / (T0 n : ℝ) := by
        rw [div_le_div_iff₀ hsY_pos hT0R_pos]; linarith only [hsY_ge]
      exact hinv_sY.trans h1'
    have hcard_T0 : 2 * ((microPrimes s_Y).card : ℝ) ≤ (1 / 1000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
      have h1' := (div_le_iff₀ ht_pos).mp hcerr_sY
      have h2' : (s_Y : ℝ) * (2 * ((microPrimes s_Y).card : ℝ)) ≤ (1 / 10000 : ℝ) * (t : ℝ) := h1'
      rw [le_div_iff₀ hT0R_pos]
      have hnn : 0 ≤ 2 * ((microPrimes s_Y).card : ℝ) := by positivity
      nlinarith only [h2', hsY_ge, hnn]
    have hcast : (T_top.card : ℝ) ≤ ∑ q ∈ Erdos390Stage4TopPeel.topPeelQ n, (e q : ℝ) := by
      exact_mod_cast hcard_le_sum
    have hmul_inv : (1001 / 1000 : ℝ) * (t : ℝ) * (∑ q ∈ microPrimes s_Y, (1 / (q : ℝ))) ≤
        (1001 / 1000 : ℝ) * (t : ℝ) * ((2 : ℝ) / (T0 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_T0 (by positivity)
    have hrew : (1001 / 1000 : ℝ) * (t : ℝ) * ((2 : ℝ) / (T0 n : ℝ)) =
        (2002 / 1000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
    have hnn_div : 0 ≤ (t : ℝ) / (T0 n : ℝ) := div_nonneg ht_pos.le hT0R_pos.le
    have hrew2 : (1 / 1000 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (1 / 1000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
    have hrew3 : (3 : ℝ) * (t : ℝ) / (T0 n : ℝ) = 3 * ((t : ℝ) / (T0 n : ℝ)) := by ring
    linarith only [hcast, hsumQ, hmul_inv, hrew, hcard_T0, hrew2, hrew3, hnn_div]
  have hsum_top_le : ∑ x ∈ T_top, Real.log (x : ℝ) ≤ (3 / 100000 : ℝ) * (t : ℝ) * Real.log (n : ℝ) := by
    calc ∑ x ∈ T_top, Real.log (x : ℝ)
        ≤ ∑ _x ∈ T_top, Real.log ((2 * n : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hIoc := Finset.mem_Ioc.mp (hTtop_sub hx)
          exact Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hIoc.2)
      _ = (T_top.card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * Real.log ((2 * n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hTtop_card_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega)))
      _ = 3 * (t : ℝ) * (Real.log ((2 * n : ℕ) : ℝ) / (T0 n : ℝ)) := by ring
      _ ≤ 3 * (t : ℝ) * ((1 / 100000 : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left env.htop_log_err (by positivity)
      _ = (3 / 100000 : ℝ) * (t : ℝ) * Real.log (n : ℝ) := by ring
  have hsplit_W :
      ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime, (e p : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
        ((∏ x ∈ T_top, x).factorization p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)) := by
    have hsub : (Finset.Icc 29 Y_eff).filter Nat.Prime ⊆ (Finset.Icc 29 Y).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIcc, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1,
        (Finset.mem_Icc.mp hIcc).2.trans env.hYeff_hi⟩, hpr⟩
    have hrew_e1 :
        ∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Icc 29 Y).filter Nat.Prime,
          ((if p ≤ Y_eff then e₁ p else 0 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        simp [hle]
      · intro p hp hpnot
        have hgt : ¬ p ≤ Y_eff := by
          intro hle
          exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1, hle⟩, (Finset.mem_filter.mp hp).2⟩)
        simp [hgt]
    rw [hrew_e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpr⟩
    have hfac := hTtop_fac p hpr (Finset.mem_Icc.mp hIcc).1 (Finset.mem_Icc.mp hIcc).2
    have hR : (((∏ x ∈ T_top, x).factorization p : ℝ) + ((if p ≤ Y_eff then e₁ p else 0 : ℕ) : ℝ)) =
        (e p : ℝ) := by exact_mod_cast hfac
    rw [← add_mul, hR]
  have hW_e1_lo : (4499 / 10000 : ℝ) * (t : ℝ) * Real.log (n : ℝ) ≤
      ∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ) := by
    have hnn : 0 ≤ (t : ℝ) * Real.log (n : ℝ) := by positivity
    linarith only [he_W, hsplit_W, hTtop_log, hsum_top_le, hnn]
  -- Step 2: Upper bound on `W_tot` by splitting `[29, Y_eff]` into `[29, Z_cut]` and `(Z_cut, Y_eff]`
  have hZ_lt_Yeff : Z_cut ≤ Y_eff := by
    have hpow : (2 : ℝ) ^ ((A : ℝ) / 20) ≤ (2 : ℝ) ^ ((s_Y : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by have := env.hsY_lo; omega)) (by norm_num))
    have hceil := Nat.ceil_mono hpow
    dsimp only [Z_cut, Y_eff, strictShellCutoff]; omega
  have hpart : (Finset.Icc 29 Y_eff).filter Nat.Prime =
      (Finset.Icc 29 Z_cut).filter Nat.Prime ∪ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases h : p ≤ Z_cut
      · exact Or.inl ⟨⟨h1, h⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨h1, h2.trans hZ_lt_Yeff⟩, hpr⟩
      · exact ⟨⟨(env.hZ_ge_band1 p hpr h1).2, h2⟩, hpr⟩
  have hdisj_part : Disjoint ((Finset.Icc 29 Z_cut).filter Nat.Prime) ((Finset.Ioc Z_cut Y_eff).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  -- Part 2a: `[29, Z_cut]` via `factorization_prod_U_le_geo_real` + `sum_prime_log_div_sub_one_le`
  have hpart_lo : ∑ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ) ≤
      (255 / 1000 : ℝ) * (t : ℝ) * Real.log (n : ℝ) := by
    have hpt : ∀ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime,
        (e₁ p : ℝ) * Real.log (p : ℝ) ≤
          (t : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            3 * Real.log ((2 * n + t : ℕ) : ℝ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIcc, hpr⟩
      have hpY : p ≤ Y := (Finset.mem_Icc.mp hIcc).2.trans (hZ_lt_Yeff.trans env.hYeff_hi)
      have he1p : e₁ p ≤ (Nat.choose (2 * n) n *
          ∏ u ∈ Erdos390SmoothU.smoothU n t (2 * Erdos390UpperMid.M_cut), u).factorization p :=
        (he1_le p).trans (he_ub p hpr (Finset.mem_Icc.mp hIcc).1 hpY)
      have hU_ne : (∏ u ∈ Erdos390SmoothU.smoothU n t (2 * Erdos390UpperMid.M_cut), u) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u hu => by
          have := (Finset.mem_Ioc.mp ((Erdos390SmoothU.smoothU_subset n t _) hu)).1; omega
      have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [Nat.factorization_mul hch_ne hU_ne, Finsupp.add_apply] at he1p
      have hch_log : ((Nat.choose (2 * n) n).factorization p : ℝ) * Real.log (p : ℝ) ≤
          Real.log ((2 * n + t : ℕ) : ℝ) := by
        have hpow : p ^ (Nat.choose (2 * n) n).factorization p ≤ 2 * n :=
          Nat.pow_factorization_choose_le (show 0 < 2 * n by omega)
        have hR : ((p : ℝ) ^ (Nat.choose (2 * n) n).factorization p) ≤ ((2 * n + t : ℕ) : ℝ) := by
          exact_mod_cast (hpow.trans (Nat.le_add_right _ _))
        have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) _) hR
        simpa [Real.log_pow] using hlog
      have hU_geo := Erdos390ValuationBounds.factorization_prod_U_le_geo_real n t (2 * Erdos390UpperMid.M_cut) p hpr
      have hlogq : ((Nat.log p (2 * n + t) : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          Real.log ((2 * n + t : ℕ) : ℝ) := by
        have hpow : p ^ Nat.log p (2 * n + t) ≤ 2 * n + t := Nat.pow_log_le_self p (by omega)
        have hpowR : ((p : ℝ) ^ Nat.log p (2 * n + t)) ≤ ((2 * n + t : ℕ) : ℝ) := by exact_mod_cast hpow
        have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) _) hpowR
        simpa [Real.log_pow] using hlog
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log ((2 * n + t : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (by exact_mod_cast (hpY.trans (by
          have : Y ≤ n := Nat.floor_le_of_le (by
            calc (n : ℝ) ^ (13 / 20 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _)
          omega)))
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have he1pR : (e₁ p : ℝ) ≤ ((Nat.choose (2 * n) n).factorization p : ℝ) +
          ((∏ u ∈ Erdos390SmoothU.smoothU n t (2 * Erdos390UpperMid.M_cut), u).factorization p : ℝ) := by
        exact_mod_cast he1p
      have hmul := mul_le_mul_of_nonneg_right he1pR hlogp_nn
      have hmul2 := mul_le_mul_of_nonneg_right hU_geo hlogp_nn
      have hrew : (t : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) = (t : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
      linarith only [hmul, hmul2, hch_log, hlogq, hlogp_le, hrew]
    have hZ29 : 29 ≤ Z_cut := by
      have hms := env.hmid_small A (Finset.mem_Icc.mpr ⟨le_rfl, by have := env.hsY_lo; omega⟩)
      norm_num at hms
      have hT40 : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
      have hZ1 : (30 : ℝ) ≤ (Z_cut : ℝ) + 1 := by
        dsimp only [Z_cut]
        linarith only [hms, hT40]
      have hnat : 30 ≤ Z_cut + 1 := by exact_mod_cast hZ1
      omega
    have hcheb := sum_prime_log_div_sub_one_le Z_cut hZ29
    have hcard_le : (((Finset.Icc 29 Z_cut).filter Nat.Prime).card : ℝ) ≤ (Z_cut : ℝ) + 1 := by
      have h1' : ((Finset.Icc 29 Z_cut).filter Nat.Prime).card ≤ (Finset.Icc 29 Z_cut).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1'
      exact_mod_cast (h1'.trans (by omega))
    calc ∑ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime,
            ((t : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) + 3 * Real.log ((2 * n + t : ℕ) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (t : ℝ) * (∑ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            (((Finset.Icc 29 Z_cut).filter Nat.Prime).card : ℝ) * (3 * Real.log ((2 * n + t : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * ((29 / 7 : ℝ) * (Real.log (Z_cut : ℝ) + 2)) +
            ((Z_cut : ℝ) + 1) * (3 * Real.log ((2 * n + t : ℕ) : ℝ)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hcheb ht_pos.le)
            (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ ≤ (t : ℝ) * ((29 / 7 : ℝ) * ((61 / 1000 : ℝ) * Real.log (n : ℝ))) +
            3 * ((1 / 10000 : ℝ) * (t : ℝ) * Real.log (n : ℝ)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left env.hlogZ_le (by norm_num)) ht_pos.le) ?_
          linarith only [env.hZ_log_err, show ((Z_cut : ℝ) + 1) * (3 * Real.log ((2 * n + t : ℕ) : ℝ)) =
            3 * (((Z_cut : ℝ) + 1) * Real.log ((2 * n + t : ℕ) : ℝ)) by ring]
      _ ≤ (255 / 1000 : ℝ) * (t : ℝ) * Real.log (n : ℝ) := by
          have hnn : 0 ≤ (t : ℝ) * Real.log (n : ℝ) := by positivity
          linarith only [hnn]
  -- Part 2b: `(Z_cut, Y_eff]` via micro-shell partition `Icc A B`
  have hpart_hi : (20 / Real.log (2 : ℝ)) *
      ∑ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ) ≤
      (60 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by
    have hB_succ : B + 1 = s_Y := by have := env.hsY_lo; omega
    have hbi := primes_Ioc_strictShellCutoff_eq_biUnion (A := A) (B := B) (by omega)
      (by have := env.hsY_lo; omega)
    rw [hB_succ] at hbi
    rw [hbi, Finset.sum_biUnion (fun s1 _ s2 _ hne => by
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact hne ((mem_microPrimes_iff.mp h1).2.symm.trans (mem_microPrimes_iff.mp h2).2)),
      Finset.mul_sum]
    have hsh_le : ∀ s ∈ Finset.Icc A B,
        (20 / Real.log (2 : ℝ)) * ∑ p ∈ microPrimes s, (e₁ p : ℝ) * Real.log (p : ℝ) ≤
          (101 / 100 : ℝ) * (t : ℝ) := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hsA, hsB⟩
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1' : (20 / Real.log (2 : ℝ)) * ∑ p ∈ microPrimes s, (e₁ p : ℝ) * Real.log (p : ℝ) ≤
          ((s : ℝ) + 1) * ∑ p ∈ microPrimes s, (e₁ p : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
        have hlogp := (log_div_log_two_approx hpr.one_lt.le).2
        rw [hsh] at hlogp
        have he1_nn : 0 ≤ (e₁ p : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlogp, he1_nn]
      have hsum_e1 : ∑ p ∈ microPrimes s, (e₁ p : ℝ) ≤
          (1001 / 1000 : ℝ) * (t : ℝ) * ((1003 / 1000 : ℝ) / (s : ℝ)) +
            2 * ((microPrimes s).card : ℝ) := by
        calc ∑ p ∈ microPrimes s, (e₁ p : ℝ)
            ≤ ∑ p ∈ microPrimes s, ((1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
              have hgtZ : Z_cut < p := by
                by_contra hle; push Not at hle
                have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle; omega
              have hleY : p ≤ Y := le_of_lt (microShell_lt_imp_lt (by omega))
              exact (Nat.cast_le.mpr (he1_le p)).trans (he_band_ub p hpr hgtZ hleY)
          _ = (1001 / 1000 : ℝ) * (t : ℝ) * (∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
                2 * ((microPrimes s).card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun p _ => by ring
              · ring
          _ ≤ (1001 / 1000 : ℝ) * (t : ℝ) * ((1003 / 1000 : ℝ) / (s : ℝ)) +
                2 * ((microPrimes s).card : ℝ) := by
              have hinv_s := (env.hinv s (by omega) (by have := env.hsY_hi; omega)).2
              linarith only [mul_le_mul_of_nonneg_left hinv_s (by positivity : (0 : ℝ) ≤ (1001 / 1000 : ℝ) * (t : ℝ))]
      have hcerr := (div_le_iff₀ ht_pos).mp (env.hcard_err s hsA (show s ≤ microShell (Erdos390UpperMid.Y n) from by change s ≤ s_Y; omega))
      have hs_big : (2000 : ℝ) ≤ (s : ℝ) := by
        have : 2000 ≤ s := by omega
        exact_mod_cast this
      have hs1_le : ((s : ℝ) + 1) ≤ (1001 / 1000 : ℝ) * (s : ℝ) := by linarith only [hs_big]
      have hmul1 : ((s : ℝ) + 1) * ((1001 / 1000 : ℝ) * (t : ℝ) * ((1003 / 1000 : ℝ) / (s : ℝ))) ≤
          (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * (1003 / 1000 : ℝ) * (t : ℝ) := by
        have hrew : ((1001 / 1000 : ℝ) * (s : ℝ)) * ((1001 / 1000 : ℝ) * (t : ℝ) * ((1003 / 1000 : ℝ) / (s : ℝ))) =
            (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * (1003 / 1000 : ℝ) * (t : ℝ) := by
          field_simp [hs_pos.ne']
        have hstep := mul_le_mul_of_nonneg_right hs1_le
          (by positivity : 0 ≤ (1001 / 1000 : ℝ) * (t : ℝ) * ((1003 / 1000 : ℝ) / (s : ℝ)))
        linarith only [hstep, hrew]
      have hmul2 : ((s : ℝ) + 1) * (2 * ((microPrimes s).card : ℝ)) ≤ (2 / 10000 : ℝ) * (t : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_right hs1_le (by positivity : (0 : ℝ) ≤ 2 * ((microPrimes s).card : ℝ))
        nlinarith only [hstep, hcerr]
      have hmul_all := mul_le_mul_of_nonneg_left hsum_e1 (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)
      linarith only [h1', hmul_all, hmul1, hmul2, ht_pos]
    calc ∑ s ∈ Finset.Icc A B,
            (20 / Real.log (2 : ℝ)) * ∑ p ∈ microPrimes s, (e₁ p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _s ∈ Finset.Icc A B, ((101 / 100 : ℝ) * (t : ℝ)) := Finset.sum_le_sum hsh_le
      _ = ((Finset.Icc A B).card : ℝ) * ((101 / 100 : ℝ) * (t : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (59 / 100 : ℝ) * (T0 n : ℝ) * ((101 / 100 : ℝ) * (t : ℝ)) := by
          have hcard : ((Finset.Icc A B).card : ℝ) ≤ (59 / 100 : ℝ) * (T0 n : ℝ) := by
            rw [Nat.card_Icc]
            have hnat : 100 * (B + 1 - A) ≤ 59 * T0 n := by have := env.hsY_hi; omega
            have hR : (100 : ℝ) * ((B + 1 - A : ℕ) : ℝ) ≤ 59 * (T0 n : ℝ) := by exact_mod_cast hnat
            linarith only [hR]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (60 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by
          have hnn : 0 ≤ (t : ℝ) * (T0 n : ℝ) := by positivity
          linarith only [hnn]
  -- Step 3: Conclude `M ∈ [(445/1000) * t, (90/100) * t]`
  have hT09_pos : (0 : ℝ) < ((T0 n + 9 : ℕ) : ℝ) := by positivity
  have hT0_bigR : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
  constructor
  · have hW_lo : (4499 / 10000 : ℝ) * (t : ℝ) * ((T0 n : ℝ) - 1) ≤ W_tot := by
      have h1' : (4499 / 10000 : ℝ) * (t : ℝ) * (20 * Real.log (n : ℝ) / Real.log 2) ≤ W_tot := by
        have hmul := mul_le_mul_of_nonneg_left hW_e1_lo (by positivity : (0 : ℝ) ≤ 20 / Real.log 2)
        dsimp only [W_tot]
        linarith only [hmul, show (20 / Real.log (2 : ℝ)) * ((4499 / 10000 : ℝ) * (t : ℝ) * Real.log (n : ℝ)) =
          (4499 / 10000 : ℝ) * (t : ℝ) * (20 * Real.log (n : ℝ) / Real.log 2) by ring]
      have h2' : (T0 n : ℝ) - 1 ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by linarith only [hT0b.2]
      nlinarith only [h1', h2', ht_pos]
    have hfl : W_tot / ((T0 n + 9 : ℕ) : ℝ) - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (W_tot / ((T0 n + 9 : ℕ) : ℝ))
      linarith only [this]
    have ht_big : (1000 : ℝ) ≤ (t : ℝ) := by
      have hG := env.hG_max_err
      have hG1 : (1 : ℝ) ≤ ((4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10 by omega)
      have h1' : (1 : ℝ) ≤ (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := hG1.trans hG
      have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < (T0 n : ℝ) ^ (2 : ℕ))).mp h1'
      have hsq : (1 : ℝ) ≤ (T0 n : ℝ) ^ (2 : ℕ) := by nlinarith only [hT0_bigR]
      linarith only [h2', hsq]
    have hdiv_ge : (448 / 1000 : ℝ) * (t : ℝ) ≤ W_tot / ((T0 n + 9 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hT09_pos]
      have hcast : ((T0 n + 9 : ℕ) : ℝ) = (T0 n : ℝ) + 9 := by push_cast; ring
      rw [hcast]
      nlinarith only [hW_lo, hT0_bigR, ht_pos]
    linarith only [hfl, hdiv_ge, ht_big]
  · have hW_hi : W_tot ≤ (86 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by
      have hsplit2 : W_tot =
          (20 / Real.log (2 : ℝ)) * (∑ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)) +
          (20 / Real.log (2 : ℝ)) * (∑ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)) := by
        dsimp only [W_tot]; rw [hpart, Finset.sum_union hdisj_part, mul_add]
      have hlo2 : (20 / Real.log (2 : ℝ)) *
          (∑ p ∈ (Finset.Icc 29 Z_cut).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)) ≤
          (255 / 1000 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_left hpart_lo (by positivity : (0 : ℝ) ≤ 20 / Real.log 2)
        have hrew : (20 / Real.log (2 : ℝ)) * ((255 / 1000 : ℝ) * (t : ℝ) * Real.log (n : ℝ)) =
            (255 / 1000 : ℝ) * (t : ℝ) * (20 * Real.log (n : ℝ) / Real.log 2) := by ring
        nlinarith only [h1', hrew, hT0b.1, ht_pos]
      have hnn : 0 ≤ (t : ℝ) * (T0 n : ℝ) := by positivity
      linarith only [hsplit2, hlo2, hpart_hi, hnn]
    have hfl : (M : ℝ) ≤ W_tot / ((T0 n + 9 : ℕ) : ℝ) := Nat.floor_le (by
      have hnn : 0 ≤ W_tot := mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)))
      exact div_nonneg hnn hT09_pos.le)
    have hdiv_le : W_tot / ((T0 n + 9 : ℕ) : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ) := by
      rw [div_le_iff₀ hT09_pos]
      have hcast : ((T0 n + 9 : ℕ) : ℝ) = (T0 n : ℝ) + 9 := by push_cast; ring
      rw [hcast]
      nlinarith only [hW_hi, ht_pos, hT0R_pos]
    exact hfl.trans hdiv_le

/-- Post-`hTiny` shell-weighted target window: proves
`M' * (T0 + 2) ≤ (∑ i : Fin M', microShell (u i)) + (∑ s ∈ Icc A B, s * E_tgt s) ≤ M' * (T0 + 10)`
using `sum_inv_Icc_le_log` and `log_div_log_two_approx`. -/
private lemma post_tiny_target_window {n t T_min M M' : ℕ} {e₁ e' : ℕ → ℕ}
    {u : Fin M' → ℕ} {T_round2 : Finset ℕ}
    (env : PackGlueEnv n t T_min)
    (hM_def : M = ⌊((20 / Real.log (2 : ℝ)) *
      ∑ p ∈ (Finset.Icc 29 (strictShellCutoff (microShell (Erdos390UpperMid.Y n)))).filter Nat.Prime,
        (e₁ p : ℝ) * Real.log (p : ℝ)) / ((T0 n + 9 : ℕ) : ℝ)⌋₊)
    (hM_lo : (445 / 1000 : ℝ) * (t : ℝ) ≤ (M : ℝ))
    (hT2_sub : T_round2 ⊆ Finset.Ioc n (2 * n))
    (hM_eq : M' + T_round2.card = M)
    (hT2_card : (T_round2.card : ℝ) ≤ (1 / 1000 : ℝ) * (t : ℝ))
    (hu_pos : ∀ i : Fin M', 1 ≤ u i)
    (he'_ub : ∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
      p ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n)) →
      (e' p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2)
    (hprod : (∏ b ∈ T_round2, b) * (∏ i : Fin M', u i) *
      (∏ p ∈ (Finset.Ioc (strictShellCutoff (6 * T0 n / 100 + 1))
        (strictShellCutoff (microShell (Erdos390UpperMid.Y n)))).filter Nat.Prime, p ^ e' p) =
      ∏ p ∈ (Finset.Icc 29 (strictShellCutoff (microShell (Erdos390UpperMid.Y n)))).filter Nat.Prime, p ^ e₁ p) :
    let A := 6 * T0 n / 100 + 1
    let B := microShell (Erdos390UpperMid.Y n) - 1
    let E_tgt : ℕ → ℕ := fun s => ∑ p ∈ microPrimes s, e' p
    ((M' : ℝ) * ((T0 n : ℝ) + 2)) ≤
      ((∑ i : Fin M', microShell (u i) : ℕ) : ℝ) + ((∑ s ∈ Finset.Icc A B, s * E_tgt s : ℕ) : ℝ) ∧
    ((∑ i : Fin M', microShell (u i) : ℕ) : ℝ) + ((∑ s ∈ Finset.Icc A B, s * E_tgt s : ℕ) : ℝ) ≤
      ((M' : ℝ) * ((T0 n : ℝ) + 10)) := by
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set Z_cut := strictShellCutoff A
  set Y_eff := strictShellCutoff s_Y
  set E_tgt : ℕ → ℕ := fun s => ∑ p ∈ microPrimes s, e' p
  set W_tot : ℝ := (20 / Real.log (2 : ℝ)) *
    ∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)
  have hn : 10000 ≤ n := env.hn
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hT0b := T0_real_bounds_glue (show 2 ≤ n by omega)
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  -- Step 1: Take `(20 / log 2) * log` of `hprod`
  have hprodR : (((∏ b ∈ T_round2, b) * (∏ i : Fin M', u i) *
      (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) : ℕ) : ℝ) =
      ((∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e₁ p : ℕ) : ℝ) := by
    exact_mod_cast hprod
  have hlog_eq :
      (20 / Real.log (2 : ℝ)) * (∑ b ∈ T_round2, Real.log (b : ℝ)) +
      (20 / Real.log (2 : ℝ)) * (∑ i : Fin M', Real.log (u i : ℝ)) +
      (20 / Real.log (2 : ℝ)) * (∑ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, (e' p : ℝ) * Real.log (p : ℝ)) =
      W_tot := by
    have hlog := congrArg Real.log hprodR
    have hne1 : ((∏ b ∈ T_round2, b : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun b hb => by have := (Finset.mem_Ioc.mp (hT2_sub hb)).1; omega)
    have hne2 : ((∏ i : Fin M', u i : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => (show 0 < u i by have := hu_pos i; omega).ne')
    have hne3 : ((∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun p hp => by
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        exact pow_ne_zero _ hpr.ne_zero)
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hne1 hne2) hne3,
      Real.log_mul hne1 hne2] at hlog
    rw [Nat.cast_prod, Real.log_prod (fun b hb => Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp (hT2_sub hb)).1; omega)),
      Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (show 0 < u i by have := hu_pos i; omega).ne'),
      Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero),
      Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)] at hlog
    simp only [Nat.cast_pow, Real.log_pow] at hlog
    dsimp only [W_tot]
    rw [← hlog]; ring
  -- Step 2: Bounds on `L_r2 = (20 / log 2) * ∑_{T_round2} log b`
  have hLr2_lo : (T_round2.card : ℝ) * ((T0 n : ℝ) - 1) ≤
      (20 / Real.log (2 : ℝ)) * (∑ b ∈ T_round2, Real.log (b : ℝ)) := by
    rw [Finset.mul_sum]
    calc (T_round2.card : ℝ) * ((T0 n : ℝ) - 1)
        = ∑ _b ∈ T_round2, ((T0 n : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ T_round2, (20 / Real.log (2 : ℝ)) * Real.log (b : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb_gt : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (hT2_sub hb)).1.le
          have hlog_le : Real.log (n : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log hn_pos hb_gt
          have h1' := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 20 / Real.log 2)
          linarith only [h1', hT0b.2, show (20 / Real.log (2 : ℝ)) * Real.log (n : ℝ) =
            20 * Real.log (n : ℝ) / Real.log 2 by ring]
  have hLr2_hi : (20 / Real.log (2 : ℝ)) * (∑ b ∈ T_round2, Real.log (b : ℝ)) ≤
      (T_round2.card : ℝ) * ((T0 n : ℝ) + 20) := by
    rw [Finset.mul_sum]
    calc ∑ b ∈ T_round2, (20 / Real.log (2 : ℝ)) * Real.log (b : ℝ)
        ≤ ∑ _b ∈ T_round2, ((T0 n : ℝ) + 20) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb_le : (b : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (hT2_sub hb)).2
          have hlog_le : Real.log (b : ℝ) ≤ Real.log (2 : ℝ) + Real.log (n : ℝ) := by
            rw [← Real.log_mul (by norm_num) hn_pos.ne']
            exact Real.log_le_log (by exact_mod_cast (show 0 < b by have := (Finset.mem_Ioc.mp (hT2_sub hb)).1; omega)) hb_le
          have h1' := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 20 / Real.log 2)
          have hrew : (20 / Real.log (2 : ℝ)) * (Real.log (2 : ℝ) + Real.log (n : ℝ)) =
              20 + 20 * Real.log (n : ℝ) / Real.log 2 := by field_simp [hlog2_pos.ne']
          linarith only [h1', hrew, hT0b.1]
      _ = (T_round2.card : ℝ) * ((T0 n : ℝ) + 20) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 3: Bounds on `L_u` vs `U_wt'`
  have hLu_bounds :
      ((∑ i : Fin M', microShell (u i) : ℕ) : ℝ) ≤
        (20 / Real.log (2 : ℝ)) * (∑ i : Fin M', Real.log (u i : ℝ)) ∧
      (20 / Real.log (2 : ℝ)) * (∑ i : Fin M', Real.log (u i : ℝ)) ≤
        ((∑ i : Fin M', microShell (u i) : ℕ) : ℝ) + (M' : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ => (log_div_log_two_approx (hu_pos i)).1
    · calc ∑ i : Fin M', (20 / Real.log (2 : ℝ)) * Real.log (u i : ℝ)
          ≤ ∑ i : Fin M', ((microShell (u i) : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ => (log_div_log_two_approx (hu_pos i)).2
        _ = (∑ i : Fin M', (microShell (u i) : ℝ)) + (M' : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const]; simp
  -- Step 4: Bounds on `L_p` vs `W'` and harmonic bound on `∑ E_tgt s`
  have hB_succ : B + 1 = s_Y := by have := env.hsY_lo; omega
  have hbi := primes_Ioc_strictShellCutoff_eq_biUnion (A := A) (B := B) (by omega)
    (by have := env.hsY_lo; omega)
  rw [hB_succ] at hbi
  have hLp_bounds :
      ((∑ s ∈ Finset.Icc A B, s * E_tgt s : ℕ) : ℝ) ≤
        (20 / Real.log (2 : ℝ)) * (∑ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, (e' p : ℝ) * Real.log (p : ℝ)) ∧
      (20 / Real.log (2 : ℝ)) * (∑ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, (e' p : ℝ) * Real.log (p : ℝ)) ≤
        ((∑ s ∈ Finset.Icc A B, s * E_tgt s : ℕ) : ℝ) + ((∑ s ∈ Finset.Icc A B, E_tgt s : ℕ) : ℝ) := by
    rw [hbi, Finset.sum_biUnion (fun s1 _ s2 _ hne => by
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2; exact hne ((mem_microPrimes_iff.mp h1).2.symm.trans (mem_microPrimes_iff.mp h2).2)),
      Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
    constructor
    · refine Finset.sum_le_sum fun s _ => ?_
      rw [Nat.cast_mul, Finset.mul_sum, show (E_tgt s : ℝ) = ∑ p ∈ microPrimes s, (e' p : ℝ) by
        dsimp only [E_tgt]; exact Nat.cast_sum _ _, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
      have h1' := (log_div_log_two_approx hpr.one_lt.le).1; rw [hsh] at h1'
      have he_nn : 0 ≤ (e' p : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1', he_nn]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Nat.cast_mul, Finset.mul_sum, show (E_tgt s : ℝ) = ∑ p ∈ microPrimes s, (e' p : ℝ) by
        dsimp only [E_tgt]; exact Nat.cast_sum _ _, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
      have h2' := (log_div_log_two_approx hpr.one_lt.le).2; rw [hsh] at h2'
      have he_nn : 0 ≤ (e' p : ℝ) := Nat.cast_nonneg _
      nlinarith only [h2', he_nn]
  have hsum_Etgt_le : ((∑ s ∈ Finset.Icc A B, E_tgt s : ℕ) : ℝ) ≤ (252 / 100 : ℝ) * (t : ℝ) := by
    rw [Nat.cast_sum]
    have hpt : ∀ s ∈ Finset.Icc A B, (E_tgt s : ℝ) ≤ (1005 / 1000 : ℝ) * (t : ℝ) * (1 / (s : ℝ)) := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hsA, hsB⟩
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1' : (E_tgt s : ℝ) ≤
          (1001 / 1000 : ℝ) * (t : ℝ) * (∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
            2 * ((microPrimes s).card : ℝ) := by
        dsimp only [E_tgt]; rw [Nat.cast_sum]
        calc ∑ p ∈ microPrimes s, (e' p : ℝ)
            ≤ ∑ p ∈ microPrimes s, ((1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_mem : p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime := by
                rw [hbi]; exact Finset.mem_biUnion.mpr ⟨s, hs, hp⟩
              rcases Finset.mem_filter.mp hp_mem with ⟨hIoc, hpr⟩
              exact he'_ub p hpr (Finset.mem_Ioc.mp hIoc).1 (Finset.mem_Ioc.mp hIoc).2
          _ = (1001 / 1000 : ℝ) * (t : ℝ) * (∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
                2 * ((microPrimes s).card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun p _ => by ring
              · ring
      have hinv_s := (env.hinv s (by omega) (by have := env.hsY_hi; omega)).2
      have hcerr := env.hcard_err s hsA (show s ≤ microShell (Erdos390UpperMid.Y n) from by change s ≤ s_Y; omega)
      have h2' : 2 * ((microPrimes s).card : ℝ) ≤ (1 / 10000 : ℝ) * ((t : ℝ) / (s : ℝ)) := by
        rw [show (1 / 10000 : ℝ) * ((t : ℝ) / (s : ℝ)) = ((1 / 10000 : ℝ) * (t : ℝ)) / (s : ℝ) by ring,
          le_div_iff₀ hs_pos]
        have := (div_le_iff₀ ht_pos).mp hcerr
        linarith only [this]
      have h3' := mul_le_mul_of_nonneg_left hinv_s (by positivity : (0 : ℝ) ≤ (1001 / 1000 : ℝ) * (t : ℝ))
      have hnn : 0 ≤ (t : ℝ) / (s : ℝ) := by positivity
      linarith only [h1', h2', h3', hnn,
        show (1001 / 1000 : ℝ) * (t : ℝ) * ((1003 / 1000 : ℝ) / (s : ℝ)) =
          (1001 * 1003 / 1000000 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring,
        show (1005 / 1000 : ℝ) * (t : ℝ) * (1 / (s : ℝ)) = (1005 / 1000 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring]
    have hharm := sum_inv_Icc_le_log (A := A) (B := B) (by omega) (by have := env.hsY_lo; omega)
    have hlog_le : Real.log (B : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) ≤ 5 / 2 := by
      have hAm1_pos : (0 : ℝ) < ((A - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by have := env.hsY_lo; omega)
      rw [← Real.log_div hB_pos.ne' hAm1_pos.ne', Real.log_le_iff_le_exp (div_pos hB_pos hAm1_pos)]
      have hrat : (B : ℝ) / ((A - 1 : ℕ) : ℝ) ≤ 11 := by
        rw [div_le_iff₀ hAm1_pos]
        have hnat : B ≤ 11 * (A - 1) := by have := env.hsY_hi; omega
        exact_mod_cast hnat
      have hexp : (11 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num) 6
        have hval : ∑ i ∈ Finset.range 6, (5 / 2 : ℝ) ^ i / (i.factorial : ℝ) ≥ 11 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith only [hsum, hval]
      exact hrat.trans hexp
    calc ∑ s ∈ Finset.Icc A B, (E_tgt s : ℝ)
        ≤ ∑ s ∈ Finset.Icc A B, ((1005 / 1000 : ℝ) * (t : ℝ) * (1 / (s : ℝ))) := Finset.sum_le_sum hpt
      _ = (1005 / 1000 : ℝ) * (t : ℝ) * ∑ s ∈ Finset.Icc A B, (1 / (s : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (1005 / 1000 : ℝ) * (t : ℝ) * (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (hharm.trans hlog_le) (by positivity)
      _ ≤ (252 / 100 : ℝ) * (t : ℝ) := by linarith only [ht_pos]
  -- Step 5: Combine with `M = ⌊W_tot / (T0 + 9)⌋₊` and `M' = M - T_round2.card`
  have hM'_ge : (444 / 1000 : ℝ) * (t : ℝ) ≤ (M' : ℝ) := by
    have hcast : (M' : ℝ) + (T_round2.card : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq
    linarith only [hcast, hM_lo, hT2_card]
  have hT09_pos : (0 : ℝ) < ((T0 n + 9 : ℕ) : ℝ) := by positivity
  have hW_ge : (M : ℝ) * ((T0 n : ℝ) + 9) ≤ W_tot := by
    have hfl : (M : ℝ) ≤ W_tot / ((T0 n + 9 : ℕ) : ℝ) := by
      rw [hM_def]
      refine Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)))) hT09_pos.le)
    have h1' := (le_div_iff₀ hT09_pos).mp hfl
    have hcast : ((T0 n + 9 : ℕ) : ℝ) = (T0 n : ℝ) + 9 := by push_cast; ring
    rw [hcast] at h1'; exact h1'
  have hW_le : W_tot ≤ ((M : ℝ) + 1) * ((T0 n : ℝ) + 9) := by
    have hfl : W_tot / ((T0 n + 9 : ℕ) : ℝ) < (M : ℝ) + 1 := by
      rw [hM_def]; exact Nat.lt_floor_add_one _
    have h1' := (div_lt_iff₀ hT09_pos).mp hfl
    have hcast : ((T0 n + 9 : ℕ) : ℝ) = (T0 n : ℝ) + 9 := by push_cast; ring
    rw [hcast] at h1'; exact le_of_lt h1'
  have hT09_le_M' : (T0 n : ℝ) + 9 ≤ (1 / 10 : ℝ) * (M' : ℝ) := by
    have hU := env.hU_thresh_err
    have hT0_pos2 : (0 : ℝ) < (T0 n : ℝ) := hT0R_pos
    have h1' : (T0 n : ℝ) ^ (2 : ℕ) ≤ (1 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
      have hG1 : 1 ≤ 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10 := by omega
      have hnat : (T0 n) ^ 2 ≤ 100 * (4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10) * (T0 n) ^ 2 :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hnatR : ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ((100 * (4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10) * (T0 n) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      exact hnatR.trans hU
    have h2' := (le_div_iff₀ hT0_pos2).mp h1'
    have hT40 : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
    nlinarith only [h2', hT40, hM'_ge, ht_pos]
  have hM_cast : (M : ℝ) = (M' : ℝ) + (T_round2.card : ℝ) := by exact_mod_cast hM_eq.symm
  have hsum_Etgt_M' : ((∑ s ∈ Finset.Icc A B, E_tgt s : ℕ) : ℝ) ≤ (57 / 10 : ℝ) * (M' : ℝ) := by
    nlinarith only [hsum_Etgt_le, hM'_ge]
  constructor
  · nlinarith only [hlog_eq, hW_ge, hLr2_hi, hLu_bounds.2, hLp_bounds.2, hsum_Etgt_M',
      hM_cast, hT2_card, hM'_ge]
  · nlinarith only [hlog_eq, hW_le, hLr2_lo, hLu_bounds.1, hLp_bounds.1,
      hM_cast, hT2_card, hM'_ge, hT09_le_M']

/-! ### Section 7: Post-`TopPeel`/`Tiny` Shell Profile, Continuous Plan, Rounding, Realization, and Main Theorem -/

/-- Step 7.1: Shell profile and pointwise bounds on `e'` after top-shell peeling and `hTiny`. -/
private lemma shell_profile_after_top_and_tiny {n t T_min : ℕ} {e e₁ e' d_P : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hP_spec : ∀ p ∈ Erdos390Stage4TopPeel.topPeelP n,
      p.Prime ∧ 29 ≤ p ∧ n / Erdos390UpperMid.Y n < p ∧ p ≤ Erdos390UpperMid.Y n ∧
      microShell (n / Erdos390UpperMid.Y n) + 3 ≤ microShell p ∧
      microShell p ≤ microShell (n / Erdos390UpperMid.Y n) + 7)
    (he1_def : ∀ p, p.Prime → 29 ≤ p → p ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n)) →
      e₁ p = e p - if p ∈ Erdos390Stage4TopPeel.topPeelP n then d_P p else 0)
    (hdP_bd : ∀ p ∈ Erdos390Stage4TopPeel.topPeelP n, d_P p ≤ e p / 3)
    (he_low29 : ∀ p, p.Prime → 29 ≤ p → p ≤ Erdos390UpperMid.Y n →
      ⌊(1 / 5 : ℝ) * (t : ℝ) / (p : ℝ)⌋₊ ≤ e p)
    (he_band1 : ∀ p, p.Prime → ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ p → p ≤ n / Erdos390UpperMid.Y n →
      (1 - (1053 / 1000 : ℝ) * (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
          ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
      (e p : ℝ) ≤ ((1001 / 1000 : ℝ) - (949 / 1000 : ℝ) *
          (Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)))) *
          ((t : ℝ) / (p : ℝ)) + 2)
    (he_band2 : ∀ p, p.Prime → n / Erdos390UpperMid.Y n < p →
      p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ →
      (37 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
      (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2)
    (he_band3 : ∀ p, p.Prime →
      ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Erdos390UpperMid.Y n : ℝ))⌋₊ < p → p ≤ Erdos390UpperMid.Y n →
      (974 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) ∧
      (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2)
    (he'_le : ∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
      p ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n)) → e' p ≤ e₁ p)
    (he'_eq : ∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
      p ≤ 2 * (n / Erdos390UpperMid.Y n) → e' p = e₁ p)
    (he'_sub : ∀ p, p.Prime → 2 * (n / Erdos390UpperMid.Y n) < p →
      p ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n)) →
      ((e₁ p - e' p : ℕ) : ℝ) ≤ (2 / 1000 : ℝ) * (t : ℝ) / (p : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let Z_cut := strictShellCutoff A
    let Y_eff := strictShellCutoff (microShell Y)
    let E_tgt : ℕ → ℕ := fun s => ∑ p ∈ microPrimes s, e' p
    let R₀ : ℕ → ℝ := fun s => (E_tgt s : ℝ) / (t : ℝ)
    (∀ s, A ≤ s → s < k_split →
      let b : ℝ := (s : ℝ) / (T0 n : ℝ)
      |(s : ℝ) * R₀ s - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (5 / 1000 : ℝ)) ∧
    (∀ s, k_split ≤ s → s ≤ k_split + 7 →
      (245 / 1000 : ℝ) ≤ (s : ℝ) * R₀ s ∧ (s : ℝ) * R₀ s ≤ (1006 / 1000 : ℝ)) ∧
    (∀ s, k_split + 7 < s → s ≤ B →
      |(s : ℝ) * R₀ s - (9875 / 10000 : ℝ)| ≤ (19 / 1000 : ℝ)) ∧
    (∀ p, p.Prime → Z_cut < p → p ≤ Y_eff →
      (e' p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 ∧
      (e' p : ℝ) ≤ 2 * ((t : ℝ) / (p : ℝ))) ∧
    (∀ s ∈ Finset.Icc A B, (1 / 5 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (E_tgt s : ℝ)) ∧
    (∀ s ∈ Finset.Icc A (k_split + 7), ∀ p ∈ microPrimes s, 1 ≤ e' p) := by
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set Z_cut := strictShellCutoff A
  set Y_eff := strictShellCutoff s_Y
  set E_tgt : ℕ → ℕ := fun s => ∑ p ∈ microPrimes s, e' p
  set R₀ : ℕ → ℝ := fun s => (E_tgt s : ℝ) / (t : ℝ)
  have hn : 10000 ≤ n := env.hn
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  have hY_pos : 1 ≤ Y := by
    have := env.hsY_lo
    by_contra h0; push Not at h0
    have hY0 : Y = 0 := Nat.lt_one_iff.mp h0
    have hs0 : s_Y = 0 := by dsimp only [s_Y]; rw [hY0]; simp [microShell, Erdos390Stage4Base.logShell]
    omega
  have hnY_pos : 1 ≤ n / Y := by
    by_contra h0; push Not at h0
    have h0' : n / Y = 0 := Nat.lt_one_iff.mp h0
    have hk0 : k_split = 0 := by dsimp only [k_split]; rw [h0']; simp [microShell, Erdos390Stage4Base.logShell]
    omega
  -- Helper: any `p ∈ microPrimes s` with `A ≤ s ≤ B` satisfies `Z_cut < p ≤ Y_eff ≤ Y` and `29 ≤ p`
  have hmem_range : ∀ s, A ≤ s → s ≤ B → ∀ p ∈ microPrimes s,
      p.Prime ∧ Z_cut < p ∧ p ≤ Y_eff ∧ p ≤ Y ∧ ⌊(n : ℝ) ^ (4 / 1000 : ℝ)⌋₊ ≤ p ∧ 29 ≤ p := by
    intro s hsA hsB p hp
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    have hp_gtZ : Z_cut < p := by
      by_contra hle; push Not at hle
      have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle
      omega
    have hp_leYeff : p ≤ Y_eff := (strictShellCutoff_iff_lt hpr.one_lt.le).mpr (by omega)
    have hp_leY : p ≤ Y := hp_leYeff.trans env.hYeff_hi
    have ⟨hp4, hp29⟩ := env.hZ_ge_band1 p hpr hp_gtZ
    exact ⟨hpr, hp_gtZ, hp_leYeff, hp_leY, hp4, hp29⟩
  -- Helper: any `p ∈ microPrimes s` with `s ≤ k_split + 7` satisfies `p ≤ 2 * (n / Y)`
  have hle_2div : ∀ s, s ≤ k_split + 7 → ∀ p ∈ microPrimes s, p ≤ 2 * (n / Y) := by
    intro s hs p hp
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    have h1' := (microShell_real_bounds hpr.one_lt.le hsh).2
    have h2' : (2 : ℝ) ^ (((s : ℝ) + 1) / 20) ≤ (2 : ℝ) ^ (((k_split : ℝ) + 8) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (s : ℝ) ≤ (k_split : ℝ) + 7 := by exact_mod_cast hs
        linarith)
    have h3' : (2 : ℝ) ^ (((k_split : ℝ) + 8) / 20) =
        (2 : ℝ) ^ ((k_split : ℝ) / 20) * (2 : ℝ) ^ ((8 : ℝ) / 20) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h4' : (2 : ℝ) ^ ((k_split : ℝ) / 20) ≤ ((n / Y : ℕ) : ℝ) :=
      (microShell_real_bounds hnY_pos rfl).1
    have h5' : (2 : ℝ) ^ ((8 : ℝ) / 20) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (8 : ℝ) / 20 ≤ 1)
    have hlt : (p : ℝ) < ((2 * (n / Y) : ℕ) : ℝ) := by
      push_cast; nlinarith only [h1', h2', h3', h4', h5', show 0 ≤ (2 : ℝ) ^ ((k_split : ℝ) / 20) by positivity]
    exact le_of_lt (by exact_mod_cast hlt)
  -- Helper: pointwise upper bound `e p ≤ (1001/1000) * (t/p) + 2` for `Z_cut < p ≤ Y_eff`
  have he_ub_all : ∀ p, p.Prime → Z_cut < p → p ≤ Y_eff →
      (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
    intro p hpr hpZ hpYeff
    have ⟨hp4, _⟩ := env.hZ_ge_band1 p hpr hpZ
    have hpY : p ≤ Y := hpYeff.trans env.hYeff_hi
    by_cases h1 : p ≤ n / Y
    · have hbd := (he_band1 p hpr hp4 h1).2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hp_lt_n : (p : ℝ) < (n : ℝ) := by
        have : p ≤ Y := hpY
        have hYlt : (Y : ℝ) < (n : ℝ) := by
          have h1' : (Y : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) := Nat.floor_le (by positivity)
          have h2' : (n : ℝ) ^ (13 / 20 : ℝ) < (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
          rw [Real.rpow_one] at h2'; exact lt_of_le_of_lt h1' h2'
        exact lt_of_le_of_lt (Nat.cast_le.mpr this) hYlt
      have hden_pos : 0 < Real.log (n : ℝ) - Real.log (p : ℝ) :=
        sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr hpr.pos) hp_lt_n)
      have hrat_nn : 0 ≤ Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) :=
        div_nonneg hlogp_nn hden_pos.le
      have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
      nlinarith only [hbd, hrat_nn, htp_nn]
    · push Not at h1
      by_cases h2 : p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊
      · exact (he_band2 p hpr h1 h2).2
      · push Not at h2
        exact (he_band3 p hpr h2 hpY).2
  -- Band 1
  have hB1 : ∀ s, A ≤ s → s < k_split →
      let b : ℝ := (s : ℝ) / (T0 n : ℝ)
      |(s : ℝ) * R₀ s - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (5 / 1000 : ℝ) := by
    intro s hsA hsk
    have hEq : E_tgt s = ∑ p ∈ microPrimes s, e p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have ⟨hpr, hpZ, hpYeff, _, _, hp29⟩ := hmem_range s hsA (by omega) p hp
      have hp2d := hle_2div s (by omega) p hp
      have hnotP : p ∉ Erdos390Stage4TopPeel.topPeelP n := by
        intro hP
        have hsh := (mem_microPrimes_iff.mp hp).2
        have hPlo := (hP_spec p hP).2.2.2.2.1
        omega
      rw [he'_eq p hpr hpZ hp2d, he1_def p hpr hp29 hpYeff, ite_eq_right hnotP, Nat.sub_zero]
    have hZ4 : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ Z_cut := by
      have h1' : ⌊(n : ℝ) ^ ((4 : ℝ) / 1000)⌋₊ ≤ ⌊(n : ℝ) ^ (6 / 100 : ℝ)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      exact h1'.trans env.hZ_lo
    have hR0_eq : R₀ s = (∑ p ∈ microPrimes s, (e p : ℝ)) / (t : ℝ) := by
      dsimp only [R₀]; rw [hEq, Nat.cast_sum]
    rw [hR0_eq]
    exact band1_reagg_five_thousandths (show 1000 ≤ n by omega) hT0_big hk_hi hZ4 (by omega) hsk
      (env.hinv s (by omega) (by omega)) ht_pos
      (env.hcard_err s hsA (show s ≤ microShell (Erdos390UpperMid.Y n) from by change s ≤ s_Y; omega))
      rfl he_band1
  -- Band 2
  have hB2 : ∀ s, k_split ≤ s → s ≤ k_split + 7 →
      (245 / 1000 : ℝ) ≤ (s : ℝ) * R₀ s ∧ (s : ℝ) * R₀ s ≤ (1006 / 1000 : ℝ) := by
    intro s hslo hshi
    have hsA : A ≤ s := by omega
    have hsB : s ≤ B := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT0b := T0_real_bounds_glue (show 2 ≤ n by omega)
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogn_lo : (((T0 n : ℝ) - 1) / 20) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := (le_div_iff₀ hlog2_pos).mp (show (T0 n : ℝ) - 1 ≤ 20 * Real.log (n : ℝ) / Real.log 2 by linarith only [hT0b.2])
      linarith only [this]
    have hpt : ∀ p ∈ microPrimes s,
        (74 / 300 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e' p : ℝ) ∧
        (e' p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
      intro p hp
      have ⟨hpr, hpZ, hpYeff, hpY, hp4, hp29⟩ := hmem_range s hsA hsB p hp
      have hp2d := hle_2div s hshi p hp
      have he'_is : e' p = e₁ p := he'_eq p hpr hpZ hp2d
      have he_lo37 : (37 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) := by
        by_cases h1 : p ≤ n / Y
        · have hbd := (he_band1 p hpr hp4 h1).1
          have hsh := (mem_microPrimes_iff.mp hp).2
          have hlp_hi := (log_div_log_two_approx hpr.one_lt.le).2
          rw [hsh] at hlp_hi
          have hlogp_hi : Real.log (p : ℝ) ≤ (((s : ℝ) + 1) / 20) * Real.log 2 := by
            have hrew : (20 / Real.log 2) * Real.log (p : ℝ) = Real.log (p : ℝ) / (Real.log 2 / 20) := by
              field_simp [hlog2_pos.ne']
            rw [hrew, div_le_iff₀ (by positivity)] at hlp_hi
            linarith only [hlp_hi]
          have hs_le37 : (s : ℝ) + 1 ≤ (36 / 100 : ℝ) * ((T0 n : ℝ) - 1) := by
            have hnat : 100 * (s + 1) ≤ 36 * (T0 n - 1) := by omega
            have hR : (100 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ 36 * ((T0 n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_sub (by omega)] at hR; push_cast at hR; linarith only [hR]
          have hlogp_le : Real.log (p : ℝ) ≤ (36 / 100 : ℝ) * Real.log (n : ℝ) := by
            have h1' : (((s : ℝ) + 1) / 20) * Real.log 2 ≤ (36 / 100 : ℝ) * ((((T0 n : ℝ) - 1) / 20) * Real.log 2) := by
              nlinarith only [hs_le37, hlog2_pos]
            nlinarith only [hlogp_hi, h1', hlogn_lo]
          have hden_ge : (64 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (p : ℝ) := by
            linarith only [hlogp_le]
          have hrat_le : Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) ≤ (36 / 64 : ℝ) := by
            rw [div_le_iff₀ (by linarith only [hden_ge, hlog_pos])]
            nlinarith only [hlogp_le, hden_ge, hlog_pos]
          have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
          nlinarith only [hbd, hrat_le, htp_nn]
        · push Not at h1
          by_cases h2 : p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊
          · exact (he_band2 p hpr h1 h2).1
          · push Not at h2
            have hbd := (he_band3 p hpr h2 hpY).1
            have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
            linarith only [hbd, htp_nn]
      constructor
      · rw [he'_is, he1_def p hpr hp29 hpYeff]
        by_cases hP : p ∈ Erdos390Stage4TopPeel.topPeelP n
        · rw [ite_eq_left hP]
          have hd := hdP_bd p hP
          have hnat : 2 * e p ≤ 3 * (e p - d_P p) := by omega
          have hR : 2 * (e p : ℝ) ≤ 3 * ((e p - d_P p : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hR, he_lo37]
        · rw [ite_eq_right hP, Nat.sub_zero]
          have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
          linarith only [he_lo37, htp_nn]
      · have hle : (e' p : ℝ) ≤ (e p : ℝ) := by
          have : e' p ≤ e p := by
            rw [he'_is, he1_def p hpr hp29 hpYeff]; exact Nat.sub_le _ _
          exact_mod_cast this
        exact hle.trans (he_ub_all p hpr hpZ hpYeff)
    have hinv_s := env.hinv s (by omega) (by omega)
    have hcerr := env.hcard_err s hsA (show s ≤ microShell (Erdos390UpperMid.Y n) from by change s ≤ s_Y; omega)
    have hs_inv_lo : (997 / 1000 : ℝ) ≤ (s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hinv_s.1 hs_pos.le
      rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
    have hs_inv_hi : (s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinv_s.2 hs_pos.le
      rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
    have hsum_inv : ∑ p ∈ microPrimes s, ((t : ℝ) / (p : ℝ)) =
        (t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    constructor
    · have hsum_lo : (74 / 300 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
          2 * ((microPrimes s).card : ℝ) ≤ (E_tgt s : ℝ) := by
        dsimp only [E_tgt]; rw [Nat.cast_sum]
        calc (74 / 300 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) - 2 * ((microPrimes s).card : ℝ)
            = ∑ p ∈ microPrimes s, ((74 / 300 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
          _ ≤ ∑ p ∈ microPrimes s, (e' p : ℝ) := Finset.sum_le_sum fun p hp => (hpt p hp).1
      have h1' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_lo ht_pos.le) hs_pos.le
      have hrew : (s : ℝ) * (((74 / 300 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
          2 * ((microPrimes s).card : ℝ)) / (t : ℝ)) =
          (74 / 300 : ℝ) * ((s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
          (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
      dsimp only [R₀]; nlinarith only [h1', hrew, hs_inv_lo, hcerr]
    · have hsum_hi : (E_tgt s : ℝ) ≤
          (1001 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) + 2 * ((microPrimes s).card : ℝ) := by
        dsimp only [E_tgt]; rw [Nat.cast_sum]
        calc ∑ p ∈ microPrimes s, (e' p : ℝ)
            ≤ ∑ p ∈ microPrimes s, ((1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2) :=
              Finset.sum_le_sum fun p hp => (hpt p hp).2
          _ = (1001 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) + 2 * ((microPrimes s).card : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
      have h1' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_hi ht_pos.le) hs_pos.le
      have hrew : (s : ℝ) * (((1001 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
          2 * ((microPrimes s).card : ℝ)) / (t : ℝ)) =
          (1001 / 1000 : ℝ) * ((s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
          (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
      dsimp only [R₀]; nlinarith only [h1', hrew, hs_inv_hi, hcerr]
  -- Band 3
  have hB3 : ∀ s, k_split + 7 < s → s ≤ B →
      |(s : ℝ) * R₀ s - (9875 / 10000 : ℝ)| ≤ (19 / 1000 : ℝ) := by
    intro s hslo hshi
    have hsA : A ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpt : ∀ p ∈ microPrimes s,
        (972 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e' p : ℝ) ∧
        (e' p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
      intro p hp
      have ⟨hpr, hpZ, hpYeff, hpY, _, hp29⟩ := hmem_range s hsA hshi p hp
      have hsh := (mem_microPrimes_iff.mp hp).2
      have hnotP : p ∉ Erdos390Stage4TopPeel.topPeelP n := by
        intro hP; have := (hP_spec p hP).2.2.2.2.2; omega
      have he1_eq : e₁ p = e p := by rw [he1_def p hpr hp29 hpYeff, ite_eq_right hnotP, Nat.sub_zero]
      have hgtB2 : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < p :=
        microShell_lt_imp_lt (by have := env.hB2_sh; dsimp only [Y, k_split] at *; omega)
      have ⟨hlo, hhi⟩ := he_band3 p hpr hgtB2 hpY
      constructor
      · by_cases h2d : p ≤ 2 * (n / Y)
        · rw [he'_eq p hpr hpZ h2d, he1_eq]
          have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
          linarith only [hlo, htp_nn]
        · push Not at h2d
          have hsub := he'_sub p hpr h2d hpYeff
          have hle := he'_le p hpr hpZ hpYeff
          have hcast : ((e₁ p - e' p : ℕ) : ℝ) = (e p : ℝ) - (e' p : ℝ) := by
            rw [Nat.cast_sub hle, he1_eq]
          rw [hcast] at hsub
          have hrew : (2 / 1000 : ℝ) * (t : ℝ) / (p : ℝ) = (2 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) := by ring
          linarith only [hlo, hsub, hrew]
      · have hle : (e' p : ℝ) ≤ (e p : ℝ) := by
          have := he'_le p hpr hpZ hpYeff; rw [he1_eq] at this; exact_mod_cast this
        exact hle.trans hhi
    have hinv_s := env.hinv s (by omega) (by omega)
    have hcerr := env.hcard_err s hsA (show s ≤ microShell (Erdos390UpperMid.Y n) from by change s ≤ s_Y; omega)
    have hs_inv_lo : (997 / 1000 : ℝ) ≤ (s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hinv_s.1 hs_pos.le
      rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
    have hs_inv_hi : (s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) ≤ (1003 / 1000 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinv_s.2 hs_pos.le
      rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
    have hsum_inv : ∑ p ∈ microPrimes s, ((t : ℝ) / (p : ℝ)) =
        (t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    have hsum_lo : (972 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
        2 * ((microPrimes s).card : ℝ) ≤ (E_tgt s : ℝ) := by
      dsimp only [E_tgt]; rw [Nat.cast_sum]
      calc (972 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) - 2 * ((microPrimes s).card : ℝ)
          = ∑ p ∈ microPrimes s, ((972 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
        _ ≤ ∑ p ∈ microPrimes s, (e' p : ℝ) := Finset.sum_le_sum fun p hp => (hpt p hp).1
    have hsum_hi : (E_tgt s : ℝ) ≤
        (1001 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) + 2 * ((microPrimes s).card : ℝ) := by
      dsimp only [E_tgt]; rw [Nat.cast_sum]
      calc ∑ p ∈ microPrimes s, (e' p : ℝ)
          ≤ ∑ p ∈ microPrimes s, ((1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2) :=
            Finset.sum_le_sum fun p hp => (hpt p hp).2
        _ = (1001 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) + 2 * ((microPrimes s).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
    have h1' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_lo ht_pos.le) hs_pos.le
    have h2' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_hi ht_pos.le) hs_pos.le
    have hrew1 : (s : ℝ) * (((972 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
        2 * ((microPrimes s).card : ℝ)) / (t : ℝ)) =
        (972 / 1000 : ℝ) * ((s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) -
        (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
    have hrew2 : (s : ℝ) * (((1001 / 1000 : ℝ) * ((t : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
        2 * ((microPrimes s).card : ℝ)) / (t : ℝ)) =
        (1001 / 1000 : ℝ) * ((s : ℝ) * ∑ p ∈ microPrimes s, (1 / (p : ℝ))) +
        (s : ℝ) * (2 * ((microPrimes s).card : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
    rw [abs_le]; dsimp only [R₀]
    constructor <;> nlinarith only [h1', h2', hrew1, hrew2, hs_inv_lo, hs_inv_hi, hcerr]
  refine ⟨hB1, hB2, hB3, ?_, ?_, ?_⟩
  · -- Pointwise `e' p` upper bounds
    intro p hpr hpZ hpYeff
    have ⟨_, hp29⟩ := env.hZ_ge_band1 p hpr hpZ
    have hle : (e' p : ℝ) ≤ (e p : ℝ) := by
      have h1' := he'_le p hpr hpZ hpYeff
      have h2' : e₁ p ≤ e p := by rw [he1_def p hpr hp29 hpYeff]; exact Nat.sub_le _ _
      exact_mod_cast h1'.trans h2'
    have h1' := hle.trans (he_ub_all p hpr hpZ hpYeff)
    have htp_ge50 : (50 : ℝ) ≤ (t : ℝ) / (p : ℝ) := by
      have hpY : (p : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr (hpYeff.trans env.hYeff_hi)
      have hdiv : (t : ℝ) / (Y : ℝ) ≤ (t : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_left ht_pos.le (Nat.cast_pos.mpr hpr.pos) hpY
      have h50 : (50 : ℝ) ≤ (t : ℝ) / (Y : ℝ) := by
        have := env.he_pos_Y
        linarith only [this, show (1 / 5 : ℝ) * (t : ℝ) / (Y : ℝ) = (1 / 5 : ℝ) * ((t : ℝ) / (Y : ℝ)) by ring]
      exact h50.trans hdiv
    exact ⟨h1', by linarith only [h1', htp_ge50]⟩
  · -- `E_tgt s ≥ (1/5) * t / s`
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hsA, hsB⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsR0 : (1 / 5 : ℝ) ≤ (s : ℝ) * R₀ s := by
      by_cases h1 : s < k_split
      · have hbd := (abs_le.mp (hB1 s hsA h1)).1
        set b : ℝ := (s : ℝ) / (T0 n : ℝ)
        have hb_le : b ≤ 36 / 100 := by
          dsimp only [b]; rw [div_le_iff₀ hT0R_pos]
          have hnat : 100 * s ≤ 36 * T0 n := by omega
          have hR : (100 : ℝ) * (s : ℝ) ≤ 36 * (T0 n : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have h1b_pos : 0 < 1 - b := by linarith only [hb_le]
        have hx_le : b / (1 - b) ≤ 6 / 10 := by rw [div_le_iff₀ h1b_pos]; linarith only [hb_le]
        linarith only [hbd, hx_le]
      · push Not at h1
        by_cases h2 : s ≤ k_split + 7
        · linarith only [(hB2 s h1 h2).1]
        · push Not at h2
          linarith only [(abs_le.mp (hB3 s h2 hsB)).1]
    have hmul := mul_le_mul_of_nonneg_right hsR0 ht_pos.le
    dsimp only [R₀] at hmul
    have hrew : (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) * (t : ℝ) = (s : ℝ) * (E_tgt s : ℝ) := by
      field_simp [ht_pos.ne']
    rw [hrew] at hmul
    rw [div_le_iff₀ hs_pos]
    linarith only [hmul]
  · -- `1 ≤ e' p` on `S_lo`
    intro s hs p hp
    rcases Finset.mem_Icc.mp hs with ⟨hsA, hsHi⟩
    have ⟨hpr, hpZ, hpYeff, hpY, _, hp29⟩ := hmem_range s hsA (by omega) p hp
    have hp2d := hle_2div s hsHi p hp
    rw [he'_eq p hpr hpZ hp2d, he1_def p hpr hp29 hpYeff]
    have he_ge10 : 10 ≤ e p := by
      have h1' := he_low29 p hpr hp29 hpY
      have hpY_R : (p : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hpY
      have h10 : (10 : ℝ) ≤ (1 / 5 : ℝ) * (t : ℝ) / (p : ℝ) :=
        env.he_pos_Y.trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hpr.pos) hpY_R)
      exact (Nat.le_floor h10).trans h1'
    by_cases hP : p ∈ Erdos390Stage4TopPeel.topPeelP n
    · rw [ite_eq_left hP]; have := hdP_bd p hP; omega
    · rw [ite_eq_right hP]; omega

/-- Step 7.2: Universal cardinality bound on valid `TupleSpec` finsets (`≤ 4 * (T0 + 1)^6`). -/
private lemma card_valid_tupleSpecs_le {T0 : ℕ} {Γ : Finset TupleSpec}
    (hΓ : ∀ τ ∈ Γ, τ.uShell ≤ T0 ∧ τ.finShell ≤ T0 ∧
      1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ 4 ∧
      ∀ s ∈ τ.midShells, s ≤ T0) :
    Γ.card ≤ 4 * (T0 + 1) ^ 6 := by
  let S := Finset.Iic T0
  let L := Finset.Icc 1 4
  let target := (((((S ×ˢ S) ×ˢ L) ×ˢ S) ×ˢ S) ×ˢ S) ×ˢ S
  let f : TupleSpec → (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ := fun τ =>
    ((((((τ.uShell, τ.finShell), τ.midShells.length),
      τ.midShells.getD 0 0), τ.midShells.getD 1 0), τ.midShells.getD 2 0), τ.midShells.getD 3 0)
  have hgetD : ∀ (l : List ℕ) (i : ℕ), (∀ s ∈ l, s ≤ T0) → l.getD i 0 ≤ T0 := by
    intro l i hl
    rw [List.getD_eq_getElem?_getD]
    cases h : l[i]? with
    | none => simp
    | some v => exact hl v (List.mem_of_getElem? h)
  have hmaps : Set.MapsTo f (↑Γ) (↑target) := by
    intro τ hτ
    rcases hΓ τ hτ with ⟨hu, hf, hlen1, hlen4, hmid⟩
    simp only [Finset.mem_coe, target, Finset.mem_product, S, L, Finset.mem_Iic, Finset.mem_Icc, f]
    exact ⟨⟨⟨⟨⟨⟨hu, hf⟩, ⟨hlen1, hlen4⟩⟩, hgetD _ 0 hmid⟩, hgetD _ 1 hmid⟩, hgetD _ 2 hmid⟩, hgetD _ 3 hmid⟩
  have hinj : Set.InjOn f (↑Γ) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hEq
    rcases hΓ τ₁ hτ₁ with ⟨_, _, _, hlen₁, _⟩
    rcases hΓ τ₂ hτ₂ with ⟨_, _, _, hlen₂, _⟩
    have h1 : τ₁.uShell = τ₂.uShell := congrArg (fun x => x.1.1.1.1.1.1) hEq
    have h2 : τ₁.finShell = τ₂.finShell := congrArg (fun x => x.1.1.1.1.1.2) hEq
    have hlen : τ₁.midShells.length = τ₂.midShells.length := congrArg (fun x => x.1.1.1.1.2) hEq
    have hg0 : τ₁.midShells.getD 0 0 = τ₂.midShells.getD 0 0 := congrArg (fun x => x.1.1.1.2) hEq
    have hg1 : τ₁.midShells.getD 1 0 = τ₂.midShells.getD 1 0 := congrArg (fun x => x.1.1.2) hEq
    have hg2 : τ₁.midShells.getD 2 0 = τ₂.midShells.getD 2 0 := congrArg (fun x => x.1.2) hEq
    have hg3 : τ₁.midShells.getD 3 0 = τ₂.midShells.getD 3 0 := congrArg (fun x => x.2) hEq
    have hmid_eq : τ₁.midShells = τ₂.midShells := by
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hi4 : i < 4 := lt_of_lt_of_le hi₁ hlen₁
      have heq_getD : τ₁.midShells.getD i 0 = τ₂.midShells.getD i 0 := by
        interval_cases i <;> assumption
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at heq_getD
      simpa using heq_getD
    cases τ₁; cases τ₂; simp_all
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  have hcard : target.card = 4 * (T0 + 1) ^ 6 := by
    simp only [target, Finset.card_product, S, L, Nat.card_Iic, Nat.card_Icc]
    ring
  omega

/-- Helper: exact shell-weighted sum of a `Stage4ShellsProp` tuple decomposition `Ω, W`. -/
private lemma shells_total_mass {A B T : ℕ} {R : ℕ → ℝ}
    {Ω : Finset (List ℕ × ℕ)} {W : (List ℕ × ℕ) → ℝ}
    (hT_pos : 0 < T)
    (hΩ : ∀ t' ∈ Ω, (∀ s ∈ t'.1, A ≤ s ∧ s < t'.2) ∧ A ≤ t'.2 ∧ t'.2 ≤ B ∧ t'.1.sum + t'.2 = T)
    (hbal : ∀ k ∈ Finset.Icc A B,
      (∑ t' ∈ Ω, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W t') = R k) :
    ∑ t' ∈ Ω, W t' = (∑ k ∈ Finset.Icc A B, (k : ℝ) * R k) / (T : ℝ) := by
  have hTR_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  rw [eq_div_iff hTR_pos.ne']
  have hsum_k : ∀ t' ∈ Ω,
      ∑ k ∈ Finset.Icc A B, (k : ℝ) * ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) = (T : ℝ) := by
    intro t' ht'
    rcases hΩ t' ht' with ⟨hmid, hfinA, hfinB, hsum⟩
    have hnat : ∑ k ∈ Finset.Icc A B, k * (t'.1.count k + if t'.2 = k then 1 else 0) = T := by
      simp only [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.Icc A B, k * t'.1.count k = t'.1.sum := by
        have hlist : ∀ l : List ℕ, (∀ s ∈ l, s ∈ Finset.Icc A B) →
            ∑ k ∈ Finset.Icc A B, k * l.count k = l.sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a tl ih =>
            intro hmem
            have ha : a ∈ Finset.Icc A B := hmem a (by simp)
            have htl : ∀ s ∈ tl, s ∈ Finset.Icc A B := fun s hs => hmem s (by simp [hs])
            have hpt : ∀ k ∈ Finset.Icc A B,
                k * (a :: tl).count k = (if k = a then a else 0) + k * tl.count k := by
              intro k _
              rw [List.count_cons]; simp only [beq_iff_eq]
              by_cases h : k = a
              · subst h; simp; ring
              · simp [h, Ne.symm h]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha,
              ih htl, List.sum_cons]
        exact hlist t'.1 (fun s hs => Finset.mem_Icc.mpr ⟨(hmid s hs).1, le_trans (le_of_lt (hmid s hs).2) hfinB⟩)
      have h2 : ∑ k ∈ Finset.Icc A B, k * (if t'.2 = k then 1 else 0) = t'.2 := by
        have hpt : ∀ k ∈ Finset.Icc A B, k * (if t'.2 = k then 1 else 0) = if k = t'.2 then t'.2 else 0 := by
          intro k _; by_cases h : k = t'.2 <;> simp [h, eq_comm]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨hfinA, hfinB⟩)]
      omega
    exact_mod_cast hnat
  calc (∑ t' ∈ Ω, W t') * (T : ℝ)
      = ∑ t' ∈ Ω, W t' * (T : ℝ) := by rw [Finset.sum_mul]
    _ = ∑ t' ∈ Ω, W t' * (∑ k ∈ Finset.Icc A B, (k : ℝ) * ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun t' ht' => by rw [hsum_k t' ht']
    _ = ∑ t' ∈ Ω, ∑ k ∈ Finset.Icc A B,
          (k : ℝ) * (((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W t') := by
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.Icc A B, (k : ℝ) *
          (∑ t' ∈ Ω, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W t') := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc A B, (k : ℝ) * R k :=
        Finset.sum_congr rfl fun k hk => by rw [hbal k hk]

/-- Shell-sum conservation for any weighted `TupleSpec` family `F` with constant total shell-sum `T`. -/
private lemma tuple_shell_sum_conservation {A B T : ℕ} {F : Finset TupleSpec} {g : TupleSpec → ℝ}
    (hF : ∀ τ ∈ F, (∀ s ∈ τ.midShells, s ∈ Finset.Icc A B) ∧ τ.finShell ∈ Finset.Icc A B ∧
      τ.uShell + τ.midShells.sum + τ.finShell = T) :
    (∑ τ ∈ F, (τ.uShell : ℝ) * g τ) +
      (∑ k ∈ Finset.Icc A B, (k : ℝ) * (∑ τ ∈ F, (tupleCoeff τ k : ℝ) * g τ)) =
      (T : ℝ) * (∑ τ ∈ F, g τ) := by
  have hsum_k : ∀ τ ∈ F,
      (τ.uShell : ℝ) + ∑ k ∈ Finset.Icc A B, (k : ℝ) * (tupleCoeff τ k : ℝ) = (T : ℝ) := by
    intro τ hτ
    rcases hF τ hτ with ⟨hmid, hfin, hsum⟩
    have hnat : τ.uShell + ∑ k ∈ Finset.Icc A B, k * tupleCoeff τ k = T := by
      have h1 : ∑ k ∈ Finset.Icc A B, k * τ.midShells.count k = τ.midShells.sum := by
        have hlist : ∀ l : List ℕ, (∀ s ∈ l, s ∈ Finset.Icc A B) →
            ∑ k ∈ Finset.Icc A B, k * l.count k = l.sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a tl ih =>
            intro hmem
            have ha : a ∈ Finset.Icc A B := hmem a (by simp)
            have htl : ∀ s ∈ tl, s ∈ Finset.Icc A B := fun s hs => hmem s (by simp [hs])
            have hpt : ∀ k ∈ Finset.Icc A B,
                k * (a :: tl).count k = (if k = a then a else 0) + k * tl.count k := by
              intro k _
              rw [List.count_cons]; simp only [beq_iff_eq]
              by_cases h : k = a
              · subst h; simp; ring
              · simp [h, Ne.symm h]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha,
              ih htl, List.sum_cons]
        exact hlist τ.midShells hmid
      have h2 : ∑ k ∈ Finset.Icc A B, k * (if τ.finShell = k then 1 else 0) = τ.finShell := by
        have hpt : ∀ k ∈ Finset.Icc A B,
            k * (if τ.finShell = k then 1 else 0) = if k = τ.finShell then τ.finShell else 0 := by
          intro k _; by_cases h : k = τ.finShell <;> simp [h, eq_comm]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq', ite_eq_left hfin]
      have hcoeff : ∑ k ∈ Finset.Icc A B, k * tupleCoeff τ k =
          (∑ k ∈ Finset.Icc A B, k * τ.midShells.count k) +
          (∑ k ∈ Finset.Icc A B, k * (if τ.finShell = k then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [tupleCoeff]; ring
      omega
    exact_mod_cast hnat
  have hswap : ∑ k ∈ Finset.Icc A B, (k : ℝ) * (∑ τ ∈ F, (tupleCoeff τ k : ℝ) * g τ) =
      ∑ τ ∈ F, (∑ k ∈ Finset.Icc A B, (k : ℝ) * (tupleCoeff τ k : ℝ)) * g τ := by
    calc ∑ k ∈ Finset.Icc A B, (k : ℝ) * (∑ τ ∈ F, (tupleCoeff τ k : ℝ) * g τ)
        = ∑ k ∈ Finset.Icc A B, ∑ τ ∈ F, ((k : ℝ) * (tupleCoeff τ k : ℝ)) * g τ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ τ ∈ F, ∑ k ∈ Finset.Icc A B, ((k : ℝ) * (tupleCoeff τ k : ℝ)) * g τ := Finset.sum_comm
      _ = ∑ τ ∈ F, (∑ k ∈ Finset.Icc A B, (k : ℝ) * (tupleCoeff τ k : ℝ)) * g τ := by
          refine Finset.sum_congr rfl fun τ _ => by rw [← Finset.sum_mul]
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have h := hsum_k τ hτ
  rw [← add_mul, h]

/-- Step 7.3a1: Construct the bootstrap family `bootTuples, w_boot` (scaled by `1 / (10000 * T0)`). -/
private lemma build_boot_family {n t T_min M' : ℕ} {U_cnt E_tgt : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hM'_lo : (444 / 1000 : ℝ) * (t : ℝ) ≤ (M' : ℝ))
    (hM'_hi : (M' : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ))
    (uShells : Finset ℕ) (huShells_sub : uShells ⊆ Finset.Iic (T0 n / 4))
    (hU_sum : ∑ s0 ∈ uShells, U_cnt s0 = M')
    (s0_star : ℕ) (hs0_star : s0_star ∈ uShells)
    (hs0_max : ∀ s0 ∈ uShells, U_cnt s0 ≤ U_cnt s0_star)
    (hE_lo : ∀ s ∈ Finset.Icc (microShell (n / Erdos390UpperMid.Y n)) (52 * T0 n / 100),
      (245 / 1000 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (E_tgt s : ℝ))
    (hE_hi : ∀ s ∈ Finset.Icc (microShell (n / Erdos390UpperMid.Y n)) (52 * T0 n / 100),
      (E_tgt s : ℝ) ≤ (1007 / 1000 : ℝ) * (t : ℝ) / (s : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let J_boot := Finset.Icc k_split (52 * T0 n / 100)
    let U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
    let low_rep : ℕ → TupleSpec := fun s0 =>
      let S := T0 n + 6 - s0 - k_split
      ⟨s0, [S / 2, S - S / 2], k_split⟩
    ∃ (bootTuples : Finset TupleSpec) (w_boot : TupleSpec → ℝ),
      (∀ τ ∈ bootTuples, τ.uShell = s0_star ∧ τ.finShell ∈ J_boot ∧
        τ.midShells.length = 2 ∧ (∀ s ∈ τ.midShells, A ≤ s ∧ s < k_split) ∧
        τ.uShell + τ.midShells.sum + τ.finShell = T0 n + 6) ∧
      (∀ τ, τ ∉ bootTuples → w_boot τ = 0) ∧
      (∀ τ ∈ bootTuples, 0 ≤ w_boot τ ∧ w_boot τ ≤ (U_cnt s0_star : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ))) ∧
      U_cut < U_cnt s0_star ∧
      low_rep s0_star ∈ bootTuples ∧
      (6 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) ≤ w_boot (low_rep s0_star) ∧
      (∑ τ ∈ bootTuples, w_boot τ ≤ (1 / 10000 : ℝ) * (U_cnt s0_star : ℝ)) ∧
      (∑ τ ∈ bootTuples, w_boot τ ≤ (6 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) ∧
      (∀ j ∈ J_boot,
        (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ∑ τ ∈ bootTuples.filter (fun τ => τ.finShell = j), w_boot τ) ∧
      (∀ k ∈ Finset.Icc A B,
        0 ≤ ∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ ∧
        (k : ℝ) * (∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ) / (t : ℝ) ≤ (1 / 100000 : ℝ)) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set J_boot := Finset.Icc k_split (52 * T0 n / 100)
  set U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := env.hn; omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by have := env.hn; omega))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  have hs0_le : s0_star ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub hs0_star)
  have huCard_le : uShells.card ≤ T0 n / 4 + 1 := by
    have := Finset.card_le_card huShells_sub; rwa [Nat.card_Iic] at this
  have hUstar_ge : (133 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ (U_cnt s0_star : ℝ) := by
    have hpig : M' ≤ uShells.card * U_cnt s0_star := by
      rw [← hU_sum]
      calc ∑ s0 ∈ uShells, U_cnt s0
          ≤ ∑ _s0 ∈ uShells, U_cnt s0_star := Finset.sum_le_sum hs0_max
        _ = uShells.card * U_cnt s0_star := by rw [Finset.sum_const, smul_eq_mul]
    have hcard3 : 3 * uShells.card ≤ T0 n := by omega
    have hnat : 3 * M' ≤ T0 n * U_cnt s0_star := by
      calc 3 * M' ≤ 3 * (uShells.card * U_cnt s0_star) := Nat.mul_le_mul_left 3 hpig
        _ = (3 * uShells.card) * U_cnt s0_star := by ring
        _ ≤ T0 n * U_cnt s0_star := Nat.mul_le_mul_right _ hcard3
    have hR : 3 * (M' : ℝ) ≤ (T0 n : ℝ) * (U_cnt s0_star : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ hT0R_pos]; nlinarith only [hR, hM'_lo, ht_pos]
  have hUstar_gt : U_cut < U_cnt s0_star := by
    have hcut_le : (U_cut : ℝ) ≤ (M' : ℝ) / (40000 * (T0 n : ℝ)) := Nat.floor_le (by positivity)
    have h1 : (M' : ℝ) / (40000 * (T0 n : ℝ)) < (133 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hT0R_pos]
      nlinarith only [hM'_hi, ht_pos, hT0R_pos]
    have hR : (U_cut : ℝ) < (U_cnt s0_star : ℝ) := lt_of_le_of_lt hcut_le (lt_of_lt_of_le h1 hUstar_ge)
    exact_mod_cast hR
  let S_b : ℕ → ℕ := fun j => T0 n + 6 - s0_star - j
  let bootOf : ℕ → ℕ → TupleSpec := fun j a₁ => ⟨s0_star, [a₁, S_b j - a₁], j⟩
  let bootTuples : Finset TupleSpec :=
    J_boot.biUnion fun j => (midPairSet A k_split (S_b j)).image (bootOf j)
  let w_boot : TupleSpec → ℝ := fun τ =>
    if τ ∈ bootTuples then
      (E_tgt τ.finShell : ℝ) / (10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b τ.finShell)).card : ℝ))
    else 0
  have hboot_card_ge : ∀ j ∈ J_boot, T0 n / 50 ≤ (midPairSet A k_split (S_b j)).card := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact midPairSet_card_ge (by omega) (by omega) hk_lo (by dsimp only [S_b]; omega) (by dsimp only [S_b]; omega)
  have hboot_card_pos : ∀ j ∈ J_boot, (0 : ℝ) < ((midPairSet A k_split (S_b j)).card : ℝ) := by
    intro j hj; exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hboot_card_ge j hj))
  have hJboot_card : J_boot.card ≤ T0 n / 5 := by
    dsimp only [J_boot]; rw [Nat.card_Icc]; omega
  have hsum_boot : ∀ f : TupleSpec → ℝ,
      ∑ τ ∈ bootTuples, f τ =
        ∑ j ∈ J_boot, ∑ a₁ ∈ midPairSet A k_split (S_b j), f (bootOf j a₁) := by
    intro f
    dsimp only [bootTuples]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_image ?_
      intro a₁ _ a₂ _ hEq
      have hmid := congrArg TupleSpec.midShells hEq
      simpa [bootOf] using congrArg List.head? hmid
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro τ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (congrArg TupleSpec.finShell hEq).symm
  have hEj_le3 : ∀ j ∈ J_boot, (E_tgt j : ℝ) ≤ 3 * (t : ℝ) / (T0 n : ℝ) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    have hj_ge : (34 / 100 : ℝ) * (T0 n : ℝ) ≤ (j : ℝ) := by
      have hnat : 34 * T0 n ≤ 100 * j := by omega
      have hR : (34 : ℝ) * (T0 n : ℝ) ≤ 100 * (j : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hhi := hE_hi j hj
    have hdiv : (1007 / 1000 : ℝ) * (t : ℝ) / (j : ℝ) ≤
        (1007 / 1000 : ℝ) * (t : ℝ) / ((34 / 100 : ℝ) * (T0 n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hj_ge
    have hrew : (1007 / 1000 : ℝ) * (t : ℝ) / ((34 / 100 : ℝ) * (T0 n : ℝ)) =
        (1007 / 340 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
    have hnn : 0 ≤ (t : ℝ) / (T0 n : ℝ) := by positivity
    linarith only [hhi, hdiv, hrew, hnn, show 3 * (t : ℝ) / (T0 n : ℝ) = 3 * ((t : ℝ) / (T0 n : ℝ)) by ring]
  have hcard_ge_R : ∀ m : ℕ, T0 n / 50 ≤ m → (T0 n : ℝ) / 51 ≤ (m : ℝ) := by
    intro m hm
    have hnat : T0 n ≤ 51 * m := by omega
    have hR : (T0 n : ℝ) ≤ 51 * (m : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hwboot_le : ∀ τ ∈ bootTuples, w_boot τ ≤ (2 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) := by
    intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨j, hj, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨a₁, _, rfl⟩
    dsimp only [w_boot, bootOf]; rw [ite_eq_left hτ]
    have hEj := hEj_le3 j hj
    have hc := hcard_ge_R _ (hboot_card_ge j hj)
    have hden : 10000 * (T0 n : ℝ) * ((T0 n : ℝ) / 51) ≤
        10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b j)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have h1' : (E_tgt j : ℝ) / (10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b j)).card : ℝ)) ≤
        (3 * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ) * ((T0 n : ℝ) / 51)) :=
      div_le_div₀ (by positivity) hEj (by positivity) hden
    have hrew : (3 * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ) * ((T0 n : ℝ) / 51)) =
        (153 / 10000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) := by
      field_simp [hT0R_pos.ne']; ring
    have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) := by positivity
    linarith only [h1', hrew, hnn]
  have hboot_tot_eq : ∑ τ ∈ bootTuples, w_boot τ =
      ∑ j ∈ J_boot, (E_tgt j : ℝ) / (10000 * (T0 n : ℝ)) := by
    rw [hsum_boot]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpt : ∀ a₁ ∈ midPairSet A k_split (S_b j),
        w_boot (bootOf j a₁) =
          (E_tgt j : ℝ) / (10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b j)).card : ℝ)) := by
      intro a₁ ha₁
      have hmem : bootOf j a₁ ∈ bootTuples :=
        Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩
      dsimp only [w_boot]; rw [ite_eq_left hmem]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcne := (hboot_card_pos j hj).ne'
    field_simp [hT0R_pos.ne', hcne]
  have hboot_tot_le : ∑ τ ∈ bootTuples, w_boot τ ≤ (6 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
    rw [hboot_tot_eq]
    calc ∑ j ∈ J_boot, (E_tgt j : ℝ) / (10000 * (T0 n : ℝ))
        ≤ ∑ _j ∈ J_boot, (3 * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ)) :=
          Finset.sum_le_sum fun j hj => div_le_div_of_nonneg_right (hEj_le3 j hj) (by positivity)
      _ = (J_boot.card : ℝ) * ((3 * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((T0 n : ℝ) / 5) * ((3 * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnat : 5 * J_boot.card ≤ T0 n := by omega
          have hR : (5 : ℝ) * (J_boot.card : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
      _ = (6 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by field_simp [hT0R_pos.ne']; ring
  have hlow_in_boot : (let S := T0 n + 6 - s0_star - k_split; (⟨s0_star, [S / 2, S - S / 2], k_split⟩ : TupleSpec)) ∈ bootTuples := by
    refine Finset.mem_biUnion.mpr ⟨k_split, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_image.mpr ⟨S_b k_split / 2, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [S_b]; omega, le_rfl⟩, by dsimp only [S_b]; omega⟩
  have hlow_w : (6 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) ≤
      w_boot (let S := T0 n + 6 - s0_star - k_split; ⟨s0_star, [S / 2, S - S / 2], k_split⟩) := by
    dsimp only [w_boot]; rw [ite_eq_left hlow_in_boot]
    have hk_mem : k_split ∈ J_boot := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hEk_lo : (68 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ (E_tgt k_split : ℝ) := by
      have h1' := hE_lo k_split hk_mem
      have hk_le36 : (k_split : ℝ) ≤ (36 / 100 : ℝ) * (T0 n : ℝ) := by
        have hnat : 100 * k_split ≤ 36 * T0 n := by omega
        have hR : (100 : ℝ) * (k_split : ℝ) ≤ 36 * (T0 n : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hdiv : (245 / 1000 : ℝ) * (t : ℝ) / ((36 / 100 : ℝ) * (T0 n : ℝ)) ≤
          (245 / 1000 : ℝ) * (t : ℝ) / (k_split : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega)) hk_le36
      have hrew : (245 / 1000 : ℝ) * (t : ℝ) / ((36 / 100 : ℝ) * (T0 n : ℝ)) =
          (245 / 360 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
      have hnn : 0 ≤ (t : ℝ) / (T0 n : ℝ) := by positivity
      linarith only [h1', hdiv, hrew, hnn,
        show (68 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (68 / 100 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) by ring]
    have hcard_leT0 : ((midPairSet A k_split (S_b k_split)).card : ℝ) ≤ (T0 n : ℝ) := by
      have hsub : midPairSet A k_split (S_b k_split) ⊆ Finset.Icc A (S_b k_split / 2) := Finset.filter_subset _ _
      have hle : (midPairSet A k_split (S_b k_split)).card ≤ S_b k_split / 2 + 1 - A := by
        have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
      have hnat : (midPairSet A k_split (S_b k_split)).card ≤ T0 n := by dsimp only [S_b] at hle ⊢; omega
      exact_mod_cast hnat
    have hden_le : 10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b k_split)).card : ℝ) ≤
        10000 * (T0 n : ℝ) * (T0 n : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_leT0 (by positivity)
    have hcard_pos := hboot_card_pos k_split hk_mem
    have h1' : ((68 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ) * (T0 n : ℝ)) ≤
        (E_tgt k_split : ℝ) / (10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b k_split)).card : ℝ)) :=
      div_le_div₀ (by positivity) hEk_lo (by positivity) hden_le
    have hrew : ((68 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ) * (T0 n : ℝ)) =
        (68 / 1000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) := by
      field_simp [hT0R_pos.ne']; ring
    have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) := by positivity
    linarith only [h1', hrew, hnn,
      show (6 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) =
        (6 / 100000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) by ring]
  refine ⟨bootTuples, w_boot, ?_, ?_, ?_, hUstar_gt, hlow_in_boot, hlow_w, ?_, hboot_tot_le, ?_, ?_⟩
  · intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨j, hj, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨a₁, ha₁, rfl⟩
    have hsp := midPairSet_spec ha₁
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    refine ⟨rfl, hj, rfl, ?_, ?_⟩
    · intro s hs; simp only [bootOf, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> omega
    · simp only [bootOf, List.sum_cons, List.sum_nil, add_zero]; dsimp only [S_b] at hsp ⊢; omega
  · intro τ hnot; dsimp only [w_boot]; rw [ite_eq_right hnot]
  · intro τ hτ
    refine ⟨by dsimp only [w_boot]; rw [ite_eq_left hτ]; positivity, ?_⟩
    have h1' := hwboot_le τ hτ
    have h2' : (2 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) ≤
        (U_cnt s0_star : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ)) := by
      rw [show (T0 n : ℝ) ^ (-(2 : ℤ)) = ((T0 n : ℝ) ^ (2 : ℕ))⁻¹ by
            rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast],
          ← div_eq_mul_inv]
      have h3' := div_le_div_of_nonneg_right hUstar_ge (by positivity : (0 : ℝ) ≤ (T0 n : ℝ) ^ (2 : ℕ))
      have hrew : (133 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) =
          (133 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) := by
        field_simp [hT0R_pos.ne']
      have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) := by positivity
      linarith only [h3', hrew, hnn]
    exact h1'.trans h2'
  · have hnn : 0 ≤ (t : ℝ) / (T0 n : ℝ) := by positivity
    linarith only [hboot_tot_le, hUstar_ge, hnn,
      show (6 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (6 / 100000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) by ring,
      show (133 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (133 / 100 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) by ring]
  · intro j hj
    rw [Finset.sum_filter, hsum_boot]
    have houter : ∀ j' ∈ J_boot,
        ∑ a₁ ∈ midPairSet A k_split (S_b j'),
            (if (bootOf j' a₁).finShell = j then w_boot (bootOf j' a₁) else 0) =
          if j' = j then (E_tgt j : ℝ) / (10000 * (T0 n : ℝ)) else 0 := by
      intro j' hj'
      by_cases heq : j' = j
      · subst heq; rw [ite_eq_left rfl]
        have hpt : ∀ a₁ ∈ midPairSet A k_split (S_b j'),
            (if (bootOf j' a₁).finShell = j' then w_boot (bootOf j' a₁) else 0) =
              (E_tgt j' : ℝ) / (10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b j')).card : ℝ)) := by
          intro a₁ ha₁
          have hmem : bootOf j' a₁ ∈ bootTuples :=
            Finset.mem_biUnion.mpr ⟨j', hj', Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩
          simp only [bootOf, ite_true, w_boot, ite_eq_left hmem]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        have hcne := (hboot_card_pos j' hj').ne'
        field_simp [hT0R_pos.ne', hcne]
      · rw [ite_eq_right heq]
        exact Finset.sum_eq_zero fun a₁ _ => by simp only [bootOf, ite_eq_right heq]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq', ite_eq_left hj]
    have hj_le52 : (j : ℝ) ≤ (52 / 100 : ℝ) * (T0 n : ℝ) := by
      have h2 := (Finset.mem_Icc.mp hj).2
      have hnat : 100 * j ≤ 52 * T0 n := by omega
      have hR : (100 : ℝ) * (j : ℝ) ≤ 52 * (T0 n : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hEj_lo : (47 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ (E_tgt j : ℝ) := by
      have h1' := hE_lo j hj
      have hdiv : (245 / 1000 : ℝ) * (t : ℝ) / ((52 / 100 : ℝ) * (T0 n : ℝ)) ≤
          (245 / 1000 : ℝ) * (t : ℝ) / (j : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hj_pos hj_le52
      have hrew : (245 / 1000 : ℝ) * (t : ℝ) / ((52 / 100 : ℝ) * (T0 n : ℝ)) =
          (245 / 520 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
      have hnn : 0 ≤ (t : ℝ) / (T0 n : ℝ) := by positivity
      linarith only [h1', hdiv, hrew, hnn,
        show (47 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (47 / 100 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) by ring]
    have h1' := div_le_div_of_nonneg_right hEj_lo (by positivity : (0 : ℝ) ≤ 10000 * (T0 n : ℝ))
    have hrew : ((47 / 100 : ℝ) * (t : ℝ) / (T0 n : ℝ)) / (10000 * (T0 n : ℝ)) =
        (47 / 1000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) := by
      field_simp [hT0R_pos.ne']; ring
    have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by positivity
    linarith only [h1', hrew, hnn,
      show (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) =
        (45 / 1000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring]
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hkA, hkB⟩
    have hk_leT0 : (k : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by omega)
    have hT0_ge : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
    have hnn_b : 0 ≤ ∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ :=
      Finset.sum_nonneg fun τ hτ => mul_nonneg (Nat.cast_nonneg _) (by dsimp only [w_boot]; rw [ite_eq_left hτ]; positivity)
    refine ⟨hnn_b, ?_⟩
    by_cases hk_lt : k < k_split
    · rw [hsum_boot]
      have hsum_le : ∑ j ∈ J_boot, ∑ a₁ ∈ midPairSet A k_split (S_b j),
            (tupleCoeff (bootOf j a₁) k : ℝ) * w_boot (bootOf j a₁) ≤
          (1 / 100 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by
        calc ∑ j ∈ J_boot, ∑ a₁ ∈ midPairSet A k_split (S_b j),
                (tupleCoeff (bootOf j a₁) k : ℝ) * w_boot (bootOf j a₁)
            ≤ ∑ j ∈ J_boot, ∑ a₁ ∈ midPairSet A k_split (S_b j),
                (([a₁, S_b j - a₁] : List ℕ).count k : ℝ) * ((2 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)))) := by
              refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun a₁ ha₁ => ?_
              have hmem : bootOf j a₁ ∈ bootTuples :=
                Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩
              have hj_ne : j ≠ k := by have := (Finset.mem_Icc.mp hj).1; omega
              have htc : tupleCoeff (bootOf j a₁) k = ([a₁, S_b j - a₁] : List ℕ).count k := by
                dsimp only [tupleCoeff, bootOf]; rw [ite_eq_right hj_ne, add_zero]
              rw [htc]
              exact mul_le_mul_of_nonneg_left (hwboot_le _ hmem) (Nat.cast_nonneg _)
          _ = ∑ j ∈ J_boot, ((∑ a₁ ∈ midPairSet A k_split (S_b j),
                (([a₁, S_b j - a₁] : List ℕ).count k : ℝ))) * ((2 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)))) := by
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
          _ ≤ ∑ _j ∈ J_boot, (2 : ℝ) * ((2 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)))) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h2 : ∑ a₁ ∈ midPairSet A k_split (S_b j), ([a₁, S_b j - a₁] : List ℕ).count k ≤ 2 :=
                sum_midPairSet_count_le_two A k_split (S_b j) k
              exact_mod_cast h2
          _ = (J_boot.card : ℝ) * ((4 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((T0 n : ℝ) / 5) * ((4 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hnat : 5 * J_boot.card ≤ T0 n := by omega
              have hR : (5 : ℝ) * (J_boot.card : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hnat
              linarith only [hR]
          _ ≤ (1 / 100 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by
              have hrew : ((T0 n : ℝ) / 5) * ((4 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)))) =
                  (4 / 500 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) := by
                field_simp [hT0R_pos.ne']; ring
              have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by positivity
              linarith only [hrew, hnn,
                show (1 / 100 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) =
                  (1 / 100 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring]
      have h1' : (k : ℝ) * (∑ j ∈ J_boot, ∑ a₁ ∈ midPairSet A k_split (S_b j),
            (tupleCoeff (bootOf j a₁) k : ℝ) * w_boot (bootOf j a₁)) / (t : ℝ) ≤
          (T0 n : ℝ) * ((1 / 100 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) / (t : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hk_leT0 hsum_le
          (by rw [← hsum_boot (fun τ => (tupleCoeff τ k : ℝ) * w_boot τ)]; exact hnn_b) hT0R_pos.le) ht_pos.le
      have hrew : (T0 n : ℝ) * ((1 / 100 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) / (t : ℝ) =
          (1 / 100 : ℝ) / (T0 n : ℝ) := by field_simp [hT0R_pos.ne', ht_pos.ne']
      have h2' : (1 / 100 : ℝ) / (T0 n : ℝ) ≤ (1 / 100 : ℝ) / 100000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT0_ge
      linarith only [h1', hrew, h2']
    · push Not at hk_lt
      rw [hsum_boot]
      have houter : ∀ j ∈ J_boot,
          ∑ a₁ ∈ midPairSet A k_split (S_b j), (tupleCoeff (bootOf j a₁) k : ℝ) * w_boot (bootOf j a₁) =
            if j = k then (E_tgt k : ℝ) / (10000 * (T0 n : ℝ)) else 0 := by
        intro j hj
        have hmid0 : ∀ a₁ ∈ midPairSet A k_split (S_b j), ([a₁, S_b j - a₁] : List ℕ).count k = 0 := by
          intro a₁ ha₁
          have hsp := midPairSet_spec ha₁
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        by_cases heq : j = k
        · subst heq; rw [ite_eq_left rfl]
          have hpt : ∀ a₁ ∈ midPairSet A k_split (S_b j),
              (tupleCoeff (bootOf j a₁) j : ℝ) * w_boot (bootOf j a₁) =
                (E_tgt j : ℝ) / (10000 * (T0 n : ℝ) * ((midPairSet A k_split (S_b j)).card : ℝ)) := by
            intro a₁ ha₁
            have hmem : bootOf j a₁ ∈ bootTuples :=
              Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩
            have hc1 : tupleCoeff (bootOf j a₁) j = 1 := by
              dsimp only [tupleCoeff, bootOf]; rw [hmid0 a₁ ha₁, ite_eq_left rfl]
            rw [hc1]; dsimp only [w_boot, bootOf]; rw [ite_eq_left hmem]; simp
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
          have hcne := (hboot_card_pos j hj).ne'
          field_simp [hT0R_pos.ne', hcne]
        · rw [ite_eq_right heq]
          refine Finset.sum_eq_zero fun a₁ ha₁ => ?_
          have hc0 : tupleCoeff (bootOf j a₁) k = 0 := by
            dsimp only [tupleCoeff, bootOf]; rw [hmid0 a₁ ha₁, ite_eq_right heq]
          simp [hc0]
      rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
      by_cases hmem : k ∈ J_boot
      · rw [ite_eq_left hmem]
        have hEk := hE_hi k hmem
        have h1' : (k : ℝ) * ((E_tgt k : ℝ) / (10000 * (T0 n : ℝ))) / (t : ℝ) ≤
            (k : ℝ) * (((1007 / 1000 : ℝ) * (t : ℝ) / (k : ℝ)) / (10000 * (T0 n : ℝ))) / (t : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hEk (by positivity)) (Nat.cast_nonneg _)) ht_pos.le
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrew : (k : ℝ) * (((1007 / 1000 : ℝ) * (t : ℝ) / (k : ℝ)) / (10000 * (T0 n : ℝ))) / (t : ℝ) =
            (1007 / 10000000 : ℝ) / (T0 n : ℝ) := by
          field_simp [hk_pos.ne', hT0R_pos.ne', ht_pos.ne']; ring
        have h2' : (1007 / 10000000 : ℝ) / (T0 n : ℝ) ≤ (1007 / 10000000 : ℝ) / 100000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT0_ge
        linarith only [h1', hrew, h2']
      · rw [ite_eq_right hmem]; simp

/-- Step 7.3a2: Construct the rare-seed spread family `rareTuples, w_rare` with exact balances. -/
private lemma build_rare_family {n t T_min M' : ℕ} {U_cnt : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hM'_hi : (M' : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ))
    (uShells : Finset ℕ) (huShells_sub : uShells ⊆ Finset.Iic (T0 n / 4)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let J_rare := Finset.Icc (52 * T0 n / 100 + 1) (58 * T0 n / 100)
    let U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
    let uRare := uShells.filter (fun s0 => U_cnt s0 ≤ U_cut)
    ∃ (rareTuples : Finset TupleSpec) (w_rare : TupleSpec → ℝ),
      (∀ τ ∈ rareTuples, τ.uShell ∈ uRare ∧ τ.finShell ∈ J_rare ∧
        τ.midShells.length = 2 ∧ (∀ s ∈ τ.midShells, A ≤ s ∧ s < k_split) ∧
        τ.uShell + τ.midShells.sum + τ.finShell = T0 n + 6) ∧
      (∀ τ, τ ∉ rareTuples → w_rare τ = 0) ∧
      (∀ τ ∈ rareTuples, 0 ≤ w_rare τ ∧
        w_rare τ ≤ 1000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ))) ∧
      (∀ s0 ∈ uRare, ∑ τ ∈ rareTuples.filter (fun τ => τ.uShell = s0), w_rare τ = (U_cnt s0 : ℝ)) ∧
      (∑ τ ∈ rareTuples, w_rare τ = ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ)) ∧
      (((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ)) ∧
      (∀ k ∈ Finset.Icc A B,
        0 ≤ ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ ∧
        (k < k_split →
          (k : ℝ) * (∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ) / (t : ℝ) ≤ (4 / 10000 : ℝ)) ∧
        (k_split ≤ k → k ≤ k_split + 7 →
          ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ = 0) ∧
        (k_split + 7 < k →
          (k : ℝ) * (∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ) / (t : ℝ) ≤ (2 / 10000 : ℝ))) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set J_rare := Finset.Icc (52 * T0 n / 100 + 1) (58 * T0 n / 100)
  set U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
  set uRare := uShells.filter (fun s0 => U_cnt s0 ≤ U_cut)
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := env.hn; omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by have := env.hn; omega))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  have huCard_le : uShells.card ≤ T0 n / 4 + 1 := by
    have := Finset.card_le_card huShells_sub; rwa [Nat.card_Iic] at this
  let S_r : ℕ → ℕ → ℕ := fun s0 j => T0 n + 6 - s0 - j
  let rareOf : ℕ → ℕ → ℕ → TupleSpec := fun s0 j a₁ => ⟨s0, [a₁, S_r s0 j - a₁], j⟩
  let rareTuples : Finset TupleSpec :=
    uRare.biUnion fun s0 => J_rare.biUnion fun j => (midPairSet A k_split (S_r s0 j)).image (rareOf s0 j)
  let w_rare : TupleSpec → ℝ := fun τ =>
    if τ ∈ rareTuples then
      (U_cnt τ.uShell : ℝ) / ((J_rare.card : ℝ) * ((midPairSet A k_split (S_r τ.uShell τ.finShell)).card : ℝ))
    else 0
  have hrare_card_ge : ∀ s0 ∈ uRare, ∀ j ∈ J_rare, T0 n / 50 ≤ (midPairSet A k_split (S_r s0 j)).card := by
    intro s0 hs0 j hj
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub (Finset.mem_filter.mp hs0).1)
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact midPairSet_card_ge (by omega) (by omega) hk_lo (by dsimp only [S_r]; omega) (by dsimp only [S_r]; omega)
  have hrare_card_pos : ∀ s0 ∈ uRare, ∀ j ∈ J_rare, (0 : ℝ) < ((midPairSet A k_split (S_r s0 j)).card : ℝ) := by
    intro s0 hs0 j hj; exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hrare_card_ge s0 hs0 j hj))
  have hJrare_card : T0 n / 20 ≤ J_rare.card ∧ J_rare.card ≤ T0 n / 15 := by
    dsimp only [J_rare]; rw [Nat.card_Icc]; omega
  have hJrare_pos : (0 : ℝ) < (J_rare.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_ge_R : ∀ m : ℕ, T0 n / 50 ≤ m → (T0 n : ℝ) / 51 ≤ (m : ℝ) := by
    intro m hm
    have hnat : T0 n ≤ 51 * m := by omega
    have hR : (T0 n : ℝ) ≤ 51 * (m : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hsum_rare : ∀ f : TupleSpec → ℝ,
      ∑ τ ∈ rareTuples, f τ =
        ∑ s0 ∈ uRare, ∑ j ∈ J_rare, ∑ a₁ ∈ midPairSet A k_split (S_r s0 j), f (rareOf s0 j a₁) := by
    intro f
    dsimp only [rareTuples]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s0 _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_image ?_
        intro a₁ _ a₂ _ hEq
        have hmid := congrArg TupleSpec.midShells hEq
        simpa [rareOf] using congrArg List.head? hmid
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro τ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hne (congrArg TupleSpec.finShell hEq).symm
    · intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro τ h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩
      exact hne (congrArg TupleSpec.uShell hEq).symm
  have hMrare_le : ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ) := by
    have h1 : ∑ s0 ∈ uRare, U_cnt s0 ≤ uRare.card * U_cut := by
      calc ∑ s0 ∈ uRare, U_cnt s0
          ≤ ∑ _s0 ∈ uRare, U_cut := Finset.sum_le_sum fun s0 hs0 => (Finset.mem_filter.mp hs0).2
        _ = uRare.card * U_cut := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_le : (uRare.card : ℝ) ≤ (26 / 100 : ℝ) * (T0 n : ℝ) := by
      have hle : uRare.card ≤ uShells.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hnat : 100 * uRare.card ≤ 26 * T0 n := by omega
      have hR : (100 : ℝ) * (uRare.card : ℝ) ≤ 26 * (T0 n : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hcut_le : (U_cut : ℝ) ≤ (M' : ℝ) / (40000 * (T0 n : ℝ)) := Nat.floor_le (by positivity)
    have hR : ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (uRare.card : ℝ) * (U_cut : ℝ) := by exact_mod_cast h1
    have hmul : (uRare.card : ℝ) * (U_cut : ℝ) ≤
        ((26 / 100 : ℝ) * (T0 n : ℝ)) * ((M' : ℝ) / (40000 * (T0 n : ℝ))) :=
      mul_le_mul hcard_le hcut_le (Nat.cast_nonneg _) (by positivity)
    have hrew : ((26 / 100 : ℝ) * (T0 n : ℝ)) * ((M' : ℝ) / (40000 * (T0 n : ℝ))) =
        (26 / 4000000 : ℝ) * (M' : ℝ) := by field_simp [hT0R_pos.ne']; ring
    linarith only [hR, hmul, hrew, hM'_hi, ht_pos]
  have hrare_u : ∀ s0 ∈ uRare,
      ∑ τ ∈ rareTuples.filter (fun τ => τ.uShell = s0), w_rare τ = (U_cnt s0 : ℝ) := by
    intro s0 hs0
    rw [Finset.sum_filter, hsum_rare]
    have houter : ∀ s1 ∈ uRare,
        ∑ j ∈ J_rare, ∑ a₁ ∈ midPairSet A k_split (S_r s1 j),
            (if (rareOf s1 j a₁).uShell = s0 then w_rare (rareOf s1 j a₁) else 0) =
          if s1 = s0 then (U_cnt s0 : ℝ) else 0 := by
      intro s1 hs1
      by_cases heq : s1 = s0
      · subst heq
        rw [ite_eq_left rfl]
        have hinner : ∀ j ∈ J_rare,
            ∑ a₁ ∈ midPairSet A k_split (S_r s1 j),
                (if (rareOf s1 j a₁).uShell = s1 then w_rare (rareOf s1 j a₁) else 0) =
              (U_cnt s1 : ℝ) / (J_rare.card : ℝ) := by
          intro j hj
          have hpt : ∀ a₁ ∈ midPairSet A k_split (S_r s1 j),
              (if (rareOf s1 j a₁).uShell = s1 then w_rare (rareOf s1 j a₁) else 0) =
                (U_cnt s1 : ℝ) / ((J_rare.card : ℝ) * ((midPairSet A k_split (S_r s1 j)).card : ℝ)) := by
            intro a₁ ha₁
            have hmem : rareOf s1 j a₁ ∈ rareTuples :=
              Finset.mem_biUnion.mpr ⟨s1, hs1, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩⟩
            simp only [rareOf, ite_true, w_rare, ite_eq_left hmem]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
          have hcne := (hrare_card_pos s1 hs1 j hj).ne'
          field_simp [hJrare_pos.ne', hcne]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        field_simp [hJrare_pos.ne']
      · rw [ite_eq_right heq]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a₁ _ => by
          simp only [rareOf, ite_eq_right heq]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq', ite_eq_left hs0]
  refine ⟨rareTuples, w_rare, ?_, ?_, ?_, hrare_u, ?_, hMrare_le, ?_⟩
  · intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨s0, hs0, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨a₁, ha₁, rfl⟩
    have hsp := midPairSet_spec ha₁
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub (Finset.mem_filter.mp hs0).1)
    rcases Finset.mem_Icc.mp hj with ⟨h1', h2'⟩
    refine ⟨hs0, hj, rfl, ?_, ?_⟩
    · intro s hs; simp only [rareOf, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> omega
    · simp only [rareOf, List.sum_cons, List.sum_nil, add_zero]; dsimp only [S_r] at hsp ⊢; omega
  · intro τ hnot; dsimp only [w_rare]; rw [ite_eq_right hnot]
  · intro τ hτ
    refine ⟨by dsimp only [w_rare]; rw [ite_eq_left hτ]; positivity, ?_⟩
    rcases Finset.mem_biUnion.mp hτ with ⟨s0, hs0, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨a₁, _, rfl⟩
    dsimp only [w_rare, rareOf]; rw [ite_eq_left hτ]
    rw [show (T0 n : ℝ) ^ (-(2 : ℤ)) = ((T0 n : ℝ) ^ (2 : ℕ))⁻¹ by
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast],
        ← div_eq_mul_inv]
    have hc51 := hcard_ge_R _ (hrare_card_ge s0 hs0 j hj)
    have hJ17 : (T0 n : ℝ) / 18 ≤ (J_rare.card : ℝ) := by
      have hnat : T0 n ≤ 18 * J_rare.card := by dsimp only [J_rare]; rw [Nat.card_Icc]; omega
      have hR : (T0 n : ℝ) ≤ 18 * (J_rare.card : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hden' : ((T0 n : ℝ) / 18) * ((T0 n : ℝ) / 51) ≤
        (J_rare.card : ℝ) * ((midPairSet A k_split (S_r s0 j)).card : ℝ) :=
      mul_le_mul hJ17 hc51 (by positivity) (by positivity)
    have h2' : (U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((midPairSet A k_split (S_r s0 j)).card : ℝ)) ≤
        (U_cnt s0 : ℝ) / (((T0 n : ℝ) / 18) * ((T0 n : ℝ) / 51)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden'
    have hrew : (U_cnt s0 : ℝ) / (((T0 n : ℝ) / 18) * ((T0 n : ℝ) / 51)) =
        (918 : ℝ) * ((U_cnt s0 : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) := by
      field_simp [hT0R_pos.ne']; ring
    have hnn : 0 ≤ (U_cnt s0 : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by positivity
    linarith only [h2', hrew, hnn,
      show 1000 * (U_cnt s0 : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) =
        1000 * ((U_cnt s0 : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring]
  · rw [hsum_rare, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s0 hs0 => ?_
    have hinner : ∀ j ∈ J_rare,
        ∑ a₁ ∈ midPairSet A k_split (S_r s0 j), w_rare (rareOf s0 j a₁) =
          (U_cnt s0 : ℝ) / (J_rare.card : ℝ) := by
      intro j hj
      have hpt : ∀ a₁ ∈ midPairSet A k_split (S_r s0 j),
          w_rare (rareOf s0 j a₁) =
            (U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((midPairSet A k_split (S_r s0 j)).card : ℝ)) := by
        intro a₁ ha₁
        have hmem : rareOf s0 j a₁ ∈ rareTuples :=
          Finset.mem_biUnion.mpr ⟨s0, hs0, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩⟩
        dsimp only [w_rare]; rw [ite_eq_left hmem]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      have hcne := (hrare_card_pos s0 hs0 j hj).ne'
      field_simp [hJrare_pos.ne', hcne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    field_simp [hJrare_pos.ne']
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hkA, hkB⟩
    have hk_leT0 : (k : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by omega)
    have hnn_r : 0 ≤ ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ :=
      Finset.sum_nonneg fun τ hτ => mul_nonneg (Nat.cast_nonneg _) (by dsimp only [w_rare]; rw [ite_eq_left hτ]; positivity)
    refine ⟨hnn_r, ?_, ?_, ?_⟩
    · intro hk_lt
      rw [hsum_rare]
      have hsum_le : ∑ s0 ∈ uRare, ∑ j ∈ J_rare, ∑ a₁ ∈ midPairSet A k_split (S_r s0 j),
            (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁) ≤
          (102 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
        calc ∑ s0 ∈ uRare, ∑ j ∈ J_rare, ∑ a₁ ∈ midPairSet A k_split (S_r s0 j),
                (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁)
            ≤ ∑ s0 ∈ uRare, ∑ j ∈ J_rare,
                (2 : ℝ) * ((U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((T0 n : ℝ) / 51))) := by
              refine Finset.sum_le_sum fun s0 hs0 => Finset.sum_le_sum fun j hj => ?_
              have hc51 := hcard_ge_R _ (hrare_card_ge s0 hs0 j hj)
              have hpt : ∀ a₁ ∈ midPairSet A k_split (S_r s0 j),
                  (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁) ≤
                    (([a₁, S_r s0 j - a₁] : List ℕ).count k : ℝ) *
                      ((U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((T0 n : ℝ) / 51))) := by
                intro a₁ ha₁
                have hmem : rareOf s0 j a₁ ∈ rareTuples :=
                  Finset.mem_biUnion.mpr ⟨s0, hs0, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩⟩
                have hj_ne : j ≠ k := by have := (Finset.mem_Icc.mp hj).1; omega
                have htc : tupleCoeff (rareOf s0 j a₁) k = ([a₁, S_r s0 j - a₁] : List ℕ).count k := by
                  dsimp only [tupleCoeff, rareOf]; rw [ite_eq_right hj_ne, add_zero]
                rw [htc]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                dsimp only [w_rare, rareOf]; rw [ite_eq_left hmem]
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                  (mul_le_mul_of_nonneg_left hc51 hJrare_pos.le)
              calc ∑ a₁ ∈ midPairSet A k_split (S_r s0 j), (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁)
                  ≤ (∑ a₁ ∈ midPairSet A k_split (S_r s0 j), (([a₁, S_r s0 j - a₁] : List ℕ).count k : ℝ)) *
                      ((U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((T0 n : ℝ) / 51))) := by
                    rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt
                _ ≤ (2 : ℝ) * ((U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((T0 n : ℝ) / 51))) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    have h2 := sum_midPairSet_count_le_two A k_split (S_r s0 j) k
                    exact_mod_cast h2
          _ = (102 / (T0 n : ℝ)) * ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) := by
              rw [Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s0 _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              field_simp [hJrare_pos.ne', hT0R_pos.ne']; ring
          _ ≤ (102 / (T0 n : ℝ)) * ((1 / 100000 : ℝ) * (t : ℝ)) :=
              mul_le_mul_of_nonneg_left hMrare_le (by positivity)
          _ = (102 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by ring
      have hk_le36 : (k : ℝ) ≤ (36 / 100 : ℝ) * (T0 n : ℝ) := by
        have hnat : 100 * k ≤ 36 * T0 n := by omega
        have hR : (100 : ℝ) * (k : ℝ) ≤ 36 * (T0 n : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have h1' : (k : ℝ) * (∑ s0 ∈ uRare, ∑ j ∈ J_rare, ∑ a₁ ∈ midPairSet A k_split (S_r s0 j),
            (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁)) / (t : ℝ) ≤
          ((36 / 100 : ℝ) * (T0 n : ℝ)) * ((102 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) / (t : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hk_le36 hsum_le
          (by rw [← hsum_rare (fun τ => (tupleCoeff τ k : ℝ) * w_rare τ)]; exact hnn_r) (by positivity)) ht_pos.le
      have hrew : ((36 / 100 : ℝ) * (T0 n : ℝ)) * ((102 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) / (t : ℝ) =
          (36 * 102 / 10000000 : ℝ) := by field_simp [hT0R_pos.ne', ht_pos.ne']; ring
      linarith only [h1', hrew]
    · intro hk1 hk2
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rcases Finset.mem_biUnion.mp hτ with ⟨s0, _, h1⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, h2⟩
      rcases Finset.mem_image.mp h2 with ⟨a₁, ha₁, rfl⟩
      have hsp := midPairSet_spec ha₁
      have hj_lo := (Finset.mem_Icc.mp hj).1
      have htc : tupleCoeff (rareOf s0 j a₁) k = 0 := by
        dsimp only [tupleCoeff, rareOf]
        rw [List.count_eq_zero.mpr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
          ite_eq_right (by omega)]
      simp [htc]
    · intro hk_gt
      rw [hsum_rare]
      have hmid0 : ∀ s0 ∈ uRare, ∀ j ∈ J_rare, ∀ a₁ ∈ midPairSet A k_split (S_r s0 j),
          ([a₁, S_r s0 j - a₁] : List ℕ).count k = 0 := by
        intro s0 _ j _ a₁ ha₁
        have hsp := midPairSet_spec ha₁
        rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hinner : ∀ s0 ∈ uRare,
          ∑ j ∈ J_rare, ∑ a₁ ∈ midPairSet A k_split (S_r s0 j),
              (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁) =
            if k ∈ J_rare then (U_cnt s0 : ℝ) / (J_rare.card : ℝ) else 0 := by
        intro s0 hs0
        have hstep : ∀ j ∈ J_rare,
            ∑ a₁ ∈ midPairSet A k_split (S_r s0 j),
                (tupleCoeff (rareOf s0 j a₁) k : ℝ) * w_rare (rareOf s0 j a₁) =
              if j = k then (U_cnt s0 : ℝ) / (J_rare.card : ℝ) else 0 := by
          intro j hj
          by_cases heq : j = k
          · subst heq; rw [ite_eq_left rfl]
            have hpt : ∀ a₁ ∈ midPairSet A k_split (S_r s0 j),
                (tupleCoeff (rareOf s0 j a₁) j : ℝ) * w_rare (rareOf s0 j a₁) =
                  (U_cnt s0 : ℝ) / ((J_rare.card : ℝ) * ((midPairSet A k_split (S_r s0 j)).card : ℝ)) := by
              intro a₁ ha₁
              have hmem : rareOf s0 j a₁ ∈ rareTuples :=
                Finset.mem_biUnion.mpr ⟨s0, hs0, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩⟩
              have hc1 : tupleCoeff (rareOf s0 j a₁) j = 1 := by
                dsimp only [tupleCoeff, rareOf]; rw [hmid0 s0 hs0 j hj a₁ ha₁, ite_eq_left rfl]
              rw [hc1]; dsimp only [w_rare, rareOf]; rw [ite_eq_left hmem]; simp
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
            have hcne := (hrare_card_pos s0 hs0 j hj).ne'
            field_simp [hJrare_pos.ne', hcne]
          · rw [ite_eq_right heq]
            refine Finset.sum_eq_zero fun a₁ ha₁ => ?_
            have hc0 : tupleCoeff (rareOf s0 j a₁) k = 0 := by
              dsimp only [tupleCoeff, rareOf]; rw [hmid0 s0 hs0 j hj a₁ ha₁, ite_eq_right heq]
            simp [hc0]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
      rw [Finset.sum_congr rfl hinner]
      by_cases hkR : k ∈ J_rare
      · simp only [ite_eq_left hkR, ← Finset.sum_div, ← Nat.cast_sum]
        have hJ18 : (T0 n : ℝ) / 18 ≤ (J_rare.card : ℝ) := by
          have hnat : T0 n ≤ 18 * J_rare.card := by dsimp only [J_rare]; rw [Nat.card_Icc]; omega
          have hR : (T0 n : ℝ) ≤ 18 * (J_rare.card : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have h1' : ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) / (J_rare.card : ℝ) ≤
            ((1 / 100000 : ℝ) * (t : ℝ)) / ((T0 n : ℝ) / 18) :=
          div_le_div₀ (by positivity) hMrare_le (by positivity) hJ18
        have h2' : (k : ℝ) * (((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) / (J_rare.card : ℝ)) / (t : ℝ) ≤
            (T0 n : ℝ) * (((1 / 100000 : ℝ) * (t : ℝ)) / ((T0 n : ℝ) / 18)) / (t : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hk_leT0 h1' (by positivity) hT0R_pos.le) ht_pos.le
        have hrew : (T0 n : ℝ) * (((1 / 100000 : ℝ) * (t : ℝ)) / ((T0 n : ℝ) / 18)) / (t : ℝ) =
            (18 / 100000 : ℝ) := by field_simp [hT0R_pos.ne', ht_pos.ne']
        linarith only [h2', hrew]
      · simp [hkR]; norm_num

/-- Step 7.3a: Construct the bootstrap family `bootTuples, w_boot` (scaled by `1 / (10000 * T0)`)
and the rare-seed spread family `rareTuples, w_rare` with exact balances and tiny perturbations. -/
private lemma build_boot_and_rare {n t T_min M' : ℕ} {U_cnt E_tgt : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hM'_lo : (444 / 1000 : ℝ) * (t : ℝ) ≤ (M' : ℝ))
    (hM'_hi : (M' : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ))
    (uShells : Finset ℕ) (huShells_sub : uShells ⊆ Finset.Iic (T0 n / 4))
    (hU_sum : ∑ s0 ∈ uShells, U_cnt s0 = M')
    (s0_star : ℕ) (hs0_star : s0_star ∈ uShells)
    (hs0_max : ∀ s0 ∈ uShells, U_cnt s0 ≤ U_cnt s0_star)
    (hE_lo : ∀ s ∈ Finset.Icc (microShell (n / Erdos390UpperMid.Y n)) (52 * T0 n / 100),
      (245 / 1000 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (E_tgt s : ℝ))
    (hE_hi : ∀ s ∈ Finset.Icc (microShell (n / Erdos390UpperMid.Y n)) (52 * T0 n / 100),
      (E_tgt s : ℝ) ≤ (1007 / 1000 : ℝ) * (t : ℝ) / (s : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let J_boot := Finset.Icc k_split (52 * T0 n / 100)
    let J_rare := Finset.Icc (52 * T0 n / 100 + 1) (58 * T0 n / 100)
    let U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
    let uRare := uShells.filter (fun s0 => U_cnt s0 ≤ U_cut)
    let low_rep : ℕ → TupleSpec := fun s0 =>
      let S := T0 n + 6 - s0 - k_split
      ⟨s0, [S / 2, S - S / 2], k_split⟩
    ∃ (bootTuples rareTuples : Finset TupleSpec) (w_boot w_rare : TupleSpec → ℝ),
      -- Validity & support
      (∀ τ ∈ bootTuples, τ.uShell = s0_star ∧ τ.finShell ∈ J_boot ∧
        τ.midShells.length = 2 ∧ (∀ s ∈ τ.midShells, A ≤ s ∧ s < k_split) ∧
        τ.uShell + τ.midShells.sum + τ.finShell = T0 n + 6) ∧
      (∀ τ, τ ∉ bootTuples → w_boot τ = 0) ∧
      (∀ τ ∈ bootTuples, 0 ≤ w_boot τ ∧ w_boot τ ≤ (U_cnt s0_star : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ))) ∧
      (∀ τ ∈ rareTuples, τ.uShell ∈ uRare ∧ τ.finShell ∈ J_rare ∧
        τ.midShells.length = 2 ∧ (∀ s ∈ τ.midShells, A ≤ s ∧ s < k_split) ∧
        τ.uShell + τ.midShells.sum + τ.finShell = T0 n + 6) ∧
      (∀ τ, τ ∉ rareTuples → w_rare τ = 0) ∧
      (∀ τ ∈ rareTuples, 0 ≤ w_rare τ ∧
        w_rare τ ≤ 1000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ))) ∧
      -- `s0_star` is non-rare and `low_rep s0_star ∈ bootTuples` has large weight
      U_cut < U_cnt s0_star ∧
      low_rep s0_star ∈ bootTuples ∧
      (6 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) ≤ w_boot (low_rep s0_star) ∧
      -- Exact seed balances & total masses
      (∑ τ ∈ bootTuples, w_boot τ ≤ (1 / 10000 : ℝ) * (U_cnt s0_star : ℝ)) ∧
      (∑ τ ∈ bootTuples, w_boot τ ≤ (6 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) ∧
      (∀ s0 ∈ uRare, ∑ τ ∈ rareTuples.filter (fun τ => τ.uShell = s0), w_rare τ = (U_cnt s0 : ℝ)) ∧
      (∑ τ ∈ rareTuples, w_rare τ = ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ)) ∧
      (((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ)) ∧
      -- `J_boot` finishing mass lower bound
      (∀ j ∈ J_boot,
        (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ∑ τ ∈ bootTuples.filter (fun τ => τ.finShell = j), w_boot τ) ∧
      -- Shell perturbation bounds
      (∀ k ∈ Finset.Icc A B,
        0 ≤ ∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ ∧
        0 ≤ ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ ∧
        (k < k_split →
          (k : ℝ) * (∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ) / (t : ℝ) ≤ (1 / 100000 : ℝ) ∧
          (k : ℝ) * (∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ) / (t : ℝ) ≤ (4 / 10000 : ℝ)) ∧
        (k_split ≤ k → k ≤ k_split + 7 →
          (k : ℝ) * (∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ) / (t : ℝ) ≤ (1 / 100000 : ℝ) ∧
          ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ = 0) ∧
        (k_split + 7 < k →
          (k : ℝ) * (∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ) / (t : ℝ) ≤ (1 / 100000 : ℝ) ∧
          (k : ℝ) * (∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ) / (t : ℝ) ≤ (2 / 10000 : ℝ))) := by
  obtain ⟨bootTuples, w_boot, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ :=
    build_boot_family env hM'_lo hM'_hi uShells huShells_sub hU_sum s0_star hs0_star hs0_max hE_lo hE_hi
  obtain ⟨rareTuples, w_rare, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ :=
    build_rare_family env hM'_hi uShells huShells_sub
  refine ⟨bootTuples, rareTuples, w_boot, w_rare, hb1, hb2, hb3, hr1, hr2, hr3,
    hb4, hb5, hb6, hb7, hb8, hr4, hr5, hr6, hb9, ?_⟩
  intro k hk
  rcases hb10 k hk with ⟨hb_nn, hb_ub⟩
  rcases hr7 k hk with ⟨hr_nn, hr_b1, hr_b2, hr_b3⟩
  exact ⟨hb_nn, hr_nn, fun h => ⟨hb_ub, hr_b1 h⟩, fun h1 h2 => ⟨hb_ub, hr_b2 h1 h2⟩,
    fun h => ⟨hb_ub, hr_b3 h⟩⟩

/-- Step 7.3b1: Call `build_boot_and_rare`, form the residual shell demand `E_rem`/`R_rem`,
verify the three `Stage4ShellsProp` bands, and pick two-step mixture `(a, b, θ)`. -/
private lemma prepare_residual_shells_profile {n t T_min M' : ℕ} {U_cnt E_tgt : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hM'_lo : (444 / 1000 : ℝ) * (t : ℝ) ≤ (M' : ℝ))
    (hM'_hi : (M' : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ))
    (uShells : Finset ℕ) (huShells_sub : uShells ⊆ Finset.Iic (T0 n / 4))
    (hU_sum : ∑ s0 ∈ uShells, U_cnt s0 = M')
    (hWin_lo : (M' : ℝ) * ((T0 n : ℝ) + 2) ≤
      ((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) +
      ((∑ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), s * E_tgt s : ℕ) : ℝ))
    (hWin_hi : ((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) +
      ((∑ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), s * E_tgt s : ℕ) : ℝ) ≤
      (M' : ℝ) * ((T0 n : ℝ) + 10))
    (hB1 : ∀ s, 6 * T0 n / 100 + 1 ≤ s → s < microShell (n / Erdos390UpperMid.Y n) →
      let b : ℝ := (s : ℝ) / (T0 n : ℝ)
      |(s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) - (1 - b / (1 - b))| ≤
        (55 / 1000 : ℝ) * (b / (1 - b)) + (5 / 1000 : ℝ))
    (hB2 : ∀ s, microShell (n / Erdos390UpperMid.Y n) ≤ s → s ≤ microShell (n / Erdos390UpperMid.Y n) + 7 →
      (245 / 1000 : ℝ) ≤ (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) ∧
      (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) ≤ (1006 / 1000 : ℝ))
    (hB3 : ∀ s, microShell (n / Erdos390UpperMid.Y n) + 7 < s → s ≤ microShell (Erdos390UpperMid.Y n) - 1 →
      |(s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) - (9875 / 10000 : ℝ)| ≤ (19 / 1000 : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let S_lo := Finset.Icc A (k_split + 7)
    let J_boot := Finset.Icc k_split (52 * T0 n / 100)
    let J_rare := Finset.Icc (52 * T0 n / 100 + 1) (58 * T0 n / 100)
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    let L_slack := 100 * T0 n * Γ_max
    let U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
    let uRare := uShells.filter (fun s0 => U_cnt s0 ≤ U_cut)
    let uNonRare := uShells.filter (fun s0 => U_cut < U_cnt s0)
    let low_rep : ℕ → TupleSpec := fun s0 =>
      let S := T0 n + 6 - s0 - k_split
      ⟨s0, [S / 2, S - S / 2], k_split⟩
    ∃ (s0_star : ℕ) (bootTuples rareTuples : Finset TupleSpec) (w_boot w_rare : TupleSpec → ℝ)
      (a b : ℕ) (θ : ℝ),
      let E_rem : ℕ → ℝ := fun k =>
        (E_tgt k : ℝ) - (if k ∈ S_lo then (L_slack : ℝ) else 0) -
        (∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ) -
        (∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ)
      let R_rem : ℕ → ℝ := fun k => E_rem k / (t : ℝ)
      let w_boot_tot : ℝ := ∑ τ ∈ bootTuples, w_boot τ
      let U_rem : ℕ → ℝ := fun s0 => (U_cnt s0 : ℝ) - if s0 = s0_star then w_boot_tot else 0
      let M_rem : ℝ := ∑ s0 ∈ uNonRare, U_rem s0
      let U_rem_wt : ℝ := ∑ s0 ∈ uNonRare, (s0 : ℝ) * U_rem s0
      let W_rem : ℝ := ∑ k ∈ Finset.Icc A B, (k : ℝ) * E_rem k
      let x_tgt : ℝ := (U_rem_wt + W_rem) / M_rem
      s0_star ∈ uShells ∧ U_cut < U_cnt s0_star ∧
      (∀ τ ∈ bootTuples, τ.uShell = s0_star ∧ τ.finShell ∈ J_boot ∧
        τ.midShells.length = 2 ∧ (∀ s ∈ τ.midShells, A ≤ s ∧ s < k_split) ∧
        τ.uShell + τ.midShells.sum + τ.finShell = T0 n + 6) ∧
      (∀ τ, τ ∉ bootTuples → w_boot τ = 0) ∧
      (∀ τ ∈ bootTuples, 0 ≤ w_boot τ ∧ w_boot τ ≤ (U_cnt s0_star : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ))) ∧
      (∀ τ ∈ rareTuples, τ.uShell ∈ uRare ∧ τ.finShell ∈ J_rare ∧
        τ.midShells.length = 2 ∧ (∀ s ∈ τ.midShells, A ≤ s ∧ s < k_split) ∧
        τ.uShell + τ.midShells.sum + τ.finShell = T0 n + 6) ∧
      (∀ τ, τ ∉ rareTuples → w_rare τ = 0) ∧
      (∀ τ ∈ rareTuples, 0 ≤ w_rare τ ∧
        w_rare τ ≤ 1000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ))) ∧
      (6 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) ≤ w_boot (low_rep s0_star) ∧
      (w_boot_tot ≤ (1 / 10000 : ℝ) * (U_cnt s0_star : ℝ)) ∧
      (∀ s0 ∈ uRare, ∑ τ ∈ rareTuples.filter (fun τ => τ.uShell = s0), w_rare τ = (U_cnt s0 : ℝ)) ∧
      (∀ j ∈ J_boot,
        (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ∑ τ ∈ bootTuples.filter (fun τ => τ.finShell = j), w_boot τ) ∧
      (∀ k, A ≤ k → k < k_split →
        let bb : ℝ := (k : ℝ) / (T0 n : ℝ)
        |(k : ℝ) * R_rem k - (1 - bb / (1 - bb))| ≤ (55 / 1000 : ℝ) * (bb / (1 - bb)) + (6 / 1000 : ℝ)) ∧
      (∀ k, k_split ≤ k → k ≤ k_split + 7 →
        (24 / 100 : ℝ) ≤ (k : ℝ) * R_rem k ∧ (k : ℝ) * R_rem k ≤ (101 / 100 : ℝ)) ∧
      (∀ k, k_split + 7 < k → k ≤ B →
        |(k : ℝ) * R_rem k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) ∧
      (∀ j ∈ Finset.Icc A B, (24 / 100 : ℝ) / (T0 n : ℝ) ≤ R_rem j) ∧
      T0 n ≤ a ∧ b ≤ T0 n + 13 ∧ b = a + 2 ∧
      (1 / 4 : ℝ) ≤ θ ∧ θ ≤ (3 / 4 : ℝ) ∧
      (1 - θ) * (a : ℝ) + θ * (b : ℝ) = x_tgt ∧
      (∀ s0 ∈ uNonRare, 0 ≤ U_rem s0 ∧ U_rem s0 ≤ (U_cnt s0 : ℝ) ∧
        (1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ U_rem s0) ∧
      0 < M_rem ∧
      (33 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) ≤ W_rem ∧
      W_rem ≤ (91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set S_lo := Finset.Icc A (k_split + 7)
  set J_boot := Finset.Icc k_split (52 * T0 n / 100)
  set Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  set L_slack := 100 * T0 n * Γ_max
  set K_res := 10 * T0 n * Γ_max
  set U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
  set uRare := uShells.filter (fun s0 => U_cnt s0 ≤ U_cut)
  set uNonRare := uShells.filter (fun s0 => U_cut < U_cnt s0)
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := env.hn; omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by have := env.hn; omega))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  have hM'_pos : 0 < M' := by
    have : (0 : ℝ) < (M' : ℝ) := lt_of_lt_of_le (by positivity) hM'_lo
    exact_mod_cast this
  have huNonempty : uShells.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hU_sum; omega
  obtain ⟨s0_star, hs0_star, hs0_max⟩ := Finset.exists_max_image uShells U_cnt huNonempty
  have hE_boot_lo : ∀ s ∈ J_boot, (245 / 1000 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (E_tgt s : ℝ) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsR : (245 / 1000 : ℝ) ≤ (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) := by
      by_cases h : s ≤ k_split + 7
      · exact (hB2 s h1 h).1
      · push Not at h
        linarith only [(abs_le.mp (hB3 s h (by omega))).1]
    have hmul := mul_le_mul_of_nonneg_right hsR ht_pos.le
    rw [show (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) * (t : ℝ) = (s : ℝ) * (E_tgt s : ℝ) by
      field_simp [ht_pos.ne']] at hmul
    rw [div_le_iff₀ hs_pos]; linarith only [hmul]
  have hE_boot_hi : ∀ s ∈ J_boot, (E_tgt s : ℝ) ≤ (1007 / 1000 : ℝ) * (t : ℝ) / (s : ℝ) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsR : (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) ≤ (1007 / 1000 : ℝ) := by
      by_cases h : s ≤ k_split + 7
      · linarith only [(hB2 s h1 h).2]
      · push Not at h
        linarith only [(abs_le.mp (hB3 s h (by omega))).2]
    have hmul := mul_le_mul_of_nonneg_right hsR ht_pos.le
    rw [show (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) * (t : ℝ) = (s : ℝ) * (E_tgt s : ℝ) by
      field_simp [ht_pos.ne']] at hmul
    rw [le_div_iff₀ hs_pos]; linarith only [hmul]
  obtain ⟨bootTuples, rareTuples, w_boot, w_rare,
    hboot_val, hboot_out, hboot_bd, hrare_val, hrare_out, hrare_bd,
    hUstar_gt, _hlow_in_boot, hlow_w, hboot_tot_U, hboot_tot_t,
    hrare_u, hrare_tot, hMrare_le, hboot_fin, hpert⟩ :=
    build_boot_and_rare env hM'_lo hM'_hi uShells huShells_sub hU_sum s0_star hs0_star hs0_max
      hE_boot_lo hE_boot_hi
  have hs0_nr : s0_star ∈ uNonRare := Finset.mem_filter.mpr ⟨hs0_star, hUstar_gt⟩
  let w_boot_coeff : ℕ → ℝ := fun k => ∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ
  let w_rare_coeff : ℕ → ℝ := fun k => ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ
  let E_rem : ℕ → ℝ := fun k =>
    (E_tgt k : ℝ) - (if k ∈ S_lo then (L_slack : ℝ) else 0) - w_boot_coeff k - w_rare_coeff k
  let R_rem : ℕ → ℝ := fun k => E_rem k / (t : ℝ)
  have hL_pert : ∀ k ∈ Finset.Icc A B, (k : ℝ) * (L_slack : ℝ) / (t : ℝ) ≤ (1 / 100000 : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    rw [div_le_iff₀ ht_pos]
    have hL := env.hL_slack_err
    have hmul : (k : ℝ) * (L_slack : ℝ) ≤ (T0 n : ℝ) * (L_slack : ℝ) :=
      mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
    exact hmul.trans hL
  have hR_B1 : ∀ k, A ≤ k → k < k_split →
      let b : ℝ := (k : ℝ) / (T0 n : ℝ)
      |(k : ℝ) * R_rem k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ) := by
    intro k hkA hkk
    have hkAB : k ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨hkA, by omega⟩
    have hkLo : k ∈ S_lo := Finset.mem_Icc.mpr ⟨hkA, by omega⟩
    have ⟨hnb, hnr, h1, _, _⟩ := hpert k hkAB
    have ⟨hb1, hr1⟩ := h1 hkk
    have hL1 := hL_pert k hkAB
    have hdiff : (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k =
        (k : ℝ) * (L_slack : ℝ) / (t : ℝ) +
        (k : ℝ) * w_boot_coeff k / (t : ℝ) +
        (k : ℝ) * w_rare_coeff k / (t : ℝ) := by
      dsimp only [R_rem, E_rem]; rw [ite_eq_left hkLo]; ring
    have hdiff_nn : 0 ≤ (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k := by
      rw [hdiff]; have h1' : 0 ≤ (k : ℝ) * (L_slack : ℝ) / (t : ℝ) := by positivity
      have h2' : 0 ≤ (k : ℝ) * w_boot_coeff k / (t : ℝ) := by positivity
      have h3' : 0 ≤ (k : ℝ) * w_rare_coeff k / (t : ℝ) := by positivity
      linarith only [h1', h2', h3']
    have hdiff_le : (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k ≤ (1 / 1000 : ℝ) := by
      linarith only [hdiff, hL1, hb1, hr1]
    have h0 := abs_le.mp (hB1 k hkA hkk)
    rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, hdiff_nn, hdiff_le]
  have hR_B2 : ∀ k, k_split ≤ k → k ≤ k_split + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * R_rem k ∧ (k : ℝ) * R_rem k ≤ (101 / 100 : ℝ) := by
    intro k hk1 hk2
    have hkAB : k ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hkLo : k ∈ S_lo := Finset.mem_Icc.mpr ⟨by omega, hk2⟩
    have ⟨hnb, _, _, h2, _⟩ := hpert k hkAB
    have ⟨hb2, hr2⟩ := h2 hk1 hk2
    have hL2 := hL_pert k hkAB
    have hdiff : (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k =
        (k : ℝ) * (L_slack : ℝ) / (t : ℝ) + (k : ℝ) * w_boot_coeff k / (t : ℝ) := by
      dsimp only [R_rem, E_rem]; rw [ite_eq_left hkLo, show w_rare_coeff k = 0 from hr2]; ring
    have hdiff_nn : 0 ≤ (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k := by
      rw [hdiff]; have h1' : 0 ≤ (k : ℝ) * (L_slack : ℝ) / (t : ℝ) := by positivity
      have h2' : 0 ≤ (k : ℝ) * w_boot_coeff k / (t : ℝ) := by positivity
      linarith only [h1', h2']
    have hdiff_le : (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k ≤ (1 / 1000 : ℝ) := by
      linarith only [hdiff, hL2, hb2]
    have h0 := hB2 k hk1 hk2
    constructor <;> linarith only [h0.1, h0.2, hdiff_nn, hdiff_le]
  have hR_B3 : ∀ k, k_split + 7 < k → k ≤ B →
      |(k : ℝ) * R_rem k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ) := by
    intro k hk1 hk2
    have hkAB : k ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, hk2⟩
    have hkNotLo : k ∉ S_lo := by simp only [S_lo, Finset.mem_Icc]; omega
    have ⟨hnb, hnr, _, _, h3⟩ := hpert k hkAB
    have ⟨hb3, hr3⟩ := h3 hk1
    have hdiff : (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k =
        (k : ℝ) * w_boot_coeff k / (t : ℝ) + (k : ℝ) * w_rare_coeff k / (t : ℝ) := by
      dsimp only [R_rem, E_rem]; rw [ite_eq_right hkNotLo]; ring
    have hdiff_nn : 0 ≤ (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k := by
      rw [hdiff]; have h1' : 0 ≤ (k : ℝ) * w_boot_coeff k / (t : ℝ) := by positivity
      have h2' : 0 ≤ (k : ℝ) * w_rare_coeff k / (t : ℝ) := by positivity
      linarith only [h1', h2']
    have hdiff_le : (k : ℝ) * ((E_tgt k : ℝ) / (t : ℝ)) - (k : ℝ) * R_rem k ≤ (1 / 1000 : ℝ) := by
      linarith only [hdiff, hb3, hr3]
    have h0 := abs_le.mp (hB3 k hk1 hk2)
    rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, hdiff_nn, hdiff_le]
  have hR_rem_ge : ∀ j ∈ Finset.Icc A B, (24 / 100 : ℝ) / (T0 n : ℝ) ≤ R_rem j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hjA, hjB⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_leT0 : (j : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by omega)
    have hjR : (24 / 100 : ℝ) ≤ (j : ℝ) * R_rem j := by
      by_cases h1 : j < k_split
      · have hbd := (abs_le.mp (hR_B1 j hjA h1)).1
        set b : ℝ := (j : ℝ) / (T0 n : ℝ)
        have hb_le : b ≤ 36 / 100 := by
          dsimp only [b]; rw [div_le_iff₀ hT0R_pos]
          have hnat : 100 * j ≤ 36 * T0 n := by omega
          have hR : (100 : ℝ) * (j : ℝ) ≤ 36 * (T0 n : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have h1b_pos : 0 < 1 - b := by linarith only [hb_le]
        have hx_le : b / (1 - b) ≤ 6 / 10 := by rw [div_le_iff₀ h1b_pos]; linarith only [hb_le]
        linarith only [hbd, hx_le]
      · push Not at h1
        by_cases h2 : j ≤ k_split + 7
        · exact (hR_B2 j h1 h2).1
        · push Not at h2
          linarith only [(abs_le.mp (hR_B3 j h2 hjB)).1]
    have h1' : (24 / 100 : ℝ) / (j : ℝ) ≤ R_rem j := (div_le_iff₀ hj_pos).mpr (by linarith only [hjR])
    exact (div_le_div_of_nonneg_left (by norm_num) hj_pos hj_leT0).trans h1'
  let w_boot_tot : ℝ := ∑ τ ∈ bootTuples, w_boot τ
  let U_rem : ℕ → ℝ := fun s0 => (U_cnt s0 : ℝ) - if s0 = s0_star then w_boot_tot else 0
  let M_rem : ℝ := ∑ s0 ∈ uNonRare, U_rem s0
  let U_rem_wt : ℝ := ∑ s0 ∈ uNonRare, (s0 : ℝ) * U_rem s0
  let W_rem : ℝ := ∑ k ∈ Finset.Icc A B, (k : ℝ) * E_rem k
  have hwboot_tot_nn : 0 ≤ w_boot_tot :=
    Finset.sum_nonneg fun τ hτ => (hboot_bd τ hτ).1
  have hpart_U : uShells = uRare ∪ uNonRare := by
    ext s0; simp only [uRare, uNonRare, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; rcases le_or_gt (U_cnt s0) U_cut with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_U : Disjoint uRare uNonRare := by
    rw [Finset.disjoint_left]; intro s0 h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hM_rem_eq : M_rem = (M' : ℝ) - (w_boot_tot + ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ)) := by
    have h1 : ∑ s0 ∈ uNonRare, (U_cnt s0 : ℝ) = (M' : ℝ) - ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) := by
      have htot : (M' : ℝ) = ∑ s0 ∈ uShells, (U_cnt s0 : ℝ) := by rw [← Nat.cast_sum, hU_sum]
      rw [htot, hpart_U, Finset.sum_union hdisj_U, Nat.cast_sum]; ring
    have h2 : M_rem = (∑ s0 ∈ uNonRare, (U_cnt s0 : ℝ)) - w_boot_tot := by
      dsimp only [M_rem, U_rem]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hs0_nr]
    linarith only [h1, h2]
  have hDelta_le : w_boot_tot + ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (1 / 10000 : ℝ) * (M' : ℝ) := by
    have hT0_ge : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
    have hbt : w_boot_tot ≤ (6 / 100000 : ℝ) * (t : ℝ) / 100000 :=
      hboot_tot_t.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hT0_ge)
    linarith only [hbt, hMrare_le, hM'_lo, ht_pos]
  have hM_rem_lo : (443 / 1000 : ℝ) * (t : ℝ) ≤ M_rem := by
    nlinarith only [hM_rem_eq, hDelta_le, hM'_lo, ht_pos]
  have hM_rem_hi : M_rem ≤ (90 / 100 : ℝ) * (t : ℝ) := by
    have hr_nn : 0 ≤ ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hM_rem_eq, hwboot_tot_nn, hr_nn, hM'_hi]
  have hM_rem_pos : 0 < M_rem := lt_of_lt_of_le (by positivity) hM_rem_lo
  have hcons_boot : (s0_star : ℝ) * w_boot_tot +
      ∑ k ∈ Finset.Icc A B, (k : ℝ) * w_boot_coeff k = ((T0 n + 6 : ℕ) : ℝ) * w_boot_tot := by
    have hc := tuple_shell_sum_conservation (A := A) (B := B) (T := T0 n + 6) (F := bootTuples) (g := w_boot)
      (fun τ hτ => by
        rcases hboot_val τ hτ with ⟨_, hfin, _, hmid, hsum⟩
        refine ⟨fun s hs => Finset.mem_Icc.mpr ⟨(hmid s hs).1, by have := (hmid s hs).2; dsimp only [Y, k_split, s_Y, B] at *; omega⟩,
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hfin).1; dsimp only [Y, k_split, A] at *; omega,
            by have := (Finset.mem_Icc.mp hfin).2; dsimp only [Y, s_Y, B] at *; omega⟩, hsum⟩)
    have h1 : ∑ τ ∈ bootTuples, (τ.uShell : ℝ) * w_boot τ = (s0_star : ℝ) * w_boot_tot := by
      dsimp only [w_boot_tot]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ hτ => by rw [(hboot_val τ hτ).1]
    rw [h1] at hc; exact hc
  have hcons_rare : ((∑ s0 ∈ uRare, s0 * U_cnt s0 : ℕ) : ℝ) +
      ∑ k ∈ Finset.Icc A B, (k : ℝ) * w_rare_coeff k =
      ((T0 n + 6 : ℕ) : ℝ) * ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) := by
    have hc := tuple_shell_sum_conservation (A := A) (B := B) (T := T0 n + 6) (F := rareTuples) (g := w_rare)
      (fun τ hτ => by
        rcases hrare_val τ hτ with ⟨_, hfin, _, hmid, hsum⟩
        refine ⟨fun s hs => Finset.mem_Icc.mpr ⟨(hmid s hs).1, by have := (hmid s hs).2; dsimp only [Y, k_split, s_Y, B] at *; omega⟩,
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hfin).1; dsimp only [A] at *; omega,
            by have := (Finset.mem_Icc.mp hfin).2; dsimp only [Y, s_Y, B] at *; omega⟩, hsum⟩)
    have h1 : ∑ τ ∈ rareTuples, (τ.uShell : ℝ) * w_rare τ = ((∑ s0 ∈ uRare, s0 * U_cnt s0 : ℕ) : ℝ) := by
      have hfib : ∑ τ ∈ rareTuples, (τ.uShell : ℝ) * w_rare τ =
          ∑ s0 ∈ uRare, ∑ τ ∈ rareTuples.filter (fun τ => τ.uShell = s0), (τ.uShell : ℝ) * w_rare τ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := TupleSpec.uShell) (t := uRare) (fun τ hτ => (hrare_val τ hτ).1)]
      rw [hfib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s0 hs0 => ?_
      have hpt : ∀ τ ∈ rareTuples.filter (fun τ => τ.uShell = s0),
          (τ.uShell : ℝ) * w_rare τ = (s0 : ℝ) * w_rare τ := by
        intro τ hτ; rw [(Finset.mem_filter.mp hτ).2]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hrare_u s0 hs0, Nat.cast_mul]
    rw [h1, hrare_tot] at hc; exact hc
  let δ_L : ℝ := ∑ k ∈ Finset.Icc A B, (k : ℝ) * (if k ∈ S_lo then (L_slack : ℝ) else 0)
  have hδL_nn : 0 ≤ δ_L := Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  have hδL_le : δ_L ≤ (1 / 10000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
    have h1 : δ_L ≤ ∑ _k ∈ Finset.Icc A B, (T0 n : ℝ) * (L_slack : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : (k : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
      split_ifs
      · exact mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
      · rw [mul_zero]; positivity
    have hcard : ((Finset.Icc A B).card : ℝ) ≤ (T0 n : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show B + 1 - A ≤ T0 n by omega)
    have hL10K : (L_slack : ℝ) = 10 * (K_res : ℝ) := by
      dsimp only [L_slack, K_res]; push_cast; ring
    have hK := env.hK_res_err
    have hK_le : (K_res : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) := by
      dsimp only [K_res]; linarith only [hK]
    calc δ_L ≤ ((Finset.Icc A B).card : ℝ) * ((T0 n : ℝ) * (L_slack : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul] at h1; exact h1
      _ ≤ (T0 n : ℝ) * ((T0 n : ℝ) * (10 * ((1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))))) := by
          rw [hL10K]
          exact mul_le_mul hcard (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hT0R_pos.le) (by positivity) hT0R_pos.le
      _ = (1 / 10000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by field_simp [hT0R_pos.ne']; ring
  have hSum_rem_eq : U_rem_wt + W_rem =
      (((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) +
        ((∑ k ∈ Finset.Icc A B, k * E_tgt k : ℕ) : ℝ)) -
      ((T0 n + 6 : ℕ) : ℝ) * (w_boot_tot + ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ)) - δ_L := by
    have hU_split : U_rem_wt =
        ((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) -
        ((∑ s0 ∈ uRare, s0 * U_cnt s0 : ℕ) : ℝ) - (s0_star : ℝ) * w_boot_tot := by
      have htot : ((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) =
          ((∑ s0 ∈ uRare, s0 * U_cnt s0 : ℕ) : ℝ) + ∑ s0 ∈ uNonRare, (s0 : ℝ) * (U_cnt s0 : ℝ) := by
        rw [hpart_U, Finset.sum_union hdisj_U, Nat.cast_add]
        congr 1; rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun s0 _ => Nat.cast_mul _ _
      have hnr : U_rem_wt = (∑ s0 ∈ uNonRare, (s0 : ℝ) * (U_cnt s0 : ℝ)) - (s0_star : ℝ) * w_boot_tot := by
        dsimp only [U_rem_wt, U_rem]
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have hpt : ∀ s0 ∈ uNonRare, (s0 : ℝ) * (if s0 = s0_star then w_boot_tot else 0) =
            if s0 = s0_star then (s0_star : ℝ) * w_boot_tot else 0 := by
          intro s0 _; split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq', ite_eq_left hs0_nr]
      linarith only [htot, hnr]
    have hW_split : W_rem = ((∑ k ∈ Finset.Icc A B, k * E_tgt k : ℕ) : ℝ) - δ_L -
        (∑ k ∈ Finset.Icc A B, (k : ℝ) * w_boot_coeff k) -
        (∑ k ∈ Finset.Icc A B, (k : ℝ) * w_rare_coeff k) := by
      dsimp only [W_rem, E_rem, δ_L]
      rw [Nat.cast_sum]
      simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_mul]
    linarith only [hU_split, hW_split, hcons_boot, hcons_rare]
  let x_tgt : ℝ := (U_rem_wt + W_rem) / M_rem
  have hx_lo : (T0 n : ℝ) + 1 ≤ x_tgt := by
    dsimp only [x_tgt]; rw [le_div_iff₀ hM_rem_pos]
    have hT06 : ((T0 n + 6 : ℕ) : ℝ) = (T0 n : ℝ) + 6 := by push_cast; ring
    have hδ_le_M : δ_L ≤ (1 / 1000 : ℝ) * M_rem := by
      have hT0_ge : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
      have h1' : δ_L ≤ (1 / 10000 : ℝ) * (t : ℝ) / 100000 :=
        hδL_le.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hT0_ge)
      linarith only [h1', hM_rem_lo, ht_pos]
    have hD_le_M : w_boot_tot + ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * M_rem := by
      nlinarith only [hDelta_le, hM_rem_lo, hM'_hi, ht_pos]
    rw [hT06] at hSum_rem_eq
    nlinarith only [hSum_rem_eq, hWin_lo, hM_rem_eq, hD_le_M, hδ_le_M, hM_rem_pos]
  have hx_hi : x_tgt ≤ (T0 n : ℝ) + 11 := by
    dsimp only [x_tgt]; rw [div_le_iff₀ hM_rem_pos]
    have hT06 : ((T0 n + 6 : ℕ) : ℝ) = (T0 n : ℝ) + 6 := by push_cast; ring
    have hD_le_M : w_boot_tot + ((∑ s0 ∈ uRare, U_cnt s0 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * M_rem := by
      nlinarith only [hDelta_le, hM_rem_lo, hM'_hi, ht_pos]
    rw [hT06] at hSum_rem_eq
    nlinarith only [hSum_rem_eq, hWin_hi, hM_rem_eq, hD_le_M, hδL_nn, hM_rem_pos]
  obtain ⟨a, b, θ, ha_ge, hb_le, hb_eq, hθ_lo, hθ_hi, hθ_mix⟩ := mix_two_step_bounds hx_lo hx_hi
  have hU_rem_spec : ∀ s0 ∈ uNonRare, 0 ≤ U_rem s0 ∧ U_rem s0 ≤ (U_cnt s0 : ℝ) ∧
      (1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ U_rem s0 := by
    intro s0 hs0
    have hgt : U_cut < U_cnt s0 := (Finset.mem_filter.mp hs0).2
    have hU_ge : (11 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ (U_cnt s0 : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((M' : ℝ) / (40000 * (T0 n : ℝ)))
      have hlt : (M' : ℝ) / (40000 * (T0 n : ℝ)) < (U_cnt s0 : ℝ) := by
        have hnat : U_cut + 1 ≤ U_cnt s0 := hgt
        have hR : (U_cut : ℝ) + 1 ≤ (U_cnt s0 : ℝ) := by exact_mod_cast hnat
        linarith only [hfl, hR]
      have h1' : (444 / 1000 : ℝ) * (t : ℝ) / (40000 * (T0 n : ℝ)) ≤ (M' : ℝ) / (40000 * (T0 n : ℝ)) :=
        div_le_div_of_nonneg_right hM'_lo (by positivity)
      have hrew : (444 / 1000 : ℝ) * (t : ℝ) / (40000 * (T0 n : ℝ)) =
          (444 / 40000000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
      have hnn : 0 ≤ (t : ℝ) / (T0 n : ℝ) := by positivity
      linarith only [hlt, h1', hrew, hnn,
        show (11 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (11 / 1000000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) by ring]
    have hnn_tp : 0 ≤ (t : ℝ) / (T0 n : ℝ) := by positivity
    have hrew11 : (11 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (11 / 1000000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
    have hrew10 : (1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) = (1 / 100000 : ℝ) * ((t : ℝ) / (T0 n : ℝ)) := by ring
    dsimp only [U_rem]
    split_ifs with h
    · subst h
      refine ⟨by linarith only [hboot_tot_U, Nat.cast_nonneg (α := ℝ) (U_cnt s0)],
        by linarith only [hwboot_tot_nn],
        by linarith only [hboot_tot_U, hU_ge, hnn_tp, hrew11, hrew10]⟩
    · refine ⟨by rw [sub_zero]; exact Nat.cast_nonneg _,
        by linarith only [hwboot_tot_nn],
        by linarith only [hU_ge, hnn_tp, hrew11, hrew10]⟩
  have hU_rem_wt_le : U_rem_wt ≤ (T0 n : ℝ) / 4 * M_rem := by
    dsimp only [U_rem_wt, M_rem]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s0 hs0 => ?_
    have hs0_le' : (s0 : ℝ) ≤ (T0 n : ℝ) / 4 := by
      have h1 : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub (Finset.mem_filter.mp hs0).1)
      have hnat : 4 * s0 ≤ T0 n := by omega
      have hR : (4 : ℝ) * (s0 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    exact mul_le_mul_of_nonneg_right hs0_le' (hU_rem_spec s0 hs0).1
  have hU_rem_wt_nn : 0 ≤ U_rem_wt :=
    Finset.sum_nonneg fun s0 hs0 => mul_nonneg (Nat.cast_nonneg _) (hU_rem_spec s0 hs0).1
  have hW_rem_lo : (33 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) ≤ W_rem := by
    have h1' : ((T0 n : ℝ) + 1) * M_rem ≤ U_rem_wt + W_rem := (le_div_iff₀ hM_rem_pos).mp hx_lo
    have h2' : (3 / 4 : ℝ) * (T0 n : ℝ) * M_rem ≤ W_rem := by linarith only [h1', hU_rem_wt_le, hM_rem_pos]
    nlinarith only [h2', hM_rem_lo, hT0R_pos]
  have hW_rem_hi : W_rem ≤ (91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by
    have h1' : U_rem_wt + W_rem ≤ ((T0 n : ℝ) + 11) * M_rem := (div_le_iff₀ hM_rem_pos).mp hx_hi
    have hT0_ge : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
    nlinarith only [h1', hU_rem_wt_nn, hM_rem_hi, hM_rem_pos, hT0_ge, ht_pos]
  exact ⟨s0_star, bootTuples, rareTuples, w_boot, w_rare, a, b, θ,
    hs0_star, hUstar_gt, hboot_val, hboot_out, hboot_bd, hrare_val, hrare_out, hrare_bd,
    hlow_w, hboot_tot_U, hrare_u, hboot_fin, hR_B1, hR_B2, hR_B3, hR_rem_ge,
    ha_ge, hb_le, hb_eq, hθ_lo, hθ_hi, hθ_mix, hU_rem_spec, hM_rem_pos, hW_rem_lo, hW_rem_hi⟩

/-- Step 7.3b-i: Build the main continuous shell-tuple family `(mainTuples, w_main)` by invoking
`hShells` at `T₁ s0 := a - s0` and `T₂ s0 := b - s0` for each `s0 ∈ uNonRare`, and establishing
validity, per-tuple upper bounds, exact `uShell` and `Icc A B` balances, and finishing-shell
lower bounds. -/
private lemma build_main_shells_family {n t T_min a b : ℕ} {θ : ℝ}
    {U_cnt : ℕ → ℕ} {U_rem E_rem : ℕ → ℝ}
    (env : PackGlueEnv n t T_min)
    (hShells : ∀ (T0 T A B k_split : ℕ) (R : ℕ → ℝ),
      T_min ≤ T0 →
      75 * T0 ≤ 100 * T → T ≤ T0 + 13 →
      6 * T0 / 100 - 2 ≤ A → A ≤ 6 * T0 / 100 + 2 →
      65 * T0 / 100 - 2 ≤ B → B ≤ 65 * T0 / 100 + 2 →
      35 * T0 / 100 - 2 ≤ k_split → k_split ≤ 35 * T0 / 100 + 2 →
      (∀ k, A ≤ k → k < k_split →
        let bb : ℝ := (k : ℝ) / (T0 : ℝ)
        |(k : ℝ) * R k - (1 - bb / (1 - bb))| ≤ (55 / 1000 : ℝ) * (bb / (1 - bb)) + (6 / 1000 : ℝ)) →
      (∀ k, k_split ≤ k → k ≤ k_split + 7 →
        (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ)) →
      (∀ k, k_split + 7 < k → k ≤ B →
        |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) →
      ∃ (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ),
        (∀ t' ∈ Ω, 1 ≤ t'.1.length ∧ t'.1.length ≤ 4 ∧
          (∀ s ∈ t'.1, A ≤ s ∧ s < t'.2) ∧
          A ≤ t'.2 ∧ t'.2 ≤ B ∧ 25 * T0 / 100 ≤ t'.2 ∧ t'.1.sum + t'.2 = T) ∧
        (∀ t' ∈ Ω, 0 ≤ W t' ∧ W t' ≤ 20000 * (T0 : ℝ) ^ (-(t'.1.length : ℤ))) ∧
        (∀ k ∈ Finset.Icc A B,
          (∑ t' ∈ Ω, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W t') = R k) ∧
        (∀ j ∈ Finset.Icc A B, (∃ t' ∈ Ω, t'.2 = j) →
          (1 / 1000 : ℝ) * R j ≤ ∑ t' ∈ Ω.filter (fun t' => t'.2 = j), W t'))
    (uNonRare : Finset ℕ) (huNR_sub : uNonRare ⊆ Finset.Iic (T0 n / 4))
    (hR_B1 : ∀ k, 6 * T0 n / 100 + 1 ≤ k → k < microShell (n / Erdos390UpperMid.Y n) →
      let bb : ℝ := (k : ℝ) / (T0 n : ℝ)
      |(k : ℝ) * (E_rem k / (t : ℝ)) - (1 - bb / (1 - bb))| ≤ (55 / 1000 : ℝ) * (bb / (1 - bb)) + (6 / 1000 : ℝ))
    (hR_B2 : ∀ k, microShell (n / Erdos390UpperMid.Y n) ≤ k → k ≤ microShell (n / Erdos390UpperMid.Y n) + 7 →
      (24 / 100 : ℝ) ≤ (k : ℝ) * (E_rem k / (t : ℝ)) ∧ (k : ℝ) * (E_rem k / (t : ℝ)) ≤ (101 / 100 : ℝ))
    (hR_B3 : ∀ k, microShell (n / Erdos390UpperMid.Y n) + 7 < k → k ≤ microShell (Erdos390UpperMid.Y n) - 1 →
      |(k : ℝ) * (E_rem k / (t : ℝ)) - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ))
    (hR_rem_ge : ∀ j ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1),
      (24 / 100 : ℝ) / (T0 n : ℝ) ≤ E_rem j / (t : ℝ))
    (ha_ge : T0 n ≤ a) (hb_le : b ≤ T0 n + 13) (hb_eq : b = a + 2)
    (hθ_lo : (1 / 4 : ℝ) ≤ θ) (hθ_hi : θ ≤ (3 / 4 : ℝ))
    (hθ_mix : (1 - θ) * (a : ℝ) + θ * (b : ℝ) =
      ((∑ s0 ∈ uNonRare, (s0 : ℝ) * U_rem s0) +
       (∑ k ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), (k : ℝ) * E_rem k)) /
      (∑ s0 ∈ uNonRare, U_rem s0))
    (hU_rem_spec : ∀ s0 ∈ uNonRare, 0 ≤ U_rem s0 ∧ U_rem s0 ≤ (U_cnt s0 : ℝ) ∧
      (1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ U_rem s0)
    (hM_rem_pos : 0 < ∑ s0 ∈ uNonRare, U_rem s0)
    (hW_rem_lo : (33 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) ≤
      ∑ k ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), (k : ℝ) * E_rem k)
    (hW_rem_hi : ∑ k ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), (k : ℝ) * E_rem k ≤
      (91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let s_Y := microShell Y
    let A := 6 * T0 n / 100 + 1
    let B := s_Y - 1
    ∃ (mainTuples : Finset TupleSpec) (w_main : TupleSpec → ℝ),
      (∀ τ ∈ mainTuples, τ.uShell ∈ uNonRare ∧ τ.finShell ∈ Finset.Icc (25 * T0 n / 100) B ∧
        1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ 4 ∧
        (∀ s ∈ τ.midShells, A ≤ s ∧ s < τ.finShell) ∧
        T0 n ≤ τ.uShell + τ.midShells.sum + τ.finShell ∧
        τ.uShell + τ.midShells.sum + τ.finShell ≤ T0 n + 13) ∧
      (∀ τ, τ ∉ mainTuples → w_main τ = 0) ∧
      (∀ τ, 0 ≤ w_main τ ∧
        w_main τ ≤ 60000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ))) ∧
      (∀ s0, ∑ τ ∈ mainTuples, (if τ.uShell = s0 then (1 : ℝ) else 0) * w_main τ =
        if s0 ∈ uNonRare then U_rem s0 else 0) ∧
      (∀ s ∈ Finset.Icc A B, ∑ τ ∈ mainTuples, (tupleCoeff τ s : ℝ) * w_main τ = E_rem s) ∧
      (∀ τ₀ ∈ mainTuples,
        (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ∑ τ ∈ mainTuples, (if τ.finShell = τ₀.finShell then (1 : ℝ) else 0) * w_main τ) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hT0_Tmin : T_min ≤ T0 n := le_trans (le_max_right _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := env.hn; omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by have := env.hn; omega))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  let R_rem : ℕ → ℝ := fun k => E_rem k / (t : ℝ)
  let M_rem : ℝ := ∑ s0 ∈ uNonRare, U_rem s0
  let U_rem_wt : ℝ := ∑ s0 ∈ uNonRare, (s0 : ℝ) * U_rem s0
  let W_rem : ℝ := ∑ k ∈ Finset.Icc A B, (k : ℝ) * E_rem k
  let x_tgt : ℝ := (U_rem_wt + W_rem) / M_rem
  change (1 - θ) * (a : ℝ) + θ * (b : ℝ) = x_tgt at hθ_mix
  change 0 < M_rem at hM_rem_pos
  change (33 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) ≤ W_rem at hW_rem_lo
  change W_rem ≤ (91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ) at hW_rem_hi
  have hW_rem_pos : 0 < W_rem := lt_of_lt_of_le (by positivity) hW_rem_lo
  have h1θ_nn : 0 ≤ 1 - θ := by linarith only [hθ_hi]
  have hθ_nn : 0 ≤ θ := by linarith only [hθ_lo]
  let T₁ : ℕ → ℕ := fun s0 => a - s0
  let T₂ : ℕ → ℕ := fun s0 => b - s0
  have hShells_at : ∀ (s0 : ℕ) (T : ℕ), s0 ∈ uNonRare → 75 * T0 n ≤ 100 * T → T ≤ T0 n + 13 →
      ∃ (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ),
        (∀ t' ∈ Ω, 1 ≤ t'.1.length ∧ t'.1.length ≤ 4 ∧
          (∀ s ∈ t'.1, A ≤ s ∧ s < t'.2) ∧
          A ≤ t'.2 ∧ t'.2 ≤ B ∧ 25 * T0 n / 100 ≤ t'.2 ∧ t'.1.sum + t'.2 = T) ∧
        (∀ t' ∈ Ω, 0 ≤ W t' ∧ W t' ≤ 20000 * (T0 n : ℝ) ^ (-(t'.1.length : ℤ))) ∧
        (∀ k ∈ Finset.Icc A B,
          (∑ t' ∈ Ω, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W t') = R_rem k) ∧
        (∀ j ∈ Finset.Icc A B, (∃ t' ∈ Ω, t'.2 = j) →
          (1 / 1000 : ℝ) * R_rem j ≤ ∑ t' ∈ Ω.filter (fun t' => t'.2 = j), W t') := by
    intro _s0 T _ hTlo hThi
    exact hShells (T0 n) T A B k_split R_rem hT0_Tmin hTlo hThi
      (by omega) (by omega) (by omega) (by omega) hk_lo hk_hi hR_B1 hR_B2 hR_B3
  have hT1_rng : ∀ s0 ∈ uNonRare, 75 * T0 n ≤ 100 * T₁ s0 ∧ T₁ s0 ≤ T0 n + 13 := by
    intro s0 hs0
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huNR_sub hs0)
    dsimp only [T₁]; omega
  have hT2_rng : ∀ s0 ∈ uNonRare, 75 * T0 n ≤ 100 * T₂ s0 ∧ T₂ s0 ≤ T0 n + 13 := by
    intro s0 hs0
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huNR_sub hs0)
    dsimp only [T₂]; omega
  let Ω₁ : ℕ → Finset (List ℕ × ℕ) := fun s0 =>
    if h : s0 ∈ uNonRare then (hShells_at s0 (T₁ s0) h (hT1_rng s0 h).1 (hT1_rng s0 h).2).choose else ∅
  let W₁ : ℕ → (List ℕ × ℕ) → ℝ := fun s0 =>
    if h : s0 ∈ uNonRare then (hShells_at s0 (T₁ s0) h (hT1_rng s0 h).1 (hT1_rng s0 h).2).choose_spec.choose else fun _ => 0
  let Ω₂ : ℕ → Finset (List ℕ × ℕ) := fun s0 =>
    if h : s0 ∈ uNonRare then (hShells_at s0 (T₂ s0) h (hT2_rng s0 h).1 (hT2_rng s0 h).2).choose else ∅
  let W₂ : ℕ → (List ℕ × ℕ) → ℝ := fun s0 =>
    if h : s0 ∈ uNonRare then (hShells_at s0 (T₂ s0) h (hT2_rng s0 h).1 (hT2_rng s0 h).2).choose_spec.choose else fun _ => 0
  have hΩ1_spec : ∀ s0 ∈ uNonRare,
      (∀ t' ∈ Ω₁ s0, 1 ≤ t'.1.length ∧ t'.1.length ≤ 4 ∧
        (∀ s ∈ t'.1, A ≤ s ∧ s < t'.2) ∧
        A ≤ t'.2 ∧ t'.2 ≤ B ∧ 25 * T0 n / 100 ≤ t'.2 ∧ t'.1.sum + t'.2 = T₁ s0) ∧
      (∀ t' ∈ Ω₁ s0, 0 ≤ W₁ s0 t' ∧ W₁ s0 t' ≤ 20000 * (T0 n : ℝ) ^ (-(t'.1.length : ℤ))) ∧
      (∀ k ∈ Finset.Icc A B,
        (∑ t' ∈ Ω₁ s0, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W₁ s0 t') = R_rem k) ∧
      (∀ j ∈ Finset.Icc A B, (∃ t' ∈ Ω₁ s0, t'.2 = j) →
        (1 / 1000 : ℝ) * R_rem j ≤ ∑ t' ∈ (Ω₁ s0).filter (fun t' => t'.2 = j), W₁ s0 t') := by
    intro s0 hs0; simp only [Ω₁, W₁, dite_eq_left hs0]
    exact (hShells_at s0 (T₁ s0) hs0 (hT1_rng s0 hs0).1 (hT1_rng s0 hs0).2).choose_spec.choose_spec
  have hΩ2_spec : ∀ s0 ∈ uNonRare,
      (∀ t' ∈ Ω₂ s0, 1 ≤ t'.1.length ∧ t'.1.length ≤ 4 ∧
        (∀ s ∈ t'.1, A ≤ s ∧ s < t'.2) ∧
        A ≤ t'.2 ∧ t'.2 ≤ B ∧ 25 * T0 n / 100 ≤ t'.2 ∧ t'.1.sum + t'.2 = T₂ s0) ∧
      (∀ t' ∈ Ω₂ s0, 0 ≤ W₂ s0 t' ∧ W₂ s0 t' ≤ 20000 * (T0 n : ℝ) ^ (-(t'.1.length : ℤ))) ∧
      (∀ k ∈ Finset.Icc A B,
        (∑ t' ∈ Ω₂ s0, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W₂ s0 t') = R_rem k) ∧
      (∀ j ∈ Finset.Icc A B, (∃ t' ∈ Ω₂ s0, t'.2 = j) →
        (1 / 1000 : ℝ) * R_rem j ≤ ∑ t' ∈ (Ω₂ s0).filter (fun t' => t'.2 = j), W₂ s0 t') := by
    intro s0 hs0; simp only [Ω₂, W₂, dite_eq_left hs0]
    exact (hShells_at s0 (T₂ s0) hs0 (hT2_rng s0 hs0).1 (hT2_rng s0 hs0).2).choose_spec.choose_spec
  let c₁ : ℕ → ℝ := fun s0 => (1 - θ) * U_rem s0 * (T₁ s0 : ℝ) * (t : ℝ) / W_rem
  let c₂ : ℕ → ℝ := fun s0 => θ * U_rem s0 * (T₂ s0 : ℝ) * (t : ℝ) / W_rem
  have hc1_nn : ∀ s0 ∈ uNonRare, 0 ≤ c₁ s0 := fun s0 hs0 => by
    dsimp only [c₁]; have := (hU_rem_spec s0 hs0).1; positivity
  have hc2_nn : ∀ s0 ∈ uNonRare, 0 ≤ c₂ s0 := fun s0 hs0 => by
    dsimp only [c₂]; have := (hU_rem_spec s0 hs0).1; positivity
  have hc_ub : ∀ s0 ∈ uNonRare, c₁ s0 ≤ 3 * (U_cnt s0 : ℝ) ∧ c₂ s0 ≤ 3 * (U_cnt s0 : ℝ) := by
    intro s0 hs0
    have hUr_nn := (hU_rem_spec s0 hs0).1
    have hUr_le := (hU_rem_spec s0 hs0).2.1
    have hT0_ge : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
    have hT1_le : (T₁ s0 : ℝ) ≤ (101 / 100 : ℝ) * (T0 n : ℝ) := by
      have h1 : (T₁ s0 : ℝ) ≤ (T0 n : ℝ) + 13 := by exact_mod_cast (hT1_rng s0 hs0).2
      linarith only [h1, hT0_ge]
    have hT2_le : (T₂ s0 : ℝ) ≤ (101 / 100 : ℝ) * (T0 n : ℝ) := by
      have h1 : (T₂ s0 : ℝ) ≤ (T0 n : ℝ) + 13 := by exact_mod_cast (hT2_rng s0 hs0).2
      linarith only [h1, hT0_ge]
    constructor
    · dsimp only [c₁]; rw [div_le_iff₀ hW_rem_pos]
      have h1 : (1 - θ) * U_rem s0 * (T₁ s0 : ℝ) * (t : ℝ) ≤
          (3 / 4 : ℝ) * (U_cnt s0 : ℝ) * ((101 / 100 : ℝ) * (T0 n : ℝ)) * (t : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by linarith only [hθ_lo]) hUr_le hUr_nn (by norm_num))
          hT1_le (Nat.cast_nonneg _) (by positivity)) ht_pos.le
      have h2 : 3 * (U_cnt s0 : ℝ) * ((33 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) ≤ 3 * (U_cnt s0 : ℝ) * W_rem :=
        mul_le_mul_of_nonneg_left hW_rem_lo (by positivity)
      have hnn : 0 ≤ (U_cnt s0 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by positivity
      nlinarith only [h1, h2, hnn]
    · dsimp only [c₂]; rw [div_le_iff₀ hW_rem_pos]
      have h1 : θ * U_rem s0 * (T₂ s0 : ℝ) * (t : ℝ) ≤
          (3 / 4 : ℝ) * (U_cnt s0 : ℝ) * ((101 / 100 : ℝ) * (T0 n : ℝ)) * (t : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hθ_hi hUr_le hUr_nn (by norm_num))
          hT2_le (Nat.cast_nonneg _) (by positivity)) ht_pos.le
      have h2 : 3 * (U_cnt s0 : ℝ) * ((33 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) ≤ 3 * (U_cnt s0 : ℝ) * W_rem :=
        mul_le_mul_of_nonneg_left hW_rem_lo (by positivity)
      have hnn : 0 ≤ (U_cnt s0 : ℝ) * (t : ℝ) * (T0 n : ℝ) := by positivity
      nlinarith only [h1, h2, hnn]
  have hc_lb : ∀ s0 ∈ uNonRare,
      (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ c₁ s0 ∧
      (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ c₂ s0 := by
    intro s0 hs0
    have hUrem_ge := (hU_rem_spec s0 hs0).2.2
    have hT1_ge : (74 / 100 : ℝ) * (T0 n : ℝ) ≤ (T₁ s0 : ℝ) := by
      have h1 := (hT1_rng s0 hs0).1
      have hnat : 74 * T0 n ≤ 100 * T₁ s0 := by omega
      have hR : (74 : ℝ) * (T0 n : ℝ) ≤ 100 * (T₁ s0 : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hT2_ge : (74 / 100 : ℝ) * (T0 n : ℝ) ≤ (T₂ s0 : ℝ) := by
      have h1 := (hT2_rng s0 hs0).1
      have hnat : 74 * T0 n ≤ 100 * T₂ s0 := by omega
      have hR : (74 : ℝ) * (T0 n : ℝ) ≤ 100 * (T₂ s0 : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    constructor
    · dsimp only [c₁]; rw [le_div_iff₀ hW_rem_pos]
      have h1' : (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) * W_rem ≤
          (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) * ((91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_rem_hi (by positivity)
      have h2' : (1 / 4 : ℝ) * ((1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * ((74 / 100 : ℝ) * (T0 n : ℝ)) * (t : ℝ) ≤
          (1 - θ) * U_rem s0 * (T₁ s0 : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by linarith only [hθ_hi]) hUrem_ge (by positivity) h1θ_nn)
          hT1_ge (by positivity) (mul_nonneg h1θ_nn (hU_rem_spec s0 hs0).1)) ht_pos.le
      have hrew1 : (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) * ((91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) =
          (182 / 100000000 : ℝ) * ((t : ℝ) ^ (2 : ℕ)) := by field_simp [hT0R_pos.ne']; ring
      have hrew2 : (1 / 4 : ℝ) * ((1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * ((74 / 100 : ℝ) * (T0 n : ℝ)) * (t : ℝ) =
          (185 / 100000000 : ℝ) * ((t : ℝ) ^ (2 : ℕ)) := by field_simp [hT0R_pos.ne']; ring
      have hnn : 0 ≤ (t : ℝ) ^ (2 : ℕ) := by positivity
      linarith only [h1', h2', hrew1, hrew2, hnn]
    · dsimp only [c₂]; rw [le_div_iff₀ hW_rem_pos]
      have h1' : (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) * W_rem ≤
          (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) * ((91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_rem_hi (by positivity)
      have h2' : (1 / 4 : ℝ) * ((1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * ((74 / 100 : ℝ) * (T0 n : ℝ)) * (t : ℝ) ≤
          θ * U_rem s0 * (T₂ s0 : ℝ) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hθ_lo hUrem_ge (by positivity) hθ_nn)
          hT2_ge (by positivity) (mul_nonneg hθ_nn (hU_rem_spec s0 hs0).1)) ht_pos.le
      have hrew1 : (2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ) * ((91 / 100 : ℝ) * (t : ℝ) * (T0 n : ℝ)) =
          (182 / 100000000 : ℝ) * ((t : ℝ) ^ (2 : ℕ)) := by field_simp [hT0R_pos.ne']; ring
      have hrew2 : (1 / 4 : ℝ) * ((1 / 100000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * ((74 / 100 : ℝ) * (T0 n : ℝ)) * (t : ℝ) =
          (185 / 100000000 : ℝ) * ((t : ℝ) ^ (2 : ℕ)) := by field_simp [hT0R_pos.ne']; ring
      have hnn : 0 ≤ (t : ℝ) ^ (2 : ℕ) := by positivity
      linarith only [h1', h2', hrew1, hrew2, hnn]
  have hc_sum_eq : ∑ s0 ∈ uNonRare, (c₁ s0 + c₂ s0) = (t : ℝ) := by
    have hpt : ∀ s0 ∈ uNonRare,
        c₁ s0 + c₂ s0 = ((t : ℝ) / W_rem) * (U_rem s0 * x_tgt - (s0 : ℝ) * U_rem s0) := by
      intro s0 hs0
      have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huNR_sub hs0)
      have hT1c : (T₁ s0 : ℝ) = (a : ℝ) - (s0 : ℝ) := by dsimp only [T₁]; rw [Nat.cast_sub (by omega)]
      have hT2c : (T₂ s0 : ℝ) = (b : ℝ) - (s0 : ℝ) := by dsimp only [T₂]; rw [Nat.cast_sub (by omega)]
      dsimp only [c₁, c₂]; rw [hT1c, hT2c, ← hθ_mix]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 : M_rem * x_tgt - U_rem_wt = W_rem := by
      dsimp only [x_tgt]; rw [mul_div_cancel₀ _ hM_rem_pos.ne']; ring
    change ((t : ℝ) / W_rem) * (M_rem * x_tgt - U_rem_wt) = (t : ℝ)
    rw [h1]; field_simp [hW_rem_pos.ne']
  let liftSpec : ℕ → (List ℕ × ℕ) → TupleSpec := fun s0 t' => ⟨s0, t'.1, t'.2⟩
  let mainTuples : Finset TupleSpec :=
    uNonRare.biUnion fun s0 => (Ω₁ s0).image (liftSpec s0) ∪ (Ω₂ s0).image (liftSpec s0)
  let w_main : TupleSpec → ℝ := fun τ =>
    if τ.uShell ∈ uNonRare then
      (if (τ.midShells, τ.finShell) ∈ Ω₁ τ.uShell then c₁ τ.uShell * W₁ τ.uShell (τ.midShells, τ.finShell) else 0) +
      (if (τ.midShells, τ.finShell) ∈ Ω₂ τ.uShell then c₂ τ.uShell * W₂ τ.uShell (τ.midShells, τ.finShell) else 0)
    else 0
  have hΩ_disj : ∀ s0 ∈ uNonRare, Disjoint (Ω₁ s0) (Ω₂ s0) := by
    intro s0 hs0
    rw [Finset.disjoint_left]
    intro t' h1 h2
    have hs1 := ((hΩ1_spec s0 hs0).1 t' h1).2.2.2.2.2.2
    have hs2 := ((hΩ2_spec s0 hs0).1 t' h2).2.2.2.2.2.2
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huNR_sub hs0)
    dsimp only [T₁, T₂] at hs1 hs2; omega
  have hsum_main : ∀ f : TupleSpec → ℝ,
      ∑ τ ∈ mainTuples, f τ * w_main τ =
        ∑ s0 ∈ uNonRare,
          (c₁ s0 * ∑ t' ∈ Ω₁ s0, f (liftSpec s0 t') * W₁ s0 t' +
           c₂ s0 * ∑ t' ∈ Ω₂ s0, f (liftSpec s0 t') * W₂ s0 t') := by
    intro f
    dsimp only [mainTuples]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s0 hs0 => ?_
      have hdisj_img : Disjoint ((Ω₁ s0).image (liftSpec s0)) ((Ω₂ s0).image (liftSpec s0)) := by
        rw [Finset.disjoint_left]
        intro τ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨t1, ht1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨t2, ht2, hEq⟩
        have htEq : t2 = t1 := by
          cases t1; cases t2
          have hA := congrArg TupleSpec.midShells hEq
          have hB := congrArg TupleSpec.finShell hEq
          simp only [liftSpec] at hA hB
          exact Prod.ext hA hB
        subst htEq; exact Finset.disjoint_left.mp (hΩ_disj s0 hs0) ht1 ht2
      have hinj : ∀ (Ω : Finset (List ℕ × ℕ)), Set.InjOn (liftSpec s0) (↑Ω) := by
        intro Ω t1 _ t2 _ hEq
        cases t1; cases t2
        have hA := congrArg TupleSpec.midShells hEq
        have hB := congrArg TupleSpec.finShell hEq
        simp only [liftSpec] at hA hB
        exact Prod.ext hA hB
      rw [Finset.sum_union hdisj_img, Finset.sum_image (hinj _), Finset.sum_image (hinj _),
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun t' ht' => ?_
        have hnot2 : t' ∉ Ω₂ s0 := Finset.disjoint_left.mp (hΩ_disj s0 hs0) ht'
        simp only [w_main, liftSpec, ite_eq_left hs0, ite_eq_left ht', ite_eq_right hnot2, add_zero]; ring
      · refine Finset.sum_congr rfl fun t' ht' => ?_
        have hnot1 : t' ∉ Ω₁ s0 := Finset.disjoint_right.mp (hΩ_disj s0 hs0) ht'
        simp only [w_main, liftSpec, ite_eq_left hs0, ite_eq_right hnot1, ite_eq_left ht', zero_add]; ring
    · intro s1 _ s2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro τ h1 h2
      have hu1 : τ.uShell = s1 := by
        rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
      have hu2 : τ.uShell = s2 := by
        rcases Finset.mem_union.mp h2 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
      exact hne (hu1.symm.trans hu2)
  have hW_sum_R : ∑ k ∈ Finset.Icc A B, (k : ℝ) * R_rem k = W_rem / (t : ℝ) := by
    dsimp only [W_rem, R_rem]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hW1_tot : ∀ s0 ∈ uNonRare, ∑ t' ∈ Ω₁ s0, W₁ s0 t' = W_rem / ((t : ℝ) * (T₁ s0 : ℝ)) := by
    intro s0 hs0
    have hTpos : 0 < T₁ s0 := by have := (hT1_rng s0 hs0).1; omega
    have h := shells_total_mass hTpos
      (fun t' ht' => by
        rcases (hΩ1_spec s0 hs0).1 t' ht' with ⟨_, _, hm, ha', hb', _, hsum⟩
        exact ⟨hm, ha', hb', hsum⟩) (hΩ1_spec s0 hs0).2.2.1
    rw [hW_sum_R, div_div] at h; exact h
  have hW2_tot : ∀ s0 ∈ uNonRare, ∑ t' ∈ Ω₂ s0, W₂ s0 t' = W_rem / ((t : ℝ) * (T₂ s0 : ℝ)) := by
    intro s0 hs0
    have hTpos : 0 < T₂ s0 := by have := (hT2_rng s0 hs0).1; omega
    have h := shells_total_mass hTpos
      (fun t' ht' => by
        rcases (hΩ2_spec s0 hs0).1 t' ht' with ⟨_, _, hm, ha', hb', _, hsum⟩
        exact ⟨hm, ha', hb', hsum⟩) (hΩ2_spec s0 hs0).2.2.1
    rw [hW_sum_R, div_div] at h; exact h
  refine ⟨mainTuples, w_main, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨s0, hs0, hmem⟩
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huNR_sub hs0)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t', ht', rfl⟩
      rcases (hΩ1_spec s0 hs0).1 t' ht' with ⟨hl1, hl4, hmid, _, hb', h25, hsum⟩
      dsimp only [liftSpec, T₁] at hsum ⊢
      exact ⟨hs0, Finset.mem_Icc.mpr ⟨h25, hb'⟩, hl1, hl4, hmid, by omega, by omega⟩
    · rcases Finset.mem_image.mp h2 with ⟨t', ht', rfl⟩
      rcases (hΩ2_spec s0 hs0).1 t' ht' with ⟨hl1, hl4, hmid, _, hb', h25, hsum⟩
      dsimp only [liftSpec, T₂] at hsum ⊢
      exact ⟨hs0, Finset.mem_Icc.mpr ⟨h25, hb'⟩, hl1, hl4, hmid, by omega, by omega⟩
  · intro τ hnot
    by_cases h1 : τ.uShell ∈ uNonRare
    · simp only [w_main, ite_eq_left h1]
      have hnot1 : (τ.midShells, τ.finShell) ∉ Ω₁ τ.uShell := fun h2 =>
        hnot (Finset.mem_biUnion.mpr ⟨τ.uShell, h1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(τ.midShells, τ.finShell), h2, by cases τ; rfl⟩)⟩)
      have hnot2 : (τ.midShells, τ.finShell) ∉ Ω₂ τ.uShell := fun h3 =>
        hnot (Finset.mem_biUnion.mpr ⟨τ.uShell, h1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(τ.midShells, τ.finShell), h3, by cases τ; rfl⟩)⟩)
      rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
    · simp only [w_main, ite_eq_right h1]
  · intro τ
    by_cases h1 : τ.uShell ∈ uNonRare
    · simp only [w_main, ite_eq_left h1]
      constructor
      · refine add_nonneg ?_ ?_
        · by_cases h2 : (τ.midShells, τ.finShell) ∈ Ω₁ τ.uShell
          · rw [ite_eq_left h2]; exact mul_nonneg (hc1_nn _ h1) ((hΩ1_spec _ h1).2.1 _ h2).1
          · rw [ite_eq_right h2]
        · by_cases h3 : (τ.midShells, τ.finShell) ∈ Ω₂ τ.uShell
          · rw [ite_eq_left h3]; exact mul_nonneg (hc2_nn _ h1) ((hΩ2_spec _ h1).2.1 _ h3).1
          · rw [ite_eq_right h3]
      · by_cases h2 : (τ.midShells, τ.finShell) ∈ Ω₁ τ.uShell
        · have hnot3 : (τ.midShells, τ.finShell) ∉ Ω₂ τ.uShell :=
            Finset.disjoint_left.mp (hΩ_disj _ h1) h2
          rw [ite_eq_left h2, ite_eq_right hnot3, add_zero]
          have hA := (hc_ub _ h1).1
          have hB := ((hΩ1_spec _ h1).2.1 _ h2).2
          have hnn := ((hΩ1_spec _ h1).2.1 _ h2).1
          have hmul := mul_le_mul hA hB hnn (by positivity)
          linarith only [hmul, show 3 * (U_cnt τ.uShell : ℝ) * (20000 * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ))) =
            60000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) by ring]
        · rw [ite_eq_right h2, zero_add]
          by_cases h3 : (τ.midShells, τ.finShell) ∈ Ω₂ τ.uShell
          · rw [ite_eq_left h3]
            have hA := (hc_ub _ h1).2
            have hB := ((hΩ2_spec _ h1).2.1 _ h3).2
            have hnn := ((hΩ2_spec _ h1).2.1 _ h3).1
            have hmul := mul_le_mul hA hB hnn (by positivity)
            linarith only [hmul, show 3 * (U_cnt τ.uShell : ℝ) * (20000 * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ))) =
              60000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) by ring]
          · rw [ite_eq_right h3]; positivity
    · simp only [w_main, ite_eq_right h1]; exact ⟨le_refl 0, by positivity⟩
  · intro s0
    rw [hsum_main]
    have hpt : ∀ s1 ∈ uNonRare,
        c₁ s1 * ∑ t' ∈ Ω₁ s1, (if (liftSpec s1 t').uShell = s0 then (1 : ℝ) else 0) * W₁ s1 t' +
        c₂ s1 * ∑ t' ∈ Ω₂ s1, (if (liftSpec s1 t').uShell = s0 then (1 : ℝ) else 0) * W₂ s1 t' =
          if s1 = s0 then U_rem s0 else 0 := by
      intro s1 hs1
      by_cases heq : s1 = s0
      · subst heq; rw [ite_eq_left rfl]
        have hT1pos : (0 : ℝ) < (T₁ s1 : ℝ) := Nat.cast_pos.mpr (by have := (hT1_rng s1 hs1).1; omega)
        have hT2pos : (0 : ℝ) < (T₂ s1 : ℝ) := Nat.cast_pos.mpr (by have := (hT2_rng s1 hs1).1; omega)
        simp only [liftSpec, ite_true, one_mul, hW1_tot s1 hs1, hW2_tot s1 hs1]
        dsimp only [c₁, c₂]
        field_simp [hW_rem_pos.ne', ht_pos.ne', hT1pos.ne', hT2pos.ne']; ring
      · rw [ite_eq_right heq]; simp [liftSpec, heq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
  · intro s hsAB
    rw [hsum_main]
    have hpt : ∀ s0 ∈ uNonRare,
        c₁ s0 * ∑ t' ∈ Ω₁ s0, (tupleCoeff (liftSpec s0 t') s : ℝ) * W₁ s0 t' +
        c₂ s0 * ∑ t' ∈ Ω₂ s0, (tupleCoeff (liftSpec s0 t') s : ℝ) * W₂ s0 t' =
          (c₁ s0 + c₂ s0) * R_rem s := by
      intro s0 hs0
      have h1 := (hΩ1_spec s0 hs0).2.2.1 s hsAB
      have h2 := (hΩ2_spec s0 hs0).2.2.1 s hsAB
      change c₁ s0 * (∑ t' ∈ Ω₁ s0, ((t'.1.count s + if t'.2 = s then 1 else 0 : ℕ) : ℝ) * W₁ s0 t') +
        c₂ s0 * (∑ t' ∈ Ω₂ s0, ((t'.1.count s + if t'.2 = s then 1 else 0 : ℕ) : ℝ) * W₂ s0 t') =
          (c₁ s0 + c₂ s0) * R_rem s
      rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hc_sum_eq]
    dsimp only [R_rem]; field_simp [ht_pos.ne']
  · intro τ₀ hτ₀
    rcases Finset.mem_biUnion.mp hτ₀ with ⟨s0, hs0, hmem⟩
    have hjAB : τ₀.finShell ∈ Finset.Icc A B := by
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t', ht', rfl⟩
        rcases (hΩ1_spec s0 hs0).1 t' ht' with ⟨_, _, _, ha', hb', _, _⟩
        exact Finset.mem_Icc.mpr ⟨ha', hb'⟩
      · rcases Finset.mem_image.mp h2 with ⟨t', ht', rfl⟩
        rcases (hΩ2_spec s0 hs0).1 t' ht' with ⟨_, _, _, ha', hb', _, _⟩
        exact Finset.mem_Icc.mpr ⟨ha', hb'⟩
    rw [hsum_main]
    have hterm_nn : ∀ s1 ∈ uNonRare,
        0 ≤ c₁ s1 * ∑ t' ∈ Ω₁ s1, (if (liftSpec s1 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₁ s1 t' +
            c₂ s1 * ∑ t' ∈ Ω₂ s1, (if (liftSpec s1 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₂ s1 t' :=
      fun s1 hs1 => add_nonneg
        (mul_nonneg (hc1_nn s1 hs1) (Finset.sum_nonneg fun t' ht' => mul_nonneg (by split_ifs <;> norm_num) ((hΩ1_spec s1 hs1).2.1 t' ht').1))
        (mul_nonneg (hc2_nn s1 hs1) (Finset.sum_nonneg fun t' ht' => mul_nonneg (by split_ifs <;> norm_num) ((hΩ2_spec s1 hs1).2.1 t' ht').1))
    have hsingle : c₁ s0 * ∑ t' ∈ Ω₁ s0, (if (liftSpec s0 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₁ s0 t' +
        c₂ s0 * ∑ t' ∈ Ω₂ s0, (if (liftSpec s0 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₂ s0 t' ≤
        ∑ s1 ∈ uNonRare,
          (c₁ s1 * ∑ t' ∈ Ω₁ s1, (if (liftSpec s1 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₁ s1 t' +
           c₂ s1 * ∑ t' ∈ Ω₂ s1, (if (liftSpec s1 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₂ s1 t') :=
      Finset.single_le_sum hterm_nn hs0
    have hR_lb := hR_rem_ge τ₀.finShell hjAB
    have hprod_lb : (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
        ((2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * ((1 / 1000 : ℝ) * ((24 / 100 : ℝ) / (T0 n : ℝ))) := by
      have hrew : ((2 / 1000000 : ℝ) * (t : ℝ) / (T0 n : ℝ)) * ((1 / 1000 : ℝ) * ((24 / 100 : ℝ) / (T0 n : ℝ))) =
          (48 / 100000000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) := by
        field_simp [hT0R_pos.ne']; ring
      have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by positivity
      linarith only [hrew, hnn,
        show (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) =
          (4 / 10000000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring]
    have hmain_lb : (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
        c₁ s0 * ∑ t' ∈ Ω₁ s0, (if (liftSpec s0 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₁ s0 t' +
        c₂ s0 * ∑ t' ∈ Ω₂ s0, (if (liftSpec s0 t').finShell = τ₀.finShell then (1 : ℝ) else 0) * W₂ s0 t' := by
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t', ht', rfl⟩
        have hW := (hΩ1_spec s0 hs0).2.2.2 t'.2 hjAB ⟨t', ht', rfl⟩
        have hfilt1 : ∑ t1 ∈ Ω₁ s0, (if (liftSpec s0 t1).finShell = t'.2 then (1 : ℝ) else 0) * W₁ s0 t1 =
            ∑ t1 ∈ (Ω₁ s0).filter (fun t1 => t1.2 = t'.2), W₁ s0 t1 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t1 _ => by simp only [liftSpec]; split_ifs <;> simp
        have hnn2 : 0 ≤ c₂ s0 * ∑ t1 ∈ Ω₂ s0, (if (liftSpec s0 t1).finShell = t'.2 then (1 : ℝ) else 0) * W₂ s0 t1 :=
          mul_nonneg (hc2_nn s0 hs0) (Finset.sum_nonneg fun t1 ht1 => mul_nonneg (by split_ifs <;> norm_num) ((hΩ2_spec s0 hs0).2.1 t1 ht1).1)
        have hmul := mul_le_mul (hc_lb s0 hs0).1
          ((mul_le_mul_of_nonneg_left hR_lb (by norm_num)).trans hW) (by positivity) (hc1_nn s0 hs0)
        rw [hfilt1]; linarith only [hprod_lb, hmul, hnn2]
      · rcases Finset.mem_image.mp h2 with ⟨t', ht', rfl⟩
        have hW := (hΩ2_spec s0 hs0).2.2.2 t'.2 hjAB ⟨t', ht', rfl⟩
        have hfilt2 : ∑ t1 ∈ Ω₂ s0, (if (liftSpec s0 t1).finShell = t'.2 then (1 : ℝ) else 0) * W₂ s0 t1 =
            ∑ t1 ∈ (Ω₂ s0).filter (fun t1 => t1.2 = t'.2), W₂ s0 t1 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t1 _ => by simp only [liftSpec]; split_ifs <;> simp
        have hnn1 : 0 ≤ c₁ s0 * ∑ t1 ∈ Ω₁ s0, (if (liftSpec s0 t1).finShell = t'.2 then (1 : ℝ) else 0) * W₁ s0 t1 :=
          mul_nonneg (hc1_nn s0 hs0) (Finset.sum_nonneg fun t1 ht1 => mul_nonneg (by split_ifs <;> norm_num) ((hΩ1_spec s0 hs0).2.1 t1 ht1).1)
        have hmul := mul_le_mul (hc_lb s0 hs0).2
          ((mul_le_mul_of_nonneg_left hR_lb (by norm_num)).trans hW) (by positivity) (hc2_nn s0 hs0)
        rw [hfilt2]; linarith only [hprod_lb, hmul, hnn1]
    exact hmain_lb.trans hsingle

/-- Step 7.3b: Build the full continuous tuple plan `(Γ, w)` combining `w_boot`, `w_rare`, and
`hShells` on `uNonRare` with exact `uShells`, `S_up`, and `S_lo` (`+ L_slack`) balances. -/
private lemma build_continuous_tuple_plan {n t T_min M' : ℕ} {U_cnt E_tgt : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hShells : ∀ (T0 T A B k_split : ℕ) (R : ℕ → ℝ),
      T_min ≤ T0 →
      75 * T0 ≤ 100 * T → T ≤ T0 + 13 →
      6 * T0 / 100 - 2 ≤ A → A ≤ 6 * T0 / 100 + 2 →
      65 * T0 / 100 - 2 ≤ B → B ≤ 65 * T0 / 100 + 2 →
      35 * T0 / 100 - 2 ≤ k_split → k_split ≤ 35 * T0 / 100 + 2 →
      (∀ k, A ≤ k → k < k_split →
        let b : ℝ := (k : ℝ) / (T0 : ℝ)
        |(k : ℝ) * R k - (1 - b / (1 - b))| ≤ (55 / 1000 : ℝ) * (b / (1 - b)) + (6 / 1000 : ℝ)) →
      (∀ k, k_split ≤ k → k ≤ k_split + 7 →
        (24 / 100 : ℝ) ≤ (k : ℝ) * R k ∧ (k : ℝ) * R k ≤ (101 / 100 : ℝ)) →
      (∀ k, k_split + 7 < k → k ≤ B →
        |(k : ℝ) * R k - (9875 / 10000 : ℝ)| ≤ (21 / 1000 : ℝ)) →
      ∃ (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ),
        (∀ t' ∈ Ω, 1 ≤ t'.1.length ∧ t'.1.length ≤ 4 ∧
          (∀ s ∈ t'.1, A ≤ s ∧ s < t'.2) ∧
          A ≤ t'.2 ∧ t'.2 ≤ B ∧ 25 * T0 / 100 ≤ t'.2 ∧ t'.1.sum + t'.2 = T) ∧
        (∀ t' ∈ Ω, 0 ≤ W t' ∧ W t' ≤ 20000 * (T0 : ℝ) ^ (-(t'.1.length : ℤ))) ∧
        (∀ k ∈ Finset.Icc A B,
          (∑ t' ∈ Ω, ((t'.1.count k + if t'.2 = k then 1 else 0 : ℕ) : ℝ) * W t') = R k) ∧
        (∀ j ∈ Finset.Icc A B, (∃ t' ∈ Ω, t'.2 = j) →
          (1 / 1000 : ℝ) * R j ≤ ∑ t' ∈ Ω.filter (fun t' => t'.2 = j), W t'))
    (hM'_lo : (444 / 1000 : ℝ) * (t : ℝ) ≤ (M' : ℝ))
    (hM'_hi : (M' : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ))
    (uShells : Finset ℕ) (huShells_sub : uShells ⊆ Finset.Iic (T0 n / 4))
    (hU_sum : ∑ s0 ∈ uShells, U_cnt s0 = M')
    (hWin_lo : (M' : ℝ) * ((T0 n : ℝ) + 2) ≤
      ((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) +
      ((∑ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), s * E_tgt s : ℕ) : ℝ))
    (hWin_hi : ((∑ s0 ∈ uShells, s0 * U_cnt s0 : ℕ) : ℝ) +
      ((∑ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1), s * E_tgt s : ℕ) : ℝ) ≤
      (M' : ℝ) * ((T0 n : ℝ) + 10))
    (hB1 : ∀ s, 6 * T0 n / 100 + 1 ≤ s → s < microShell (n / Erdos390UpperMid.Y n) →
      let b : ℝ := (s : ℝ) / (T0 n : ℝ)
      |(s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) - (1 - b / (1 - b))| ≤
        (55 / 1000 : ℝ) * (b / (1 - b)) + (5 / 1000 : ℝ))
    (hB2 : ∀ s, microShell (n / Erdos390UpperMid.Y n) ≤ s → s ≤ microShell (n / Erdos390UpperMid.Y n) + 7 →
      (245 / 1000 : ℝ) ≤ (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) ∧
      (s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) ≤ (1006 / 1000 : ℝ))
    (hB3 : ∀ s, microShell (n / Erdos390UpperMid.Y n) + 7 < s → s ≤ microShell (Erdos390UpperMid.Y n) - 1 →
      |(s : ℝ) * ((E_tgt s : ℝ) / (t : ℝ)) - (9875 / 10000 : ℝ)| ≤ (19 / 1000 : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let S_lo := Finset.Icc A (k_split + 7)
    let S_up := Finset.Ioc (k_split + 7) B
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    let L_slack := 100 * T0 n * Γ_max
    let K_res := 10 * T0 n * Γ_max
    ∃ (Γ : Finset TupleSpec) (w : TupleSpec → ℝ) (s0_star : ℕ) (low_rep up_rep : ℕ → TupleSpec),
      s0_star ∈ uShells ∧
      (∀ τ ∈ Γ, τ.uShell ∈ uShells ∧
        τ.finShell ∈ Finset.Icc (25 * T0 n / 100) B ∧
        1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ 4 ∧
        (∀ s ∈ τ.midShells, A ≤ s ∧ s < τ.finShell) ∧
        T0 n ≤ τ.uShell + τ.midShells.sum + τ.finShell ∧
        τ.uShell + τ.midShells.sum + τ.finShell ≤ T0 n + 13) ∧
      (∀ τ ∈ Γ, 0 ≤ w τ ∧
        w τ ≤ 70000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ))) ∧
      (∀ s0 ∈ uShells, low_rep s0 ∈ Γ ∧ (low_rep s0).uShell = s0 ∧
        (low_rep s0).finShell = k_split ∧ (low_rep s0).midShells.length = 2 ∧
        (∀ s ∈ S_up, tupleCoeff (low_rep s0) s = 0) ∧
        (∀ s ∈ S_lo, tupleCoeff (low_rep s0) s ≤ 3)) ∧
      (∀ s ∈ S_up, up_rep s ∈ Γ ∧ (up_rep s).uShell = s0_star ∧
        (up_rep s).finShell = s ∧ (up_rep s).midShells.length ≤ 2 ∧
        (∀ s' ∈ S_up, tupleCoeff (up_rep s) s' = if s' = s then 1 else 0) ∧
        (∀ s' ∈ S_lo, tupleCoeff (up_rep s) s' ≤ 2)) ∧
      (∀ s0 ∈ uShells, ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), w τ = (U_cnt s0 : ℝ)) ∧
      (∀ s ∈ S_up, ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ = (E_tgt s : ℝ)) ∧
      (∀ s ∈ S_lo, ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ + (L_slack : ℝ) = (E_tgt s : ℝ)) ∧
      K_res ≤ ⌊w (low_rep s0_star)⌋₊ ∧
      (∀ j ∈ Finset.Icc k_split (52 * T0 n / 100),
        (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), w τ) ∧
      (∀ j ∈ Γ.image (·.finShell), j < k_split →
        (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), w τ) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set S_lo := Finset.Icc A (k_split + 7)
  set S_up := Finset.Ioc (k_split + 7) B
  set Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  set L_slack := 100 * T0 n * Γ_max
  set K_res := 10 * T0 n * Γ_max
  set U_cut := ⌊(M' : ℝ) / (40000 * (T0 n : ℝ))⌋₊
  set uRare := uShells.filter (fun s0 => U_cnt s0 ≤ U_cut)
  set uNonRare := uShells.filter (fun s0 => U_cut < U_cnt s0)
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨s0_star, bootTuples, rareTuples, w_boot, w_rare, a, b, θ,
    hs0_star, hUstar_gt, hboot_val, hboot_out, hboot_bd, hrare_val, hrare_out, hrare_bd,
    hlow_w, _hboot_tot_U, hrare_u, hboot_fin, hR_B1, hR_B2, hR_B3, hR_rem_ge,
    ha_ge, hb_le, hb_eq, hθ_lo, hθ_hi, hθ_mix, hU_rem_spec, hM_rem_pos, hW_rem_lo, hW_rem_hi⟩ :=
    prepare_residual_shells_profile env hM'_lo hM'_hi uShells huShells_sub hU_sum
      hWin_lo hWin_hi hB1 hB2 hB3
  have hs0_nr : s0_star ∈ uNonRare := Finset.mem_filter.mpr ⟨hs0_star, hUstar_gt⟩
  have hs0_le : s0_star ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub hs0_star)
  have hpart_U : uShells = uRare ∪ uNonRare := by
    ext s0; simp only [uRare, uNonRare, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; rcases le_or_gt (U_cnt s0) U_cut with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_U : Disjoint uRare uNonRare := by
    rw [Finset.disjoint_left]; intro s0 h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  let w_boot_coeff : ℕ → ℝ := fun k => ∑ τ ∈ bootTuples, (tupleCoeff τ k : ℝ) * w_boot τ
  let w_rare_coeff : ℕ → ℝ := fun k => ∑ τ ∈ rareTuples, (tupleCoeff τ k : ℝ) * w_rare τ
  let E_rem : ℕ → ℝ := fun k =>
    (E_tgt k : ℝ) - (if k ∈ S_lo then (L_slack : ℝ) else 0) - w_boot_coeff k - w_rare_coeff k
  let w_boot_tot : ℝ := ∑ τ ∈ bootTuples, w_boot τ
  let U_rem : ℕ → ℝ := fun s0 => (U_cnt s0 : ℝ) - if s0 = s0_star then w_boot_tot else 0
  have huNR_sub : uNonRare ⊆ Finset.Iic (T0 n / 4) := (Finset.filter_subset _ _).trans huShells_sub
  obtain ⟨mainTuples, w_main, hmain_val, hwmain_out, hmain_bd, hmain_u, hmain_E, hmain_fin⟩ :=
    build_main_shells_family env hShells uNonRare huNR_sub
      hR_B1 hR_B2 hR_B3 hR_rem_ge ha_ge hb_le hb_eq hθ_lo hθ_hi hθ_mix
      hU_rem_spec hM_rem_pos hW_rem_lo hW_rem_hi
  let low_rep : ℕ → TupleSpec := fun s0 =>
    let S := T0 n + 6 - s0 - k_split
    ⟨s0, [S / 2, S - S / 2], k_split⟩
  let up_rep : ℕ → TupleSpec := fun j =>
    let S := T0 n + 6 - s0_star - j
    if S < k_split then ⟨s0_star, [S], j⟩ else ⟨s0_star, [S / 2, S - S / 2], j⟩
  let Γ : Finset TupleSpec :=
    bootTuples ∪ rareTuples ∪ mainTuples ∪ uShells.image low_rep ∪ S_up.image up_rep
  let w : TupleSpec → ℝ := fun τ => w_boot τ + w_rare τ + w_main τ
  have hsum_Γ : ∀ f : TupleSpec → ℝ,
      ∑ τ ∈ Γ, f τ * w τ =
        (∑ τ ∈ bootTuples, f τ * w_boot τ) +
        (∑ τ ∈ rareTuples, f τ * w_rare τ) +
        (∑ τ ∈ mainTuples, f τ * w_main τ) := by
    intro f
    have hsplit : ∑ τ ∈ Γ, f τ * w τ =
        (∑ τ ∈ Γ, f τ * w_boot τ) + (∑ τ ∈ Γ, f τ * w_rare τ) + (∑ τ ∈ Γ, f τ * w_main τ) := by
      simp only [w, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hsub1 : bootTuples ⊆ Γ := fun τ h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hsub2 : rareTuples ⊆ Γ := fun τ h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hsub3 : mainTuples ⊆ Γ := fun τ h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    rw [Finset.sum_subset hsub1 (fun τ _ h => by rw [hboot_out τ h, mul_zero]),
      Finset.sum_subset hsub2 (fun τ _ h => by rw [hrare_out τ h, mul_zero]),
      Finset.sum_subset hsub3 (fun τ _ h => by rw [hwmain_out τ h, mul_zero])]
  refine ⟨Γ, w, s0_star, low_rep, up_rep, hs0_star, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Validity of `Γ`
    intro τ hτ
    simp only [Γ, Finset.mem_union] at hτ
    rcases hτ with (((h | h) | h) | h) | h
    · rcases hboot_val τ h with ⟨hu, hfin, hlen, hmid, hsum⟩
      rcases Finset.mem_Icc.mp hfin with ⟨h1, h2⟩
      change k_split ≤ τ.finShell at h1
      refine ⟨hu.symm ▸ hs0_star, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega,
        fun s hs => ⟨(hmid s hs).1, by have hlt' : s < k_split := (hmid s hs).2; omega⟩,
        by omega, by omega⟩
    · rcases hrare_val τ h with ⟨hu, hfin, hlen, hmid, hsum⟩
      rcases Finset.mem_Icc.mp hfin with ⟨h1, h2⟩
      refine ⟨(Finset.mem_filter.mp hu).1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega,
        fun s hs => ⟨(hmid s hs).1, by have hlt' : s < k_split := (hmid s hs).2; omega⟩,
        by omega, by omega⟩
    · rcases hmain_val τ h with ⟨hu, hfin, hl1, hl4, hmid, hsum1, hsum2⟩
      exact ⟨(Finset.mem_filter.mp hu).1, hfin, hl1, hl4, hmid, hsum1, hsum2⟩
    · rcases Finset.mem_image.mp h with ⟨s0, hs0, rfl⟩
      have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub hs0)
      simp only [low_rep]
      refine ⟨hs0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp, by simp, ?_, ?_, ?_⟩
      · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> omega
      · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
      · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
      rcases Finset.mem_Ioc.mp hj with ⟨h1, h2⟩
      dsimp only [up_rep]
      by_cases hlt : T0 n + 6 - s0_star - j < k_split
      · rw [ite_eq_left hlt]; dsimp only
        refine ⟨hs0_star, Finset.mem_Icc.mpr ⟨by omega, h2⟩, by simp, by simp, ?_, ?_, ?_⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
      · rw [ite_eq_right hlt]; dsimp only
        refine ⟨hs0_star, Finset.mem_Icc.mpr ⟨by omega, h2⟩, by simp, by simp, ?_, ?_, ?_⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> omega
        · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
  · -- 2. Nonnegativity and per-tuple upper bound `w τ ≤ 70000 * U_cnt τ.uShell * T0^{-m}`
    intro τ _
    have hwb_nn : 0 ≤ w_boot τ := by
      by_cases h : τ ∈ bootTuples
      · exact (hboot_bd τ h).1
      · rw [hboot_out τ h]
    have hwr_nn : 0 ≤ w_rare τ := by
      by_cases h : τ ∈ rareTuples
      · exact (hrare_bd τ h).1
      · rw [hrare_out τ h]
    have hwm_nn : 0 ≤ w_main τ := (hmain_bd τ).1
    refine ⟨by dsimp only [w]; linarith only [hwb_nn, hwr_nn, hwm_nn], ?_⟩
    have hwb_ub : w_boot τ ≤ (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by
      by_cases h : τ ∈ bootTuples
      · have h1 := (hboot_val τ h).1
        have h2 := (hboot_val τ h).2.2.1
        rw [h1, h2]; exact (hboot_bd τ h).2
      · rw [hboot_out τ h]; positivity
    have hwr_ub : w_rare τ ≤ 1000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by
      by_cases h : τ ∈ rareTuples
      · have h2 := (hrare_val τ h).2.2.1
        rw [h2]; exact (hrare_bd τ h).2
      · rw [hrare_out τ h]; positivity
    have hwm_ub : w_main τ ≤ 60000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) :=
      (hmain_bd τ).2
    have hnn_term : 0 ≤ (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by positivity
    dsimp only [w]; linarith only [hwb_ub, hwr_ub, hwm_ub, hnn_term]
  · -- 3. `low_rep` properties
    intro s0 hs0
    have hs0_le' : s0 ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub hs0)
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s0, hs0, rfl⟩)),
      rfl, rfl, rfl, ?_, ?_⟩
    · intro s hs
      have h1 := (Finset.mem_Ioc.mp hs).1
      dsimp only [tupleCoeff, low_rep]
      rw [List.count_eq_zero.mpr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
        ite_eq_right (by omega)]
    · intro s _
      dsimp only [tupleCoeff, low_rep]
      have h1 : ([(T0 n + 6 - s0 - k_split) / 2, (T0 n + 6 - s0 - k_split) - (T0 n + 6 - s0 - k_split) / 2] : List ℕ).count s ≤ 2 :=
        List.count_le_length
      split_ifs <;> omega
  · -- 4. `up_rep` properties
    intro j hj
    rcases Finset.mem_Ioc.mp hj with ⟨h1, h2⟩
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩), ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [up_rep]; split_ifs <;> rfl
    · dsimp only [up_rep]; split_ifs <;> rfl
    · dsimp only [up_rep]; split_ifs <;> simp
    · intro s' hs'
      have h1' := (Finset.mem_Ioc.mp hs').1
      dsimp only [up_rep]
      by_cases hlt : T0 n + 6 - s0_star - j < k_split
      · rw [ite_eq_left hlt]; dsimp only [tupleCoeff]
        rw [List.count_eq_zero.mpr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), zero_add]
        by_cases heq : s' = j
        · subst heq; simp
        · simp [heq, Ne.symm heq]
      · rw [ite_eq_right hlt]; dsimp only [tupleCoeff]
        rw [List.count_eq_zero.mpr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), zero_add]
        by_cases heq : s' = j
        · subst heq; simp
        · simp [heq, Ne.symm heq]
    · intro s' hs'
      have h2' := (Finset.mem_Icc.mp hs').2
      dsimp only [up_rep]
      by_cases hlt : T0 n + 6 - s0_star - j < k_split
      · rw [ite_eq_left hlt]; dsimp only [tupleCoeff]
        rw [ite_eq_right (by omega), add_zero]; exact List.count_le_length.trans (by simp)
      · rw [ite_eq_right hlt]; dsimp only [tupleCoeff]
        rw [ite_eq_right (by omega), add_zero]; exact List.count_le_length.trans (by simp)
  · -- 5. Exact `uShells` balance
    intro s0 hs0
    have hfilt : ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), w τ =
        ∑ τ ∈ Γ, (if τ.uShell = s0 then (1 : ℝ) else 0) * w τ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [hfilt, hsum_Γ, hmain_u s0]
    have hboot_s0 : ∑ τ ∈ bootTuples, (if τ.uShell = s0 then (1 : ℝ) else 0) * w_boot τ =
        if s0 = s0_star then w_boot_tot else 0 := by
      by_cases heq : s0 = s0_star
      · subst heq; rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun τ hτ => by rw [(hboot_val τ hτ).1]; simp
      · rw [ite_eq_right heq]
        refine Finset.sum_eq_zero fun τ hτ => by rw [(hboot_val τ hτ).1, ite_eq_right (Ne.symm heq), zero_mul]
    have hrare_s0 : ∑ τ ∈ rareTuples, (if τ.uShell = s0 then (1 : ℝ) else 0) * w_rare τ =
        if s0 ∈ uRare then (U_cnt s0 : ℝ) else 0 := by
      by_cases hR : s0 ∈ uRare
      · rw [ite_eq_left hR, ← hrare_u s0 hR, Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
      · rw [ite_eq_right hR]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        have hne : τ.uShell ≠ s0 := fun heq => hR (heq ▸ (hrare_val τ hτ).1)
        rw [ite_eq_right hne, zero_mul]
    rw [hboot_s0, hrare_s0]
    by_cases hR : s0 ∈ uRare
    · have hnotNR : s0 ∉ uNonRare := Finset.disjoint_left.mp hdisj_U hR
      have hne : s0 ≠ s0_star := fun heq => hnotNR (heq ▸ hs0_nr)
      simp [hR, hnotNR, hne]
    · have hNR : s0 ∈ uNonRare := by
        have hmem := hs0; rw [hpart_U, Finset.mem_union] at hmem; exact hmem.resolve_left hR
      simp only [ite_eq_right hR, ite_eq_left hNR]
      split_ifs <;> ring
  · -- 6. Exact `S_up` balance
    intro s hs
    have hsAB : s ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hs).1; omega, (Finset.mem_Ioc.mp hs).2⟩
    have hsNotLo : s ∉ S_lo := by simp only [S_lo, Finset.mem_Icc]; have := (Finset.mem_Ioc.mp hs).1; omega
    rw [hsum_Γ, hmain_E s hsAB]
    rw [ite_eq_right (by dsimp only [S_lo, A, k_split, Y] at hsNotLo; exact hsNotLo)]; ring
  · -- 7. Exact `S_lo` balance (`+ L_slack`)
    intro s hs
    have hsAB : s ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
    rw [hsum_Γ, hmain_E s hsAB]
    rw [ite_eq_left (by dsimp only [S_lo, A, k_split, Y] at hs; exact hs)]
    dsimp only [L_slack, Γ_max]; ring
  · -- 8. `K_res ≤ ⌊w (low_rep s0_star)⌋₊`
    have hnn_r : 0 ≤ w_rare (low_rep s0_star) := by
      by_cases h : low_rep s0_star ∈ rareTuples
      · exact (hrare_bd _ h).1
      · rw [hrare_out _ h]
    have hnn_m : 0 ≤ w_main (low_rep s0_star) := (hmain_bd _).1
    have hK := env.hK_res_err
    have hK_le : (K_res : ℝ) ≤ w (low_rep s0_star) := by
      dsimp only [w, K_res] at *
      have hnn : 0 ≤ (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) := by positivity
      linarith only [hK, hlow_w, hnn_r, hnn_m, hnn,
        show (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) = (1 / 100000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) by ring,
        show (6 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) = (6 / 100000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ))) by ring]
    exact Nat.le_floor hK_le
  · -- 9. `J_boot` finishing mass lower bound
    intro j hj
    have hfilt : ∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), w τ =
        ∑ τ ∈ Γ, (if τ.finShell = j then (1 : ℝ) else 0) * w τ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [hfilt, hsum_Γ]
    have h1 : ∑ τ ∈ bootTuples, (if τ.finShell = j then (1 : ℝ) else 0) * w_boot τ =
        ∑ τ ∈ bootTuples.filter (fun τ => τ.finShell = j), w_boot τ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    have h2 : 0 ≤ ∑ τ ∈ rareTuples, (if τ.finShell = j then (1 : ℝ) else 0) * w_rare τ :=
      Finset.sum_nonneg fun τ hτ => mul_nonneg (by split_ifs <;> norm_num) (hrare_bd τ hτ).1
    have h3 : 0 ≤ ∑ τ ∈ mainTuples, (if τ.finShell = j then (1 : ℝ) else 0) * w_main τ :=
      Finset.sum_nonneg fun τ _ => mul_nonneg (by split_ifs <;> norm_num) (hmain_bd τ).1
    linarith only [hboot_fin j hj, h1, h2, h3]
  · -- 10. `j < k_split` finishing mass lower bound (from `hShells` on `uNonRare`)
    intro j hj hj_lt
    rcases Finset.mem_image.mp hj with ⟨τ₀, hτ₀, rfl⟩
    have hτ₀_main : τ₀ ∈ mainTuples := by
      simp only [Γ, Finset.mem_union] at hτ₀
      rcases hτ₀ with (((h | h) | h) | h) | h
      · exfalso; have h1' : k_split ≤ τ₀.finShell := (Finset.mem_Icc.mp (hboot_val τ₀ h).2.1).1; omega
      · exfalso; have h1' := (Finset.mem_Icc.mp (hrare_val τ₀ h).2.1).1; omega
      · exact h
      · exfalso; rcases Finset.mem_image.mp h with ⟨s0, _, rfl⟩; dsimp only [low_rep] at hj_lt; omega
      · exfalso; rcases Finset.mem_image.mp h with ⟨j', hj', rfl⟩
        have h1 := (Finset.mem_Ioc.mp hj').1
        dsimp only [up_rep] at hj_lt; split_ifs at hj_lt <;> dsimp only at hj_lt <;> omega
    have hfilt : ∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), w τ =
        ∑ τ ∈ Γ, (if τ.finShell = τ₀.finShell then (1 : ℝ) else 0) * w τ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [hfilt, hsum_Γ]
    have h1_nn : 0 ≤ ∑ τ ∈ bootTuples, (if τ.finShell = τ₀.finShell then (1 : ℝ) else 0) * w_boot τ :=
      Finset.sum_nonneg fun τ hτ => mul_nonneg (by split_ifs <;> norm_num) (hboot_bd τ hτ).1
    have h2_nn : 0 ≤ ∑ τ ∈ rareTuples, (if τ.finShell = τ₀.finShell then (1 : ℝ) else 0) * w_rare τ :=
      Finset.sum_nonneg fun τ hτ => mul_nonneg (by split_ifs <;> norm_num) (hrare_bd τ hτ).1
    linarith only [h1_nn, h2_nn, hmain_fin τ₀ hτ₀_main]

/-- Step 7.3c: Round the continuous tuple plan via `round_uShell_and_upper_exact`, restrict to
positive-count tuples `Γ_act`, and establish all integer balances, per-tuple upper bounds,
and finishing-shell lower bounds. -/
private lemma round_continuous_tuple_plan {n t T_min : ℕ} {U_cnt E_tgt : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (uShells : Finset ℕ) (huShells_sub : uShells ⊆ Finset.Iic (T0 n / 4))
    (hE_lo : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1),
      (1 / 5 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (E_tgt s : ℝ))
    (Γ : Finset TupleSpec) (w : TupleSpec → ℝ) (s0_star : ℕ) (low_rep up_rep : ℕ → TupleSpec)
    (hs0_star : s0_star ∈ uShells)
    (hΓ_val : ∀ τ ∈ Γ, τ.uShell ∈ uShells ∧
      τ.finShell ∈ Finset.Icc (25 * T0 n / 100) (microShell (Erdos390UpperMid.Y n) - 1) ∧
      1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ 4 ∧
      (∀ s ∈ τ.midShells, 6 * T0 n / 100 + 1 ≤ s ∧ s < τ.finShell) ∧
      T0 n ≤ τ.uShell + τ.midShells.sum + τ.finShell ∧
      τ.uShell + τ.midShells.sum + τ.finShell ≤ T0 n + 13)
    (hw_bd : ∀ τ ∈ Γ, 0 ≤ w τ ∧
      w τ ≤ 70000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)))
    (hlow_spec : ∀ s0 ∈ uShells, low_rep s0 ∈ Γ ∧ (low_rep s0).uShell = s0 ∧
      (low_rep s0).finShell = microShell (n / Erdos390UpperMid.Y n) ∧
      (low_rep s0).midShells.length = 2 ∧
      (∀ s ∈ Finset.Ioc (microShell (n / Erdos390UpperMid.Y n) + 7) (microShell (Erdos390UpperMid.Y n) - 1),
        tupleCoeff (low_rep s0) s = 0) ∧
      (∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
        tupleCoeff (low_rep s0) s ≤ 3))
    (hup_spec : ∀ s ∈ Finset.Ioc (microShell (n / Erdos390UpperMid.Y n) + 7) (microShell (Erdos390UpperMid.Y n) - 1),
      up_rep s ∈ Γ ∧ (up_rep s).uShell = s0_star ∧
      (up_rep s).finShell = s ∧ (up_rep s).midShells.length ≤ 2 ∧
      (∀ s' ∈ Finset.Ioc (microShell (n / Erdos390UpperMid.Y n) + 7) (microShell (Erdos390UpperMid.Y n) - 1),
        tupleCoeff (up_rep s) s' = if s' = s then 1 else 0) ∧
      (∀ s' ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
        tupleCoeff (up_rep s) s' ≤ 2))
    (hw_u : ∀ s0 ∈ uShells, ∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), w τ = (U_cnt s0 : ℝ))
    (hw_up : ∀ s ∈ Finset.Ioc (microShell (n / Erdos390UpperMid.Y n) + 7) (microShell (Erdos390UpperMid.Y n) - 1),
      ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ = (E_tgt s : ℝ))
    (hw_lo : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
      let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
      ∑ τ ∈ Γ, (tupleCoeff τ s : ℝ) * w τ + ((100 * T0 n * Γ_max : ℕ) : ℝ) = (E_tgt s : ℝ))
    (hK_le : 10 * T0 n * (4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10) ≤ ⌊w (low_rep s0_star)⌋₊)
    (hfin_boot : ∀ j ∈ Finset.Icc (microShell (n / Erdos390UpperMid.Y n)) (52 * T0 n / 100),
      (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
        ∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), w τ)
    (hfin_lo : ∀ j ∈ Γ.image (·.finShell), j < microShell (n / Erdos390UpperMid.Y n) →
      (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
        ∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), w τ) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let B := microShell Y - 1
    let k_split := microShell (n / Y)
    let S_lo := Finset.Icc A (k_split + 7)
    let S_up := Finset.Ioc (k_split + 7) B
    let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
    let L_slack := 100 * T0 n * Γ_max
    let K_res := 10 * T0 n * Γ_max
    ∃ (Γ_act : Finset TupleSpec) (x : TupleSpec → ℕ),
      Γ_act ⊆ Γ ∧
      (∀ τ ∈ Γ_act, 0 < x τ) ∧
      (∀ s0 ∈ uShells, ∑ τ ∈ Γ_act.filter (fun τ => τ.uShell = s0), x τ = U_cnt s0) ∧
      (∀ s ∈ S_up, ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ = E_tgt s) ∧
      (∀ s ∈ S_lo, ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ ≤ E_tgt s ∧
        E_tgt s - ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ ≤ L_slack + 5 * Γ_max + 3 * K_res) ∧
      (∀ τ ∈ Γ_act, 100 * Γ_max * (T0 n) ^ 2 < U_cnt τ.uShell →
        (x τ : ℝ) ≤ 100000 * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ))) ∧
      (∀ j ∈ Γ_act.image (·.finShell),
        (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
          ((∑ τ ∈ Γ_act.filter (fun τ => τ.finShell = j), x τ : ℕ) : ℝ)) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set S_lo := Finset.Icc A (k_split + 7)
  set S_up := Finset.Ioc (k_split + 7) B
  set Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  set L_slack := 100 * T0 n * Γ_max
  set K_res := 10 * T0 n * Γ_max
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := env.hn; omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  have hΓ_card : Γ.card ≤ Γ_max := by
    have h1 := card_valid_tupleSpecs_le (T0 := T0 n) (Γ := Γ) (fun τ hτ => by
      rcases hΓ_val τ hτ with ⟨hu, hfin, hl1, hl4, hmid, _, _⟩
      have hu_le : τ.uShell ≤ T0 n / 4 := Finset.mem_Iic.mp (huShells_sub hu)
      have hf_le : τ.finShell ≤ B := (Finset.mem_Icc.mp hfin).2
      exact ⟨by omega, by omega, hl1, hl4, fun s hs => by have := (hmid s hs).2; omega⟩)
    dsimp only [Γ_max]; omega
  have hdisj_S : Disjoint S_lo S_up := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hSup_card : S_up.card ≤ T0 n := by dsimp only [S_up]; rw [Nat.card_Ioc]; omega
  have hu_card : uShells.card ≤ T0 n := by
    have := Finset.card_le_card huShells_sub; rw [Nat.card_Iic] at this; omega
  have hK_ge : 5 * S_up.card * Γ.card ≤ K_res := by
    dsimp only [K_res]
    calc 5 * S_up.card * Γ.card ≤ 5 * T0 n * Γ_max := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hSup_card) hΓ_card
      _ ≤ 10 * T0 n * Γ_max := Nat.mul_le_mul_right Γ_max (by omega)
  have hL_ge : 10 * S_up.card * Γ.card + 3 * uShells.card * Γ.card ≤ L_slack := by
    dsimp only [L_slack]
    have h1 : 10 * S_up.card * Γ.card ≤ 10 * T0 n * Γ_max :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 10 hSup_card) hΓ_card
    have h2 : 3 * uShells.card * Γ.card ≤ 3 * T0 n * Γ_max :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hu_card) hΓ_card
    calc 10 * S_up.card * Γ.card + 3 * uShells.card * Γ.card
        ≤ 10 * T0 n * Γ_max + 3 * T0 n * Γ_max := add_le_add h1 h2
      _ = 13 * (T0 n * Γ_max) := by ring
      _ ≤ 100 * (T0 n * Γ_max) := Nat.mul_le_mul_right _ (by omega)
      _ = 100 * T0 n * Γ_max := by ring
  obtain ⟨x, hx_u, hx_up, hx_lo, hx_lb, hx_lb_star, hx_ub⟩ :=
    round_uShell_and_upper_exact Γ uShells S_lo S_up U_cnt E_tgt w s0_star low_rep up_rep K_res L_slack
      hdisj_S hs0_star (fun τ hτ => (hΓ_val τ hτ).1) (fun τ hτ => (hΓ_val τ hτ).2.2.2.1)
      (fun τ hτ => (hw_bd τ hτ).1)
      (fun s0 hs0 => (hlow_spec s0 hs0).1) (fun s0 hs0 => (hlow_spec s0 hs0).2.1)
      (fun s0 hs0 => by rw [(hlow_spec s0 hs0).2.2.1]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun s0 hs0 => (hlow_spec s0 hs0).2.2.2.2.1) (fun s0 hs0 => (hlow_spec s0 hs0).2.2.2.2.2)
      (fun s hs => (hup_spec s hs).1) (fun s hs => (hup_spec s hs).2.1)
      (fun s hs => (hup_spec s hs).2.2.1) (fun s hs => (hup_spec s hs).2.2.2.2.1)
      (fun s hs => (hup_spec s hs).2.2.2.2.2)
      hw_u hw_up hw_lo hK_le hK_ge hL_ge
  let Γ_act := Γ.filter (fun τ => 0 < x τ)
  have hsum_act : ∀ f : TupleSpec → ℕ, ∑ τ ∈ Γ_act, f τ * x τ = ∑ τ ∈ Γ, f τ * x τ := by
    intro f
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ hτ hnot => ?_
    have h0 : x τ = 0 := by
      simp only [Γ_act, Finset.mem_filter] at hnot
      have : ¬ 0 < x τ := fun h => hnot ⟨hτ, h⟩
      omega
    simp [h0]
  have hfilt_act : ∀ P : TupleSpec → Prop, [DecidablePred P] →
      ∑ τ ∈ Γ_act.filter P, x τ = ∑ τ ∈ Γ.filter P, x τ := by
    intro P _
    have hsub : Γ_act.filter P ⊆ Γ.filter P := fun τ h => by
      simp only [Γ_act, Finset.mem_filter] at h ⊢; exact ⟨h.1.1, h.2⟩
    refine Finset.sum_subset hsub fun τ hτ hnot => ?_
    simp only [Γ_act, Finset.mem_filter] at hτ hnot
    have : ¬ 0 < x τ := fun h => hnot ⟨⟨hτ.1, h⟩, hτ.2⟩
    omega
  refine ⟨Γ_act, x, Finset.filter_subset _ _, fun τ hτ => (Finset.mem_filter.mp hτ).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro s0 hs0; rw [hfilt_act]; exact hx_u s0 hs0
  · intro s hs; rw [hsum_act]; exact hx_up s hs
  · intro s hs
    rw [hsum_act]
    have ⟨h1, h2⟩ := hx_lo s hs
    exact ⟨h1, h2.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hΓ_card) _) _)⟩
  · -- Per-tuple upper bound for `100 * Γ_max * T0^2 < U_cnt τ.uShell`
    intro τ hτ hUgt
    have hτΓ : τ ∈ Γ := (Finset.mem_filter.mp hτ).1
    have h1 := hx_ub τ hτΓ
    have hfl : (⌊w τ⌋₊ : ℝ) ≤ w τ := Nat.floor_le (hw_bd τ hτΓ).1
    have hwτ := (hw_bd τ hτΓ).2
    by_cases hrep : (∃ s ∈ S_up, τ = up_rep s) ∨ (∃ s0 ∈ uShells, τ = low_rep s0)
    · rw [ite_eq_left hrep] at h1
      have hlen_le2 : τ.midShells.length ≤ 2 := by
        rcases hrep with ⟨s, hs, rfl⟩ | ⟨s0, hs0, rfl⟩
        · exact (hup_spec s hs).2.2.2.1
        · exact (hlow_spec s0 hs0).2.2.2.1.le
      have hpow_ge : (T0 n : ℝ) ^ (-(2 : ℤ)) ≤ (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by
        have h1' : (1 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast (show 1 ≤ T0 n by omega)
        exact zpow_le_zpow_right₀ h1' (by omega)
      have h5G : (5 * Γ.card : ℝ) ≤ (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by
        have hnat : 5 * Γ.card * (T0 n) ^ 2 ≤ U_cnt τ.uShell := by
          have h5 : 5 * Γ.card * (T0 n) ^ 2 ≤ 100 * Γ_max * (T0 n) ^ 2 := by
            have := Nat.mul_le_mul_right ((T0 n) ^ 2) (show 5 * Γ.card ≤ 100 * Γ_max by omega)
            simpa [mul_assoc] using this
          omega
        have hR : (5 * Γ.card : ℝ) * ((T0 n : ℝ) ^ (2 : ℕ)) ≤ (U_cnt τ.uShell : ℝ) := by exact_mod_cast hnat
        have hdiv : (5 * Γ.card : ℝ) ≤ (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(2 : ℤ)) := by
          rw [show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          exact hR
        exact hdiv.trans (mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _))
      have hR : (x τ : ℝ) ≤ (⌊w τ⌋₊ : ℝ) + (5 * Γ.card : ℝ) := by exact_mod_cast h1
      have hnn : 0 ≤ (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by positivity
      linarith only [hR, hfl, hwτ, h5G, hnn]
    · rw [ite_eq_right hrep, add_zero] at h1
      have hR : (x τ : ℝ) ≤ (⌊w τ⌋₊ : ℝ) := by exact_mod_cast h1
      have hnn : 0 ≤ (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)) := by positivity
      linarith only [hR, hfl, hwτ, hnn]
  · -- Finishing-shell lower bound `N_fin j ≥ (1/10^{11}) * t / T0^2` for all `j ∈ Γ_act.image (·.finShell)`
    intro j hj
    rw [hfilt_act]
    rcases Finset.mem_image.mp hj with ⟨τ₀, hτ₀, rfl⟩
    have hτ₀Γ : τ₀ ∈ Γ := (Finset.mem_filter.mp hτ₀).1
    have hj_rng := (hΓ_val τ₀ hτ₀Γ).2.1
    by_cases hhi : 52 * T0 n / 100 < τ₀.finShell
    · -- Case 1: `τ₀.finShell > 52 * T0 / 100`: never appears in `midShells`, so `N_fin = E_tgt`
      have hno_mid : ∀ τ ∈ Γ, τ.midShells.count τ₀.finShell = 0 := by
        intro τ hτ
        rw [List.count_eq_zero]
        intro hmem
        rcases hΓ_val τ hτ with ⟨_, _, _, _, hmid, _, hsum⟩
        have hlt : τ₀.finShell < τ.finShell := (hmid _ hmem).2
        have hle_sum : τ₀.finShell ≤ τ.midShells.sum := List.le_sum_of_mem hmem
        omega
      have heq_E : ∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), x τ = E_tgt τ₀.finShell := by
        have hSup_mem : τ₀.finShell ∈ S_up := Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hj_rng).2⟩
        rw [← hx_up τ₀.finShell hSup_mem, Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        dsimp only [tupleCoeff]; rw [hno_mid τ hτ, zero_add]
        split_ifs <;> simp
      rw [heq_E]
      have hjAB : τ₀.finShell ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj_rng).2⟩
      have hE := hE_lo τ₀.finShell hjAB
      have hj_leT0 : (τ₀.finShell : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hj_rng).2; omega)
      have hj_pos : (0 : ℝ) < (τ₀.finShell : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1' : (1 / 5 : ℝ) * (t : ℝ) / (T0 n : ℝ) ≤ (E_tgt τ₀.finShell : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) hj_pos hj_leT0).trans hE
      have hT0_ge1 : (1 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast (show 1 ≤ T0 n by omega)
      have h2' : (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤ (1 / 5 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hT0R_pos]
        have hnn : 0 ≤ (t : ℝ) * (T0 n : ℝ) := by positivity
        nlinarith only [hT0_ge1, hnn, show (T0 n : ℝ) ^ (2 : ℕ) = (T0 n : ℝ) * (T0 n : ℝ) by ring]
      exact h2'.trans h1'
    · push Not at hhi
      by_cases hmid : k_split ≤ τ₀.finShell
      · -- Case 2: `τ₀.finShell ∈ J_boot`
        have hjB : τ₀.finShell ∈ Finset.Icc k_split (52 * T0 n / 100) := Finset.mem_Icc.mpr ⟨hmid, hhi⟩
        have hbw := hfin_boot τ₀.finShell hjB
        -- Lower bound `∑_{finShell = j} x τ` via `x τ ≥ ⌊w τ⌋₊` except at `low_rep s0_star` (`- K_res`)
        have hsum_lb : (∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), w τ) -
            (Γ.card : ℝ) - (K_res : ℝ) ≤
            ((∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), x τ : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          have h1 : ∀ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell),
              w τ - 1 - (if τ = low_rep s0_star then (K_res : ℝ) else 0) ≤ (x τ : ℝ) := by
            intro τ hτ
            have hτΓ : τ ∈ Γ := (Finset.mem_filter.mp hτ).1
            have hfl : w τ - 1 ≤ (⌊w τ⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (w τ); linarith only [this]
            by_cases heq : τ = low_rep s0_star
            · subst heq; rw [ite_eq_left rfl]
              have hsub : (⌊w (low_rep s0_star)⌋₊ : ℝ) - (K_res : ℝ) ≤ (x (low_rep s0_star) : ℝ) := by
                have h2 : (⌊w (low_rep s0_star)⌋₊ - K_res : ℕ) ≤ x (low_rep s0_star) := hx_lb_star
                have hR : ((⌊w (low_rep s0_star)⌋₊ - K_res : ℕ) : ℝ) ≤ (x (low_rep s0_star) : ℝ) := by exact_mod_cast h2
                rw [Nat.cast_sub hK_le] at hR; exact hR
              linarith only [hfl, hsub]
            · rw [ite_eq_right heq, sub_zero]
              have h2 : (⌊w τ⌋₊ : ℝ) ≤ (x τ : ℝ) := Nat.cast_le.mpr (hx_lb τ hτΓ heq)
              linarith only [hfl, h2]
          have h2 := Finset.sum_le_sum h1
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
          have hcard : ((Γ.filter (fun τ => τ.finShell = τ₀.finShell)).card : ℝ) ≤ (Γ.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          have hKsum : ∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell),
              (if τ = low_rep s0_star then (K_res : ℝ) else 0) ≤ (K_res : ℝ) := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact Nat.cast_nonneg _
          linarith only [h2, hcard, hKsum]
        have hG : (Γ_max : ℝ) ≤ (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := env.hG_max_err
        have hGc : (Γ.card : ℝ) ≤ (Γ_max : ℝ) := Nat.cast_le.mpr hΓ_card
        have hK : (K_res : ℝ) + 1 ≤ (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) := env.hK_res_err
        have hK_le2 : (K_res : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := by
          have hT0_ge1 : (1 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast (show 1 ≤ T0 n by omega)
          have hpow : (T0 n : ℝ) ^ (2 : ℕ) ≤ (T0 n : ℝ) ^ (3 : ℕ) := by
            nlinarith only [hT0_ge1, show (T0 n : ℝ) ^ (3 : ℕ) = (T0 n : ℝ) * (T0 n : ℝ) ^ (2 : ℕ) by ring]
          have hdiv : (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (3 : ℕ)) ≤
              (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
          linarith only [hK, hdiv]
        linarith only [hsum_lb, hbw, hG, hGc, hK_le2,
          show (0 : ℝ) ≤ (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) by positivity,
          show (45 / 1000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) = (45 / 1000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring,
          show (1 / 100000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) = (1 / 100000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring,
          show (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) = (1 / 100000000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring]
      · -- Case 3: `τ₀.finShell < k_split` (`low_rep s0_star` has `finShell = k_split ≠ τ₀.finShell`!)
        push Not at hmid
        have hflw := hfin_lo τ₀.finShell (Finset.mem_image.mpr ⟨τ₀, hτ₀Γ, rfl⟩) hmid
        have hsum_lb : (∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), w τ) - (Γ.card : ℝ) ≤
            ((∑ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), x τ : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          have h1 : ∀ τ ∈ Γ.filter (fun τ => τ.finShell = τ₀.finShell), w τ - 1 ≤ (x τ : ℝ) := by
            intro τ hτ
            have ⟨hτΓ, hfin⟩ := Finset.mem_filter.mp hτ
            have hne : τ ≠ low_rep s0_star := by
              intro heq; subst heq
              have := (hlow_spec s0_star hs0_star).2.2.1; omega
            have hfl : w τ - 1 ≤ (⌊w τ⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (w τ); linarith only [this]
            have h2 : (⌊w τ⌋₊ : ℝ) ≤ (x τ : ℝ) := Nat.cast_le.mpr (hx_lb τ hτΓ hne)
            linarith only [hfl, h2]
          have h2 := Finset.sum_le_sum h1
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
          have hcard : ((Γ.filter (fun τ => τ.finShell = τ₀.finShell)).card : ℝ) ≤ (Γ.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          linarith only [h2, hcard]
        have hG : (Γ_max : ℝ) ≤ (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) := env.hG_max_err
        have hGc : (Γ.card : ℝ) ≤ (Γ_max : ℝ) := Nat.cast_le.mpr hΓ_card
        linarith only [hsum_lb, hflw, hG, hGc,
          show (0 : ℝ) ≤ (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) by positivity,
          show (4 / 10000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) = (4 / 10000000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring,
          show (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) = (1 / 100000000000 : ℝ) * ((t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ))) by ring]

/-- Helper: support, apply, total mass, and product of `∑ i ∈ S, Finsupp.single (f i) 1`. -/
private lemma finset_single_one_props {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) :
    let F : ℕ →₀ ℕ := ∑ i ∈ S, Finsupp.single (f i) 1
    (∀ x, F x = (S.filter (fun i => f i = x)).card) ∧
    (F.sum fun _ c => c) = S.card ∧
    (F.prod fun x c => x ^ c) = ∏ i ∈ S, f i ∧
    (∀ x ∈ F.support, ∃ i ∈ S, f i = x) := by
  classical
  have hmain : (∀ x, (∑ i ∈ S, Finsupp.single (f i) 1) x = (S.filter (fun i => f i = x)).card) ∧
      ((∑ i ∈ S, Finsupp.single (f i) 1).sum fun _ c => c) = S.card ∧
      ((∑ i ∈ S, Finsupp.single (f i) 1).prod fun x c => x ^ c) = ∏ i ∈ S, f i := by
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [Finsupp.add_apply, Finsupp.single_apply, ih.1 x, Finset.filter_insert]
        by_cases h : f a = x
        · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp [ha])]; omega
        · rw [ite_eq_right h, ite_eq_right h]; omega
      · rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), ih.2.1]; omega
      · rw [Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _),
          Finsupp.prod_single_index (pow_zero _), pow_one, ih.2.2]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  intro x hx
  have hpos : 0 < (S.filter (fun i => f i = x)).card := by
    rw [← hmain.1 x]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

/-- Helper: apply, total mass, product, and support of `∑ p ∈ P, Finsupp.single p (g p)`. -/
private lemma finset_single_prime_props (P : Finset ℕ) (g : ℕ → ℕ) :
    let G : ℕ →₀ ℕ := ∑ p ∈ P, Finsupp.single p (g p)
    (∀ x, G x = if x ∈ P then g x else 0) ∧
    (G.sum fun _ c => c) = ∑ p ∈ P, g p ∧
    (G.prod fun x c => x ^ c) = ∏ p ∈ P, p ^ g p ∧
    (∀ x ∈ G.support, x ∈ P) := by
  classical
  have hmain : (∀ x, (∑ p ∈ P, Finsupp.single p (g p)) x = if x ∈ P then g x else 0) ∧
      ((∑ p ∈ P, Finsupp.single p (g p)).sum fun _ c => c) = ∑ p ∈ P, g p ∧
      ((∑ p ∈ P, Finsupp.single p (g p)).prod fun x c => x ^ c) = ∏ p ∈ P, p ^ g p := by
    induction P using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [Finsupp.add_apply, Finsupp.single_apply, ih.1 x]
        by_cases hax : a = x
        · subst hax; simp [ha]
        · simp [hax, Ne.symm hax]
      · rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), ih.2.1]
      · rw [Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _),
          Finsupp.prod_single_index (pow_zero _), ih.2.2]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  intro x hx
  have hne := Finsupp.mem_support_iff.mp hx
  rw [hmain.1 x] at hne
  by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl

/-- Step 7.4: Realize the rounded tuple plan `(Γ_act, x)` via `drop_single_prime_remainders_multi`,
`splitPoolTwoWay`, and `master_realize_U1_seeded`. -/
private lemma realize_rounded_tuple_plan {n t T_min M' : ℕ} {u : Fin M' → ℕ} {e' : ℕ → ℕ}
    (env : PackGlueEnv n t T_min)
    (hu_spec : ∀ i : Fin M', 1 ≤ u i ∧ u i ≤ ⌊(n : ℝ) ^ (25 / 100 : ℝ)⌋₊ ∧
      ∀ p, p.Prime → p ∣ u i → 29 ≤ p ∧ p ≤ strictShellCutoff (6 * T0 n / 100 + 1))
    (hu_mult : ∀ x, 1 ≤ x →
      ((Finset.univ.filter fun i : Fin M' => u i = x).card : ℝ) ≤
        (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (x : ℝ) + 2)
    (he'_ub2 : ∀ p, p.Prime → strictShellCutoff (6 * T0 n / 100 + 1) < p →
      p ≤ strictShellCutoff (microShell (Erdos390UpperMid.Y n)) → (e' p : ℝ) ≤ 2 * ((t : ℝ) / (p : ℝ)))
    (hE_lo : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (Erdos390UpperMid.Y n) - 1),
      (1 / 5 : ℝ) * (t : ℝ) / (s : ℝ) ≤ ((∑ p ∈ microPrimes s, e' p : ℕ) : ℝ))
    (he'_pos_lo : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
      ∀ p ∈ microPrimes s, 1 ≤ e' p)
    (Γ_act : Finset TupleSpec) (x : TupleSpec → ℕ)
    (hΓ_val : ∀ τ ∈ Γ_act,
      τ.uShell ∈ (Finset.Iic (T0 n / 4)).filter (fun s0 =>
        0 < (Finset.univ.filter fun i : Fin M' => microShell (u i) = s0).card) ∧
      τ.finShell ∈ Finset.Icc (25 * T0 n / 100) (microShell (Erdos390UpperMid.Y n) - 1) ∧
      1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ 4 ∧
      (∀ s ∈ τ.midShells, 6 * T0 n / 100 + 1 ≤ s ∧ s < τ.finShell) ∧
      T0 n ≤ τ.uShell + τ.midShells.sum + τ.finShell ∧
      τ.uShell + τ.midShells.sum + τ.finShell ≤ T0 n + 13)
    (hx_u : ∀ s0 ∈ (Finset.Iic (T0 n / 4)).filter (fun s0 =>
        0 < (Finset.univ.filter fun i : Fin M' => microShell (u i) = s0).card),
      ∑ τ ∈ Γ_act.filter (fun τ => τ.uShell = s0), x τ =
        (Finset.univ.filter fun i : Fin M' => microShell (u i) = s0).card)
    (hx_up : ∀ s ∈ Finset.Ioc (microShell (n / Erdos390UpperMid.Y n) + 7) (microShell (Erdos390UpperMid.Y n) - 1),
      ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ = ∑ p ∈ microPrimes s, e' p)
    (hx_lo : ∀ s ∈ Finset.Icc (6 * T0 n / 100 + 1) (microShell (n / Erdos390UpperMid.Y n) + 7),
      let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
      ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ ≤ ∑ p ∈ microPrimes s, e' p ∧
      (∑ p ∈ microPrimes s, e' p) - ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ ≤
        100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max))
    (hx_ub : ∀ τ ∈ Γ_act,
      let Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
      100 * Γ_max * (T0 n) ^ 2 < (Finset.univ.filter fun i : Fin M' => microShell (u i) = τ.uShell).card →
      (x τ : ℝ) ≤ 100000 * (((Finset.univ.filter fun i : Fin M' => microShell (u i) = τ.uShell).card : ℕ) : ℝ) *
        (T0 n : ℝ) ^ (-(τ.midShells.length : ℤ)))
    (hNfin_lb : ∀ j ∈ Γ_act.image (·.finShell),
      (1 / 100000000000 : ℝ) * (t : ℝ) / ((T0 n : ℝ) ^ (2 : ℕ)) ≤
        ((∑ τ ∈ Γ_act.filter (fun τ => τ.finShell = j), x τ : ℕ) : ℝ)) :
    let Y := Erdos390UpperMid.Y n
    let A := 6 * T0 n / 100 + 1
    let Z_cut := strictShellCutoff A
    let Y_eff := strictShellCutoff (microShell Y)
    let S_lo := Finset.Icc A (microShell (n / Y) + 7)
    ∃ (T_main S_drop : Finset ℕ),
      T_main ⊆ Finset.Ioc n (2 * n) ∧
      (∀ q ∈ S_drop, ∃ s ∈ S_lo, q ∈ microPrimes s) ∧
      S_drop.card ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊ ∧
      (∏ b ∈ T_main, b) * (∏ q ∈ S_drop, q) =
        (∏ i : Fin M', u i) * (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) ∧
      (∀ b ∈ T_main, ∃ i : Fin M', ∃ m : ℕ, (∀ p, p.Prime → p ∣ m → Z_cut < p) ∧ b = u i * m) := by
  classical
  set Y := Erdos390UpperMid.Y n
  set s_Y := microShell Y
  set A := 6 * T0 n / 100 + 1
  set B := s_Y - 1
  set k_split := microShell (n / Y)
  set Z_cut := strictShellCutoff A
  set Y_eff := strictShellCutoff s_Y
  set S_lo := Finset.Icc A (k_split + 7)
  set S_up := Finset.Ioc (k_split + 7) B
  set Γ_max := 4 * (T0 n + 1) ^ 6 + 2 * T0 n + 10
  set U_thresh := 100 * Γ_max * (T0 n) ^ 2
  set U_cnt : ℕ → ℕ := fun s0 => (Finset.univ.filter fun i : Fin M' => microShell (u i) = s0).card
  set uShells : Finset ℕ := (Finset.Iic (T0 n / 4)).filter (fun s0 => 0 < U_cnt s0)
  set E_tgt : ℕ → ℕ := fun s => ∑ p ∈ microPrimes s, e' p
  have hn : 10000 ≤ n := env.hn
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
  have hT0R_pos : (0 : ℝ) < (T0 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  -- Step 1: Build raw shell pools `m_of s` and drop single-prime remainders on `S_lo`
  let m_of : ℕ → (ℕ →₀ ℕ) := fun s => ∑ p ∈ microPrimes s, Finsupp.single p (e' p)
  let rem : ℕ → ℕ := fun s => E_tgt s - ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ
  have hrem_card : ∀ s ∈ S_lo, rem s ≤ (microPrimes s).card := fun s hs =>
    (hx_lo s hs).2.trans (env.hrem_card s hs)
  have hm_pos : ∀ s ∈ S_lo, ∀ q ∈ microPrimes s, 1 ≤ m_of s q := by
    intro s hs q hq
    rw [(finset_single_prime_props (microPrimes s) e').1 q, ite_eq_left hq]
    exact he'_pos_lo s hs q hq
  obtain ⟨S_drop, m'_of, hSdrop_mem, hSdrop_card, hm'_le, hm'_sum, hm'_prod⟩ :=
    drop_single_prime_remainders_multi S_lo microPrimes m_of rem (fun _ _ => Finset.Subset.rfl) hrem_card hm_pos
  -- Step 2: Unified trimmed pool `pool s` on `Icc A B`, split via `splitPoolTwoWay`
  let pool : ℕ → (ℕ →₀ ℕ) := fun s => if s ∈ S_lo then m'_of s else m_of s
  let N_mid : ℕ → ℕ := fun s => ∑ τ ∈ Γ_act, τ.midShells.count s * x τ
  let N_fin : ℕ → ℕ := fun s => ∑ τ ∈ Γ_act.filter (fun τ => τ.finShell = s), x τ
  have hN_sum : ∀ s, N_mid s + N_fin s = ∑ τ ∈ Γ_act, tupleCoeff τ s * x τ := by
    intro s
    dsimp only [N_mid, N_fin]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [tupleCoeff]; split_ifs <;> ring
  have hpool_sum : ∀ s ∈ Finset.Icc A B, N_mid s + N_fin s = (pool s).sum fun _ c => c := by
    intro s hs
    rw [hN_sum s]
    by_cases hlo : s ∈ S_lo
    · dsimp only [pool]; rw [ite_eq_left hlo]
      have h1 := hm'_sum s hlo
      have h2 := (finset_single_prime_props (microPrimes s) e').2.1
      have h3 := (hx_lo s hlo).1
      dsimp only [rem, m_of, E_tgt] at h1 h2 h3 ⊢; omega
    · dsimp only [pool]; rw [ite_eq_right hlo]
      have hup : s ∈ S_up := by
        rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
        simp only [S_lo, Finset.mem_Icc] at hlo
        exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
      rw [(finset_single_prime_props (microPrimes s) e').2.1, hx_up s hup]
  have hpool_le : ∀ s ∈ Finset.Icc A B, ∀ p, pool s p ≤ m_of s p := by
    intro s _ p; dsimp only [pool]; split_ifs with h
    · exact hm'_le s h p
    · exact le_rfl
  have hpool_sum_ge6 : ∀ s ∈ Finset.Icc A B, (1 / 6 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (((pool s).sum fun _ c => c : ℕ) : ℝ) := by
    intro s hs
    have hE := hE_lo s hs
    by_cases hlo : s ∈ S_lo
    · dsimp only [pool]; rw [ite_eq_left hlo]
      have h1 := hm'_sum s hlo
      have h2 := (finset_single_prime_props (microPrimes s) e').2.1
      have hrem_bd := (hx_lo s hlo).2
      have hrem_R : (rem s : ℝ) ≤ (1 / 1000 : ℝ) * (t : ℝ) / (T0 n : ℝ) := by
        have hnat : rem s ≤ 131 * (T0 n * Γ_max) := by
          have h5 : 5 * Γ_max ≤ T0 n * Γ_max := Nat.mul_le_mul_right Γ_max (by omega)
          calc rem s ≤ 100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max) := hrem_bd
            _ ≤ 100 * T0 n * Γ_max + T0 n * Γ_max + 3 * (10 * T0 n * Γ_max) := by omega
            _ = 131 * (T0 n * Γ_max) := by ring
        have hR : (rem s : ℝ) ≤ 131 * ((T0 n : ℝ) * (Γ_max : ℝ)) := by exact_mod_cast hnat
        have hL : (T0 n : ℝ) * ((100 * T0 n * Γ_max : ℕ) : ℝ) ≤ (1 / 100000 : ℝ) * (t : ℝ) := env.hL_slack_err
        have hL' : (T0 n : ℝ) * (100 * (T0 n : ℝ) * (Γ_max : ℝ)) ≤ (1 / 100000 : ℝ) * (t : ℝ) := by
          simpa [Nat.cast_mul] using hL
        have hmul : 131 * ((T0 n : ℝ) * (Γ_max : ℝ)) * (T0 n : ℝ) ≤ (1 / 1000 : ℝ) * (t : ℝ) := by
          have hnn : 0 ≤ (T0 n : ℝ) * (T0 n : ℝ) * (Γ_max : ℝ) := by positivity
          nlinarith only [hL', hnn, ht_pos]
        rw [le_div_iff₀ hT0R_pos]
        exact (mul_le_mul_of_nonneg_right hR hT0R_pos.le).trans hmul
      have hs_leT0 : (s : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hs).2; omega)
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
      have hrem_s : (rem s : ℝ) ≤ (1 / 1000 : ℝ) * (t : ℝ) / (s : ℝ) :=
        hrem_R.trans (div_le_div_of_nonneg_left (by positivity) hs_pos hs_leT0)
      have hcast : (((m'_of s).sum fun _ c => c : ℕ) : ℝ) + (rem s : ℝ) = (E_tgt s : ℝ) := by
        have : ((m'_of s).sum fun _ c => c) + rem s = E_tgt s := by rw [h1, h2]
        exact_mod_cast this
      have hnn : 0 ≤ (t : ℝ) / (s : ℝ) := by positivity
      linarith only [hcast, hE, hrem_s, hnn,
        show (1 / 5 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 5 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring,
        show (1 / 1000 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 1000 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring,
        show (1 / 6 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 6 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring]
    · dsimp only [pool]; rw [ite_eq_right hlo, (finset_single_prime_props (microPrimes s) e').2.1]
      have hnn : 0 ≤ (t : ℝ) / (s : ℝ) := by positivity
      linarith only [hE, hnn,
        show (1 / 5 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 5 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring,
        show (1 / 6 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 6 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring]
  have hpool_sum_ge : ∀ s ∈ Finset.Icc A B, (1 / 10 : ℝ) * (t : ℝ) / (s : ℝ) ≤ (((pool s).sum fun _ c => c : ℕ) : ℝ) := by
    intro s hs
    have h6 := hpool_sum_ge6 s hs
    have hnn : 0 ≤ (t : ℝ) / (s : ℝ) := by positivity
    linarith only [h6, hnn,
      show (1 / 6 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 6 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring,
      show (1 / 10 : ℝ) * (t : ℝ) / (s : ℝ) = (1 / 10 : ℝ) * ((t : ℝ) / (s : ℝ)) by ring]
  -- Split each `pool s` into `(midPool s, finPool s)`
  let hsp := fun (s : ℕ) (hs : s ∈ Finset.Icc A B) => splitPoolTwoWay (pool s) (N_mid s) (N_fin s) (hpool_sum s hs)
  let midPool : ℕ → (ℕ →₀ ℕ) := fun s => if h : s ∈ Finset.Icc A B then (hsp s h).choose else 0
  let finPool : ℕ → (ℕ →₀ ℕ) := fun s => if h : s ∈ Finset.Icc A B then (hsp s h).choose_spec.choose else 0
  have hsp_spec : ∀ s ∈ Finset.Icc A B,
      midPool s + finPool s = pool s ∧
      ((midPool s).sum fun _ c => c) = N_mid s ∧
      ((finPool s).sum fun _ c => c) = N_fin s ∧
      (∀ p, midPool s p ≤ 48 * N_mid s * pool s p / ((pool s).sum fun _ c => c) + 4) ∧
      (∀ p, finPool s p ≤ 48 * N_fin s * pool s p / ((pool s).sum fun _ c => c) + 4) := by
    intro s hs; simp only [midPool, finPool, dite_eq_left hs]
    exact (hsp s hs).choose_spec.choose_spec
  -- Step 3: Build `uPool`, parameter functions, and call `master_realize_U1_seeded`
  let uPool : ℕ → (ℕ →₀ ℕ) := fun s0 =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin M' => microShell (u i) = s0), Finsupp.single (u i) 1
  let finShells : Finset ℕ := Γ_act.image (·.finShell)
  let C_U : ℕ → ℝ := fun s0 =>
    if U_cnt s0 ≤ U_thresh then 0 else (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (U_cnt s0 : ℝ)
  let E_U : ℝ := (U_thresh : ℝ) + 2
  let E_mid : ℝ := 4
  let xmin : ℕ → ℕ := fun s => strictShellCutoff s + 1
  let C_mid : ℕ → ℝ := fun _ => 960 * (T0 n : ℝ)
  let cutoff : ℕ → ℕ := fun j => strictShellCutoff j
  let B_fin : ℕ → ℝ := fun _ => (10 ^ 36 : ℝ) * (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ)
  have hfinSub : finShells ⊆ Finset.Icc A B := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨τ, hτ, rfl⟩
    rcases Finset.mem_Icc.mp (hΓ_val τ hτ).2.1 with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hfin25 : ∀ j ∈ finShells, j ∈ Finset.Icc (25 * T0 n / 100) B := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨τ, hτ, rfl⟩; exact (hΓ_val τ hτ).2.1
  have hmem_range : ∀ s ∈ Finset.Icc A B, ∀ p ∈ microPrimes s,
      p.Prime ∧ Z_cut < p ∧ p ≤ Y_eff ∧ microShell p = s := by
    intro s hs p hp
    rcases Finset.mem_Icc.mp hs with ⟨hsA, hsB⟩
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    have hpZ : Z_cut < p := by
      by_contra hle; push Not at hle
      have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle; omega
    have hpY : p ≤ Y_eff := (strictShellCutoff_iff_lt hpr.one_lt.le).mpr (by omega)
    exact ⟨hpr, hpZ, hpY, hsh⟩
  -- Invoke `master_realize_U1_seeded`
  obtain ⟨T_main, hT_sub, _, hT_prod, hT_rough⟩ :=
    master_realize_U1_seeded (n := n) (Z := Z_cut) (D := 1) (mMax := 4)
      (E_U := E_U) (E_mid := E_mid)
      microShell uShells (Finset.Icc A B) finShells
      uPool midPool finPool C_U xmin C_mid cutoff B_fin Γ_act x
      (by omega) (by dsimp only [E_U]; positivity) (by norm_num)
      (fun s0 _ => by dsimp only [C_U]; split_ifs <;> positivity)
      (fun _ _ => by dsimp only [C_mid]; positivity)
      (fun _ _ => by dsimp only [xmin]; omega)
      (fun τ hτ => by
        rcases hΓ_val τ hτ with ⟨hu, hfin, hl1, hl4, hmid, _, _⟩
        refine ⟨hu, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩, hl1, hl4, fun s hs => ?_⟩
        exact Finset.mem_Icc.mpr ⟨(hmid s hs).1, by have := (hmid s hs).2; have := (Finset.mem_Icc.mp hfin).2; omega⟩)
      (fun s0 hs0 => by
        rw [(finset_single_one_props _ u).2.1]
        exact hx_u s0 hs0)
      (fun s hs => (hsp_spec s hs).2.1.symm)
      (fun j hj => (hsp_spec j (hfinSub hj)).2.2.1.symm)
      (by -- `hU_supp`
        intro s0 hs0 y hy
        obtain ⟨i, hi, rfl⟩ := (finset_single_one_props _ u).2.2.2 y hy
        have hsh : microShell (u i) = s0 := (Finset.mem_filter.mp hi).2
        have ⟨hu1, _, huZ⟩ := hu_spec i
        refine ⟨hu1, fun p hpr hp => (huZ p hpr hp).2, hsh, ?_⟩
        rw [(finset_single_one_props _ u).1 (u i), (finset_single_one_props _ u).2.1]
        have hle_all : ((Finset.univ.filter fun j : Fin M' => microShell (u j) = s0).filter fun j => u j = u i).card ≤
            (Finset.univ.filter fun j : Fin M' => u j = u i).card :=
          Finset.card_le_card (fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩)
        have hle_cnt : ((Finset.univ.filter fun j : Fin M' => microShell (u j) = s0).filter fun j => u j = u i).card ≤ U_cnt s0 :=
          Finset.card_le_card (Finset.filter_subset _ _)
        dsimp only [C_U, E_U]
        by_cases hle : U_cnt s0 ≤ U_thresh
        · rw [ite_eq_left hle, zero_mul, zero_div, zero_add]
          have h1 : (((Finset.univ.filter fun j : Fin M' => microShell (u j) = s0).filter fun j => u j = u i).card : ℝ) ≤
              (U_thresh : ℝ) := Nat.cast_le.mpr (hle_cnt.trans hle)
          linarith only [h1]
        · rw [ite_eq_right hle]
          have hUpos : (0 : ℝ) < (U_cnt s0 : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrew : (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (U_cnt s0 : ℝ) * (U_cnt s0 : ℝ) / (u i : ℝ) =
              (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (u i : ℝ) := by
            field_simp [hUpos.ne']
          rw [hrew]
          have h1 : (((Finset.univ.filter fun j : Fin M' => microShell (u j) = s0).filter fun j => u j = u i).card : ℝ) ≤
              ((Finset.univ.filter fun j : Fin M' => u j = u i).card : ℝ) := Nat.cast_le.mpr hle_all
          have h2 := hu_mult (u i) hu1
          linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) U_thresh])
      (by -- `hMid_supp`
        intro s hs p hp
        have hle_p : midPool s p ≤ m_of s p := by
          have h1 : midPool s p ≤ pool s p := by
            have := congrArg (fun f : ℕ →₀ ℕ => f p) (hsp_spec s hs).1
            rw [Finsupp.add_apply] at this; omega
          exact h1.trans (hpool_le s hs p)
        have hp_mem : p ∈ microPrimes s := by
          have hne : m_of s p ≠ 0 := by have := Finsupp.mem_support_iff.mp hp; omega
          exact (finset_single_prime_props (microPrimes s) e').2.2.2 p (Finsupp.mem_support_iff.mpr hne)
        have ⟨hpr, hpZ, hpY, hsh⟩ := hmem_range s hs p hp_mem
        have hxmin : xmin s ≤ p := by
          dsimp only [xmin]; by_contra hlt; push Not at hlt
          have hle : p ≤ strictShellCutoff s := by omega
          have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle; omega
        refine ⟨hxmin, hsh, fun r hr hrd => by
            have := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hrd; subst this; exact hpZ,
          by rw [Nat.primeFactorsList_prime hpr]; simp, ?_⟩
        rw [(hsp_spec s hs).2.1]
        have hmul_bd := (hsp_spec s hs).2.2.2.1 p
        have hpool_p : (pool s p : ℝ) ≤ 2 * ((t : ℝ) / (p : ℝ)) := by
          have h1 : pool s p ≤ e' p := by
            have := hpool_le s hs p
            rwa [(finset_single_prime_props (microPrimes s) e').1 p, ite_eq_left hp_mem] at this
          exact (Nat.cast_le.mpr h1).trans (he'_ub2 p hpr hpZ hpY)
        have hs_pos0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
        have hsum_pos : (0 : ℝ) < (((pool s).sum fun _ c => c : ℕ) : ℝ) :=
          lt_of_lt_of_le (by positivity) (hpool_sum_ge6 s hs)
        have hdivR : ((48 * N_mid s * pool s p / ((pool s).sum fun _ c => c) : ℕ) : ℝ) ≤
            (48 * (N_mid s : ℝ) * (pool s p : ℝ)) / (((pool s).sum fun _ c => c : ℕ) : ℝ) := by
          have hnat := Nat.div_mul_le_self (48 * N_mid s * pool s p) ((pool s).sum fun _ c => c)
          have hR : ((48 * N_mid s * pool s p / ((pool s).sum fun _ c => c) : ℕ) : ℝ) *
              (((pool s).sum fun _ c => c : ℕ) : ℝ) ≤ 48 * (N_mid s : ℝ) * (pool s p : ℝ) := by
            exact_mod_cast hnat
          exact (le_div_iff₀ hsum_pos).mpr hR
        have hfrac : (48 * (N_mid s : ℝ) * (pool s p : ℝ)) / (((pool s).sum fun _ c => c : ℕ) : ℝ) ≤
            (960 * (T0 n : ℝ)) * (N_mid s : ℝ) / (p : ℝ) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hs_leT0 : (s : ℝ) ≤ (T0 n : ℝ) := Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hs).2; omega)
          have hnum : 48 * (N_mid s : ℝ) * (pool s p : ℝ) ≤ 48 * (N_mid s : ℝ) * (2 * ((t : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hpool_p (by positivity)
          have h1' := div_le_div₀ (by positivity) hnum (by positivity) (hpool_sum_ge6 s hs)
          have hrew : 48 * (N_mid s : ℝ) * (2 * ((t : ℝ) / (p : ℝ))) / ((1 / 6 : ℝ) * (t : ℝ) / (s : ℝ)) =
              576 * (s : ℝ) * (N_mid s : ℝ) / (p : ℝ) := by
            field_simp [ht_pos.ne', hp_pos.ne', hs_pos.ne']; ring
          have h2' : 576 * (s : ℝ) * (N_mid s : ℝ) / (p : ℝ) ≤ 960 * (T0 n : ℝ) * (N_mid s : ℝ) / (p : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hp_pos.le
            have hnn : 0 ≤ (N_mid s : ℝ) := Nat.cast_nonneg _
            nlinarith only [hs_leT0, hnn, hs_pos]
          linarith only [h1', hrew, h2']
        have hR : (midPool s p : ℝ) ≤ ((48 * N_mid s * pool s p / ((pool s).sum fun _ c => c) : ℕ) : ℝ) + 4 := by
          exact_mod_cast hmul_bd
        dsimp only [C_mid, E_mid]; linarith only [hR, hdivR, hfrac])
      (by -- `hFin_supp`
        intro j hj q hq
        have hjAB := hfinSub hj
        have hle_q : finPool j q ≤ m_of j q := by
          have h1 : finPool j q ≤ pool j q := by
            have := congrArg (fun f : ℕ →₀ ℕ => f q) (hsp_spec j hjAB).1
            rw [Finsupp.add_apply] at this; omega
          exact h1.trans (hpool_le j hjAB q)
        have hq_mem : q ∈ microPrimes j := by
          have hne : m_of j q ≠ 0 := by have := Finsupp.mem_support_iff.mp hq; omega
          exact (finset_single_prime_props (microPrimes j) e').2.2.2 q (Finsupp.mem_support_iff.mpr hne)
        have ⟨hpr, _, _, hsh⟩ := hmem_range j hjAB q hq_mem
        refine ⟨hq_mem, ?_⟩
        dsimp only [cutoff]; by_contra hle; push Not at hle
        have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle; omega)
      (by -- `hWindow`
        intro τ hτ y hy
        obtain ⟨i, hi, rfl⟩ := (finset_single_one_props _ u).2.2.2 y hy
        have hsh : microShell (u i) = τ.uShell := (Finset.mem_filter.mp hi).2
        rcases hΓ_val τ hτ with ⟨_, _, _, hl4, _, hsum_lo, hsum_hi⟩
        rw [hsh]; omega)
      (by -- `hHygiene`
        intro τ hτ
        rcases hΓ_val τ hτ with ⟨_, hfin, _, _, hmid, _, _⟩
        have hA_le : A ≤ τ.finShell := by have := (Finset.mem_Icc.mp hfin).1; omega
        refine ⟨?_, ?_⟩
        · dsimp only [Z_cut, cutoff]
          have hpow : (2 : ℝ) ^ ((A : ℝ) / 20) ≤ (2 : ℝ) ^ ((τ.finShell : ℝ) / 20) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hA_le) (by norm_num))
          have hceil := Nat.ceil_mono hpow
          unfold strictShellCutoff; omega
        · intro s hs p hp r hr hrd
          have hsAB : s ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨(hmid s hs).1, by
            have := (hmid s hs).2; have := (Finset.mem_Icc.mp hfin).2; omega⟩
          have hle_p : midPool s p ≤ m_of s p := by
            have h1 : midPool s p ≤ pool s p := by
              have := congrArg (fun f : ℕ →₀ ℕ => f p) (hsp_spec s hsAB).1
              rw [Finsupp.add_apply] at this; omega
            exact h1.trans (hpool_le s hsAB p)
          have hp_mem : p ∈ microPrimes s := by
            have hne : m_of s p ≠ 0 := by have := Finsupp.mem_support_iff.mp hp; omega
            exact (finset_single_prime_props (microPrimes s) e').2.2.2 p (Finsupp.mem_support_iff.mpr hne)
          have ⟨hpr, _, _, hsh⟩ := hmem_range s hsAB p hp_mem
          have hrp := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hrd; subst hrp
          exact (strictShellCutoff_iff_lt hr.one_lt.le).mpr (by rw [hsh]; exact (hmid s hs).2))
      (fun s hs => env.hmid_small s hs)
      (fun _ _ => by dsimp only [B_fin]; positivity)
      (by -- `hBfin_bd`
        intro τ hτ
        dsimp only [C_U, C_mid, B_fin]
        by_cases hle : U_cnt τ.uShell ≤ U_thresh
        · rw [ite_eq_left hle]; simp; positivity
        · rw [ite_eq_right hle]
          push Not at hle
          have hx_bd := hx_ub τ hτ hle
          have hUpos : (0 : ℝ) < (U_cnt τ.uShell : ℝ) := Nat.cast_pos.mpr (by omega)
          have ⟨_, _, hl1, hl4, _, _, _⟩ := hΓ_val τ hτ
          set m := τ.midShells.length
          have hprod_map : (τ.midShells.map (fun _ => 48 * (960 * (T0 n : ℝ)))).prod =
              (46080 : ℝ) ^ m * (T0 n : ℝ) ^ m := by
            rw [List.map_const', List.prod_replicate]
            change (48 * (960 * (T0 n : ℝ))) ^ m = (46080 : ℝ) ^ m * (T0 n : ℝ) ^ m
            rw [← mul_pow]; congr 1; ring
          rw [hprod_map]
          have hconst : (100000 : ℝ) * 48 * 48 * seqAlpha m 1 * (46080 : ℝ) ^ m ≤ (10 ^ 36 : ℝ) := by
            interval_cases m <;> norm_num [seqAlpha]
          have hα_nn : 0 ≤ seqAlpha m 1 := by interval_cases m <;> norm_num [seqAlpha]
          have hfac_nn : 0 ≤ 48 * (48 * ((Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (U_cnt τ.uShell : ℝ))) *
              (seqAlpha m 1 * ((46080 : ℝ) ^ m * (T0 n : ℝ) ^ m)) := by positivity
          have h1' := mul_le_mul_of_nonneg_right hx_bd hfac_nn
          have hcancel : (T0 n : ℝ) ^ (-(m : ℤ)) * (T0 n : ℝ) ^ m = 1 := by
            rw [zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (pow_ne_zero m hT0R_pos.ne')
          have hrew : (100000 : ℝ) * (U_cnt τ.uShell : ℝ) * (T0 n : ℝ) ^ (-(m : ℤ)) *
              (48 * (48 * ((Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (U_cnt τ.uShell : ℝ))) *
                (seqAlpha m 1 * ((46080 : ℝ) ^ m * (T0 n : ℝ) ^ m))) =
              ((100000 : ℝ) * 48 * 48 * seqAlpha m 1 * (46080 : ℝ) ^ m) *
                ((Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ)) := by
            calc _ = ((100000 : ℝ) * 48 * 48 * seqAlpha m 1 * (46080 : ℝ) ^ m) *
                  ((T0 n : ℝ) ^ (-(m : ℤ)) * (T0 n : ℝ) ^ m) *
                  ((U_cnt τ.uShell : ℝ) * ((Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ) / (U_cnt τ.uShell : ℝ))) := by ring
              _ = ((100000 : ℝ) * 48 * 48 * seqAlpha m 1 * (46080 : ℝ) ^ m) *
                  ((Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ)) := by
                  rw [hcancel, mul_one, mul_div_cancel₀ _ hUpos.ne']
          rw [hrew] at h1'
          have h2' := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ (-(24 / 100 : ℝ)) * (t : ℝ))
          linarith only [h1', h2'])
      (by -- `hHall` via `verify_hHall_shell`
        intro j hj q hq a haq
        have hjAB := hfinSub hj
        have hj25 := hfin25 j hj
        have hle_q : finPool j q ≤ m_of j q := by
          have h1 : finPool j q ≤ pool j q := by
            have := congrArg (fun f : ℕ →₀ ℕ => f q) (hsp_spec j hjAB).1
            rw [Finsupp.add_apply] at this; omega
          exact h1.trans (hpool_le j hjAB q)
        have hq_mem : q ∈ microPrimes j := by
          have hne : m_of j q ≠ 0 := by have := Finsupp.mem_support_iff.mp hq; omega
          exact (finset_single_prime_props (microPrimes j) e').2.2.2 q (Finsupp.mem_support_iff.mpr hne)
        have ⟨hpr, hqZ, hqY, _⟩ := hmem_range j hjAB q hq_mem
        have ⟨hq_ge, hq_le⟩ := env.hfin_rpow j hj25 q hq_mem
        have haq_gt : n < a * q := (Finset.mem_Ioc.mp haq).1
        have ha_pos : 0 < a := by
          by_contra h0; push Not at h0
          have ha0 : a = 0 := by omega
          rw [ha0, zero_mul] at haq_gt
          exact Nat.not_lt_zero n haq_gt
        have hfin_le : (finPool j q : ℝ) ≤
            48 * (N_fin j : ℝ) * (e' q : ℝ) / (((pool j).sum fun _ c => c : ℕ) : ℝ) + 4 := by
          have h1 := (hsp_spec j hjAB).2.2.2.2 q
          have hpool_q : (pool j q : ℝ) ≤ (e' q : ℝ) := by
            have := hpool_le j hjAB q
            rw [(finset_single_prime_props (microPrimes j) e').1 q, ite_eq_left hq_mem] at this
            exact_mod_cast this
          have hj_pos0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hjAB).1; omega)
          have hsum_pos : (0 : ℝ) < (((pool j).sum fun _ c => c : ℕ) : ℝ) :=
            lt_of_lt_of_le (by positivity) (hpool_sum_ge j hjAB)
          have hdivR : ((48 * N_fin j * pool j q / ((pool j).sum fun _ c => c) : ℕ) : ℝ) ≤
              (48 * (N_fin j : ℝ) * (pool j q : ℝ)) / (((pool j).sum fun _ c => c : ℕ) : ℝ) := by
            have hnat := Nat.div_mul_le_self (48 * N_fin j * pool j q) ((pool j).sum fun _ c => c)
            have hR : ((48 * N_fin j * pool j q / ((pool j).sum fun _ c => c) : ℕ) : ℝ) *
                (((pool j).sum fun _ c => c : ℕ) : ℝ) ≤ 48 * (N_fin j : ℝ) * (pool j q : ℝ) := by
              exact_mod_cast hnat
            exact (le_div_iff₀ hsum_pos).mpr hR
          have hnum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpool_q (by positivity : 0 ≤ 48 * (N_fin j : ℝ))) hsum_pos.le
          have hR : (finPool j q : ℝ) ≤ ((48 * N_fin j * pool j q / ((pool j).sum fun _ c => c) : ℕ) : ℝ) + 4 := by
            exact_mod_cast h1
          linarith only [hR, hdivR, hnum]
        have hEerr_le : (48 * (48 * E_U + 4 + seqBeta 4 1 (48 * E_mid + 4)) + 4 : ℝ) ≤
            (2000000 : ℝ) * (T0 n : ℝ) ^ (8 : ℕ) := by
          have hT0_ge : (100000 : ℝ) ≤ (T0 n : ℝ) := by exact_mod_cast hT0_big
          have hG5 : (Γ_max : ℝ) ≤ 5 * (T0 n : ℝ) ^ (6 : ℕ) := by
            have hcast : (Γ_max : ℝ) = 4 * ((T0 n : ℝ) + 1) ^ (6 : ℕ) + 2 * (T0 n : ℝ) + 10 := by
              dsimp only [Γ_max]; push_cast; ring
            have h1' : ((T0 n : ℝ) + 1) ^ (6 : ℕ) ≤ (11 / 10 : ℝ) * (T0 n : ℝ) ^ (6 : ℕ) := by
              have hle : (T0 n : ℝ) + 1 ≤ (101 / 100 : ℝ) * (T0 n : ℝ) := by linarith only [hT0_ge]
              calc ((T0 n : ℝ) + 1) ^ (6 : ℕ)
                  ≤ ((101 / 100 : ℝ) * (T0 n : ℝ)) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) hle 6
                _ = (101 / 100 : ℝ) ^ (6 : ℕ) * (T0 n : ℝ) ^ (6 : ℕ) := by ring
                _ ≤ (11 / 10 : ℝ) * (T0 n : ℝ) ^ (6 : ℕ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            have h2' : 2 * (T0 n : ℝ) + 10 ≤ (1 / 10 : ℝ) * (T0 n : ℝ) ^ (6 : ℕ) := by
              have hp5 : (1000 : ℝ) ≤ (T0 n : ℝ) ^ (5 : ℕ) := by
                calc (1000 : ℝ) ≤ (100000 : ℝ) ^ (5 : ℕ) := by norm_num
                  _ ≤ (T0 n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hT0_ge 5
              nlinarith only [hp5, hT0_ge, show (T0 n : ℝ) ^ (6 : ℕ) = (T0 n : ℝ) * (T0 n : ℝ) ^ (5 : ℕ) by ring]
            linarith only [hcast, h1', h2']
          have hEU_le : E_U ≤ 501 * (T0 n : ℝ) ^ (8 : ℕ) := by
            have hU : (U_thresh : ℝ) ≤ 500 * (T0 n : ℝ) ^ (8 : ℕ) := by
              have hcast : (U_thresh : ℝ) = 100 * (Γ_max : ℝ) * (T0 n : ℝ) ^ (2 : ℕ) := by
                dsimp only [U_thresh]; push_cast; ring
              have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG5 (by norm_num : (0 : ℝ) ≤ 100))
                (by positivity : 0 ≤ (T0 n : ℝ) ^ (2 : ℕ))
              linarith only [hcast, h1', show 100 * (5 * (T0 n : ℝ) ^ (6 : ℕ)) * (T0 n : ℝ) ^ (2 : ℕ) =
                500 * (T0 n : ℝ) ^ (8 : ℕ) by ring]
            have hp8 : (2 : ℝ) ≤ (T0 n : ℝ) ^ (8 : ℕ) := by
              calc (2 : ℝ) ≤ (100000 : ℝ) ^ (8 : ℕ) := by norm_num
                _ ≤ (T0 n : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hT0_ge 8
            dsimp only [E_U]; linarith only [hU, hp8]
          have hbeta : seqBeta 4 1 (48 * E_mid + 4) ≤ (T0 n : ℝ) ^ (8 : ℕ) := by
            have h196 : 48 * E_mid + 4 = 196 := by dsimp only [E_mid]; norm_num
            rw [h196]; exact env.hseqBeta_le
          have hp8 : (1 : ℝ) ≤ (T0 n : ℝ) ^ (8 : ℕ) := by
            calc (1 : ℝ) ≤ (100000 : ℝ) ^ (8 : ℕ) := by norm_num
              _ ≤ (T0 n : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hT0_ge 8
          linarith only [hEU_le, hbeta, hp8]
        have htT0_le : (t : ℝ) * (T0 n : ℝ) ≤ 6 * (n : ℝ) := by
          have hT0_hi := (T0_real_bounds_glue (show 2 ≤ n by omega)).2
          have hlog2_gt : (69 / 100 : ℝ) < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
          have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
          have hT30 : (T0 n : ℝ) ≤ 30 * Real.log (n : ℝ) := by
            have h1' : 20 * Real.log (n : ℝ) / Real.log 2 ≤ 29 * Real.log (n : ℝ) := by
              rw [div_le_iff₀ (by linarith only [hlog2_gt])]; nlinarith only [hlog2_gt, hlog_pos]
            linarith only [hT0_hi, h1', env.hlogn]
          have hmul := mul_le_mul env.ht_hi hT30 hT0R_pos.le (by positivity)
          have hrew : (156 / 1000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) * (30 * Real.log (n : ℝ)) =
              (468 / 100 : ℝ) * (n : ℝ) := by field_simp [hlog_pos.ne']; ring
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith only [hmul, hrew, hn_nn]
        have hK_eq : ((4 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * 1)) ^ 4 = (262144 : ℝ) := by norm_num
        have hEmid_nn : 0 ≤ seqBeta 4 1 (48 * E_mid + 4) := by
          have h196 : 48 * E_mid + 4 = 196 := by dsimp only [E_mid]; norm_num
          rw [h196]; norm_num [seqBeta, seqAlpha]
        have hfin_eq : (((finPool j).sum fun _ c => c : ℕ) : ℝ) = (N_fin j : ℝ) := by
          rw [(hsp_spec j hjAB).2.2.1]
        rw [hfin_eq]
        simpa only [hK_eq] using verify_hHall_shell (n := n) (t := t) (T0 := T0 n) (j := j) (q := q)
          (a := a) (N_fin := N_fin j) (E_j := (pool j).sum fun _ c => c) (e_q := e' q) (fin_q := finPool j q)
          (B_fin := B_fin j) (E_err := 48 * (48 * E_U + 4 + seqBeta 4 1 (48 * E_mid + 4)) + 4)
          (K_const := 262144) (C_B := 10 ^ 36) (C_E := 2000000)
          (by omega) (by omega) ht_pos (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [B_fin]; positivity)
          (by dsimp only [E_U]; linarith only [hEmid_nn, Nat.cast_nonneg (α := ℝ) U_thresh])
          hfin_le (hpool_sum_ge j hjAB) ((he'_ub2 q hpr hqZ hqY).trans_eq (by ring)) le_rfl hEerr_le
          (by have := (Finset.mem_Icc.mp hj25).1; omega) (by have := (Finset.mem_Icc.mp hj25).2; omega)
          hpr.pos hq_ge hq_le ha_pos (by exact_mod_cast haq_gt.le) htT0_le
          (hNfin_lb j hj) env.hHall_t1 env.hHall_t2 env.hHall_t3 env.hHall_t4)
  -- Step 4: Verify exact product identity, `S_drop.card`, and `Z_cut`-rough witness
  refine ⟨T_main, S_drop, hT_sub, hSdrop_mem, ?_, ?_, ?_⟩
  · -- `S_drop.card ≤ ⌊n^{36/100}⌋₊`
    rw [hSdrop_card]
    calc ∑ s ∈ S_lo, rem s
        ≤ ∑ _s ∈ S_lo, (100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max)) :=
          Finset.sum_le_sum fun s hs => (hx_lo s hs).2
      _ = S_lo.card * (100 * T0 n * Γ_max + 5 * Γ_max + 3 * (10 * T0 n * Γ_max)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ⌊(n : ℝ) ^ (36 / 100 : ℝ)⌋₊ := env.hS0_card
  · -- Exact product conservation
    have hu_prod : ∏ s0 ∈ uShells, (uPool s0).prod (fun y c => y ^ c) = ∏ i : Fin M', u i := by
      have hfib : ∏ i : Fin M', u i =
          ∏ s0 ∈ uShells, ∏ i ∈ Finset.univ.filter (fun i : Fin M' => microShell (u i) = s0), u i := by
        refine (Finset.prod_fiberwise_of_maps_to (g := fun i : Fin M' => microShell (u i))
          (t := uShells) (f := u) ?_).symm
        intro i _
        have ⟨hu1, hu25, _⟩ := hu_spec i
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (microShell_le_quarter_T0 (by omega) hu1 hu25), ?_⟩
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [hfib]
      exact Finset.prod_congr rfl fun s0 _ => (finset_single_one_props _ u).2.2.1
    have hfin_zero : ∀ j ∈ Finset.Icc A B, j ∉ finShells → (finPool j).prod (fun y c => y ^ c) = 1 := by
      intro j hj hnot
      have hN0 : N_fin j = 0 := by
        dsimp only [N_fin]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        exfalso; exact hnot (Finset.mem_image.mpr ⟨τ, (Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2⟩)
      have hf0 : finPool j = 0 := by
        have hsum0 : ((finPool j).sum fun _ c => c) = 0 := by rw [(hsp_spec j hj).2.2.1, hN0]
        ext y
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne
        have hge : finPool j y ≤ (finPool j).sum fun _ c => c := by
          rw [Finsupp.sum]
          exact Finset.single_le_sum (f := fun z => finPool j z) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
        omega
      rw [hf0, Finsupp.prod_zero_index]
    have hfin_ext : (∏ j ∈ finShells, (finPool j).prod fun y c => y ^ c) =
        ∏ j ∈ Finset.Icc A B, (finPool j).prod fun y c => y ^ c :=
      Finset.prod_subset hfinSub hfin_zero
    have hmf_prod : (∏ s ∈ Finset.Icc A B, (midPool s).prod fun y c => y ^ c) *
        (∏ j ∈ finShells, (finPool j).prod fun y c => y ^ c) =
        ∏ s ∈ Finset.Icc A B, (pool s).prod fun y c => y ^ c := by
      rw [hfin_ext, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [← (hsp_spec s hs).1,
        Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _)]
    have hpart_AB : Finset.Icc A B = S_lo ∪ S_up := by
      ext s; simp only [S_lo, S_up, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj_AB : Disjoint S_lo S_up := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hpool_drop : (∏ s ∈ Finset.Icc A B, (pool s).prod fun y c => y ^ c) * (∏ q ∈ S_drop, q) =
        ∏ s ∈ Finset.Icc A B, (m_of s).prod fun y c => y ^ c := by
      rw [hpart_AB, Finset.prod_union hdisj_AB, Finset.prod_union hdisj_AB]
      have h1 : ∏ s ∈ S_lo, (pool s).prod (fun y c => y ^ c) = ∏ s ∈ S_lo, (m'_of s).prod fun y c => y ^ c :=
        Finset.prod_congr rfl fun s hs => by dsimp only [pool]; rw [ite_eq_left hs]
      have h2 : ∏ s ∈ S_up, (pool s).prod (fun y c => y ^ c) = ∏ s ∈ S_up, (m_of s).prod fun y c => y ^ c :=
        Finset.prod_congr rfl fun s hs => by
          dsimp only [pool]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_AB hs)]
      rw [h1, h2]
      calc (∏ s ∈ S_lo, (m'_of s).prod fun y c => y ^ c) *
            (∏ s ∈ S_up, (m_of s).prod fun y c => y ^ c) * (∏ q ∈ S_drop, q)
          = ((∏ s ∈ S_lo, (m'_of s).prod fun y c => y ^ c) * (∏ q ∈ S_drop, q)) *
            (∏ s ∈ S_up, (m_of s).prod fun y c => y ^ c) := by ring
        _ = (∏ s ∈ S_lo, (m_of s).prod fun y c => y ^ c) *
            (∏ s ∈ S_up, (m_of s).prod fun y c => y ^ c) := by rw [hm'_prod]
    have hbi := primes_Ioc_strictShellCutoff_eq_biUnion (A := A) (B := B) (by omega) (by omega)
    have hBsucc : B + 1 = s_Y := by omega
    rw [hBsucc] at hbi
    have hm_prod_eq : ∏ s ∈ Finset.Icc A B, (m_of s).prod (fun y c => y ^ c) =
        ∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p := by
      rw [hbi, Finset.prod_biUnion (fun s1 _ s2 _ hne => by
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2; exact hne ((mem_microPrimes_iff.mp h1).2.symm.trans (mem_microPrimes_iff.mp h2).2))]
      exact Finset.prod_congr rfl fun s _ => (finset_single_prime_props (microPrimes s) e').2.2.1
    rw [hT_prod, hu_prod]
    calc ((∏ i : Fin M', u i) * (∏ s ∈ Finset.Icc A B, (midPool s).prod fun y c => y ^ c)) *
          (∏ j ∈ finShells, (finPool j).prod fun y c => y ^ c) * (∏ q ∈ S_drop, q)
        = (∏ i : Fin M', u i) * (((∏ s ∈ Finset.Icc A B, (midPool s).prod fun y c => y ^ c) *
            (∏ j ∈ finShells, (finPool j).prod fun y c => y ^ c)) * (∏ q ∈ S_drop, q)) := by ring
      _ = (∏ i : Fin M', u i) * (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p) := by
          rw [hmf_prod, hpool_drop, hm_prod_eq]
  · -- `Z_cut`-rough witness for every `b ∈ T_main`
    intro b hb
    obtain ⟨s0, _, y, hy, m, hm, rfl⟩ := hT_rough b hb
    obtain ⟨i, _, rfl⟩ := (finset_single_one_props _ u).2.2.2 y hy
    exact ⟨i, m, hm, rfl⟩

/-- **Step 7.5 (Main Public Theorem):** End-to-end assembly of `Erdos390Upper.Stage42PackProp` from
`Stage4TinyProp` (`Erdos390Stage4Tiny`) and `Stage4ShellsProp` (`Erdos390Stage4Shells`). -/
theorem stage42_pack_of_tiny_and_shells
    (hTiny : Stage4TinyProp)
    (hShells : Stage4ShellsProp) :
    Erdos390Upper.Stage42PackProp := by
  classical
  obtain ⟨T_min, hShells_spec⟩ := hShells
  intro ε hε0 hε1
  filter_upwards [eventually_packglue_env hε0 hε1 T_min,
    Erdos390Stage4TopPeel.stage4_top_shell_peel_eventually,
    hTiny hε0 hε1] with n env hTop hTiny_n
  set t : ℕ := ⌊(Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ)⌋₊
  set Y : ℕ := Erdos390UpperMid.Y n
  set s_Y : ℕ := microShell Y
  set A : ℕ := 6 * T0 n / 100 + 1
  set B : ℕ := s_Y - 1
  set k_split : ℕ := microShell (n / Y)
  set Z_cut : ℕ := strictShellCutoff A
  set Y_eff : ℕ := strictShellCutoff s_Y
  set S_lo : Finset ℕ := Finset.Icc A (k_split + 7)
  rcases hTop with ⟨hP_spec, hQ_spec, hk7_lt_sY, hTop_call⟩
  have hY_eq13 : ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊ = Y := rfl
  rw [hY_eq13] at hP_spec hQ_spec hk7_lt_sY hTop_call
  dsimp only
  intro R R3 hR_sub hR3_sub _ _ _ e he_ub he_low29 he_band_hi he_W he_band1 he_band2 he_band3
  have hn : 10000 ≤ n := env.hn
  have hT0_big : 100000 ≤ T0 n := le_trans (le_max_left _ _) env.hT0
  have hk_lo : 35 * T0 n / 100 - 2 ≤ k_split := env.hk_lo
  have hk_hi : k_split ≤ 35 * T0 n / 100 + 2 := env.hk_hi
  have hsY_lo : 65 * T0 n / 100 - 1 ≤ s_Y := env.hsY_lo
  have hsY_hi : s_Y ≤ 65 * T0 n / 100 := env.hsY_hi
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [env.hlogn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) env.ht_lo
  -- Step 1: Invoke `Erdos390Stage4TopPeel`
  have ht_top_lo : (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (t : ℝ) := by
    have hnn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [env.ht_lo, hnn]
  have ht_top_hi : (t : ℝ) ≤ (1 / 5 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hnn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [env.ht_hi, hnn]
  have hQ_ub : ∀ q ∈ Erdos390Stage4TopPeel.topPeelQ n,
      (e q : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (q : ℝ)) + 2 := by
    intro q hq
    have ⟨hqpr, _, hqY, hqsh⟩ := hQ_spec q hq
    have hgtB2 : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < q :=
      microShell_lt_imp_lt (by have := env.hB2_sh; dsimp only [Y, k_split, s_Y] at *; omega)
    exact (he_band3 q hqpr hgtB2 hqY).2
  have hP_lb : ∀ p ∈ Erdos390Stage4TopPeel.topPeelP n,
      (37 / 100 : ℝ) * ((t : ℝ) / (p : ℝ)) - 2 ≤ (e p : ℝ) := by
    intro p hp
    have ⟨hpr, _, hp_gt, hpY, _, _⟩ := hP_spec p hp
    by_cases hle : p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊
    · exact (he_band2 p hpr hp_gt hle).1
    · push Not at hle
      have h3 := (he_band3 p hpr hle hpY).1
      have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
      linarith only [h3, htp_nn]
  obtain ⟨T_top, d_P, hTtop_sub, hTtop_sm, hTtop_Q, hdP_spec, hTtop_fac⟩ :=
    hTop_call t e ht_top_lo ht_top_hi hQ_ub hP_lb
  -- Define post-top-peel demand `e₁`
  let e₁ : ℕ → ℕ := fun p => e p - if p ∈ Erdos390Stage4TopPeel.topPeelP n then d_P p else 0
  have he1_le : ∀ p, e₁ p ≤ e p := fun p => Nat.sub_le _ _
  have hTtop_fac_e1 : ∀ p, p.Prime → 29 ≤ p → p ≤ Y →
      (∏ x ∈ T_top, x).factorization p + (if p ≤ Y_eff then e₁ p else 0) = e p := by
    intro p hpr hp29 hpY
    rw [hTtop_fac p hpr]
    by_cases hQ : p ∈ Erdos390Stage4TopPeel.topPeelQ n
    · have hsh := (hQ_spec p hQ).2.2.2
      have hnotYeff : ¬ p ≤ Y_eff := by
        intro hle; have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle
        dsimp only [Y, s_Y] at *; omega
      rw [ite_eq_left hQ, ite_eq_right hnotYeff, add_zero]
    · have hYeff : p ≤ Y_eff := by
        have hlt : microShell p < s_Y := by
          have hle : microShell p ≤ s_Y := microShell_mono hpY
          by_contra hge; push Not at hge
          have heq : microShell p = s_Y := by omega
          exact hQ (Finset.mem_filter.mpr ⟨mem_microPrimes_iff.mpr ⟨hpr, heq⟩, hpY⟩)
        exact (strictShellCutoff_iff_lt hpr.one_lt.le).mpr hlt
      rw [ite_eq_right hQ, ite_eq_left hYeff]
      dsimp only [e₁]
      by_cases hP : p ∈ Erdos390Stage4TopPeel.topPeelP n
      · rw [ite_eq_left hP]
        have hd : d_P p ≤ e p := (hdP_spec p hP).1.trans (Nat.div_le_self _ _)
        omega
      · rw [ite_eq_right hP]; omega
  -- Step 2: Log-weight bounds on `e₁` and invoke `hTiny_n`
  have he_band_ub : ∀ p, p.Prime → Z_cut < p → p ≤ Y →
      (e p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
    intro p hpr hpZ hpY
    have ⟨hp4, _⟩ := env.hZ_ge_band1 p hpr hpZ
    by_cases h1 : p ≤ n / Y
    · have hbd := (he_band1 p hpr hp4 h1).2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hYlt : (Y : ℝ) < (n : ℝ) := by
        have h1' : (Y : ℝ) ≤ (n : ℝ) ^ (13 / 20 : ℝ) := Nat.floor_le (by positivity)
        have h2' : (n : ℝ) ^ (13 / 20 : ℝ) < (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
        rw [Real.rpow_one] at h2'; exact lt_of_le_of_lt h1' h2'
      have hden_pos : 0 < Real.log (n : ℝ) - Real.log (p : ℝ) :=
        sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr hpr.pos) (lt_of_le_of_lt (Nat.cast_le.mpr hpY) hYlt))
      have hrat_nn : 0 ≤ Real.log (p : ℝ) / (Real.log (n : ℝ) - Real.log (p : ℝ)) :=
        div_nonneg hlogp_nn hden_pos.le
      have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
      nlinarith only [hbd, hrat_nn, htp_nn]
    · push Not at h1
      by_cases h2 : p ≤ ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊
      · exact (he_band2 p hpr h1 h2).2
      · push Not at h2
        exact (he_band3 p hpr h2 hpY).2
  set W_tot : ℝ := (20 / Real.log (2 : ℝ)) *
    ∑ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, (e₁ p : ℝ) * Real.log (p : ℝ)
  set M : ℕ := ⌊W_tot / ((T0 n + 9 : ℕ) : ℝ)⌋₊
  have ⟨hM_lo, hM_hi⟩ := logWeight_e1_bounds env he_ub he_W he_band_ub he1_le
    hTtop_sub hTtop_sm hTtop_Q hTtop_fac_e1
  have he1_low29 : ∀ p, p.Prime → 29 ≤ p → p ≤ Y_eff → ⌊(1 / 5 : ℝ) * (t : ℝ) / (p : ℝ)⌋₊ ≤ e₁ p := by
    intro p hpr hp29 hpYeff
    dsimp only [e₁]
    by_cases hP : p ∈ Erdos390Stage4TopPeel.topPeelP n
    · rw [ite_eq_left hP]
      have h24 := (hdP_spec p hP).2
      have htp_nn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
      have h1' : (1 / 5 : ℝ) * (t : ℝ) / (p : ℝ) ≤ ((e p - d_P p : ℕ) : ℝ) := by
        linarith only [h24, htp_nn,
          show (1 / 5 : ℝ) * (t : ℝ) / (p : ℝ) = (1 / 5 : ℝ) * ((t : ℝ) / (p : ℝ)) by ring]
      exact Nat.floor_le_of_le h1'
    · rw [ite_eq_right hP, Nat.sub_zero]
      exact he_low29 p hpr hp29 (hpYeff.trans env.hYeff_hi)
  have he1_hi2d : ∀ p, p.Prime → 2 * (n / Y) < p → p ≤ Y_eff →
      ⌊(97 / 100 : ℝ) * (t : ℝ) / (p : ℝ)⌋₊ ≤ e₁ p ∧
      (e₁ p : ℝ) ≤ (1001 / 1000 : ℝ) * ((t : ℝ) / (p : ℝ)) + 2 := by
    intro p hpr hgt hpYeff
    have hnotP : p ∉ Erdos390Stage4TopPeel.topPeelP n := by
      intro hP; have := env.hP_le_2div p hP; dsimp only [Y] at *; omega
    have he1_eq : e₁ p = e p := by dsimp only [e₁]; rw [ite_eq_right hnotP, Nat.sub_zero]
    rw [he1_eq]
    have hpY : p ≤ Y := hpYeff.trans env.hYeff_hi
    have hgtB2 : ⌊(121 / 100 : ℝ) * ((n : ℝ) / (Y : ℝ))⌋₊ < p := lt_trans env.h2div_gt_B2 hgt
    exact ⟨he_band_hi p hpr hgt hpY, (he_band3 p hpr hgtB2 hpY).2⟩
  obtain ⟨M', u, T_round2, e', hT2_sub, hT2_sm, hM_eq, hT2_card, hT2_disj, hu_spec, hu_mult,
    he'_le, he'_eq, he'_sub, hTiny_prod⟩ :=
    hTiny_n Z_cut Y_eff M env.hZ_lo env.hZ_hi env.hYeff_lo env.hYeff_hi hM_lo hM_hi e₁
      (fun p hpr hp29 hpYeff => (he1_le p).trans (he_ub p hpr hp29 (hpYeff.trans env.hYeff_hi)))
      he1_low29 he1_hi2d
  -- Step 3: Post-`Tiny` shell profile and target window
  have ⟨hB1, hB2, hB3, he'_ub_both, hE_lo, he'_pos_lo⟩ :=
    shell_profile_after_top_and_tiny env hP_spec (fun _ _ _ _ => rfl)
      (fun p hp => (hdP_spec p hp).1) he_low29 he_band1 he_band2 he_band3 he'_le he'_eq he'_sub
  have ⟨hWin_lo, hWin_hi⟩ :=
    post_tiny_target_window env rfl hM_lo hT2_sub hM_eq hT2_card
      (fun i => (hu_spec i).1) (fun p hpr hpZ hpYeff => (he'_ub_both p hpr hpZ hpYeff).1) hTiny_prod
  -- Step 4: Build continuous plan, round, and realize into `(T_main, S_drop)`
  set U_cnt : ℕ → ℕ := fun s0 => (Finset.univ.filter fun i : Fin M' => microShell (u i) = s0).card
  set uShells : Finset ℕ := (Finset.Iic (T0 n / 4)).filter (fun s0 => 0 < U_cnt s0)
  set E_tgt : ℕ → ℕ := fun s => ∑ p ∈ microPrimes s, e' p
  have hM'_lo : (444 / 1000 : ℝ) * (t : ℝ) ≤ (M' : ℝ) := by
    have hcast : (M' : ℝ) + (T_round2.card : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq
    linarith only [hcast, hM_lo, hT2_card]
  have hM'_hi : (M' : ℝ) ≤ (90 / 100 : ℝ) * (t : ℝ) := by
    have hcast : (M' : ℝ) + (T_round2.card : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq
    linarith only [hcast, hM_hi, Nat.cast_nonneg (α := ℝ) T_round2.card]
  have hu_maps : ∀ i : Fin M', microShell (u i) ∈ uShells := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (microShell_le_quarter_T0 (by omega) (hu_spec i).1 (hu_spec i).2.1),
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hU_sum : ∑ s0 ∈ uShells, U_cnt s0 = M' := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin M')))
      (t := uShells) (g := fun i : Fin M' => microShell (u i))
    have h2 : (Finset.univ.filter fun i : Fin M' => microShell (u i) ∈ uShells) = Finset.univ := by
      ext i; simp [hu_maps i]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hU_wt_eq : ∑ s0 ∈ uShells, s0 * U_cnt s0 = ∑ i : Fin M', microShell (u i) := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M')))
      (g := fun i : Fin M' => microShell (u i))
      (t := uShells) (f := fun i : Fin M' => microShell (u i)) (fun i _ => hu_maps i)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun s0 _ => ?_
    have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin M' => microShell (u i) = s0),
        microShell (u i) = s0 := fun i hi => (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hU_wt_eq] at hWin_lo hWin_hi
  obtain ⟨Γ, w, s0_star, low_rep, up_rep, hs0_star, hΓ_val, hw_bd, hlow_spec, hup_spec,
    hw_u, hw_up, hw_lo, hK_le, hfin_boot, hfin_lo⟩ :=
    build_continuous_tuple_plan env hShells_spec hM'_lo hM'_hi uShells (Finset.filter_subset _ _)
      hU_sum hWin_lo hWin_hi hB1 hB2 hB3
  obtain ⟨Γ_act, x, hΓact_sub, _, hx_u, hx_up, hx_lo, hx_ub, hNfin_lb⟩ :=
    round_continuous_tuple_plan env uShells (Finset.filter_subset _ _) hE_lo
      Γ w s0_star low_rep up_rep hs0_star hΓ_val hw_bd hlow_spec hup_spec
      hw_u hw_up hw_lo hK_le hfin_boot hfin_lo
  obtain ⟨T_main, S_drop, hTmain_sub, hSdrop_mem, hSdrop_card, hMain_prod, hMain_rough⟩ :=
    realize_rounded_tuple_plan env hu_spec hu_mult
      (fun p hpr hpZ hpYeff => (he'_ub_both p hpr hpZ hpYeff).2) hE_lo he'_pos_lo
      Γ_act x (fun τ hτ => hΓ_val τ (hΓact_sub hτ)) hx_u hx_up hx_lo hx_ub hNfin_lb
  -- Step 5: Assemble `T_42 := T_top ∪ T_round2 ∪ T_main`, `S₀ := S_drop`, `c := fun _ => 1`
  have hTmain_sm : ∀ b ∈ T_main, ∀ p, p.Prime → p ∣ b → 29 ≤ p ∧ p ≤ Y_eff := by
    intro b hb p hpr hpb
    have hprod_ne : (∏ i : Fin M', u i) * (∏ q ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, q ^ e' q) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (show 0 < u i by have := (hu_spec i).1; omega).ne')
        (Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero)
    have hbdvd : b ∣ (∏ i : Fin M', u i) * (∏ q ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, q ^ e' q) := by
      rw [← hMain_prod]
      exact (Finset.dvd_prod_of_mem _ hb).trans (dvd_mul_right _ _)
    have hpdvd := hpb.trans hbdvd
    rcases hpr.dvd_mul.mp hpdvd with h1 | h2
    · obtain ⟨i, _, hpi⟩ := (hpr.prime.dvd_finsetProd_iff u).mp h1
      have ⟨hp29, hpZ⟩ := (hu_spec i).2.2 p hpr hpi
      have hZ_le_Yeff : Z_cut ≤ Y_eff := by
        dsimp only [Z_cut, Y_eff]
        have hpow : (2 : ℝ) ^ ((A : ℝ) / 20) ≤ (2 : ℝ) ^ ((s_Y : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
        have hceil := Nat.ceil_mono hpow
        unfold strictShellCutoff; omega
      exact ⟨hp29, hpZ.trans hZ_le_Yeff⟩
    · obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff (fun q => q ^ e' q)).mp h2
      rcases Finset.mem_filter.mp hq with ⟨hIoc, hqpr⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp (hpr.dvd_of_dvd_pow hpq)
      subst heq
      rcases Finset.mem_Ioc.mp hIoc with ⟨hgtZ, hleY⟩
      exact ⟨(env.hZ_ge_band1 p hpr hgtZ).2, hleY⟩
  have hdisj_top_r2 : Disjoint T_top T_round2 := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨q, hq, hqb⟩ := hTtop_Q b hb1
    have ⟨hqpr, _, _, hqsh⟩ := hQ_spec q hq
    have hq_le := (hT2_sm b hb2 q hqpr hqb).2
    have := (strictShellCutoff_iff_lt hqpr.one_lt.le).mp hq_le
    dsimp only [Y, s_Y] at *; omega
  have hdisj_top_main : Disjoint T_top T_main := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨q, hq, hqb⟩ := hTtop_Q b hb1
    have ⟨hqpr, _, _, hqsh⟩ := hQ_spec q hq
    have hq_le := (hTmain_sm b hb2 q hqpr hqb).2
    have := (strictShellCutoff_iff_lt hqpr.one_lt.le).mp hq_le
    dsimp only [Y, s_Y] at *; omega
  have hdisj_r2_main : Disjoint T_round2 T_main := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨i, m, hm, rfl⟩ := hMain_rough b hb2
    exact hT2_disj (u i * m) hb1 i m hm rfl
  let T_42 : Finset ℕ := T_top ∪ T_round2 ∪ T_main
  refine ⟨T_42, S_drop, fun _ => 1, ?_, ?_, ?_, ?_, ?_, hSdrop_card, fun _ _ => by norm_num, ?_⟩
  · -- `T_42 ⊆ Ioc n (2 * n)`
    exact Finset.union_subset (Finset.union_subset hTtop_sub hT2_sub) hTmain_sub
  · -- Upper prime bound `≤ Y`
    intro b hb p hpr hpb
    simp only [T_42, Finset.mem_union] at hb
    rcases hb with (h | h) | h
    · exact (hTtop_sm b h p hpr hpb).2
    · exact (hT2_sm b h p hpr hpb).2.trans env.hYeff_hi
    · exact (hTmain_sm b h p hpr hpb).2.trans env.hYeff_hi
  · -- Lower prime bound `29 ≤ p`
    intro b hb p hpr hpb
    simp only [T_42, Finset.mem_union] at hb
    rcases hb with (h | h) | h
    · exact (hTtop_sm b h p hpr hpb).1
    · exact (hT2_sm b h p hpr hpb).1
    · exact (hTmain_sm b h p hpr hpb).1
  · -- `S_drop ⊆ (Icc 29 Y).filter Nat.Prime`
    intro q hq
    obtain ⟨s, hs, hqs⟩ := hSdrop_mem q hq
    rcases Finset.mem_Icc.mp hs with ⟨hsA, hsHi⟩
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hqs
    have hqZ : Z_cut < q := by
      by_contra hle; push Not at hle
      have := (strictShellCutoff_iff_lt hpr.one_lt.le).mp hle; omega
    have hqY : q ≤ Y :=
      ((strictShellCutoff_iff_lt hpr.one_lt.le).mpr (by dsimp only [Y, s_Y, k_split] at *; omega)).trans env.hYeff_hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(env.hZ_ge_band1 q hpr hqZ).2, hqY⟩, hpr⟩
  · -- `Disjoint S_drop (R ∪ R3)`
    rw [Finset.disjoint_left]; intro q hq hR
    obtain ⟨s, hs, hqs⟩ := hSdrop_mem q hq
    have hq40 : q ≤ ⌊(n : ℝ) ^ (40 / 100 : ℝ)⌋₊ := env.hSlo_le_40 s hs q hqs
    rcases Finset.mem_union.mp hR with h | h
    · have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR_sub h)).1).1; omega
    · have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hR3_sub h)).1).1; omega
  · -- Exact factorization on `[29, Y]`
    have hprod_T42 : (∏ b ∈ T_42, b) * (∏ q ∈ S_drop, q) =
        (∏ b ∈ T_top, b) * (∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e₁ p) := by
      have hdisj12 : Disjoint (T_top ∪ T_round2) T_main :=
        Finset.disjoint_union_left.mpr ⟨hdisj_top_main, hdisj_r2_main⟩
      dsimp only [T_42]
      rw [Finset.prod_union hdisj12, Finset.prod_union hdisj_top_r2]
      calc (∏ b ∈ T_top, b) * (∏ b ∈ T_round2, b) * (∏ b ∈ T_main, b) * (∏ q ∈ S_drop, q)
          = (∏ b ∈ T_top, b) * ((∏ b ∈ T_round2, b) * ((∏ b ∈ T_main, b) * (∏ q ∈ S_drop, q))) := by ring
        _ = (∏ b ∈ T_top, b) * ((∏ b ∈ T_round2, b) * (∏ i : Fin M', u i) *
              (∏ p ∈ (Finset.Ioc Z_cut Y_eff).filter Nat.Prime, p ^ e' p)) := by rw [hMain_prod]; ring
        _ = (∏ b ∈ T_top, b) * (∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e₁ p) := by rw [hTiny_prod]
    have hne_T42 : (∏ b ∈ T_42, b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => by
      have hsub := Finset.union_subset (Finset.union_subset hTtop_sub hT2_sub) hTmain_sub hb
      have := (Finset.mem_Ioc.mp hsub).1; omega
    have hne_Sdrop : (∏ q ∈ S_drop, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
      obtain ⟨s, _, hqs⟩ := hSdrop_mem q hq
      exact (mem_microPrimes_iff.mp hqs).1.ne_zero
    have hne_Ttop : (∏ b ∈ T_top, b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => by
      have := (Finset.mem_Ioc.mp (hTtop_sub hb)).1; omega
    have hne_e1 : (∏ q ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, q ^ e₁ q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero
    intro p hpr hp29 hpY
    have hfac := congrArg (fun x => x.factorization p) hprod_T42
    rw [Nat.factorization_mul hne_T42 hne_Sdrop, Finsupp.add_apply,
      Nat.factorization_mul hne_Ttop hne_e1, Finsupp.add_apply] at hfac
    have hSdrop_fac : (∏ q ∈ S_drop, q).factorization p = if p ∈ S_drop then 1 else 0 := by
      rw [Nat.factorization_prod_apply (fun q hq => by
        obtain ⟨s, _, hqs⟩ := hSdrop_mem q hq; exact (mem_microPrimes_iff.mp hqs).1.ne_zero)]
      have hpt : ∀ q ∈ S_drop, q.factorization p = if q = p then 1 else 0 := by
        intro q hq
        obtain ⟨s, _, hqs⟩ := hSdrop_mem q hq
        have hqpr := (mem_microPrimes_iff.mp hqs).1
        by_cases heq : q = p
        · subst heq; simp [hqpr.factorization_self]
        · rw [ite_eq_right heq, hqpr.factorization, Finsupp.single_apply, ite_eq_right heq]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
    have he1_fac : (∏ q ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, q ^ e₁ q).factorization p =
        if p ≤ Y_eff then e₁ p else 0 := by
      rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero)]
      have hpt : ∀ q ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime,
          (q ^ e₁ q).factorization p = if q = p then e₁ p else 0 := by
        intro q hq
        have hqpr := (Finset.mem_filter.mp hq).2
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqpr.factorization, Finsupp.single_apply]
        by_cases heq : q = p
        · subst heq; simp
        · rw [ite_eq_right heq, ite_eq_right heq, mul_zero]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
      by_cases hle : p ≤ Y_eff
      · rw [ite_eq_left hle, ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp29, hle⟩, hpr⟩)]
      · rw [ite_eq_right hle, ite_eq_right (by intro hm; exact hle (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2)]
    rw [hSdrop_fac, he1_fac] at hfac
    rw [hfac, hTtop_fac_e1 p hpr hp29 hpY]

end Erdos390Stage4PackGlue
