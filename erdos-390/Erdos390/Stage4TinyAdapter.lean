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
public import Erdos390.UpperMid
public import Erdos390.SmoothU
public import Erdos390.Stage4Tiny

/-!
# Stage 4.2a Adapter for `Erdos390Stage4PackGlue.Stage4TinyProp`

This module adapts `Erdos390Stage4Tiny.stage4_tiny_pack_eventually` to the exact
`Stage4TinyProp` interface expected by `Erdos390Stage4PackGlue` and `Erdos390Stage4Pack`.
-/

@[expose] public section

open scoped Nat
open Filter Asymptotics Topology

namespace Erdos390Stage4TinyAdapter

private lemma tendsto_floor_mul_n_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ =>
        ((Nat.floor (c * (n : ℝ) / Real.log (n : ℝ)) : ℕ) : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 c) := by
  have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp only [Function.comp_apply, Real.rpow_one]
  have hlo_lim : Tendsto (fun n : ℕ => c - Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have hlt := Nat.lt_floor_add_one (c * (n : ℝ) / Real.log (n : ℝ))
    rw [le_div_iff₀ hq_pos]
    have hrew : (c - Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) =
        c * (n : ℝ) / Real.log (n : ℝ) - 1 := by
      field_simp [hn_pos.ne', hlog_pos.ne']
    linarith only [hlt, hrew]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have hle : ((Nat.floor (c * (n : ℝ) / Real.log (n : ℝ)) : ℕ) : ℝ) ≤
        c * (n : ℝ) / Real.log (n : ℝ) :=
      Nat.floor_le (by positivity)
    rw [div_le_iff₀ hq_pos]
    linarith only [hle, show c * ((n : ℝ) / Real.log (n : ℝ)) =
      c * (n : ℝ) / Real.log (n : ℝ) by ring]

/-- Exact `Erdos390Stage4PackGlue.Stage4TinyProp` contract proved from
`Erdos390Stage4Tiny.stage4_tiny_pack_eventually`. -/
theorem stage4_tiny_prop :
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
                ∏ p ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, p ^ e p := by
  intro ε hε_pos hε_lt t U
  have hc_pos : 0 < Erdos390UpperMid.C0 + ε := by
    unfold Erdos390UpperMid.C0; linarith
  have hc_le : Erdos390UpperMid.C0 + ε ≤ 1 := by
    unfold Erdos390UpperMid.C0; linarith
  have ht : Tendsto (fun n : ℕ => (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop
      (𝓝 (Erdos390UpperMid.C0 + ε)) :=
    tendsto_floor_mul_n_div_log hc_pos
  filter_upwards [Erdos390Stage4Tiny.stage4_tiny_pack_eventually hc_pos hc_le ht] with n hmain
  intro Y Z_cut Y_eff M hZcut_lo hZcut_hi hYeff_lo hYeff_hi hM_lo hM_hi e he_ub he_lo _he_band3
  obtain ⟨M', u, T_round2, e', hcard_eq, hT_card, hu_prop, hu_fib, hT_sub, _hT_29,
      hT_disj, _he'_zero, he'_mid, he'_band3, hprod, _hfac⟩ :=
    hmain M Z_cut Y_eff (U n) e hM_lo hM_hi hZcut_lo hZcut_hi hYeff_lo hYeff_hi
      (Erdos390SmoothU.smoothU_subset n (t n) (2 * Erdos390UpperMid.M_cut)) he_ub he_lo
  refine ⟨M', u, T_round2, e', hT_sub, ?_, hcard_eq, hT_card, hT_disj,
    fun i => ⟨(hu_prop i).1, (hu_prop i).2.1, (hu_prop i).2.2.2⟩,
    ?_, ?_, he'_mid, ?_, hprod⟩
  · intro b hb p hp hpb
    have hdvd_prod : p ∣ ∏ q ∈ (Finset.Icc 29 Y_eff).filter Nat.Prime, q ^ e q := by
      rw [← hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpb.trans (Finset.dvd_prod_of_mem _ hb)) _) _
    obtain ⟨q, hq_mem, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd_prod
    have hqf := Finset.mem_filter.mp hq_mem
    have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqf.2).mp (hp.dvd_of_dvd_pow hpq)
    subst hp_eq
    exact Finset.mem_Icc.mp hqf.1
  · intro x hx
    have hfib := hu_fib x hx
    have hexp : (-(24 / 100 : ℝ)) = ((-24 : ℝ) / 100) := by norm_num
    rw [hexp]
    exact hfib
  · intro p hp hpZ hpY
    by_cases hmid : p ≤ 2 * (n / Y)
    · exact le_of_eq (he'_mid p hp hpZ hmid)
    · exact (he'_band3 p hp (lt_of_not_ge hmid) hpY).1
  · intro p hp hplo hphi
    have h1 := (he'_band3 p hp hplo hphi).2
    have hnn : 0 ≤ (t n : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hrew1 : (1 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) = (1 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by
      ring
    have hrew2 : (2 / 1000 : ℝ) * (t n : ℝ) / (p : ℝ) = (2 / 1000 : ℝ) * ((t n : ℝ) / (p : ℝ)) := by
      ring
    rw [hrew1] at h1
    rw [hrew2]
    linarith only [h1, hnn]

end Erdos390Stage4TinyAdapter
