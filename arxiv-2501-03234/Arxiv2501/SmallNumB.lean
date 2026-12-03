/-
Copyright 2025 The Formal Conjectures Authors.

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
public import Arxiv2501.SmallNum2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Small-Numerator Bound Part B (Sections 8.4–8.5)
-/

@[expose] public section

namespace Arxiv.«2501.03234».SmallNum

section SmallNumB

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open scoped BigOperators

/-! ### Section 8.4: From reciprocal sums to the sign (`(B5)`) -/

lemma eps_eq_neg_lam {p n v : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hv_pos : 0 < v) (hv_lt : v < p) (hv_odd : Odd v)
    (hn_pos : 0 < n) (hn_lt : n < p) (hn_odd : Odd n) :
    eps p n v = - lam p ((v : ZMod p) * (n : ZMod p)⁻¹) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [eps, ite_eq_left rfl]
    simp only [Nat.cast_one, inv_one, mul_one, lam]
    rw [ZMod.val_cast_of_lt hv_lt, Nat.odd_iff.mp hv_odd]
    norm_num
  · have hn_gt1 : 1 < n := by omega
    have : NeZero n := ⟨by omega⟩
    have hcop : Nat.Coprime p n :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn_pos hn_lt)
    have hpn_eq : (p : ZMod n) * (p : ZMod n)⁻¹ = 1 := by
      rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm,
        hcop.gcd_eq_one, Nat.cast_one]
    set c := c_n p n
    have hc_lt : c < n := ZMod.val_lt _
    have hpc_eq : (p : ZMod n) * (c : ZMod n) = -1 := by
      have hc_eq : (c : ZMod n) = -(p : ZMod n)⁻¹ := ZMod.natCast_zmod_val _
      rw [hc_eq, mul_neg, hpn_eq]
    have hpc_dvd : n ∣ p * c + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hpc_eq]; ring
    rcases hpc_dvd with ⟨k, hk⟩
    set r := (v * c) % n
    set q := (v * c) / n
    have hvc : v * c = n * q + r := (Nat.div_add_mod (v * c) n).symm
    have hr_lt : r < n := Nat.mod_lt _ (by omega)
    have hpr_v : p * r + v = n * (k * v - p * q) := by
      have h1 : p * (v * c) = p * (n * q + r) := congrArg (p * ·) hvc
      have h2 : v * (p * c + 1) = v * (n * k) := congrArg (v * ·) hk
      zify at h1 h2 ⊢
      have h3 : (p * r + v : ℤ) = n * (k * v - p * q) := by linarith
      have hnn : (0 : ℤ) ≤ (k * v : ℤ) - p * q := by
        have hpos : (0 : ℤ) < p * r + v := by positivity
        nlinarith [show (0 : ℤ) < n by exact_mod_cast hn_pos]
      have hle_pq : p * q ≤ k * v := by exact_mod_cast (sub_nonneg.mp hnn)
      rw [Nat.cast_sub hle_pq]
      push_cast
      exact h3
    set t := k * v - p * q
    have htn_lt : t * n < p * n := by
      have h1 : t * n = p * r + v := by linarith
      have h2 : p * r + v ≤ p * (n - 1) + (p - 1) := by
        have : r ≤ n - 1 := by omega
        have : v ≤ p - 1 := by omega
        nlinarith
      have h3 : p * (n - 1) + (p - 1) = p * n - 1 := by
        have hpn : p * (n - 1) + p = p * n := by
          calc p * (n - 1) + p = p * (n - 1 + 1) := by ring
            _ = p * n := by rw [Nat.sub_add_cancel hn_pos]
        have hpn_pos : 1 ≤ p * n := Nat.mul_pos hp.pos hn_pos
        omega
      omega
    have ht_lt_p : t < p := Nat.lt_of_mul_lt_mul_right htn_lt
    have hn_ne0 : (n : ZMod p) ≠ 0 := by
      intro h0; have := congrArg ZMod.val h0
      rw [ZMod.val_cast_of_lt hn_lt, ZMod.val_zero] at this; omega
    have ht_val : ((v : ZMod p) * (n : ZMod p)⁻¹).val = t := by
      have hmod : (t : ZMod p) * (n : ZMod p) = (v : ZMod p) := by
        have heq : (t * n : ℕ) = p * r + v := by linarith
        have := congrArg (Nat.cast (R := ZMod p)) heq
        push_cast at this
        simpa [ZMod.natCast_self] using this
      have hinv : (v : ZMod p) * (n : ZMod p)⁻¹ = (t : ZMod p) := by
        rw [← hmod, mul_assoc, mul_inv_cancel₀ hn_ne0, mul_one]
      rw [hinv, ZMod.val_cast_of_lt ht_lt_p]
    have hpar : (t % 2 = 0 ∧ r % 2 = 1) ∨ (t % 2 = 1 ∧ r % 2 = 0) := by
      have hp2 := Nat.odd_iff.mp hp_odd
      have hv2 := Nat.odd_iff.mp hv_odd
      have hn2 := Nat.odd_iff.mp hn_odd
      have heq := congrArg (· % 2) (show t * n = p * r + v by linarith)
      have htn : (t * n) % 2 = t % 2 := by rw [Nat.mul_mod, hn2, mul_one, Nat.mod_mod]
      have hpr : (p * r + v) % 2 = (r % 2 + 1) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, hp2, one_mul, Nat.mod_mod, hv2]
      rw [htn, hpr] at heq
      omega
    simp only [eps, ite_eq_right hn1, lam, ht_val]
    change (if r % 2 = 0 then (1 : ℝ) else -1) = -(if t % 2 = 0 then (1 : ℝ) else -1)
    rcases hpar with ⟨ht0, hr1⟩ | ⟨ht1, hr0⟩
    · simp [ht0, hr1]
    · simp [ht1, hr0]

lemma odd_recip_exp_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    {T : ℝ}
    (hT_lo : 2 * Real.exp (Real.log (p : ℝ) / (1000 * (Real.log (Real.log (p : ℝ))) ^ 2)) ≤ T)
    (hT_hi : T < (p : ℝ))
    {v : ℕ} (hv : (v : ZMod p) ≠ 0) :
    ‖∑ n ∈ (Finset.Icc 1 ⌊T⌋₊).filter Odd,
        Complex.exp (2 * Real.pi * Complex.I * (v : ℝ) *
          (((n : ZMod p)⁻¹).val : ℝ) / (p : ℝ))‖ ≤
      (9 / 8) * ((1 + Real.log (Real.log (Real.log (p : ℝ)))) /
        (Real.log (Real.log (p : ℝ))) ^ 4) * T := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hTmin_pos :
      0 < Real.exp (Real.log (p : ℝ) / (1000 * (Real.log (Real.log (p : ℝ))) ^ 2)) :=
    Real.exp_pos _
  have hT_pos : 0 < T := by linarith
  let term : ℕ → ℂ := fun n =>
    Complex.exp (2 * Real.pi * Complex.I * (v : ℝ) * (((n : ZMod p)⁻¹).val : ℝ) / (p : ℝ))
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, term n =
      (∑ n ∈ (Finset.Icc 1 ⌊T⌋₊).filter Odd, term n) +
      (∑ n ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun n => ¬ Odd n), term n) := by
    symm; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have heven_bij : ∑ n ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun n => ¬ Odd n), term n =
      ∑ m ∈ Finset.Icc 1 ⌊T / 2⌋₊, term (2 * m) := by
    refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
    · intro n hn
      have hnf := Finset.mem_filter.mp hn
      have hicc := Finset.mem_Icc.mp hnf.1
      rcases Nat.not_odd_iff_even.mp hnf.2 with ⟨k, hk⟩
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
      have h1 : ((2 * (n / 2) : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have h2 : ((2 * (n / 2) : ℕ) : ℝ) ≤ T := h1.trans (Nat.floor_le hT_pos.le)
      push_cast at h2
      linarith
    · intro n₁ hn₁ n₂ hn₂ h
      rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hn₁).2 with ⟨k₁, hk₁⟩
      rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hn₂).2 with ⟨k₂, hk₂⟩
      omega
    · intro m hm
      have hmicc := Finset.mem_Icc.mp hm
      refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, by omega⟩
      · have h1 : (m : ℝ) ≤ T / 2 :=
          (Nat.cast_le.mpr hmicc.2).trans (Nat.floor_le (by linarith))
        exact Nat.le_floor (by push_cast; linarith)
      · rw [Nat.not_odd_iff_even]; exact ⟨m, by ring⟩
    · intro n hn
      rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hn).2 with ⟨k, hk⟩
      rw [show 2 * (n / 2) = n by omega]
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl,
      ZMod.val_cast_of_lt hp2, ZMod.val_zero] at this
    omega
  set v2 := ((v : ZMod p) * (2 : ZMod p)⁻¹).val
  have hv2_ne0 : (v2 : ZMod p) ≠ 0 := by
    rw [ZMod.natCast_zmod_val]
    exact mul_ne_zero hv (inv_ne_zero h2_ne0)
  have heven_eq : ∑ m ∈ Finset.Icc 1 ⌊T / 2⌋₊, term (2 * m) =
      ∑ m ∈ Finset.Icc 1 ⌊T / 2⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (v2 : ℝ) *
          (((m : ZMod p)⁻¹).val : ℝ) / (p : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : term (2 * m) = ep p ((v : ZMod p) * ((2 * m : ℕ) : ZMod p)⁻¹) := by
      dsimp [term]; rw [ep_mul_nat_val]; simp only [Complex.ofReal_natCast]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * (v2 : ℝ) *
        (((m : ZMod p)⁻¹).val : ℝ) / (p : ℝ)) = ep p ((v2 : ZMod p) * (m : ZMod p)⁻¹) := by
      rw [ep_mul_nat_val]; simp only [Complex.ofReal_natCast]
    rw [h1, h2]
    congr 1
    rw [ZMod.natCast_zmod_val]
    push_cast
    rw [mul_inv, mul_comm (2 : ZMod p)⁻¹ (m : ZMod p)⁻¹]
    ring
  have hb1 := B4_bound (T := T) hp hp2 hℓ (by linarith) hT_hi hv
  have hb2 := B4_bound (T := T / 2) hp hp2 hℓ (by linarith) (by linarith) hv2_ne0
  have hodd_eq : ∑ n ∈ (Finset.Icc 1 ⌊T⌋₊).filter Odd, term n =
      (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, term n) - ∑ m ∈ Finset.Icc 1 ⌊T / 2⌋₊, term (2 * m) := by
    rw [hsplit, heven_bij]; ring
  rw [hodd_eq, heven_eq]
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊T⌋₊, term n) -
          ∑ m ∈ Finset.Icc 1 ⌊T / 2⌋₊,
            Complex.exp (2 * Real.pi * Complex.I * (v2 : ℝ) *
              (((m : ZMod p)⁻¹).val : ℝ) / (p : ℝ))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 ⌊T⌋₊, term n‖ +
          ‖∑ m ∈ Finset.Icc 1 ⌊T / 2⌋₊,
            Complex.exp (2 * Real.pi * Complex.I * (v2 : ℝ) *
              (((m : ZMod p)⁻¹).val : ℝ) / (p : ℝ))‖ := norm_sub_le _ _
    _ ≤ (3 / 4) * ((1 + Real.log (Real.log (Real.log (p : ℝ)))) /
          (Real.log (Real.log (p : ℝ))) ^ 4) * T +
        (3 / 4) * ((1 + Real.log (Real.log (Real.log (p : ℝ)))) /
          (Real.log (Real.log (p : ℝ))) ^ 4) * (T / 2) := add_le_add hb1 hb2
    _ = (9 / 8) * ((1 + Real.log (Real.log (Real.log (p : ℝ)))) /
          (Real.log (Real.log (p : ℝ))) ^ 4) * T := by ring

private noncomputable def B5_cQ (p W L : ℕ) (h : ZMod p) : ℂ :=
  (2 / ((W : ℂ) * (p : ℂ))) *
    (∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))) *
    (∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))) -
  if h = 0 then (1 : ℂ) else 0

private lemma B5_coeff_sum_le {p H W L : ℕ} [NeZero p] (hp : p.Prime)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    (hH_pos : 0 < H) (hH_lt33 : (H : ℝ) < 33 * (Real.log (Real.log (p : ℝ))) ^ 3)
    (hH_le_half : 2 * H ≤ p)
    (hW_pos : 0 < W) (hW_ge : (p : ℝ) / H ≤ W) :
    let ℓ := Real.log (Real.log (p : ℝ))
    ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), ‖B5_cQ p W L h‖ ≤
      8 * (1 + Real.log ℓ) := by
  intro ℓ
  have hℓ_pos : 0 < ℓ := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hbound : ∀ h : ZMod p, h ≠ 0 →
      ‖B5_cQ p W L h‖ ≤ min (1 / (min (h.val : ℝ) ((p : ℝ) - h.val)))
        ((H : ℝ) / (2 * (min (h.val : ℝ) ((p : ℝ) - h.val)) ^ 2)) := by
    intro h hh
    have hh_pos : 1 ≤ h.val :=
      Nat.pos_of_ne_zero (fun h0 => hh ((ZMod.val_eq_zero h).mp h0))
    have hh_lt : h.val < p := ZMod.val_lt h
    have hd_pos : (0 : ℝ) < min (h.val : ℝ) ((p : ℝ) - h.val) :=
      lt_min (by exact_mod_cast hh_pos) (sub_pos.mpr (by exact_mod_cast hh_lt))
    have hnorm_lb : 4 * (min (h.val : ℝ) ((p : ℝ) - h.val) / p) ≤ ‖1 - ep p h‖ := by
      rw [← ZMod.natCast_zmod_val h]
      simpa [Nat.cast_sub hh_lt.le] using norm_one_sub_ep_ge hp.pos hh_pos hh_lt
    have hnorm_star : ‖1 - ep p (-h)‖ = ‖1 - ep p h‖ := by
      have : 1 - ep p (-h) = star (1 - ep p h) := by simp [ep_neg]
      rw [this, norm_star]
    have hden_pos : 0 < ‖1 - ep p h‖ :=
      lt_of_lt_of_le (mul_pos (by norm_num) (div_pos hd_pos hp_pos)) hnorm_lb
    have hsum_u : ‖∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))‖ ≤
        2 / ‖1 - ep p h‖ := by
      have hpow : ∀ u : ℕ, ep p (-h * (u : ZMod p)) = ep p (-h) ^ u := by
        intro u; induction u with
        | zero => simp [ep_zero]
        | succ u ih => rw [Nat.cast_succ, mul_add, mul_one, ep_add, ih, pow_succ]
      have hgeom : (1 - ep p (-h)) * ∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p)) =
          1 - ep p (-h) ^ (L + W) := by
        rw [Nat.Ico_zero_eq_range, Finset.sum_congr rfl fun u _ => hpow u]
        linear_combination geom_sum_mul_neg (ep p (-h)) (L + W)
      have hnum : ‖1 - ep p (-h) ^ (L + W)‖ ≤ 2 := by
        calc ‖1 - ep p (-h) ^ (L + W)‖ ≤ ‖(1 : ℂ)‖ + ‖ep p (-h) ^ (L + W)‖ := norm_sub_le _ _
          _ = 2 := by simp [ep_norm]; norm_num
      rw [← hnorm_star, le_div_iff₀ (hnorm_star ▸ hden_pos), mul_comm, ← norm_mul, hgeom]
      exact hnum
    have hsum_j_triv : ‖∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))‖ ≤ W := by
      calc ‖∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))‖
          ≤ ∑ _j ∈ Finset.Ico 0 W, (1 : ℝ) := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun _ _ => (ep_norm _ _).le)
        _ = W := by simp
    have hsum_j_geom : ‖∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))‖ ≤
        2 / ‖1 - ep p h‖ := by
      have hpow : ∀ j : ℕ, ep p (h * (j : ZMod p)) = ep p h ^ j := by
        intro j; induction j with
        | zero => simp [ep_zero]
        | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, ep_add, ih, pow_succ]
      have hgeom : (1 - ep p h) * ∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p)) =
          1 - ep p h ^ W := by
        rw [Nat.Ico_zero_eq_range, Finset.sum_congr rfl fun j _ => hpow j]
        linear_combination geom_sum_mul_neg (ep p h) W
      have hnum : ‖1 - ep p h ^ W‖ ≤ 2 := by
        calc ‖1 - ep p h ^ W‖ ≤ ‖(1 : ℂ)‖ + ‖ep p h ^ W‖ := norm_sub_le _ _
          _ = 2 := by simp [ep_norm]; norm_num
      rw [le_div_iff₀ hden_pos, mul_comm, ← norm_mul, hgeom]; exact hnum
    have hc_eq : ‖B5_cQ p W L h‖ = (2 / ((W : ℝ) * (p : ℝ))) *
        ‖∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))‖ *
        ‖∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))‖ := by
      dsimp [B5_cQ]; rw [ite_eq_right hh, sub_zero, norm_mul, norm_mul, norm_div, Complex.norm_ofNat,
        norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hc_eq]
    refine le_min ?_ ?_
    · calc (2 / ((W : ℝ) * (p : ℝ))) *
            ‖∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))‖ *
            ‖∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))‖
          ≤ (2 / ((W : ℝ) * (p : ℝ))) * W * (2 / ‖1 - ep p h‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_j_triv (by positivity)) hsum_u
              (norm_nonneg _) (by positivity)
        _ ≤ (2 / ((W : ℝ) * (p : ℝ))) * W *
              (2 / (4 * (min (h.val : ℝ) ((p : ℝ) - h.val) / p))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num)
              (mul_pos (by norm_num) (div_pos hd_pos hp_pos)) hnorm_lb
        _ = 1 / min (h.val : ℝ) ((p : ℝ) - h.val) := by
            field_simp [(Nat.cast_pos.mpr hW_pos).ne', hp_pos.ne', hd_pos.ne']; ring
    · have hpW_le_H : (p : ℝ) / W ≤ H := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hW_pos)]
        exact (div_le_iff₀ (Nat.cast_pos.mpr hH_pos)).mp hW_ge |>.trans_eq (by ring)
      calc (2 / ((W : ℝ) * (p : ℝ))) *
            ‖∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))‖ *
            ‖∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))‖
          ≤ (2 / ((W : ℝ) * (p : ℝ))) * (2 / ‖1 - ep p h‖) * (2 / ‖1 - ep p h‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_j_geom (by positivity)) hsum_u
              (norm_nonneg _) (by positivity)
        _ ≤ (2 / ((W : ℝ) * (p : ℝ))) *
              (2 / (4 * (min (h.val : ℝ) ((p : ℝ) - h.val) / p))) *
              (2 / (4 * (min (h.val : ℝ) ((p : ℝ) - h.val) / p))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
              (by positivity) (by positivity)
            · exact div_le_div_of_nonneg_left (by norm_num)
                (mul_pos (by norm_num) (div_pos hd_pos hp_pos)) hnorm_lb
            · exact div_le_div_of_nonneg_left (by norm_num)
                (mul_pos (by norm_num) (div_pos hd_pos hp_pos)) hnorm_lb
        _ = ((p : ℝ) / W) / (2 * (min (h.val : ℝ) ((p : ℝ) - h.val)) ^ 2) := by
            field_simp [(Nat.cast_pos.mpr hW_pos).ne', hp_pos.ne', hd_pos.ne']; ring
        _ ≤ (H : ℝ) / (2 * (min (h.val : ℝ) ((p : ℝ) - h.val)) ^ 2) :=
            div_le_div_of_nonneg_right hpW_le_H (by positivity)
  have hbij : ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0),
        min (1 / (min (h.val : ℝ) ((p : ℝ) - h.val)))
          ((H : ℝ) / (2 * (min (h.val : ℝ) ((p : ℝ) - h.val)) ^ 2)) =
      ∑ d ∈ Finset.Ico 1 p,
        min (1 / (min (d : ℝ) ((p : ℝ) - d)))
          ((H : ℝ) / (2 * (min (d : ℝ) ((p : ℝ) - d)) ^ 2)) := by
    refine Finset.sum_bij (fun h _ => h.val) ?_ ?_ ?_ ?_
    · intro h hh
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h0 => (Finset.mem_filter.mp hh).2
        ((ZMod.val_eq_zero h).mp h0)), ZMod.val_lt h⟩
    · intro h₁ _ h₂ _ heq; exact ZMod.val_injective p heq
    · intro d hd
      have hd_mem := Finset.mem_Ico.mp hd
      refine ⟨(d : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_cast_of_lt hd_mem.2⟩
      intro h0; have := congrArg ZMod.val h0
      rw [ZMod.val_cast_of_lt hd_mem.2, ZMod.val_zero] at this; omega
    · intro _ _; rfl
  have hhalf : ∑ d ∈ Finset.Ico 1 p,
        min (1 / (min (d : ℝ) ((p : ℝ) - d)))
          ((H : ℝ) / (2 * (min (d : ℝ) ((p : ℝ) - d)) ^ 2)) ≤
      2 * ∑ d ∈ Finset.Icc 1 (p / 2), min ((1 : ℝ) / d) ((H : ℝ) / (2 * (d : ℝ) ^ 2)) := by
    have hsplit_ico : Finset.Ico 1 p = Finset.Icc 1 (p / 2) ∪ Finset.Ioc (p / 2) (p - 1) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Ioc (p / 2) (p - 1)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    have hpart1 : ∑ d ∈ Finset.Icc 1 (p / 2),
          min (1 / (min (d : ℝ) ((p : ℝ) - d)))
            ((H : ℝ) / (2 * (min (d : ℝ) ((p : ℝ) - d)) ^ 2)) =
        ∑ d ∈ Finset.Icc 1 (p / 2), min ((1 : ℝ) / d) ((H : ℝ) / (2 * (d : ℝ) ^ 2)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd2 := (Finset.mem_Icc.mp hd).2
      have h2d : (2 : ℝ) * d ≤ p := by exact_mod_cast (by omega : 2 * d ≤ p)
      have hm : min (d : ℝ) ((p : ℝ) - d) = (d : ℝ) := min_eq_left (by linarith)
      rw [hm]
    have hpart2 : ∑ d ∈ Finset.Ioc (p / 2) (p - 1),
          min (1 / (min (d : ℝ) ((p : ℝ) - d)))
            ((H : ℝ) / (2 * (min (d : ℝ) ((p : ℝ) - d)) ^ 2)) ≤
        ∑ d ∈ Finset.Icc 1 (p / 2), min ((1 : ℝ) / d) ((H : ℝ) / (2 * (d : ℝ) ^ 2)) := by
      have hcongr : ∑ d ∈ Finset.Ioc (p / 2) (p - 1),
            min (1 / (min (d : ℝ) ((p : ℝ) - d)))
              ((H : ℝ) / (2 * (min (d : ℝ) ((p : ℝ) - d)) ^ 2)) =
          ∑ d ∈ Finset.Ioc (p / 2) (p - 1),
            min ((1 : ℝ) / ((p - d : ℕ) : ℝ))
              ((H : ℝ) / (2 * ((p - d : ℕ) : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_mem := Finset.mem_Ioc.mp hd
        have h2d : (p : ℝ) < 2 * d := by exact_mod_cast (by omega : p < 2 * d)
        have hm : min (d : ℝ) ((p : ℝ) - d) = (p : ℝ) - d := min_eq_right (by linarith)
        rw [hm, Nat.cast_sub (by omega : d ≤ p)]
      rw [hcongr]
      calc ∑ d ∈ Finset.Ioc (p / 2) (p - 1),
            min ((1 : ℝ) / ((p - d : ℕ) : ℝ)) ((H : ℝ) / (2 * ((p - d : ℕ) : ℝ) ^ 2))
          = ∑ r ∈ (Finset.Ioc (p / 2) (p - 1)).image (fun d => p - d),
              min ((1 : ℝ) / r) ((H : ℝ) / (2 * (r : ℝ) ^ 2)) := by
            symm; refine Finset.sum_image fun a ha b hb hab => ?_
            have := (Finset.mem_Ioc.mp ha).2; have := (Finset.mem_Ioc.mp hb).2; omega
        _ ≤ ∑ r ∈ Finset.Icc 1 (p / 2), min ((1 : ℝ) / r) ((H : ℝ) / (2 * (r : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ => le_min (by positivity) (by positivity))
            intro r hr; rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
            have := Finset.mem_Ioc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hsplit_ico, Finset.sum_union hdisj, hpart1]; linarith
  have hH_lt_half : H ≤ p / 2 := by omega
  have hsplit_H : ∑ d ∈ Finset.Icc 1 (p / 2), min ((1 : ℝ) / d) ((H : ℝ) / (2 * (d : ℝ) ^ 2)) ≤
      (∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / d) +
      ∑ d ∈ Finset.Ioc H (p / 2), (H : ℝ) / (2 * (d : ℝ) ^ 2) := by
    have hsp : Finset.Icc 1 (p / 2) = Finset.Icc 1 H ∪ Finset.Ioc H (p / 2) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdj : Disjoint (Finset.Icc 1 H) (Finset.Ioc H (p / 2)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    rw [hsp, Finset.sum_union hdj]
    exact add_le_add (Finset.sum_le_sum fun d _ => min_le_left _ _)
      (Finset.sum_le_sum fun d _ => min_le_right _ _)
  have htail : ∑ d ∈ Finset.Ioc H (p / 2), (H : ℝ) / (2 * (d : ℝ) ^ 2) ≤ 1 / 2 := by
    have htel : ∀ d ∈ Finset.Ioc H (p / 2),
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
      intro d hd
      have hd_mem := Finset.mem_Ioc.mp hd
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      rw [div_sub_div _ _ (by linarith) (by linarith),
        div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
      nlinarith
    calc ∑ d ∈ Finset.Ioc H (p / 2), (H : ℝ) / (2 * (d : ℝ) ^ 2)
        = ((H : ℝ) / 2) * ∑ d ∈ Finset.Ioc H (p / 2), (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ((H : ℝ) / 2) * ∑ d ∈ Finset.Ioc H (p / 2), (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum htel) (by positivity)
      _ ≤ ((H : ℝ) / 2) * (1 / (H : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htel_eq : ∀ N : ℕ, H ≤ N →
              ∑ d ∈ Finset.Ioc H N, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
                1 / (H : ℝ) - 1 / (N : ℝ) := by
            intro N hHN
            induction N with
            | zero => omega
            | succ N ih =>
              by_cases hH_eq : H = N + 1
              · rw [hH_eq]; simp
              · have hHN' : H ≤ N := by omega
                have hsplit_ioc : Finset.Ioc H (N + 1) = insert (N + 1) (Finset.Ioc H N) := by
                  ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                rw [hsplit_ioc, Finset.sum_insert (by simp), ih hHN']
                push_cast
                ring
          have hsub_le := htel_eq (p / 2) hH_lt_half
          have hnn : 0 ≤ 1 / ((p / 2 : ℕ) : ℝ) := by positivity
          linarith
      _ = 1 / 2 := by field_simp [(Nat.cast_pos.mpr hH_pos).ne']
  have hharmH := harmonic_Icc_upper H
  have hmaxH : max (H : ℝ) 1 = H := max_eq_left (by exact_mod_cast hH_pos)
  rw [hmaxH] at hharmH
  have hlogH : Real.log H ≤ 4 + 3 * Real.log ℓ := by
    calc Real.log H ≤ Real.log (33 * ℓ ^ 3) :=
          Real.log_le_log (Nat.cast_pos.mpr hH_pos) hH_lt33.le
      _ = Real.log 33 + 3 * Real.log ℓ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 4 + 3 * Real.log ℓ := by
          have hlog33 : Real.log 33 ≤ 4 := by
            rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
            have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have he4 : (2.718 : ℝ) ^ 4 ≤ Real.exp 4 := by
              calc (2.718 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
                _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
            linarith [show (33 : ℝ) ≤ (2.718 : ℝ) ^ 4 by norm_num]
          linarith
  have hlog_ge5 : 5 ≤ Real.log ℓ := by
    have hexp5 : Real.exp 5 ≤ ℓ := by
      have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h2 : (Real.exp 1) ^ 5 ≤ (2.719 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 5
      linarith [show (2.719 : ℝ) ^ 5 ≤ 250 by norm_num]
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log ℓ := Real.log_le_log (Real.exp_pos 5) hexp5
  calc ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), ‖B5_cQ p W L h‖
      ≤ ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0),
          min (1 / (min (h.val : ℝ) ((p : ℝ) - h.val)))
            ((H : ℝ) / (2 * (min (h.val : ℝ) ((p : ℝ) - h.val)) ^ 2)) :=
        Finset.sum_le_sum fun h hh => hbound h (Finset.mem_filter.mp hh).2
    _ ≤ 2 * ((1 + Real.log H) + 1 / 2) := by
        rw [hbij]; linarith
    _ ≤ 8 * (1 + Real.log ℓ) := by linarith

private lemma B5_majorant_exists {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ))) :
    let ℓ := Real.log (Real.log (p : ℝ))
    let L := (p + 1) / 2
    let F : ZMod p → ℝ := fun z => if z.val < L then 1 else -1
    ∃ (Q : ZMod p → ℝ) (c_Q : ZMod p → ℂ),
      (∀ z : ZMod p, F z ≤ Q z) ∧
      (∀ z : ZMod p, z ≠ 0 → -F z = F (-z)) ∧
      (∀ z : ZMod p, (Q z : ℂ) = ∑ h : ZMod p, c_Q h * ep p (h * z)) ∧
      ‖c_Q 0‖ ≤ 1 / (4 * ℓ ^ 3) ∧
      ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), ‖c_Q h‖ ≤ 8 * (1 + Real.log ℓ) := by
  intro ℓ L F
  set x := Real.log (p : ℝ)
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_eq : x = Real.exp ℓ :=
    (Real.exp_log (Real.log_pos (by exact_mod_cast hp.one_lt))).symm
  have hx_ge : Real.exp 250 ≤ x := by rw [hx_eq]; exact Real.exp_le_exp.mpr hℓ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge : Real.exp (Real.exp 250) ≤ (p : ℝ) := by
    have : (p : ℝ) = Real.exp x := (Real.exp_log hp_pos).symm
    rw [this]; exact Real.exp_le_exp.mpr hx_ge
  have h100_ℓ3 : 100 * ℓ ^ 3 ≤ x := by
    have h5 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1) 5 hℓ_pos.le
    rw [one_mul] at h5
    have h5' : ℓ ^ 5 / 120 ≤ x := by rw [hx_eq]; simpa [Nat.factorial] using h5
    have hℓ2 : (250 : ℝ) ^ 2 ≤ ℓ ^ 2 := by nlinarith
    have hℓ3_nn : 0 ≤ ℓ ^ 3 := by positivity
    have hmul : (250 : ℝ) ^ 2 * ℓ ^ 3 ≤ ℓ ^ 5 := by
      calc (250 : ℝ) ^ 2 * ℓ ^ 3 ≤ ℓ ^ 2 * ℓ ^ 3 :=
            mul_le_mul_of_nonneg_right hℓ2 hℓ3_nn
        _ = ℓ ^ 5 := by ring
    linarith
  have hx_le_p : x ≤ (p : ℝ) := by linarith [Real.add_one_le_exp x, Real.exp_log hp_pos]
  set H := ⌈32 * ℓ ^ 3⌉₊
  have hH_pos : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hH_ge : 32 * ℓ ^ 3 ≤ (H : ℝ) := Nat.le_ceil _
  have hH_lt : (H : ℝ) < 32 * ℓ ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hℓ3_ge : (250 : ℝ) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by norm_num) hℓ 3
  have hH_lt33 : (H : ℝ) < 33 * ℓ ^ 3 := by linarith
  set W := ⌈(p : ℝ) / H⌉₊
  have hW_pos : 0 < W := Nat.ceil_pos.mpr (div_pos hp_pos (Nat.cast_pos.mpr hH_pos))
  have hW_ge : (p : ℝ) / H ≤ W := Nat.le_ceil _
  have hW_lt : (W : ℝ) < (p : ℝ) / H + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp100_nat : 100 ≤ p := by exact_mod_cast (by linarith : (100 : ℝ) ≤ p)
  have h4W : 4 * W < p := by
    have hH100 : (100 : ℝ) ≤ H := by linarith
    have hW_le : (W : ℝ) < (p : ℝ) / 100 + 1 := by
      have : (p : ℝ) / H ≤ (p : ℝ) / 100 :=
        div_le_div_of_nonneg_left hp_pos.le (by norm_num) hH100
      linarith
    exact_mod_cast (show ((4 * W : ℕ) : ℝ) < (p : ℝ) by push_cast; linarith)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hL_eq : 2 * L = p + 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    dsimp [L]; omega
  have hLW_lt_p : L + W < p := by omega
  let Q : ZMod p → ℝ := fun z =>
    (2 / (W : ℝ)) *
      (∑ j ∈ Finset.Ico 0 W, if (z + (j : ZMod p)).val < L + W then (1 : ℝ) else 0) - 1
  refine ⟨Q, B5_cQ p W L, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z.val < L
    · have hsum_W : ∑ j ∈ Finset.Ico 0 W,
          (if (z + (j : ZMod p)).val < L + W then (1 : ℝ) else 0) = W := by
        have hcongr : ∀ j ∈ Finset.Ico 0 W,
            (if (z + (j : ZMod p)).val < L + W then (1 : ℝ) else 0) = (1 : ℝ) := by
          intro j hj
          have hjW := (Finset.mem_Ico.mp hj).2
          have hval : (z + (j : ZMod p)).val = z.val + j := by
            have h1 : (z + (j : ZMod p)) = ((z.val + j : ℕ) : ZMod p) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_cast_of_lt (by omega)]
          rw [ite_eq_left (by omega)]
        rw [Finset.sum_congr rfl hcongr]
        simp
      dsimp [F, Q]
      rw [ite_eq_left hz, hsum_W]
      have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
      field_simp [hW_ne]; norm_num
    · dsimp [F, Q]
      rw [ite_eq_right hz]
      have hnn : 0 ≤ (2 / (W : ℝ)) *
          ∑ j ∈ Finset.Ico 0 W, if (z + (j : ZMod p)).val < L + W then (1 : ℝ) else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      linarith
  · intro z hz
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz ((ZMod.val_eq_zero z).mp h0))
    have hz_lt : z.val < p := ZMod.val_lt z
    have hneg_val : (-z).val = p - z.val := by
      rw [ZMod.neg_val' z, Nat.mod_eq_of_lt (by omega)]
    dsimp [F]
    by_cases h : z.val < L
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num
  · intro z
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hW_ne : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
    have hsum_ind : ∀ y : ZMod p,
        (if y.val < L + W then (1 : ℂ) else 0) =
          ∑ h : ZMod p, ((1 / (p : ℂ)) *
            ∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))) * ep p (h * y) := by
      intro y
      have h1 : ∑ h : ZMod p,
            ((1 / (p : ℂ)) * ∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))) *
              ep p (h * y) =
          (1 / (p : ℂ)) * ∑ u ∈ Finset.Ico 0 (L + W),
            ∑ h : ZMod p, ep p ((y - (u : ZMod p)) * h) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun h _ => ?_
        rw [mul_assoc, ← ep_add]; congr 2; ring
      rw [h1]
      have h2 : ∑ u ∈ Finset.Ico 0 (L + W), ∑ h : ZMod p, ep p ((y - (u : ZMod p)) * h) =
          ∑ u ∈ Finset.Ico 0 (L + W), if y.val = u then (p : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [sum_ep_mul_eq]
        have hu_lt : u < p := (Finset.mem_Ico.mp hu).2.trans hLW_lt_p
        have heq : (y - (u : ZMod p) = 0) ↔ y.val = u := by
          rw [sub_eq_zero]
          constructor
          · intro h; rw [h, ZMod.val_cast_of_lt hu_lt]
          · intro h; rw [← h, ZMod.natCast_zmod_val]
        simp [heq]
      rw [h2]
      by_cases hy : y.val < L + W
      · rw [ite_eq_left hy, Finset.sum_ite_eq]
        simp [hy, hp_ne]
      · rw [ite_eq_right hy, Finset.sum_ite_eq]
        simp [hy]
    dsimp [Q]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum,
      Complex.ofReal_one, apply_ite Complex.ofReal, Complex.ofReal_zero]
    simp_rw [hsum_ind]
    have hQ1 : (2 / (W : ℂ)) * ∑ j ∈ Finset.Ico 0 W, ∑ h : ZMod p,
          ((1 / (p : ℂ)) * ∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))) *
            ep p (h * (z + (j : ZMod p))) =
        ∑ h : ZMod p, ((2 / ((W : ℂ) * (p : ℂ))) *
          (∑ j ∈ Finset.Ico 0 W, ep p (h * (j : ZMod p))) *
          (∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p)))) * ep p (h * z) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      generalize (∑ u ∈ Finset.Ico 0 (L + W), ep p (-h * (u : ZMod p))) = Su
      conv_lhs => rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, ep_add]
      field_simp [hp_ne, hW_ne]
    rw [hQ1]
    have h1_sum : (1 : ℂ) = ∑ h : ZMod p, (if h = 0 then (1 : ℂ) else 0) * ep p (h * z) := by
      rw [Finset.sum_eq_single 0]
      · simp [ep_zero]
      · intro h _ hh; simp [hh]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    conv_lhs => rhs; rw [h1_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp [B5_cQ]; ring
  · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hW_ne : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
    have h0_eq : B5_cQ p W L 0 = (((1 + 2 * (W : ℝ)) / (p : ℝ) : ℝ) : ℂ) := by
      dsimp [B5_cQ]
      rw [ite_eq_left rfl]
      simp only [zero_mul, neg_zero, ep_zero, Finset.sum_const, Nat.card_Ico, tsub_zero,
        nsmul_eq_mul, mul_one]
      have hL2 : (2 * (L : ℂ)) = (p : ℂ) + 1 := by exact_mod_cast hL_eq
      have hW_cancel : (2 / ((W : ℂ) * (p : ℂ))) * (W : ℂ) = 2 / (p : ℂ) := by
        field_simp [hp_ne, hW_ne]
      rw [hW_cancel]
      push_cast
      field_simp [hp_ne]
      linear_combination hL2
    rw [h0_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + 2 * (W : ℝ)) / (p : ℝ) ≤ 2 / (H : ℝ) + 3 / (p : ℝ) := by
      have : 1 + 2 * (W : ℝ) ≤ 2 * ((p : ℝ) / H) + 3 := by linarith
      rw [div_le_iff₀ hp_pos]
      have : (2 / (H : ℝ) + 3 / (p : ℝ)) * (p : ℝ) = 2 * ((p : ℝ) / H) + 3 := by
        field_simp [hp_pos.ne']
      linarith
    have h2 : 2 / (H : ℝ) ≤ 1 / (16 * ℓ ^ 3) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hH_pos) (by positivity)]
      linarith
    have h3 : 3 / (p : ℝ) ≤ 1 / (16 * ℓ ^ 3) := by
      rw [div_le_div_iff₀ hp_pos (by positivity)]
      linarith
    have h4 : 1 / (16 * ℓ ^ 3) + 1 / (16 * ℓ ^ 3) ≤ 1 / (4 * ℓ ^ 3) := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have h2H : 2 * H ≤ p := by
      exact_mod_cast (show ((2 * H : ℕ) : ℝ) ≤ p by push_cast; linarith)
    exact B5_coeff_sum_le hp hℓ hH_pos hH_lt33 h2H hW_pos hW_ge

theorem B5_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    {T : ℝ}
    (hT_lo : 2 * Real.exp (Real.log (p : ℝ) / (1000 * (Real.log (Real.log (p : ℝ))) ^ 2)) ≤ T)
    (hT_hi : T < (p : ℝ))
    {v : ℕ} (hv : (v : ZMod p) ≠ 0) :
    |∑ n ∈ (Finset.Icc 1 ⌊T⌋₊).filter Odd,
        (- lam p ((v : ZMod p) * (n : ZMod p)⁻¹))| ≤
      (1 / (4 * (Real.log (Real.log (p : ℝ))) ^ 3) +
        9 * (1 + Real.log (Real.log (Real.log (p : ℝ)))) ^ 2 /
          (Real.log (Real.log (p : ℝ))) ^ 4) * T := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set x := Real.log (p : ℝ)
  set ℓ := Real.log x
  have hT_nn : 0 ≤ T := by linarith [Real.exp_pos (x / (1000 * ℓ ^ 2))]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set L := (p + 1) / 2
  have hL_eq : 2 * L = p + 1 := by rcases hp_odd with ⟨k, rfl⟩; dsimp [L]; omega
  let F : ZMod p → ℝ := fun z => if z.val < L then 1 else -1
  rcases B5_majorant_exists hp hp2 hℓ with ⟨Q, c_Q, hF_le_Q, hF_neg, hQ_four, hc0_le, hcnz_le⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl,
      ZMod.val_cast_of_lt hp2, ZMod.val_zero] at this
    omega
  have hlam_eq_F : ∀ a : ZMod p, lam p a = F (a * (2 : ZMod p)⁻¹) := by
    intro a
    set b := a * (2 : ZMod p)⁻¹
    by_cases hpar : a.val % 2 = 0
    · have ha_lt : a.val < p := ZMod.val_lt a
      have h2b : 2 * (a.val / 2) = a.val := by omega
      have hb_val_eq : b = ((a.val / 2 : ℕ) : ZMod p) := by
        have h1 : (2 : ZMod p) * ((a.val / 2 : ℕ) : ZMod p) = a := by
          have := congrArg (Nat.cast (R := ZMod p)) h2b
          push_cast at this
          simpa [ZMod.natCast_zmod_val] using this
        calc b = ((2 : ZMod p) * ((a.val / 2 : ℕ) : ZMod p)) * (2 : ZMod p)⁻¹ := by
              dsimp [b]; rw [h1]
          _ = ((a.val / 2 : ℕ) : ZMod p) := by
              rw [mul_comm (2 : ZMod p), mul_assoc, mul_inv_cancel₀ h2_ne0, mul_one]
      have hb_val : b.val = a.val / 2 := by rw [hb_val_eq, ZMod.val_cast_of_lt (by omega)]
      dsimp [lam, F]
      rw [ite_eq_left hpar, ite_eq_left (by omega)]
    · have ha_lt : a.val < p := ZMod.val_lt a
      have h2b : 2 * ((a.val + p) / 2) = a.val + p := by
        rcases hp_odd with ⟨kp, hkp⟩
        omega
      have hb_val_eq : b = (((a.val + p) / 2 : ℕ) : ZMod p) := by
        have h1 : (2 : ZMod p) * (((a.val + p) / 2 : ℕ) : ZMod p) = a := by
          have := congrArg (Nat.cast (R := ZMod p)) h2b
          push_cast at this
          simpa [ZMod.natCast_self, ZMod.natCast_zmod_val] using this
        calc b = ((2 : ZMod p) * (((a.val + p) / 2 : ℕ) : ZMod p)) * (2 : ZMod p)⁻¹ := by
              dsimp [b]; rw [h1]
          _ = (((a.val + p) / 2 : ℕ) : ZMod p) := by
              rw [mul_comm (2 : ZMod p), mul_assoc, mul_inv_cancel₀ h2_ne0, mul_one]
      have hb_val : b.val = (a.val + p) / 2 := by rw [hb_val_eq, ZMod.val_cast_of_lt (by omega)]
      dsimp [lam, F]
      rw [ite_eq_right hpar, ite_eq_right (by omega)]
  set S_odd := (Finset.Icc 1 ⌊T⌋₊).filter Odd
  have hQ_sum_bound : ∀ s : ZMod p, s = 1 ∨ s = -1 →
      ∑ n ∈ S_odd, Q (s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) ≤
        (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T := by
    intro s hs
    have hs_ne0 : s ≠ 0 := by
      rcases hs with rfl | rfl
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (one_ne_zero (α := ZMod p))
    have hsumC :
        ((∑ n ∈ S_odd, Q (s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) : ℝ) : ℂ) =
        (S_odd.card : ℂ) * c_Q 0 +
        ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), c_Q h *
          ∑ n ∈ S_odd, ep p (h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) := by
      push_cast
      simp_rw [hQ_four]
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      · simp [ep_zero]
      · refine Finset.sum_congr (by ext h; simp [Finset.mem_erase, ne_comm]) fun h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 2; ring
    have hcard_le : (S_odd.card : ℝ) ≤ T := by
      have h1 : S_odd.card ≤ ⌊T⌋₊ := by
        have hsub := Finset.card_le_card (Finset.filter_subset Odd (Finset.Icc 1 ⌊T⌋₊))
        rwa [Nat.card_Icc] at hsub
      exact (by exact_mod_cast h1 : (S_odd.card : ℝ) ≤ ⌊T⌋₊).trans (Nat.floor_le hT_nn)
    have hnz_bound : ∀ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0),
        ‖∑ n ∈ S_odd, ep p (h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹)‖ ≤
          (9 / 8) * ((1 + Real.log ℓ) / ℓ ^ 4) * T := by
      intro h hh
      have hh_ne0 := (Finset.mem_filter.mp hh).2
      set vh := ((h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ : ZMod p)).val
      have hvh_ne0 : (vh : ZMod p) ≠ 0 := by
        rw [ZMod.natCast_zmod_val]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hh_ne0 hs_ne0) hv) (inv_ne_zero h2_ne0)
      have heq : ∑ n ∈ S_odd, ep p (h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) =
          ∑ n ∈ S_odd, Complex.exp (2 * Real.pi * Complex.I * (vh : ℝ) *
            (((n : ZMod p)⁻¹).val : ℝ) / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hcast : h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ = (vh : ZMod p) :=
          (ZMod.natCast_zmod_val _).symm
        rw [hcast, ep_mul_nat_val]
        simp only [Complex.ofReal_natCast]
      rw [heq]
      exact odd_recip_exp_bound hp hp2 hℓ hT_lo hT_hi hvh_ne0
    have hnormC :
        ‖((∑ n ∈ S_odd, Q (s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) : ℝ) : ℂ)‖ ≤
        (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T := by
      rw [hsumC]
      have hℓ_pos : 0 < ℓ := by linarith
      have hlogℓ_nn : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
      calc ‖(S_odd.card : ℂ) * c_Q 0 +
              ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), c_Q h *
                ∑ n ∈ S_odd, ep p (h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹)‖
          ≤ ‖(S_odd.card : ℂ) * c_Q 0‖ +
              ‖∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), c_Q h *
                ∑ n ∈ S_odd, ep p (h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹)‖ :=
            norm_add_le _ _
        _ ≤ (S_odd.card : ℝ) * ‖c_Q 0‖ +
              ∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), ‖c_Q h‖ *
                ‖∑ n ∈ S_odd, ep p (h * s * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹)‖ := by
            refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_))
            · rw [norm_mul, Complex.norm_natCast]
            · rw [norm_mul]
        _ ≤ T * (1 / (4 * ℓ ^ 3)) +
              (∑ h ∈ Finset.univ.filter (fun h : ZMod p => h ≠ 0), ‖c_Q h‖) *
                ((9 / 8) * ((1 + Real.log ℓ) / ℓ ^ 4) * T) := by
            refine add_le_add (mul_le_mul hcard_le hc0_le (norm_nonneg _) hT_nn) ?_
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun h hh =>
              mul_le_mul_of_nonneg_left (hnz_bound h hh) (norm_nonneg _)
        _ ≤ T * (1 / (4 * ℓ ^ 3)) +
              (8 * (1 + Real.log ℓ)) * ((9 / 8) * ((1 + Real.log ℓ) / ℓ ^ 4) * T) := by
            have hfac_nn : 0 ≤ (9 / 8) * ((1 + Real.log ℓ) / ℓ ^ 4) * T := by positivity
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcnz_le hfac_nn)
        _ = (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T := by ring
    rw [Complex.norm_real, Real.norm_eq_abs] at hnormC
    exact (le_abs_self _).trans hnormC
  have hz_ne0 : ∀ n ∈ S_odd, (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹ ≠ 0 := by
    intro n hn
    have hnicc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_lt_p : n < p := by
      have : (n : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hnicc.2
      exact_mod_cast (this.trans (Nat.floor_le hT_nn)).trans_lt hT_hi
    have hn_ne0 : (n : ZMod p) ≠ 0 := by
      intro h0; have := congrArg ZMod.val h0
      rw [ZMod.val_cast_of_lt hn_lt_p, ZMod.val_zero] at this; omega
    exact mul_ne_zero (mul_ne_zero hv (inv_ne_zero h2_ne0)) (inv_ne_zero hn_ne0)
  have hup : ∑ n ∈ S_odd, (- lam p ((v : ZMod p) * (n : ZMod p)⁻¹)) ≤
      (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T := by
    calc ∑ n ∈ S_odd, (- lam p ((v : ZMod p) * (n : ZMod p)⁻¹))
        = ∑ n ∈ S_odd, F (- ((v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hlam_eq_F,
            show (v : ZMod p) * (n : ZMod p)⁻¹ * (2 : ZMod p)⁻¹ =
              (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹ by ring]
          exact hF_neg _ (hz_ne0 n hn)
      _ ≤ ∑ n ∈ S_odd, Q (-1 * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := hF_le_Q (- ((v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹))
          simpa [mul_assoc, neg_mul, one_mul] using this
      _ ≤ (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T :=
          hQ_sum_bound (-1) (Or.inr rfl)
  have hlo : - ∑ n ∈ S_odd, (- lam p ((v : ZMod p) * (n : ZMod p)⁻¹)) ≤
      (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T := by
    calc - ∑ n ∈ S_odd, (- lam p ((v : ZMod p) * (n : ZMod p)⁻¹))
        = ∑ n ∈ S_odd, F (1 * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [neg_neg, hlam_eq_F]; ring_nf
      _ ≤ ∑ n ∈ S_odd, Q (1 * (v : ZMod p) * (2 : ZMod p)⁻¹ * (n : ZMod p)⁻¹) :=
          Finset.sum_le_sum fun n _ => hF_le_Q _
      _ ≤ (1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) * T :=
          hQ_sum_bound 1 (Or.inl rfl)
  exact abs_le.mpr ⟨by linarith, hup⟩

/-! ### Section 8.5: Error in the original normalization (`T_small_bound`) -/

private lemma T_small_odd_harm_le {p : ℕ}
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ))) :
    let ℓ := Real.log (Real.log (p : ℝ))
    let B : ℕ := 2 ^ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊
    ∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 : ℝ) / v ≤ 17 * ℓ ^ 2 := by
  intro ℓ B
  have hℓ_pos : 0 < ℓ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : Real.log (B : ℝ) ≤ 32 * ℓ ^ 2 + Real.log 2 := by
    have hB_eq : Real.log (B : ℝ) = (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
      dsimp [B]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hceil : (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) < 32 * ℓ ^ 2 / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [hB_eq]
    calc (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) * Real.log 2
        ≤ (32 * ℓ ^ 2 / Real.log 2 + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hceil.le hlog2_pos.le
      _ = 32 * ℓ ^ 2 + Real.log 2 := by field_simp [hlog2_pos.ne']
  have hB_even : Even B := by
    dsimp [B]
    have hceil_pos : 0 < ⌈32 * ℓ ^ 2 / Real.log 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rcases Nat.exists_eq_succ_of_ne_zero hceil_pos.ne' with ⟨m, hm⟩
    rw [hm, pow_succ']; exact even_two_mul _
  have hbij : ∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 : ℝ) / v =
      1 + ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / (2 * k + 1 : ℝ) := by
    have h1_mem : 1 ∈ (Finset.Ioc 0 B).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num, Nat.one_le_pow _ _ (by norm_num)⟩,
        ⟨0, by ring⟩⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, Nat.cast_one, div_one]
    congr 1
    refine Finset.sum_bij (fun v _ => (v - 1) / 2) ?_ ?_ ?_ ?_
    · intro v hv
      have hv1 := Finset.mem_erase.mp hv
      have hvf := Finset.mem_filter.mp hv1.2
      have hvoc := Finset.mem_Ioc.mp hvf.1
      rcases hvf.2 with ⟨k, rfl⟩
      rcases hB_even with ⟨m, hm⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₁).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₂).2).2
      rcases h1 with ⟨k₁, rfl⟩; rcases h2 with ⟨k₂, rfl⟩; omega
    · intro k hk
      have hkc := Finset.mem_Icc.mp hk
      rcases hB_even with ⟨m, hm⟩
      refine ⟨2 * k + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩⟩, by omega⟩
    · intro v hv
      have hvf := Finset.mem_filter.mp (Finset.mem_erase.mp hv).2
      rcases hvf.2 with ⟨k, rfl⟩
      rw [show (2 * k + 1 - 1) / 2 = k by omega]
      push_cast; ring_nf
  rw [hbij]
  have htail_le : ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / (2 * k + 1 : ℝ) ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (B / 2), (1 : ℝ) / k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / (2 * k + 1 : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (B / 2), (1 : ℝ) / (2 * k + 1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      _ ≤ ∑ k ∈ Finset.Icc 1 (B / 2), (1 / 2 : ℝ) * ((1 : ℝ) / k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          rw [show (1 / 2 : ℝ) * ((1 : ℝ) / k) = 1 / (2 * k) by ring]
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hharm := harmonic_Icc_upper (B / 2)
  have hlog_half : Real.log (max ((B / 2 : ℕ) : ℝ) 1 : ℝ) ≤ Real.log (B : ℝ) := by
    refine Real.log_le_log (by positivity) (max_le ?_ ?_)
    · exact_mod_cast Nat.div_le_self B 2
    · exact_mod_cast (Nat.one_le_pow _ _ (by norm_num) : 1 ≤ B)
  have hℓ_250 : (250 : ℝ) ^ 2 ≤ ℓ ^ 2 := by nlinarith
  linarith [Real.log_two_lt_d9]

private lemma T_small_abel_sum {a p : ℕ} (ha : 1 ≤ a) (hap : a ≤ p - 1) (S : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc (a - 1) (p - 1), (S n - S (n - 1)) / (n : ℝ) =
      S (p - 1) / ((p - 1 : ℕ) : ℝ) - S (a - 1) / (a : ℝ) +
      ∑ n ∈ Finset.Icc a (p - 2), S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have hsplit1 : Finset.Ioc (a - 1) (p - 1) = Finset.Icc a (p - 1) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hsplit1]
  have hsum1 : ∑ n ∈ Finset.Icc a (p - 1), S n / (n : ℝ) =
      S (p - 1) / ((p - 1 : ℕ) : ℝ) + ∑ n ∈ Finset.Icc a (p - 2), S n / (n : ℝ) := by
    by_cases hpa : a = p - 1
    · rw [hpa, Finset.Icc_self, Finset.sum_singleton,
        Finset.Icc_eq_empty (by omega : ¬ (p - 1 ≤ p - 2)), Finset.sum_empty, add_zero]
    · have hsp : Finset.Icc a (p - 1) = insert (p - 1) (Finset.Icc a (p - 2)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hsum2 : ∑ n ∈ Finset.Icc a (p - 1), S (n - 1) / (n : ℝ) =
      S (a - 1) / (a : ℝ) + ∑ n ∈ Finset.Icc a (p - 2), S n / ((n + 1 : ℕ) : ℝ) := by
    have hsp : Finset.Icc a (p - 1) = insert a (Finset.Icc (a + 1) (p - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    congr 1
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega
    · intro m hm; have := Finset.mem_Icc.mp hm
      refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; have := Finset.mem_Icc.mp hn
      rw [show n - 1 + 1 = n by omega]
  simp_rw [sub_div]
  rw [Finset.sum_sub_distrib, hsum1, hsum2]
  have hdiff : ∑ n ∈ Finset.Icc a (p - 2), S n / (n : ℝ) -
        ∑ n ∈ Finset.Icc a (p - 2), S n / ((n + 1 : ℕ) : ℝ) =
      ∑ n ∈ Finset.Icc a (p - 2), S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ hn_pos.ne' hn1_pos.ne']
    push_cast; ring
  linarith

private lemma T_small_inner_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    {Z a v : ℕ}
    (hZ_lt_a : Z < a) (ha1 : 2 ≤ a) (ha_le_p1 : a ≤ p - 1)
    (ha_ge : 2 * Real.exp (Real.log (p : ℝ) / (1000 * (Real.log (Real.log (p : ℝ))) ^ 2)) ≤
      ((a - 1 : ℕ) : ℝ))
    (ha_lt : ((a - 1 : ℕ) : ℝ) <
      2 * Real.exp (Real.log (p : ℝ) / (1000 * (Real.log (Real.log (p : ℝ))) ^ 2)) + 1)
    (hv_pos : 0 < v) (hv_lt_p : v < p) (hv_odd : Odd v) :
    let x := Real.log (p : ℝ)
    let ℓ := Real.log x
    let g := x / (1000 * ℓ ^ 2)
    let δ := 1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4
    |∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd, eps p n v / (n : ℝ)| ≤
      2 + g + δ * (3 + x) := by
  intro x ℓ g δ
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_pos : 0 < x := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hδ_nn : 0 ≤ δ := by
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    positivity
  have hv_ne0 : (v : ZMod p) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_cast_of_lt hv_lt_p, ZMod.val_zero] at this; omega
  have hsplit_n : (Finset.Ioc Z (p - 1)).filter Odd =
      (Finset.Ioc Z (a - 1)).filter Odd ∪ (Finset.Ioc (a - 1) (p - 1)).filter Odd := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩
      by_cases hna : n ≤ a - 1
      · exact Or.inl ⟨⟨h1, hna⟩, ho⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, ho⟩
    · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
      · exact ⟨⟨h1, by omega⟩, ho⟩
      · exact ⟨⟨by omega, h2⟩, ho⟩
  have hdisj_n : Disjoint ((Finset.Ioc Z (a - 1)).filter Odd)
      ((Finset.Ioc (a - 1) (p - 1)).filter Odd) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn1 hn2; omega
  rw [hsplit_n, Finset.sum_union hdisj_n]
  have hbelow : |∑ n ∈ (Finset.Ioc Z (a - 1)).filter Odd, eps p n v / (n : ℝ)| ≤ 2 + g := by
    have h1 : |∑ n ∈ (Finset.Ioc Z (a - 1)).filter Odd, eps p n v / (n : ℝ)| ≤
        ∑ n ∈ Finset.Icc 1 (a - 1), (1 : ℝ) / n := by
      calc |∑ n ∈ (Finset.Ioc Z (a - 1)).filter Odd, eps p n v / (n : ℝ)|
          ≤ ∑ n ∈ (Finset.Ioc Z (a - 1)).filter Odd, |eps p n v / (n : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ (Finset.Ioc Z (a - 1)).filter Odd, (1 : ℝ) / n := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_pos : (0 : ℝ) < n := by
              exact_mod_cast
                (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.trans_le' (Nat.zero_le _)
            rw [abs_div, abs_of_pos hn_pos, one_div, div_eq_mul_inv]
            have heps : |eps p n v| ≤ 1 := by dsimp [eps]; split_ifs <;> norm_num
            exact (mul_le_mul_of_nonneg_right heps (inv_nonneg.mpr hn_pos.le)).trans_eq
              (one_mul _)
        _ ≤ ∑ n ∈ Finset.Icc 1 (a - 1), (1 : ℝ) / n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn
            have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
            exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hharm := harmonic_Icc_upper (a - 1)
    have ha_pos : 1 ≤ a - 1 := by omega
    rw [max_eq_left (by exact_mod_cast ha_pos)] at hharm
    have hlog_a : Real.log ((a - 1 : ℕ) : ℝ) ≤ g + 1 := by
      have hx_eq : x = Real.exp ℓ := (Real.exp_log hx_pos).symm
      have hg_ge1 : 1 ≤ g := by
        have h4 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1) 4 hℓ_pos.le
        rw [one_mul] at h4
        have hℓ4 : ℓ ^ 4 / 24 ≤ x := by rw [hx_eq]; simpa [Nat.factorial] using h4
        have hℓ2_ge : (250 : ℝ) ^ 2 ≤ ℓ ^ 2 := by nlinarith
        have hℓ4_ge : (250 : ℝ) ^ 2 * ℓ ^ 2 ≤ ℓ ^ 4 := by nlinarith
        rw [show g = x / (1000 * ℓ ^ 2) by rfl, one_le_div (by positivity)]
        linarith
      have h2T_le : 2 * Real.exp g + 1 ≤ Real.exp (g + 1) := by
        rw [Real.exp_add]
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hT1 : (2.7 : ℝ) ≤ Real.exp g := he1.trans (Real.exp_le_exp.mpr hg_ge1)
        nlinarith
      calc Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log (Real.exp (g + 1)) :=
            Real.log_le_log (by exact_mod_cast ha_pos) (ha_lt.le.trans h2T_le)
        _ = g + 1 := Real.log_exp _
    linarith
  have habove : |∑ n ∈ (Finset.Ioc (a - 1) (p - 1)).filter Odd, eps p n v / (n : ℝ)| ≤
      δ * (3 + x) := by
    let S : ℕ → ℝ := fun N =>
      ∑ n ∈ (Finset.Icc 1 N).filter Odd, (- lam p ((v : ZMod p) * (n : ZMod p)⁻¹))
    have hS_bd : ∀ N : ℕ, a - 1 ≤ N → N ≤ p - 1 → |S N| ≤ δ * (N : ℝ) := by
      intro N hNa hNp
      have hN_lo : 2 * Real.exp g ≤ (N : ℝ) := ha_ge.trans (by exact_mod_cast hNa)
      have hN_hi : (N : ℝ) < p := by exact_mod_cast (by omega : N < p)
      have hB5 := B5_bound hp hp2 hℓ hN_lo hN_hi hv_ne0
      have hfloorN : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
      simpa [S, hfloorN, ℓ, δ] using hB5
    have hterm_diff : ∑ n ∈ (Finset.Ioc (a - 1) (p - 1)).filter Odd, eps p n v / (n : ℝ) =
        ∑ n ∈ Finset.Ioc (a - 1) (p - 1), (S n - S (n - 1)) / (n : ℝ) := by
      have hcongr1 : ∑ n ∈ (Finset.Ioc (a - 1) (p - 1)).filter Odd, eps p n v / (n : ℝ) =
          ∑ n ∈ (Finset.Ioc (a - 1) (p - 1)).filter Odd, (S n - S (n - 1)) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnf := Finset.mem_filter.mp hn
        have hnoc := Finset.mem_Ioc.mp hnf.1
        have hn_pos : 0 < n := by omega
        have hn_lt_p : n < p := by omega
        have heps := eps_eq_neg_lam hp hp_odd hv_pos hv_lt_p hv_odd hn_pos hn_lt_p hnf.2
        have hS_diff : S n - S (n - 1) = - lam p ((v : ZMod p) * (n : ZMod p)⁻¹) := by
          have hsp : (Finset.Icc 1 n).filter Odd =
              insert n ((Finset.Icc 1 (n - 1)).filter Odd) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨hk, hko⟩; by_cases hkn : k = n
              · exact Or.inl hkn
              · exact Or.inr ⟨⟨hk.1, by omega⟩, hko⟩
            · rintro (rfl | ⟨hk, hko⟩)
              · exact ⟨⟨hn_pos, le_rfl⟩, hnf.2⟩
              · exact ⟨⟨hk.1, by omega⟩, hko⟩
          dsimp [S]
          rw [hsp, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
          ring
        rw [heps, hS_diff]
      rw [hcongr1, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (a - 1) (p - 1)) Odd]
      have hzero : ∑ n ∈ (Finset.Ioc (a - 1) (p - 1)).filter (fun n => ¬ Odd n),
          (S n - S (n - 1)) / (n : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnf := Finset.mem_filter.mp hn
        have hnoc := Finset.mem_Ioc.mp hnf.1
        have hsp : (Finset.Icc 1 n).filter Odd = (Finset.Icc 1 (n - 1)).filter Odd := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hk, hko⟩; refine ⟨⟨hk.1, ?_⟩, hko⟩
            by_contra hlt
            have hkn : k = n := by omega
            rw [hkn] at hko
            exact hnf.2 hko
          · rintro ⟨hk, hko⟩; exact ⟨⟨hk.1, by omega⟩, hko⟩
        simp [S, hsp]
      rw [hzero, add_zero]
    rw [hterm_diff, T_small_abel_sum (by omega : 1 ≤ a) ha_le_p1 S]
    have h1 : |S (p - 1) / ((p - 1 : ℕ) : ℝ)| ≤ δ := by
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      rw [abs_div, abs_of_pos hp1_pos, div_le_iff₀ hp1_pos]
      exact hS_bd (p - 1) (by omega) le_rfl
    have h2 : |S (a - 1) / (a : ℝ)| ≤ δ := by
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      rw [abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
      have hS := hS_bd (a - 1) le_rfl (by omega)
      have : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : a - 1 ≤ a)
      nlinarith
    have h3 : |∑ n ∈ Finset.Icc a (p - 2), S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤
        δ * (1 + x) := by
      calc |∑ n ∈ Finset.Icc a (p - 2), S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Finset.Icc a (p - 2), |S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc a (p - 2), δ / ((n + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_mem := Finset.mem_Icc.mp hn
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hS := hS_bd n (by omega) (by omega)
            rw [abs_div, abs_of_pos (mul_pos hn_pos hn1_pos)]
            rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) hn1_pos]
            nlinarith
        _ = δ * ∑ n ∈ Finset.Icc a (p - 2), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ δ * ∑ m ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / (m : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_nn
            calc ∑ n ∈ Finset.Icc a (p - 2), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
                = ∑ m ∈ (Finset.Icc a (p - 2)).image (fun n : ℕ => n + 1), (1 : ℝ) / (m : ℝ) := by
                  symm
                  exact Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
                    (fun x _ y _ hxy => by omega)
              _ ≤ ∑ m ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / (m : ℝ) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro m hm; rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
                  have := Finset.mem_Icc.mp hn
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ δ * (1 + x) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_nn
            have hharm := harmonic_Icc_upper (p - 1)
            have hp1 : 1 ≤ p - 1 := by omega
            rw [max_eq_left (by exact_mod_cast hp1)] at hharm
            have hlog_le : Real.log ((p - 1 : ℕ) : ℝ) ≤ x :=
              Real.log_le_log (by exact_mod_cast hp1) (by exact_mod_cast (by omega : p - 1 ≤ p))
            linarith
    calc |S (p - 1) / ((p - 1 : ℕ) : ℝ) - S (a - 1) / (a : ℝ) +
            ∑ n ∈ Finset.Icc a (p - 2), S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))|
        ≤ |S (p - 1) / ((p - 1 : ℕ) : ℝ) - S (a - 1) / (a : ℝ)| +
            |∑ n ∈ Finset.Icc a (p - 2), S n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := abs_add_le _ _
      _ ≤ (|S (p - 1) / ((p - 1 : ℕ) : ℝ)| + |S (a - 1) / (a : ℝ)|) + δ * (1 + x) :=
          add_le_add (abs_sub _ _) h3
      _ ≤ (δ + δ) + δ * (1 + x) := add_le_add (add_le_add h1 h2) le_rfl
      _ = δ * (3 + x) := by ring
  exact (abs_add_le _ _).trans (add_le_add hbelow habove)

private lemma T_small_final_num {x ℓ : ℝ} (hℓ : 250 ≤ ℓ) (hx_eq : x = Real.exp ℓ) :
    let g := x / (1000 * ℓ ^ 2)
    let δ := 1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4
    (17 * ℓ ^ 2) * (2 + g + δ * (3 + x)) ≤ 0.20 * x := by
  intro g δ
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_pos : 0 < x := by rw [hx_eq]; exact Real.exp_pos _
  have hℓ_exp4 : ℓ ^ 4 / 24 ≤ x := by
    have h4 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1) 4 hℓ_pos.le
    rw [one_mul] at h4
    rw [hx_eq]; simpa [Nat.factorial] using h4
  have hℓ2_ge : (250 : ℝ) ^ 2 ≤ ℓ ^ 2 := by nlinarith
  have hlog_le : Real.log ℓ ≤ ℓ / 40 := by
    rw [← Real.exp_le_exp, Real.exp_log hℓ_pos]
    set d := ℓ - 250
    have hd : 0 ≤ d := by linarith
    have hsplit : ℓ / 40 = 6.25 + d / 40 := by simp [d]; ring
    rw [hsplit, Real.exp_add]
    have h6 : 250 ≤ Real.exp 6.25 := by
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have he6 : (2.718 : ℝ) ^ 6 ≤ Real.exp 6 := by
        calc (2.718 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      have he025 : 1 ≤ Real.exp 0.25 := Real.one_le_exp (by norm_num)
      have h625 : Real.exp 6.25 = Real.exp 6 * Real.exp 0.25 := by rw [← Real.exp_add]; norm_num
      rw [h625]
      nlinarith [show (2.718 : ℝ) ^ 6 ≥ 250 by norm_num]
    have hd_exp : 1 + d / 40 ≤ Real.exp (d / 40) := by linarith [Real.add_one_le_exp (d / 40)]
    have hmul : 250 * (1 + d / 40) ≤ Real.exp 6.25 * Real.exp (d / 40) :=
      mul_le_mul h6 hd_exp (by positivity) (by positivity)
    have hℓ_eq : ℓ = 250 + d := by simp [d]
    nlinarith
  have hℓ2_δ : ℓ ^ 2 * δ ≤ 0.0086 := by
    have h1 : ℓ ^ 2 * (1 / (4 * ℓ ^ 3)) ≤ 0.001 := by
      rw [show ℓ ^ 2 * (1 / (4 * ℓ ^ 3)) = 1 / (4 * ℓ) by field_simp [hℓ_pos.ne']]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h2 : ℓ ^ 2 * (9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) ≤ 0.0076 := by
      have hsq : (1 + Real.log ℓ) ^ 2 ≤ (0.029 * ℓ) ^ 2 := by
        have : 1 + Real.log ℓ ≤ 0.029 * ℓ := by linarith
        exact pow_le_pow_left₀
          (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ ℓ); linarith) this 2
      have hdiv : ℓ ^ 2 * (9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) ≤ 9 * 0.029 ^ 2 := by
        rw [show ℓ ^ 2 * (9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) =
            9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 2 by field_simp [hℓ_pos.ne'],
          div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hadd : ℓ ^ 2 * δ =
        ℓ ^ 2 * (1 / (4 * ℓ ^ 3)) + ℓ ^ 2 * (9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4) := by
      dsimp [δ]; ring
    linarith
  have h17_below : (17 * ℓ ^ 2) * (2 + g) ≤ 0.031 * x := by
    have hg_eq : (17 * ℓ ^ 2) * g = 0.017 * x := by
      dsimp [g]; field_simp [hℓ_pos.ne']; ring
    have h34_le : 34 * ℓ ^ 2 ≤ 0.014 * x := by
      have hℓ4 : (250 : ℝ) ^ 2 * ℓ ^ 2 ≤ ℓ ^ 4 := by nlinarith
      linarith
    linarith
  have h17_above : (17 * ℓ ^ 2) * (δ * (3 + x)) ≤ 0.15 * x := by
    have hx_big : (3000 : ℝ) ≤ x := by
      have hℓ4 : (250 : ℝ) ^ 4 ≤ ℓ ^ 4 := by nlinarith
      linarith
    have h3x : 3 + x ≤ 1.001 * x := by linarith
    have hmul : (17 * ℓ ^ 2) * (δ * (3 + x)) = 17 * (ℓ ^ 2 * δ) * (3 + x) := by ring
    rw [hmul]
    calc 17 * (ℓ ^ 2 * δ) * (3 + x) ≤ 17 * 0.0086 * (1.001 * x) := by gcongr
      _ ≤ 0.15 * x := by linarith
  linarith [show (17 * ℓ ^ 2) * (2 + g + δ * (3 + x)) =
    (17 * ℓ ^ 2) * (2 + g) + (17 * ℓ ^ 2) * (δ * (3 + x)) by ring]

theorem T_small_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ))) :
    let ℓ := Real.log (Real.log (p : ℝ))
    let B := 2 ^ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊
    let Z := B ^ 2
    |T_small p Z B| ≤ 0.20 * Real.log (p : ℝ) := by
  intro ℓ B Z
  have : NeZero p := ⟨hp.ne_zero⟩
  set x := Real.log (p : ℝ)
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_eq : x = Real.exp ℓ :=
    (Real.exp_log (Real.log_pos (by exact_mod_cast hp.one_lt))).symm
  have hx_ge : Real.exp 250 ≤ x := by rw [hx_eq]; exact Real.exp_le_exp.mpr hℓ
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 250) hx_ge
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : Real.log (B : ℝ) ≤ 32 * ℓ ^ 2 + Real.log 2 := by
    have hB_eq : Real.log (B : ℝ) = (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
      dsimp [B]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hceil : (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) < 32 * ℓ ^ 2 / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [hB_eq]
    calc (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) * Real.log 2
        ≤ (32 * ℓ ^ 2 / Real.log 2 + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hceil.le hlog2_pos.le
      _ = 32 * ℓ ^ 2 + Real.log 2 := by field_simp [hlog2_pos.ne']
  have hℓ_exp4 : ℓ ^ 4 / 24 ≤ x := by
    have h4 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1) 4 hℓ_pos.le
    rw [one_mul] at h4
    rw [hx_eq]; simpa [Nat.factorial] using h4
  have hℓ2_ge : (250 : ℝ) ^ 2 ≤ ℓ ^ 2 := by nlinarith
  have hB_lt_p : B < p := by
    have hlogB_lt : Real.log (B : ℝ) < x := by
      have hℓ4 : (250 : ℝ) ^ 2 * ℓ ^ 2 ≤ ℓ ^ 4 := by nlinarith
      linarith [Real.log_two_lt_d9]
    have hBpR : (B : ℝ) < (p : ℝ) := by
      calc (B : ℝ) = Real.exp (Real.log (B : ℝ)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp x := Real.exp_lt_exp.mpr hlogB_lt
        _ = (p : ℝ) := Real.exp_log hp_pos
    exact_mod_cast hBpR
  set g := x / (1000 * ℓ ^ 2)
  set T_min := Real.exp g
  set a := ⌈2 * T_min⌉₊ + 1
  have ha_ge : 2 * T_min ≤ ((a - 1 : ℕ) : ℝ) := by
    have : 2 * T_min ≤ (⌈2 * T_min⌉₊ : ℝ) := Nat.le_ceil _
    simpa [a] using this
  have ha_lt : ((a - 1 : ℕ) : ℝ) < 2 * T_min + 1 := by
    have : (⌈2 * T_min⌉₊ : ℝ) < 2 * T_min + 1 := Nat.ceil_lt_add_one (by positivity)
    simpa [a] using this
  have ha1 : 2 ≤ a := by
    have hceil_pos : 1 ≤ ⌈2 * T_min⌉₊ := Nat.ceil_pos.mpr (by positivity)
    dsimp [a]; omega
  have hZ_lt_a : Z < a := by
    have hlogZ : Real.log (Z : ℝ) ≤ 64 * ℓ ^ 2 + 2 * Real.log 2 := by
      have : (Z : ℝ) = (B : ℝ) ^ 2 := by dsimp [Z]; push_cast; ring
      rw [this, Real.log_pow]; push_cast; linarith
    have hg_gt : 64 * ℓ ^ 2 + 2 * Real.log 2 < g := by
      have hx_gt : 1000 * ℓ ^ 2 * (64 * ℓ ^ 2 + 2 * Real.log 2) < x := by
        have hℓ8 : ℓ ^ 8 / 40320 ≤ x := by
          have h8 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1) 8 hℓ_pos.le
          rw [one_mul] at h8
          rw [hx_eq]; simpa [Nat.factorial] using h8
        have hℓ4_ge : (250 : ℝ) ^ 4 ≤ ℓ ^ 4 := by nlinarith
        have hℓ8_ge : (250 : ℝ) ^ 4 * ℓ ^ 4 ≤ ℓ ^ 8 := by nlinarith
        have hlog2_lt : 2 * Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
        have hmul1 : 1000 * ℓ ^ 2 * (64 * ℓ ^ 2 + 2 * Real.log 2) ≤ 65000 * ℓ ^ 4 := by
          nlinarith
        linarith
      rw [show g = x / (1000 * ℓ ^ 2) by rfl, lt_div_iff₀ (by positivity)]
      linarith
    have hZ_lt_Tmin : (Z : ℝ) < T_min := by
      have hZ_pos : (0 : ℝ) < Z := by positivity
      calc (Z : ℝ) = Real.exp (Real.log (Z : ℝ)) := (Real.exp_log hZ_pos).symm
        _ < Real.exp g := Real.exp_lt_exp.mpr (hlogZ.trans_lt hg_gt)
    have ha_sub_le : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a 1
    have : (Z : ℝ) < (a : ℝ) := by linarith [Real.exp_pos g]
    exact_mod_cast this
  have ha_le_p1 : a ≤ p - 1 := by
    have ha_lt_R : (a : ℝ) < 2 * T_min + 2 := by
      have : (⌈2 * T_min⌉₊ : ℝ) < 2 * T_min + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast [a]; linarith
    have h2T_le : 2 * T_min + 2 ≤ (p : ℝ) - 1 := by
      have hg_le : g ≤ x / 2 := by
        rw [show g = x / (1000 * ℓ ^ 2) by rfl]
        exact div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by nlinarith)
      have hT_le : T_min ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr hg_le
      have hexp_ge4 : 4 ≤ Real.exp (x / 2) := by
        have h2x : (2 : ℝ) ≤ x / 2 := by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        exact he2.trans (Real.exp_le_exp.mpr h2x)
      have hx2_le : 4 * Real.exp (x / 2) ≤ Real.exp x := by
        have hadd : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [hadd]
        exact mul_le_mul_of_nonneg_right hexp_ge4 (Real.exp_pos _).le
      have hp_eq : (p : ℝ) = Real.exp x := (Real.exp_log hp_pos).symm
      linarith
    have ha_lt_p : a < p := by exact_mod_cast (show (a : ℝ) < (p : ℝ) by linarith)
    omega
  have hB_harm : ∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 : ℝ) / v ≤ 17 * ℓ ^ 2 :=
    T_small_odd_harm_le hℓ
  set δ := 1 / (4 * ℓ ^ 3) + 9 * (1 + Real.log ℓ) ^ 2 / ℓ ^ 4
  have hδ_nn : 0 ≤ δ := by
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    positivity
  have hT_swap : T_small p Z B =
      ∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 / (v : ℝ)) *
        ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd, eps p n v / (n : ℝ) := by
    dsimp [T_small]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun n _ => by ring
  have hT_abs : |T_small p Z B| ≤ (17 * ℓ ^ 2) * (2 + g + δ * (3 + x)) := by
    rw [hT_swap]
    calc |∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 / (v : ℝ)) *
            ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd, eps p n v / (n : ℝ)|
        ≤ ∑ v ∈ (Finset.Ioc 0 B).filter Odd, |(1 / (v : ℝ)) *
            ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd, eps p n v / (n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 / (v : ℝ)) * (2 + g + δ * (3 + x)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvf := Finset.mem_filter.mp hv
          have hvoc := Finset.mem_Ioc.mp hvf.1
          have hv_pos : (0 : ℝ) < v := by exact_mod_cast hvoc.1
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hv_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact T_small_inner_bound hp hp2 hℓ hZ_lt_a ha1 ha_le_p1 ha_ge ha_lt
            hvoc.1 (hvoc.2.trans_lt hB_lt_p) hvf.2
      _ = (∑ v ∈ (Finset.Ioc 0 B).filter Odd, (1 : ℝ) / v) * (2 + g + δ * (3 + x)) := by
          rw [← Finset.sum_mul]
      _ ≤ (17 * ℓ ^ 2) * (2 + g + δ * (3 + x)) :=
          mul_le_mul_of_nonneg_right hB_harm (by positivity)
  exact hT_abs.trans (T_small_final_num hℓ hx_eq)

end SmallNumB

end Arxiv.«2501.03234».SmallNum
