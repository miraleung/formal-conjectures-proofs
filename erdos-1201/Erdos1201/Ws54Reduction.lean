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

public import Erdos1201.Defs

/-! # WS54 Dyadic-to-Lower-Density Reduction for Erdős Problem 1201 -/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/-- Same set as `Erdos1201.Erdos1201Set`, defined here to avoid circular imports with `1201.lean`. -/
noncomputable def Ws54Set (ε : ℝ) (k : ℕ) : Set ℕ :=
  { n : ℕ |
    ((sSup {p : ℕ | p.Prime ∧ p ∣ ∏ i ∈ Finset.range (k + 1), (n + i)} : ℕ) : ℝ) > (n : ℝ) ^ (1 - ε) }

open scoped Classical in
/-- Dyadic bad set on `[X, 2X)`: numbers `n ∈ [X, 2X)` whose block `n, ..., n + k`
has no prime factor exceeding `(2 * X)^(1 - ε)`. -/
noncomputable def BadDyadic (X k : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter fun n ↦
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (n + i) → (p : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (1 - ε)

/-- `0` is never in `Ws54Set ε k`, since the product `∏ i ∈ range (k + 1), (0 + i)` vanishes
and its prime-divisor set is unbounded above, giving `sSup = 0`. -/
theorem zero_not_mem_Ws54Set (ε : ℝ) (k : ℕ) : 0 ∉ Ws54Set ε k := by
  intro h0
  simp only [Ws54Set, Set.mem_ofPred_eq, Nat.cast_zero, gt_iff_lt] at h0
  have hprod : (∏ i ∈ Finset.range (k + 1), (0 + i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k)) (by simp)
  rw [hprod] at h0
  have hnot_bdd : ¬ BddAbove {p : ℕ | p.Prime ∧ p ∣ 0} := by
    intro ⟨b, hb⟩
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (b + 1)
    have hle : p ≤ b := hb ⟨hp_prime, dvd_zero p⟩
    omega
  have hsSup : sSup {p : ℕ | p.Prime ∧ p ∣ 0} = 0 :=
    Nat.sSup_of_not_bddAbove hnot_bdd
  rw [hsSup, Nat.cast_zero] at h0
  exact not_lt_of_ge (Real.rpow_nonneg le_rfl (1 - ε)) h0

/-- For `n ≥ 1`, membership in `Ws54Set ε k` is equivalent to the existence of a prime
exceeding `n ^ (1 - ε)` dividing `n + i` for some `i ≤ k`. -/
theorem mem_Ws54Set_iff_of_pos {ε : ℝ} {k n : ℕ} (hn : 1 ≤ n) :
    n ∈ Ws54Set ε k ↔
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ p ∣ (n + i) ∧ (n : ℝ) ^ (1 - ε) < (p : ℝ) := by
  set M : ℕ := ∏ i ∈ Finset.range (k + 1), (n + i)
  set S : Set ℕ := {p : ℕ | p.Prime ∧ p ∣ M}
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ by omega
  have hS_bdd : BddAbove S := ⟨M, fun p hp ↦ Nat.le_of_dvd hM_pos hp.2⟩
  constructor
  · intro hmem
    simp only [Ws54Set, Set.mem_ofPred_eq, gt_iff_lt] at hmem
    change (n : ℝ) ^ (1 - ε) < ((sSup S : ℕ) : ℝ) at hmem
    have hsSup_pos : 0 < sSup S := by
      have h0 : (0 : ℝ) < ((sSup S : ℕ) : ℝ) :=
        lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg n) (1 - ε)) hmem
      exact_mod_cast h0
    have hS_ne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, csSup_empty] at hsSup_pos
      exact lt_irrefl 0 hsSup_pos
    have hmem_sSup : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
    obtain ⟨hp_prime, hp_dvd⟩ := hmem_sSup
    have hp_irred : Prime (sSup S) := Nat.prime_iff.mp hp_prime
    obtain ⟨i, hi_range, hi_dvd⟩ := (hp_irred.dvd_finsetProd_iff (fun i ↦ n + i)).mp hp_dvd
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range), sSup S, hp_prime, hi_dvd, hmem⟩
  · rintro ⟨i, hi_le, p, hp_prime, hp_dvd, hp_gt⟩
    simp only [Ws54Set, Set.mem_ofPred_eq, gt_iff_lt]
    change (n : ℝ) ^ (1 - ε) < ((sSup S : ℕ) : ℝ)
    have hp_mem : p ∈ S := by
      refine ⟨hp_prime, dvd_trans hp_dvd ?_⟩
      exact Finset.dvd_prod_of_mem (fun j ↦ n + j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le))
    have hp_le : (p : ℝ) ≤ ((sSup S : ℕ) : ℝ) := by exact_mod_cast le_csSup hS_bdd hp_mem
    exact lt_of_lt_of_le hp_gt hp_le

/-- `Ws54Set ε k` is monotone in `ε`. -/
theorem Ws54Set_mono {ε₁ ε₂ : ℝ} {k : ℕ} (hε : ε₁ ≤ ε₂) :
    Ws54Set ε₁ k ⊆ Ws54Set ε₂ k := by
  intro n hn
  have hn_ne : n ≠ 0 := fun h ↦ zero_not_mem_Ws54Set ε₁ k (h ▸ hn)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne
  simp only [Ws54Set, Set.mem_ofPred_eq, gt_iff_lt] at hn ⊢
  have hexp : 1 - ε₂ ≤ 1 - ε₁ := by linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn_one hexp) hn

open scoped Classical in
/-- Lower asymptotic density is monotone with respect to set inclusion. -/
theorem liminf_density_mono {A B : Set ℕ} (hAB : A ⊆ B) :
    Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ A) x : ℝ) / (x : ℝ)) : EReal)) ≤
      Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ B) x : ℝ) / (x : ℝ)) : EReal)) := by
  refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [← EReal.coe_div, ← EReal.coe_div, EReal.coe_le_coe_iff]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
  have hcnt : Nat.count (· ∈ A) x ≤ Nat.count (· ∈ B) x := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hAB hn.2⟩
  exact_mod_cast hcnt

private lemma sum_two_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 2 ^ j ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

open scoped Classical in
private lemma not_mem_Ws54Set_imp_mem_BadDyadic {ε : ℝ} {X k n : ℕ}
    (hε : ε ≤ 1) (hX : 1 ≤ X) (hn_Ico : n ∈ Finset.Ico X (2 * X)) (hn_not : n ∉ Ws54Set ε k) :
    n ∈ BadDyadic X k ε := by
  rw [BadDyadic, Finset.mem_filter]
  refine ⟨hn_Ico, fun i hi p hp_prime hp_dvd ↦ ?_⟩
  have hn_pos : 1 ≤ n := le_trans hX (Finset.mem_Ico.mp hn_Ico).1
  have hn_lt : n < 2 * X := (Finset.mem_Ico.mp hn_Ico).2
  have hp_le_n : (p : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
    by_contra hlt
    exact hn_not ((mem_Ws54Set_iff_of_pos hn_pos).mpr ⟨i, hi, p, hp_prime, hp_dvd, lt_of_not_ge hlt⟩)
  have hrpow : (n : ℝ) ^ (1 - ε) ≤ ((2 * X : ℕ) : ℝ) ^ (1 - ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast le_of_lt hn_lt) (by linarith)
  exact le_trans hp_le_n hrpow

private lemma one_sub_ereal_le {η : EReal} {δ : ℝ} (hη : 0 < η) (hδ : (δ : EReal) < η) :
    (1 - η : EReal) ≤ ((1 - δ : ℝ) : EReal) := by
  cases η with
  | bot => exact absurd hη (not_lt_bot)
  | top =>
    have htop : (1 : EReal) - ⊤ = ⊥ := by simp
    rw [htop]
    exact bot_le
  | coe r =>
    have hδr : δ < r := EReal.coe_lt_coe_iff.mp hδ
    have hsub : (1 : EReal) - (r : EReal) = ((1 - r : ℝ) : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_sub]
    rw [hsub, EReal.coe_le_coe_iff]
    linarith

open scoped Classical in
/-- Dyadic bad-set density bounds imply the full lower-density statement of Erdős Problem 1201. -/
theorem erdos_1201_of_dyadic_bound
    (h_dyadic : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, (#(BadDyadic X k ε) : ℝ) ≤ (η / 2) * (X : ℝ)) :
    ∀ (ε : ℝ), ε > 0 → ∀ (η : EReal), η > 0 → ∃ k : ℕ,
      Filter.atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Ws54Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  intro ε hε η hη
  set ε' : ℝ := min ε (1 / 8)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt : ε' < 1 / 4 := lt_of_le_of_lt (min_le_right ε (1 / 8)) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 8)
  obtain ⟨δ, hδ_pos_ereal, hδ_lt⟩ := EReal.exists_between_coe_real hη
  have hδ_pos : 0 < δ := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hδ_pos_ereal
    exact hδ_pos_ereal
  obtain ⟨k, X₀, hX₀⟩ := h_dyadic ε' hε'_pos hε'_lt (δ / 2) (half_pos hδ_pos)
  refine ⟨k, ?_⟩
  have hmono :
      Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ Ws54Set ε' k) x : ℝ) / (x : ℝ)) : EReal)) ≤
        Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ Ws54Set ε k) x : ℝ) / (x : ℝ)) : EReal)) :=
    liminf_density_mono (Ws54Set_mono hε'_le)
  have h1sub : (1 - η : EReal) ≤ ((1 - δ : ℝ) : EReal) := one_sub_ereal_le hη hδ_lt
  refine le_trans h1sub (le_trans ?_ hmono)
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  set J₀ : ℕ := X₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 ^ J₀ : ℝ) / (δ / 2))
  set X₁ : ℕ := max (2 ^ J₀) N
  refine Filter.eventually_atTop.mpr ⟨X₁, fun x hx ↦ ?_⟩
  have hx_ge_pow : 2 ^ J₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_ge_N : N ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.two_pow_pos J₀) hx_ge_pow
  have hx_pos_real : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  set m : ℕ := Nat.log 2 x
  have hpow_le_x : 2 ^ m ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx_pos)
  set BadRange : Finset ℕ := (Finset.range x).filter (fun n ↦ n ∉ Ws54Set ε' k)
  have hsub : BadRange ⊆
      Finset.range (2 ^ J₀) ∪ (Finset.Icc J₀ m).biUnion (fun j ↦ BadDyadic (2 ^ j) k ε') := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hn_lt, hn_not⟩ := hn
    rw [Finset.mem_union]
    by_cases hsmall : n < 2 ^ J₀
    · exact Or.inl (Finset.mem_range.mpr hsmall)
    · right
      have hn_ge : 2 ^ J₀ ≤ n := le_of_not_gt hsmall
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos J₀) hn_ge
      set j : ℕ := Nat.log 2 n
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by norm_num) hn_ge,
        Nat.log_mono_right (le_of_lt hn_lt)⟩, ?_⟩
      have hn_Ico : n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j) := by
        rw [Finset.mem_Ico]
        refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos), ?_⟩
        have hlt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        simpa [pow_succ'] using hlt
      exact not_mem_Ws54Set_imp_mem_BadDyadic (by linarith) Nat.one_le_two_pow hn_Ico hn_not
  have hcard_nat : #BadRange ≤ 2 ^ J₀ + ∑ j ∈ Finset.Icc J₀ m, #(BadDyadic (2 ^ j) k ε') := by
    calc #BadRange
        ≤ #(Finset.range (2 ^ J₀) ∪ (Finset.Icc J₀ m).biUnion (fun j ↦ BadDyadic (2 ^ j) k ε')) :=
          Finset.card_le_card hsub
      _ ≤ #(Finset.range (2 ^ J₀)) + #((Finset.Icc J₀ m).biUnion (fun j ↦ BadDyadic (2 ^ j) k ε')) :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ J₀ + ∑ j ∈ Finset.Icc J₀ m, #(BadDyadic (2 ^ j) k ε') := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_dyadic :
      ∑ j ∈ Finset.Icc J₀ m, (#(BadDyadic (2 ^ j) k ε') : ℝ) ≤ (δ / 2) * (x : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc J₀ m,
        (#(BadDyadic (2 ^ j) k ε') : ℝ) ≤ ((δ / 2) / 2) * ((2 ^ j : ℕ) : ℝ) := by
      intro j hj
      have hj_ge : J₀ ≤ j := (Finset.mem_Icc.mp hj).1
      have hX_ge : X₀ ≤ 2 ^ j :=
        le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) hj_ge)
      exact hX₀ (2 ^ j) hX_ge
    have hsum_pow_nat : ∑ j ∈ Finset.Icc J₀ m, 2 ^ j ≤ 2 * 2 ^ m := by
      have hsub_Icc : Finset.Icc J₀ m ⊆ Finset.range (m + 1) := by
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      exact le_trans (Finset.sum_le_sum_of_subset hsub_Icc) (sum_two_pow_le m)
    have hsum_pow_real : ∑ j ∈ Finset.Icc J₀ m, ((2 ^ j : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
      calc ∑ j ∈ Finset.Icc J₀ m, ((2 ^ j : ℕ) : ℝ)
          = ((∑ j ∈ Finset.Icc J₀ m, 2 ^ j : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((2 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast hsum_pow_nat
        _ = 2 * ((2 ^ m : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 2 * (x : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact_mod_cast hpow_le_x
    calc ∑ j ∈ Finset.Icc J₀ m, (#(BadDyadic (2 ^ j) k ε') : ℝ)
        ≤ ∑ j ∈ Finset.Icc J₀ m, ((δ / 2) / 2) * ((2 ^ j : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((δ / 2) / 2) * ∑ j ∈ Finset.Icc J₀ m, ((2 ^ j : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((δ / 2) / 2) * (2 * (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_pow_real (by positivity)
      _ = (δ / 2) * (x : ℝ) := by ring
  have hsmall_term : ((2 ^ J₀ : ℕ) : ℝ) ≤ (δ / 2) * (x : ℝ) := by
    have h1 : (2 ^ J₀ : ℝ) < (δ / 2) * (N : ℝ) := by
      rw [div_lt_iff₀ (half_pos hδ_pos)] at hN
      linarith
    have h2 : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge_N
    have h3 : (δ / 2) * (N : ℝ) ≤ (δ / 2) * (x : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt (half_pos hδ_pos))
    have hcast : ((2 ^ J₀ : ℕ) : ℝ) = (2 ^ J₀ : ℝ) := by push_cast; rfl
    rw [hcast]
    exact le_trans (le_of_lt h1) h3
  have hbad_real : (#BadRange : ℝ) ≤ δ * (x : ℝ) := by
    calc (#BadRange : ℝ)
        ≤ ((2 ^ J₀ + ∑ j ∈ Finset.Icc J₀ m, #(BadDyadic (2 ^ j) k ε') : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat
      _ = ((2 ^ J₀ : ℕ) : ℝ) + ∑ j ∈ Finset.Icc J₀ m, (#(BadDyadic (2 ^ j) k ε') : ℝ) := by
          push_cast; rfl
      _ ≤ (δ / 2) * (x : ℝ) + (δ / 2) * (x : ℝ) := add_le_add hsmall_term hsum_dyadic
      _ = δ * (x : ℝ) := by ring
  have hcount_add : Nat.count (· ∈ Ws54Set ε' k) x + #BadRange = x := by
    rw [Nat.count_eq_card_filter_range]
    have hdisj : Disjoint ((Finset.range x).filter (fun n ↦ n ∈ Ws54Set ε' k)) BadRange := by
      rw [Finset.disjoint_filter]
      intro n _ h1 h2
      exact h2 h1
    have hunion :
        ((Finset.range x).filter (fun n ↦ n ∈ Ws54Set ε' k)) ∪ BadRange = Finset.range x := by
      ext n
      simp only [BadRange, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hcount_real : (1 - δ) * (x : ℝ) ≤ (Nat.count (· ∈ Ws54Set ε' k) x : ℝ) := by
    have hadd_real : (Nat.count (· ∈ Ws54Set ε' k) x : ℝ) + (#BadRange : ℝ) = (x : ℝ) := by
      exact_mod_cast hcount_add
    linarith
  rw [← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ hx_pos_real]
  exact hcount_real

end Erdos1201.Ws54
