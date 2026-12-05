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

public import Erdos1063.Defs
public import Erdos1063.Ws49Defs

/-!
# Witness Construction and Divisibility Verification for Erdős Problem 1063

Constructs an integer `m` with `2 * k ≤ m ≤ witnessBound k y Δ` such that `(m - i) ∣ m.choose k`
for all `i < k` with `i ≠ Δ`, while `(m - Δ) ∤ m.choose k`, via a pigeonhole argument over
`goodPrimes k y Δ` and `p`-adic valuation analysis.
-/

@[expose] public section

namespace Erdos1063

private theorem badModulus_pos (k y Δ : ℕ) : 0 < badModulus k y Δ := by
  unfold badModulus
  exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _

private theorem two_le_choose_sub_one {k Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔk : Δ + 1 ≤ k - 1) :
    2 ≤ (k - 1).choose Δ := by
  obtain ⟨n, hn⟩ : ∃ n, k - 1 = n + 2 := ⟨k - 1 - 2, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, Δ = r + 1 := ⟨Δ - 1, by omega⟩
  rw [hn, hr, Nat.choose_succ_succ]
  have h1 : 1 ≤ (n + 1).choose r := Nat.choose_pos (by omega)
  have h2 : 1 ≤ (n + 1).choose r.succ := Nat.choose_pos (by omega)
  omega

private theorem two_mul_le_baseModulus {k y Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (hΔk : Δ + 1 ≤ k - 1) :
    2 * k ≤ baseModulus k y Δ := by
  unfold baseModulus
  have hch : 2 ≤ (k - 1).choose Δ := two_le_choose_sub_one hΔ1 hΔk
  have hbm : 1 ≤ badModulus k y Δ := badModulus_pos k y Δ
  calc 2 * k = k * 2 * 1 := by ring
    _ ≤ k * (k - 1).choose Δ * badModulus k y Δ := by gcongr

private theorem exists_pigeonhole_multiplier {k y Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ pigeonholeBound k y Δ ∧
      ∀ p ∈ goodPrimes k y Δ, (t₀ * baseModulus k y Δ + Δ) % p < k % p := by
  let M₁ := baseModulus k y Δ
  let N := pigeonholeBound k y Δ
  let F : Fin (N + 1) → ((p : goodPrimes k y Δ) → Fin (p.1 / Δ + 1)) := fun x p =>
    ⟨((x.1 * M₁) % p.1) / Δ, by
      have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2.1
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (Nat.mod_lt _ hp.pos)))⟩
  have hcard :
      Fintype.card ((p : goodPrimes k y Δ) → Fin (p.1 / Δ + 1)) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    have hprod : (∏ p : goodPrimes k y Δ, (p.1 / Δ + 1)) = N := by
      unfold N pigeonholeBound
      exact Finset.prod_coe_sort (goodPrimes k y Δ) (fun p => p / Δ + 1)
    rw [hprod]
    exact Nat.lt_succ_self N
  obtain ⟨x₁, x₂, hne, hFx⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  have hpair : ∃ u v : ℕ, u < v ∧ v ≤ N ∧
      ∀ p ∈ goodPrimes k y Δ, ((u * M₁) % p) / Δ = ((v * M₁) % p) / Δ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨x₁.1, x₂.1, hlt, Nat.le_of_lt_succ x₂.2, fun p hp => ?_⟩
      exact congr_arg Fin.val (congr_fun hFx ⟨p, hp⟩)
    · refine ⟨x₂.1, x₁.1, hgt, Nat.le_of_lt_succ x₁.2, fun p hp => ?_⟩
      exact (congr_arg Fin.val (congr_fun hFx ⟨p, hp⟩)).symm
  obtain ⟨u, v, huv, hvN, hdiv⟩ := hpair
  refine ⟨v - u, by omega, by omega, fun p hp => ?_⟩
  have hp_mem := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := hp_mem.2.1
  have h2Δ : 2 * Δ < k % p := hp_mem.2.2
  have hkmod_lt : k % p < p := Nat.mod_lt k hp_prime.pos
  set a := (u * M₁) % p
  set b := (v * M₁) % p
  have hab_div : a / Δ = b / Δ := hdiv p hp
  have ha_eq : Δ * (b / Δ) + a % Δ = a := by
    rw [← hab_div]
    exact Nat.div_add_mod a Δ
  have hb_eq : Δ * (b / Δ) + b % Δ = b := Nat.div_add_mod b Δ
  have ha_mod : a % Δ < Δ := Nat.mod_lt a (by omega)
  have hb_mod : b % Δ < Δ := Nat.mod_lt b (by omega)
  set d := b + Δ - a
  have hd_lt_2Δ : d < 2 * Δ := by omega
  have hd_add_a : d + a = b + Δ := by omega
  have hd_lt_p : d < p := by omega
  have hmod1 : (v - u) * M₁ + Δ + a ≡ (v - u) * M₁ + Δ + u * M₁ [MOD p] :=
    Nat.ModEq.add_left ((v - u) * M₁ + Δ) (Nat.mod_modEq (u * M₁) p)
  have hsum_eq : (v - u) * M₁ + Δ + u * M₁ = v * M₁ + Δ := by
    calc (v - u) * M₁ + Δ + u * M₁
        = ((v - u) + u) * M₁ + Δ := by ring
      _ = v * M₁ + Δ := by rw [Nat.sub_add_cancel (le_of_lt huv)]
  have hmod2 : v * M₁ + Δ ≡ b + Δ [MOD p] :=
    Nat.ModEq.add_right Δ (Nat.mod_modEq (v * M₁) p).symm
  have hmod3 : (v - u) * M₁ + Δ + a ≡ d + a [MOD p] := by
    rw [hd_add_a]
    exact hmod1.trans (hsum_eq ▸ hmod2)
  have hmod : (v - u) * M₁ + Δ ≡ d [MOD p] :=
    Nat.ModEq.add_right_cancel' a hmod3
  have hrem : ((v - u) * M₁ + Δ) % p = d := by
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt hd_lt_p]
  change ((v - u) * M₁ + Δ) % p < k % p
  omega

private theorem prod_Icc_eq_factorial (n : ℕ) : ∏ x ∈ Finset.Icc 1 n, x = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private theorem factorial_split {k Δ : ℕ} (hk : 2 ≤ k) (hΔk : Δ + 1 ≤ k - 1) :
    k.factorial =
      k * (k - 1).choose Δ * (∏ u ∈ Finset.Icc 1 Δ, u) *
        (∏ v ∈ Finset.Icc 1 (k - 1 - Δ), v) := by
  rw [prod_Icc_eq_factorial Δ, prod_Icc_eq_factorial (k - 1 - Δ)]
  have h1 : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
  have h2 : (k - 1).choose Δ * Δ.factorial * (k - 1 - Δ).factorial = (k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc k.factorial = k * (k - 1).factorial := h1.symm
    _ = k * ((k - 1).choose Δ * Δ.factorial * (k - 1 - Δ).factorial) := by rw [h2]
    _ = k * (k - 1).choose Δ * Δ.factorial * (k - 1 - Δ).factorial := by ring

private theorem prod_range_sub_split {k m₀ Δ : ℕ} (hΔk : Δ + 1 ≤ k - 1) :
    ∏ j ∈ Finset.range k, (m₀ + Δ - j) =
      m₀ * (∏ u ∈ Finset.Icc 1 Δ, (m₀ + u)) *
        (∏ v ∈ Finset.Icc 1 (k - 1 - Δ), (m₀ - v)) := by
  have hΔ_lt_k : Δ + 1 ≤ k := by omega
  rw [← Finset.prod_range_mul_prod_Ico (fun j => m₀ + Δ - j) hΔ_lt_k]
  rw [Finset.prod_range_succ]
  have hmid : m₀ + Δ - Δ = m₀ := by omega
  rw [hmid]
  have hleft : ∏ j ∈ Finset.range Δ, (m₀ + Δ - j) = ∏ u ∈ Finset.Icc 1 Δ, (m₀ + u) := by
    refine Finset.prod_bij (fun j _ => Δ - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_range] at hj₁ hj₂
      omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      refine ⟨Δ - u, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      omega
  have hright :
      ∏ j ∈ Finset.Ico (Δ + 1) k, (m₀ + Δ - j) =
        ∏ v ∈ Finset.Icc 1 (k - 1 - Δ), (m₀ - v) := by
    refine Finset.prod_bij (fun j _ => j - Δ) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      refine ⟨Δ + v, ?_, ?_⟩
      · simp only [Finset.mem_Ico]; omega
      · omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
  rw [hleft, hright]
  ring

private theorem padicValNat_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [padicValNat.mul ha_ne hprod_ne, ih hs_ne]

private theorem padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hdvd : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  have hp : p.Prime := Fact.out
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hdvd
  have hle : a.factorization ≤ b.factorization := (Nat.factorization_le_iff_dvd ha hb).mpr hdvd
  have := hle p
  rwa [Nat.factorization_def a hp, Nat.factorization_def b hp] at this

private theorem dvd_of_forall_prime_padicValNat_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p a ≤ padicValNat p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def a hp, Nat.factorization_def b hp]
    exact h p hp
  · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]

private theorem padicValNat_le_add_of_le {p m₀ u : ℕ} [Fact p.Prime]
    (hu : u ≠ 0) (hle : padicValNat p u ≤ padicValNat p m₀) :
    padicValNat p u ≤ padicValNat p (m₀ + u) := by
  have h1 : p ^ padicValNat p u ∣ u := pow_padicValNat_dvd
  have h2 : p ^ padicValNat p u ∣ m₀ := by
    by_cases hm₀ : m₀ = 0
    · simp [hm₀]
    · exact (padicValNat_dvd_iff_le hm₀).mpr hle
  have h3 : p ^ padicValNat p u ∣ m₀ + u := dvd_add h2 h1
  exact (padicValNat_dvd_iff_le (by omega)).mp h3

private theorem padicValNat_le_sub_of_le {p m₀ u : ℕ} [Fact p.Prime]
    (hult : u < m₀) (hle : padicValNat p u ≤ padicValNat p m₀) :
    padicValNat p u ≤ padicValNat p (m₀ - u) := by
  have h1 : p ^ padicValNat p u ∣ u := pow_padicValNat_dvd
  have h2 : p ^ padicValNat p u ∣ m₀ := (padicValNat_dvd_iff_le (by omega)).mpr hle
  have h3 : p ^ padicValNat p u ∣ m₀ - u := Nat.dvd_sub h2 h1
  exact (padicValNat_dvd_iff_le (by omega)).mp h3

private theorem padicValNat_add_eq_of_lt {p m₀ u : ℕ} [Fact p.Prime]
    (hu : u ≠ 0) (hm₀ : m₀ ≠ 0) (hlt : padicValNat p u < padicValNat p m₀) :
    padicValNat p (m₀ + u) = padicValNat p u := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : p ^ (padicValNat p u + 1) ∣ m₀ + u :=
      (padicValNat_dvd_iff_le (by omega)).mpr hgt
    have h2 : p ^ (padicValNat p u + 1) ∣ m₀ :=
      (padicValNat_dvd_iff_le hm₀).mpr hlt
    have h3 : p ^ (padicValNat p u + 1) ∣ u := (Nat.dvd_add_right h2).mp h1
    have h4 : padicValNat p u + 1 ≤ padicValNat p u := (padicValNat_dvd_iff_le hu).mp h3
    omega
  · exact padicValNat_le_add_of_le hu (le_of_lt hlt)

private theorem padicValNat_sub_eq_of_lt {p m₀ u : ℕ} [Fact p.Prime]
    (hu : u ≠ 0) (hult : u < m₀) (hlt : padicValNat p u < padicValNat p m₀) :
    padicValNat p (m₀ - u) = padicValNat p u := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : p ^ (padicValNat p u + 1) ∣ m₀ - u :=
      (padicValNat_dvd_iff_le (by omega)).mpr hgt
    have h2 : p ^ (padicValNat p u + 1) ∣ m₀ :=
      (padicValNat_dvd_iff_le (by omega)).mpr hlt
    have h2' : p ^ (padicValNat p u + 1) ∣ m₀ - u + u := by
      rwa [Nat.sub_add_cancel (le_of_lt hult)]
    have h3 : p ^ (padicValNat p u + 1) ∣ u := (Nat.dvd_add_right h1).mp h2'
    have h4 : padicValNat p u + 1 ≤ padicValNat p u := (padicValNat_dvd_iff_le hu).mp h3
    omega
  · exact padicValNat_le_sub_of_le hult (le_of_lt hlt)

private theorem padicValNat_le_log {p u n : ℕ} [Fact p.Prime] (hu1 : 1 ≤ u) (hun : u ≤ n) :
    padicValNat p u ≤ Nat.log p n := by
  have hp : p.Prime := Fact.out
  have hpow_le : p ^ padicValNat p u ≤ n :=
    le_trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) hun
  exact Nat.le_log_of_pow_le hp.one_lt hpow_le

private theorem pow_log_dvd_badModulus {k y Δ p : ℕ} (hp : p.Prime)
    (hpk : p ≤ k) (hnotgood : p ∉ goodPrimes k y Δ) :
    p ^ Nat.log p (k - 1) ∣ badModulus k y Δ := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpeq : p = k
  · have hlog : Nat.log p (k - 1) = 0 := by
      rw [hpeq]
      exact Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    rw [hlog, pow_zero]
    exact one_dvd _
  · have hmem : p ∈ badPrimes k y Δ := by
      unfold badPrimes
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp2, by omega⟩, hp, hnotgood⟩
    unfold badModulus
    exact Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q (k - 1)) hmem

private theorem padicValNat_base_bound {k y Δ t₀ p : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) (hΔk : Δ + 1 ≤ k - 1) (ht₀ : 1 ≤ t₀)
    (hpk : p ≤ k) (hnotgood : p ∉ goodPrimes k y Δ) :
    padicValNat p k + padicValNat p ((k - 1).choose Δ) + Nat.log p (k - 1) ≤
      padicValNat p (t₀ * baseModulus k y Δ) := by
  have hp : p.Prime := Fact.out
  have hbm_pos : 0 < badModulus k y Δ := badModulus_pos k y Δ
  have hch_pos : 0 < (k - 1).choose Δ := Nat.choose_pos (by omega)
  have hm₀_ne : t₀ * baseModulus k y Δ ≠ 0 := by
    unfold baseModulus
    positivity
  have hpow_dvd : p ^ Nat.log p (k - 1) ∣ badModulus k y Δ :=
    pow_log_dvd_badModulus hp hpk hnotgood
  have hdvd : k * (k - 1).choose Δ * p ^ Nat.log p (k - 1) ∣ t₀ * baseModulus k y Δ := by
    unfold baseModulus
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (k * (k - 1).choose Δ) hpow_dvd) t₀
  have hle := padicValNat_le_of_dvd (p := p) hm₀_ne hdvd
  rw [padicValNat.mul (by positivity) (pow_ne_zero _ hp.ne_zero),
      padicValNat.mul (by omega) (Nat.ne_of_gt hch_pos),
      padicValNat.prime_pow (p := p)] at hle
  exact hle

private theorem padicValNat_choose_eq_sum {m k p : ℕ} [Fact p.Prime] (hkm : k ≤ m) :
    padicValNat p k.factorial + padicValNat p (m.choose k) =
      ∑ j ∈ Finset.range k, padicValNat p (m - j) := by
  have hdesc : k.factorial * m.choose k = ∏ j ∈ Finset.range k, (m - j) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hch_ne : m.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkm)
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have h1 := congr_arg (padicValNat p) hdesc
  rw [padicValNat.mul hfac_ne hch_ne] at h1
  rw [padicValNat_finset_prod _ _ (fun j hj => by
    simp only [Finset.mem_range] at hj
    omega)] at h1
  exact h1

private theorem padicValNat_choose_split {k m₀ Δ p : ℕ} [Fact p.Prime]
    (hΔk : Δ + 1 ≤ k - 1) (hkm₀ : k ≤ m₀) :
    padicValNat p k.factorial + padicValNat p ((m₀ + Δ).choose k) =
      padicValNat p m₀ +
        (∑ u ∈ Finset.Icc 1 Δ, padicValNat p (m₀ + u)) +
        (∑ v ∈ Finset.Icc 1 (k - 1 - Δ), padicValNat p (m₀ - v)) := by
  have hdesc : k.factorial * (m₀ + Δ).choose k = ∏ j ∈ Finset.range k, (m₀ + Δ - j) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  rw [prod_range_sub_split hΔk] at hdesc
  have h1 := congr_arg (padicValNat p) hdesc
  have hch_ne : (m₀ + Δ).choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hm₀_ne : m₀ ≠ 0 := by omega
  have hprod1_ne : (∏ u ∈ Finset.Icc 1 Δ, (m₀ + u)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => by simp only [Finset.mem_Icc] at hu; omega
  have hprod2_ne : (∏ v ∈ Finset.Icc 1 (k - 1 - Δ), (m₀ - v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => by simp only [Finset.mem_Icc] at hv; omega
  rw [padicValNat.mul (Nat.factorial_ne_zero k) hch_ne] at h1
  rw [padicValNat.mul (mul_ne_zero hm₀_ne hprod1_ne) hprod2_ne,
      padicValNat.mul hm₀_ne hprod1_ne,
      padicValNat_finset_prod _ _ (fun u hu => by simp only [Finset.mem_Icc] at hu; omega),
      padicValNat_finset_prod _ _ (fun v hv => by simp only [Finset.mem_Icc] at hv; omega)] at h1
  exact h1

private theorem padicValNat_factorial_split {k Δ p : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) (hΔk : Δ + 1 ≤ k - 1) :
    padicValNat p k.factorial =
      padicValNat p k + padicValNat p ((k - 1).choose Δ) +
        (∑ u ∈ Finset.Icc 1 Δ, padicValNat p u) +
        (∑ v ∈ Finset.Icc 1 (k - 1 - Δ), padicValNat p v) := by
  have h1 := congr_arg (padicValNat p) (factorial_split hk hΔk)
  have hk_ne : k ≠ 0 := by omega
  have hch_ne : (k - 1).choose Δ ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hp1_ne : (∏ u ∈ Finset.Icc 1 Δ, u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => by simp only [Finset.mem_Icc] at hu; omega
  have hp2_ne : (∏ v ∈ Finset.Icc 1 (k - 1 - Δ), v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => by simp only [Finset.mem_Icc] at hv; omega
  rw [padicValNat.mul (mul_ne_zero (mul_ne_zero hk_ne hch_ne) hp1_ne) hp2_ne,
      padicValNat.mul (mul_ne_zero hk_ne hch_ne) hp1_ne,
      padicValNat.mul hk_ne hch_ne,
      padicValNat_finset_prod _ _ (fun u hu => by simp only [Finset.mem_Icc] at hu; omega),
      padicValNat_finset_prod _ _ (fun v hv => by simp only [Finset.mem_Icc] at hv; omega)] at h1
  exact h1

/--
Existence of a witness `m` with `2 * k ≤ m ≤ witnessBound k y Δ` such that `(m - i) ∣ m.choose k`
for all `i < k` except `i = Δ`.
-/
theorem exists_witness_le_witnessBound {k y Δ : ℕ}
    (hk : 2 ≤ k) (hΔ1 : 1 ≤ Δ) (hΔk : Δ + 1 ≤ k - 1) (hy : k < (y + 1) ^ 2) :
    ∃ m, 2 * k ≤ m ∧
      (∃ i0 < k, ¬ (m - i0) ∣ m.choose k ∧ ∀ i < k, i ≠ i0 → (m - i) ∣ m.choose k) ∧
      m ≤ witnessBound k y Δ := by
  obtain ⟨t₀, ht₀1, ht₀N, hgood_rem⟩ := exists_pigeonhole_multiplier (k := k) (y := y) hΔ1
  set M₁ := baseModulus k y Δ
  set m₀ := t₀ * M₁
  set m := m₀ + Δ
  have hM₁_ge : 2 * k ≤ M₁ := two_mul_le_baseModulus hΔ1 hΔk
  have hm₀_ge : 2 * k ≤ m₀ := le_trans hM₁_ge (Nat.le_mul_of_pos_left M₁ ht₀1)
  have hm_ge : 2 * k ≤ m := by omega
  have hm_le : m ≤ witnessBound k y Δ := by
    unfold witnessBound
    dsimp only [m, m₀, M₁]
    gcongr
  refine ⟨m, hm_ge, ⟨Δ, by omega, ?_, ?_⟩, hm_le⟩
  · -- Non-divisibility at i0 = Δ: ¬ m₀ ∣ m.choose k
    have hm_sub : m - Δ = m₀ := by omega
    rw [hm_sub]
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have : Fact p.Prime := ⟨hp⟩
    have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hpk
    have hp_not_good : p ∉ goodPrimes k y Δ := by
      intro hmem
      have h2Δ : 2 * Δ < k % p := (Finset.mem_filter.mp hmem).2.2
      rw [Nat.mod_eq_zero_of_dvd hpk] at h2Δ
      omega
    have hbase : padicValNat p k + padicValNat p ((k - 1).choose Δ) + Nat.log p (k - 1) ≤
        padicValNat p m₀ := padicValNat_base_bound (p := p) hk hΔk ht₀1 hp_le_k hp_not_good
    have hpk_ge : 1 ≤ padicValNat p k := by
      have h1 : p ^ 1 ∣ k := by simpa using hpk
      exact (padicValNat_dvd_iff_le (by omega)).mp h1
    have hlt_m₀ : ∀ u, 1 ≤ u → u ≤ k - 1 → padicValNat p u < padicValNat p m₀ := by
      intro u hu1 huk
      have hlog : padicValNat p u ≤ Nat.log p (k - 1) := padicValNat_le_log hu1 huk
      omega
    have hsum_add :
        ∑ u ∈ Finset.Icc 1 Δ, padicValNat p (m₀ + u) =
          ∑ u ∈ Finset.Icc 1 Δ, padicValNat p u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_Icc] at hu
      exact padicValNat_add_eq_of_lt (by omega) (by omega) (hlt_m₀ u hu.1 (by omega))
    have hsum_sub :
        ∑ v ∈ Finset.Icc 1 (k - 1 - Δ), padicValNat p (m₀ - v) =
          ∑ v ∈ Finset.Icc 1 (k - 1 - Δ), padicValNat p v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Finset.mem_Icc] at hv
      exact padicValNat_sub_eq_of_lt (by omega) (by omega) (hlt_m₀ v hv.1 (by omega))
    have hch_split := padicValNat_choose_split (m₀ := m₀) (p := p) hΔk (by omega)
    have hfac_split := padicValNat_factorial_split (Δ := Δ) (p := p) hk hΔk
    rw [hsum_add, hsum_sub] at hch_split
    have hval_lt : padicValNat p (m.choose k) < padicValNat p m₀ := by
      dsimp only [m]
      omega
    intro hdvd
    have hch_ne : m.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hle := padicValNat_le_of_dvd (p := p) hch_ne hdvd
    omega
  · -- Divisibility for all i < k, i ≠ Δ
    intro i hi hik_ne
    have hmi_ne : m - i ≠ 0 := by omega
    have hch_ne : m.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    refine dvd_of_forall_prime_padicValNat_le hmi_ne hch_ne fun p hp => ?_
    have : Fact p.Prime := ⟨hp⟩
    by_cases hkp : k < p
    · -- Case A: k < p
      have hfac0 : padicValNat p k.factorial = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        rw [hp.dvd_factorial]
        omega
      have hsum := padicValNat_choose_eq_sum (m := m) (k := k) (p := p) (by omega)
      rw [hfac0, zero_add] at hsum
      rw [hsum]
      exact Finset.single_le_sum (f := fun j => padicValNat p (m - j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    · push Not at hkp
      by_cases hgood : p ∈ goodPrimes k y Δ
      · -- Case B: p ∈ goodPrimes k y Δ
        have hp_ge_y : y + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hgood).1).1
        have hk_lt_p2 : k < p ^ 2 := lt_of_lt_of_le hy (Nat.pow_le_pow_left hp_ge_y 2)
        have hfac_eq : padicValNat p k.factorial = k / p := by
          have hlog_lt : Nat.log p k < 2 := Nat.log_lt_of_lt_pow (by omega) hk_lt_p2
          rw [padicValNat_factorial hlog_lt]
          have hIco : Finset.Ico 1 2 = {1} := by decide
          rw [hIco, Finset.sum_singleton, pow_one]
        have hm_rem : m % p < k % p := hgood_rem p hgood
        let f : ℕ → ℕ := fun a => m % p + a * p
        let S : Finset ℕ := (Finset.range (k / p + 1)).image f
        have hf_inj : Function.Injective f := by
          intro a₁ a₂ h
          dsimp only [f] at h
          have : a₁ * p = a₂ * p := by omega
          exact Nat.eq_of_mul_eq_mul_right hp.pos this
        have hS_card : S.card = k / p + 1 := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
        have hS_sub : S ⊆ Finset.range k := by
          intro j hj
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
          rw [Finset.mem_range] at ha ⊢
          have hk_eq : k % p + p * (k / p) = k := Nat.mod_add_div k p
          have hle_mul : a * p ≤ (k / p) * p := Nat.mul_le_mul_right p (Nat.lt_succ_iff.mp ha)
          dsimp only [f]
          nlinarith
        have hS_val : ∀ j ∈ S, 1 ≤ padicValNat p (m - j) := by
          intro j hj
          have hj_lt_k : j < k := Finset.mem_range.mp (hS_sub hj)
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
          have hm_eq : m % p + p * (m / p) = m := Nat.mod_add_div m p
          have ha_le : a ≤ m / p := by
            have : a * p < (m / p) * p := by dsimp only [f] at hj_lt_k; nlinarith
            exact le_of_lt (lt_of_mul_lt_mul_right this (Nat.zero_le p))
          have hdvd : p ^ 1 ∣ m - f a := by
            rw [pow_one]
            refine ⟨m / p - a, ?_⟩
            have hcalc : p * (m / p - a) + (m % p + a * p) = m := by
              calc p * (m / p - a) + (m % p + a * p)
                  = m % p + (p * (m / p - a) + p * a) := by ring
                _ = m % p + p * (m / p - a + a) := by rw [← mul_add]
                _ = m % p + p * (m / p) := by rw [Nat.sub_add_cancel ha_le]
                _ = m := hm_eq
            dsimp only [f]
            omega
          exact (padicValNat_dvd_iff_le (by omega)).mp hdvd
        have hSe_sub : S.erase i ⊆ (Finset.range k).erase i := Finset.erase_subset_erase i hS_sub
        have hSe_card : k / p ≤ (S.erase i).card := by
          have := Finset.pred_card_le_card_erase (s := S) (a := i)
          omega
        have hsum_erase :
            k / p ≤ ∑ j ∈ (Finset.range k).erase i, padicValNat p (m - j) := by
          calc k / p ≤ (S.erase i).card := hSe_card
            _ = ∑ _j ∈ S.erase i, 1 := by simp
            _ ≤ ∑ j ∈ S.erase i, padicValNat p (m - j) :=
              Finset.sum_le_sum fun j hj => hS_val j (Finset.mem_of_mem_erase hj)
            _ ≤ ∑ j ∈ (Finset.range k).erase i, padicValNat p (m - j) :=
              Finset.sum_le_sum_of_subset hSe_sub
        have hsum := padicValNat_choose_eq_sum (m := m) (k := k) (p := p) (by omega)
        have hsplit := Finset.add_sum_erase (Finset.range k) (fun j => padicValNat p (m - j))
          (Finset.mem_range.mpr hi)
        rw [hfac_eq] at hsum
        omega
      · -- Case C: p ≤ k and p ∉ goodPrimes k y Δ
        have hbase : padicValNat p k + padicValNat p ((k - 1).choose Δ) + Nat.log p (k - 1) ≤
            padicValNat p m₀ := padicValNat_base_bound (p := p) hk hΔk ht₀1 hkp hgood
        have hle_m₀ : ∀ u, 1 ≤ u → u ≤ k - 1 → padicValNat p u ≤ padicValNat p m₀ := by
          intro u hu1 huk
          have hlog := padicValNat_le_log (p := p) hu1 huk
          omega
        have hch_split := padicValNat_choose_split (m₀ := m₀) (p := p) hΔk (by omega)
        have hfac_split := padicValNat_factorial_split (Δ := Δ) (p := p) hk hΔk
        rcases lt_or_gt_of_ne hik_ne with hi_lt | hi_gt
        · -- Subcase i < Δ: m - i = m₀ + (Δ - i)
          set u₀ := Δ - i
          have hu₀_mem : u₀ ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hmi_eq : m - i = m₀ + u₀ := by omega
          have hu₀_log : padicValNat p u₀ ≤ Nat.log p (k - 1) :=
            padicValNat_le_log (by omega) (by omega)
          have hsum_u_erase :
              ∑ u ∈ (Finset.Icc 1 Δ).erase u₀, padicValNat p u ≤
                ∑ u ∈ (Finset.Icc 1 Δ).erase u₀, padicValNat p (m₀ + u) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hu)
            exact padicValNat_le_add_of_le (by omega) (hle_m₀ u hu'.1 (by omega))
          have hsum_v :
              ∑ v ∈ Finset.Icc 1 (k - 1 - Δ), padicValNat p v ≤
                ∑ v ∈ Finset.Icc 1 (k - 1 - Δ), padicValNat p (m₀ - v) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv' := Finset.mem_Icc.mp hv
            exact padicValNat_le_sub_of_le (by omega) (hle_m₀ v hv'.1 (by omega))
          have h1 := Finset.add_sum_erase (Finset.Icc 1 Δ) (fun u => padicValNat p (m₀ + u)) hu₀_mem
          have h2 := Finset.add_sum_erase (Finset.Icc 1 Δ) (fun u => padicValNat p u) hu₀_mem
          rw [hmi_eq]
          dsimp only [m] at *
          omega
        · -- Subcase Δ < i: m - i = m₀ - (i - Δ)
          set v₀ := i - Δ
          have hv₀_mem : v₀ ∈ Finset.Icc 1 (k - 1 - Δ) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hmi_eq : m - i = m₀ - v₀ := by omega
          have hv₀_log : padicValNat p v₀ ≤ Nat.log p (k - 1) :=
            padicValNat_le_log (by omega) (by omega)
          have hsum_u :
              ∑ u ∈ Finset.Icc 1 Δ, padicValNat p u ≤
                ∑ u ∈ Finset.Icc 1 Δ, padicValNat p (m₀ + u) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu' := Finset.mem_Icc.mp hu
            exact padicValNat_le_add_of_le (by omega) (hle_m₀ u hu'.1 (by omega))
          have hsum_v_erase :
              ∑ v ∈ (Finset.Icc 1 (k - 1 - Δ)).erase v₀, padicValNat p v ≤
                ∑ v ∈ (Finset.Icc 1 (k - 1 - Δ)).erase v₀, padicValNat p (m₀ - v) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hv)
            exact padicValNat_le_sub_of_le (by omega) (hle_m₀ v hv'.1 (by omega))
          have h1 := Finset.add_sum_erase (Finset.Icc 1 (k - 1 - Δ))
            (fun v => padicValNat p (m₀ - v)) hv₀_mem
          have h2 := Finset.add_sum_erase (Finset.Icc 1 (k - 1 - Δ))
            (fun v => padicValNat p v) hv₀_mem
          rw [hmi_eq]
          dsimp only [m] at *
          omega

end Erdos1063
