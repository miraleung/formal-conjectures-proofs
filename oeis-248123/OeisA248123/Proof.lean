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

/-!
# Least $m > 0$ coprime to $n$ such that $mn \mid C(m+n)$

The sequence $a(n)$ is the least positive integer $m$ such that $\gcd(m, n) = 1$ and
$m \cdot n \mid C(m+n)$, where $C(k) = \frac{1}{k+1} \binom{2k}{k}$ is the $k$-th Catalan number.

*References:*
- [A248123](https://oeis.org/A248123)
-/

@[expose] public section

namespace OeisA248123

open Nat Set

/-- Least integer $m > 0$ such that $\gcd(m, n) = 1$ and $m \cdot n \mid C(m+n)$, where $C(k)$ is
the $k$-th Catalan number. Returns $0$ if no such $m$ exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n) }

theorem a_1 : a 1 = 1 := by
  simp only [a, catalan_eq_centralBinom_div]
  exact IsLeast.csInf_eq (by decide)

theorem a_2 : a 2 = 3 := by
  simp only [a, catalan_eq_centralBinom_div]
  exact IsLeast.csInf_eq (by decide)

theorem a_3 : a 3 = 2 := by
  simp only [a, catalan_eq_centralBinom_div]
  exact IsLeast.csInf_eq (by decide)

theorem a_4 : a 4 = 21 := by
  simp only [a, catalan_eq_centralBinom_div]
  exact IsLeast.csInf_eq (by decide)

theorem a_5 : a 5 = 9 := by
  simp only [a, catalan_eq_centralBinom_div]
  exact IsLeast.csInf_eq (by decide)

/- ### Helper lemmas for proving `conjecture` -/

private lemma exists_pow_gt_real {β : ℝ} (hβ : 1 < β) (X : ℝ) : ∃ k : ℕ, X < β ^ k := by
  have hpos : 0 < β - 1 := sub_pos.mpr hβ
  let k : ℕ := ⌈max (0 : ℝ) X / (β - 1)⌉₊ + 1
  refine ⟨k, ?_⟩
  have hk : max (0 : ℝ) X / (β - 1) < (k : ℝ) := by
    have hle : max (0 : ℝ) X / (β - 1) ≤ (⌈max (0 : ℝ) X / (β - 1)⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [k]; push_cast; linarith
  have hmul : max (0 : ℝ) X < (k : ℝ) * (β - 1) := (div_lt_iff₀ hpos).mp hk
  have hbern : 1 + (k : ℝ) * (β - 1) ≤ β ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ β - 1 by linarith) k
    simpa [add_sub_cancel] using this
  linarith [le_max_right (0 : ℝ) X]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hsub : t a ∩ s.biUnion t ⊆ t a := Finset.inter_subset_left
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb => hf a (Finset.mem_insert_self a s) b (hsub hb)
      linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)]
    have h2 : ∑ b ∈ s.biUnion t, f b ≤ ∑ x ∈ s, ∑ b ∈ t x, f b :=
      ih fun x hx b hb => hf x (Finset.mem_insert_of_mem hx) b hb
    linarith

private lemma modEq_finset_prod {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℕ} {M : ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD M]) :
    ∏ x ∈ s, f x ≡ ∏ x ∈ s, g x [MOD M] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.rfl]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma nat_prod_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) :
    ∏ a ∈ s, f a ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hcop_s.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
          (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

private lemma catalan_ne_zero (N : ℕ) : catalan N ≠ 0 := by
  have h : (N + 1) * catalan N = N.centralBinom := succ_mul_catalan_eq_centralBinom N
  intro h0
  rw [h0, mul_zero] at h
  exact (Nat.centralBinom_pos N).ne h

private lemma padicValNat_centralBinom_eq {p N b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (N + N) < b) :
    padicValNat p N.centralBinom =
      ({i ∈ Finset.Ico 1 b | p ^ i ≤ 2 * (N % p ^ i)} : Finset ℕ).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, padicValNat_choose' hb]
  congr 1
  ext i
  simp [two_mul]

private lemma prime_dvd_catalan_of_carry {p N k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcarry : p ^ k ≤ 2 * (N % p ^ k)) (hndvd : ¬ p ∣ N + 1) :
    p ∣ catalan N := by
  have : Fact p.Prime := ⟨hp⟩
  let b := max (k + 1) (Nat.log p (N + N) + 1)
  have hb : Nat.log p (N + N) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hk_mem : k ∈ ({i ∈ Finset.Ico 1 b | p ^ i ≤ 2 * (N % p ^ i)} : Finset ℕ) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hk, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)⟩, hcarry⟩
  have hval : 1 ≤ padicValNat p N.centralBinom := by
    rw [padicValNat_centralBinom_eq hp hb]
    exact Finset.card_pos.mpr ⟨k, hk_mem⟩
  have hdvd_cb : p ∣ N.centralBinom := by
    have hpow := pow_padicValNat_dvd (p := p) (n := N.centralBinom)
    have h1 : p ^ 1 ∣ N.centralBinom := (pow_dvd_pow p hval).trans hpow
    simpa using h1
  rw [← succ_mul_catalan_eq_centralBinom] at hdvd_cb
  exact (hp.dvd_mul.mp hdvd_cb).resolve_left hndvd

private lemma prime_pow_dvd_catalan_of_modEq {p e N : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hmod : N ≡ (if p = 2 then 2 ^ (e + 3) - 3 else p ^ (e + 3) - 2) [MOD p ^ (e + 3)]) :
    p ^ e ∣ catalan N := by
  have : Fact p.Prime := ⟨hp⟩
  have hcat_ne : catalan N ≠ 0 := catalan_ne_zero N
  have hcb_eq : (N + 1) * catalan N = N.centralBinom := succ_mul_catalan_eq_centralBinom N
  have hval_add : padicValNat p (N + 1) + padicValNat p (catalan N) =
      padicValNat p N.centralBinom := by
    rw [← padicValNat.mul (Nat.succ_ne_zero N) hcat_ne, hcb_eq]
  let b := max (e + 4) (Nat.log p (N + N) + 1)
  have hb : Nat.log p (N + N) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hle_b : e + 4 ≤ b := le_max_left _ _
  have hval_ge : e ≤ padicValNat p (catalan N) := by
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte] at hmod
      have hpow4 : 16 ≤ 2 ^ (e + 3) := by
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (e + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4dvd : 4 ∣ 2 ^ (e + 3) := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ (e + 3) := Nat.pow_dvd_pow 2 (by omega)
      have hN1_mod4 : (N + 1) % 4 = 2 := by
        have h1 : N + 1 ≡ 2 ^ (e + 3) - 3 + 1 [MOD 4] :=
          (hmod.of_dvd h4dvd).add_right 1
        have h2 : 2 ^ (e + 3) - 3 + 1 = 2 ^ (e + 3) - 2 := by omega
        rw [h2] at h1
        have h3 : (2 ^ (e + 3) - 2) % 4 = 2 := by
          obtain ⟨q, hq⟩ := h4dvd
          have hq1 : 1 ≤ q := by omega
          have : 2 ^ (e + 3) - 2 = 4 * (q - 1) + 2 := by omega
          rw [this]
          omega
        exact h1.trans (show 2 ^ (e + 3) - 2 ≡ 2 [MOD 4] by rw [Nat.ModEq, h3])
      have hval_N1 : padicValNat 2 (N + 1) ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h4 : 2 ^ 2 ∣ N + 1 :=
          (pow_dvd_pow 2 hgt).trans pow_padicValNat_dvd
        have : (N + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h4)
        omega
      have hcb_ge : e + 1 ≤ padicValNat 2 N.centralBinom := by
        rw [padicValNat_centralBinom_eq hp hb]
        have hsub : Finset.Ico 3 (e + 4) ⊆
            ({i ∈ Finset.Ico 1 b | 2 ^ i ≤ 2 * (N % 2 ^ i)} : Finset ℕ) := by
          intro j hj
          simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢
          refine ⟨⟨by omega, lt_of_lt_of_le hj.2 hle_b⟩, ?_⟩
          have hjdvd : 2 ^ j ∣ 2 ^ (e + 3) := Nat.pow_dvd_pow 2 (by omega)
          have h2j : 8 ≤ 2 ^ j := by
            calc (8 : ℕ) = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
          have hNj : N % 2 ^ j = 2 ^ j - 3 := by
            have h1 : N % 2 ^ j = (2 ^ (e + 3) - 3) % 2 ^ j := hmod.of_dvd hjdvd
            rw [h1]
            obtain ⟨q, hq⟩ := hjdvd
            have hq1 : 1 ≤ q := by
              by_contra hq0
              push Not at hq0
              have : q = 0 := by omega
              rw [this, mul_zero] at hq
              omega
            have hrewrite : 2 ^ (e + 3) - 3 = 2 ^ j * (q - 1) + (2 ^ j - 3) := by
              have : 2 ^ j * (q - 1) + 2 ^ j = 2 ^ j * q := by
                rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
                exact Nat.le_mul_of_pos_right _ hq1
              omega
            rw [hrewrite, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hNj]
          omega
        calc e + 1 = (Finset.Ico 3 (e + 4)).card := by simp
          _ ≤ ({i ∈ Finset.Ico 1 b | 2 ^ i ≤ 2 * (N % 2 ^ i)} : Finset ℕ).card :=
            Finset.card_le_card hsub
      omega
    · simp only [hp2, ↓reduceIte] at hmod
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hpow_ge : 9 ≤ p ^ (e + 3) := by
        calc (9 : ℕ) = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ (e + 3) := Nat.pow_le_pow_right hp.pos (by omega)
      have hpdvd : p ∣ p ^ (e + 3) := dvd_pow_self p (by omega)
      have hN1_ndvd : ¬ p ∣ N + 1 := by
        intro hd
        have h1 : (N + 1) % p = (p ^ (e + 3) - 2 + 1) % p := (hmod.of_dvd hpdvd).add_right 1
        have h0 : (N + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [h0] at h1
        have h2 : p ^ (e + 3) - 2 + 1 = p ^ (e + 3) - 1 := by omega
        rw [h2] at h1
        obtain ⟨q, hq⟩ := hpdvd
        have hq1 : 1 ≤ q := by
          by_contra hq0
          push Not at hq0
          have : q = 0 := by omega
          rw [this, mul_zero] at hq
          omega
        have hrewrite : p ^ (e + 3) - 1 = p * (q - 1) + (p - 1) := by
          have : p * (q - 1) + p = p * q := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
            exact Nat.le_mul_of_pos_right _ hq1
          omega
        rw [hrewrite, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      have hval_N1 : padicValNat p (N + 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd hN1_ndvd
      have hcb_ge : e + 2 ≤ padicValNat p N.centralBinom := by
        rw [padicValNat_centralBinom_eq hp hb]
        have hsub : Finset.Ico 2 (e + 4) ⊆
            ({i ∈ Finset.Ico 1 b | p ^ i ≤ 2 * (N % p ^ i)} : Finset ℕ) := by
          intro j hj
          simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢
          refine ⟨⟨by omega, lt_of_lt_of_le hj.2 hle_b⟩, ?_⟩
          have hjdvd : p ^ j ∣ p ^ (e + 3) := Nat.pow_dvd_pow p (by omega)
          have hpj : 9 ≤ p ^ j := by
            calc (9 : ℕ) = 3 ^ 2 := by norm_num
              _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
              _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
          have hNj : N % p ^ j = p ^ j - 2 := by
            have h1 : N % p ^ j = (p ^ (e + 3) - 2) % p ^ j := hmod.of_dvd hjdvd
            rw [h1]
            obtain ⟨q, hq⟩ := hjdvd
            have hq1 : 1 ≤ q := by
              by_contra hq0
              push Not at hq0
              have : q = 0 := by omega
              rw [this, mul_zero] at hq
              omega
            have hrewrite : p ^ (e + 3) - 2 = p ^ j * (q - 1) + (p ^ j - 2) := by
              have : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
                rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
                exact Nat.le_mul_of_pos_right _ hq1
              omega
            rw [hrewrite, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hNj]
          omega
        calc e + 2 = (Finset.Ico 2 (e + 4)).card := by simp
          _ ≤ ({i ∈ Finset.Ico 1 b | p ^ i ≤ 2 * (N % p ^ i)} : Finset ℕ).card :=
            Finset.card_le_card hsub
      omega
  exact (pow_dvd_pow p hval_ge).trans pow_padicValNat_dvd

private lemma exists_crt_for_finset (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (f g : ℕ → ℕ) :
    ∃ c : ℕ, ∀ p ∈ s, c ≡ f p [MOD p ^ g p] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp_not_mem ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    obtain ⟨c₀, hc₀⟩ := ih hs'
    let P := ∏ q ∈ s, q ^ g q
    have hcop : Nat.Coprime (p ^ g p) P := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs' q hq
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      exact ((Nat.coprime_primes hp hqp).mpr hne).pow _ _
    let cr := Nat.chineseRemainder hcop (f p) c₀
    refine ⟨cr.val, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact cr.property.1
    · exact (cr.property.2.of_dvd (Finset.dvd_prod_of_mem _ hqs)).trans (hc₀ q hqs)

private lemma exists_modulus_residue (n : ℕ) (hn : 2 ≤ n) :
    ∃ M u : ℕ, 1 ≤ M ∧ n ∣ M ∧ Nat.Coprime u M ∧
      ∀ m : ℕ, m ≡ u [MOD M] → Nat.Coprime m n ∧ n ∣ catalan (m + n) := by
  have hn0 : n ≠ 0 := by omega
  let S := n.primeFactors
  let g : ℕ → ℕ := fun p => padicValNat p n + 3
  let f : ℕ → ℕ := fun p => if p = 2 then 2 ^ g 2 - 3 else p ^ g p - 2
  let M : ℕ := ∏ p ∈ S, p ^ g p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (hS_prime p hp).pos
  have hn_eq_prod : n = ∏ p ∈ S, p ^ padicValNat p n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod] at h
    convert h.symm using 1
    refine Finset.prod_congr ?_ fun p hp => ?_
    · exact Nat.support_factorization n
    · have hp' : p.Prime := hS_prime p hp
      rw [Nat.factorization_def n hp']
  have hn_dvd_M : n ∣ M := by
    rw [hn_eq_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
      Nat.pow_dvd_pow p (Nat.le_add_right _ 3)
  obtain ⟨c, hc⟩ := exists_crt_for_finset S hS_prime f g
  let u : ℕ := c + (M - n % M)
  have hu_add : u + n ≡ c [MOD M] := by
    have hlt : n % M < M := Nat.mod_lt n hM_pos
    have h1 : u + n = c + (M * (n / M + 1)) := by
      have hdiv := Nat.div_add_mod n M
      have hmul : M * (n / M + 1) = M * (n / M) + M := by ring
      dsimp only [u]
      omega
    rw [h1, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hu_cop : Nat.Coprime u M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hp_u : p ∣ u := hpdvd.trans (Nat.gcd_dvd_left u M)
    have hp_M : p ∣ M := hpdvd.trans (Nat.gcd_dvd_right u M)
    have hpS : p ∈ S := by
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_M
      have hqp := hS_prime q hqS
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hqS
    have hp_n : p ∣ n := Nat.dvd_of_mem_primeFactors hpS
    have hp_pow_dvd : p ^ g p ∣ M := Finset.dvd_prod_of_mem _ hpS
    have hp_dvd_pow : p ∣ p ^ g p := dvd_pow_self p (by dsimp [g]; omega)
    have huc : u ≡ c [MOD p] := by
      have h1 : u + n ≡ c [MOD p] := hu_add.of_dvd hp_M
      have h2 : u + n ≡ u + 0 [MOD p] := Nat.ModEq.add_left u (Nat.modEq_zero_iff_dvd.mpr hp_n)
      exact (h2.symm.trans h1)
    have huf : u ≡ f p [MOD p] := huc.trans ((hc p hpS).of_dvd hp_dvd_pow)
    have hpf : p ∣ f p :=
      Nat.modEq_zero_iff_dvd.mp (huf.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_u))
    dsimp only [f, g] at hpf
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte] at hpf
      have h2pow : 8 ≤ 2 ^ (padicValNat 2 n + 3) := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (padicValNat 2 n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2even : 2 ∣ 2 ^ (padicValNat 2 n + 3) := dvd_pow_self 2 (by omega)
      have : 2 ∣ 3 :=
        (Nat.dvd_sub_iff_right (show 3 ≤ 2 ^ (padicValNat 2 n + 3) by omega) h2even).mp hpf
      omega
    · simp only [hp2, ↓reduceIte] at hpf
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hppow : 9 ≤ p ^ (padicValNat p n + 3) := by
        calc (9 : ℕ) = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ (padicValNat p n + 3) := Nat.pow_le_pow_right hp.pos (by omega)
      have hpdvd' : p ∣ p ^ (padicValNat p n + 3) := dvd_pow_self p (by omega)
      have : p ∣ 2 :=
        (Nat.dvd_sub_iff_right (show 2 ≤ p ^ (padicValNat p n + 3) by omega) hpdvd').mp hpf
      have := Nat.le_of_dvd (by norm_num) this
      omega
  refine ⟨M, u, hM_pos, hn_dvd_M, hu_cop, fun m hm => ?_⟩
  have hm_cop_M : Nat.Coprime m M := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hu_cop
  refine ⟨hm_cop_M.coprime_dvd_right hn_dvd_M, ?_⟩
  have hmn_c : m + n ≡ c [MOD M] := (hm.add_right n).trans hu_add
  nth_rw 1 [hn_eq_prod]
  refine nat_prod_dvd_of_coprime ?_ fun p hpS => ?_
  · intro p hp q hq hne
    exact ((Nat.coprime_primes (hS_prime p hp) (hS_prime q hq)).mpr hne).pow _ _
  · have hp : p.Prime := hS_prime p hpS
    have : Fact p.Prime := ⟨hp⟩
    have he : 1 ≤ padicValNat p n :=
      one_le_padicValNat_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpS)
    have hmod_p : m + n ≡ f p [MOD p ^ (padicValNat p n + 3)] :=
      (hmn_c.of_dvd (Finset.dvd_prod_of_mem _ hpS)).trans (hc p hpS)
    dsimp only [f, g] at hmod_p
    have hmod_p' : m + n ≡ (if p = 2 then 2 ^ (padicValNat p n + 3) - 3
        else p ^ (padicValNat p n + 3) - 2) [MOD p ^ (padicValNat p n + 3)] := by
      split_ifs at hmod_p ⊢ with hp2
      · subst hp2; exact hmod_p
      · exact hmod_p
    exact prime_pow_dvd_catalan_of_modEq hp he hmod_p'

/- ### Elementary binomial upper bound on primes in short intervals -/

private lemma choose_le_exp_div_pow {B k : ℕ} (hk : 1 ≤ k) (hkB : k ≤ B) :
    (B.choose k : ℝ) ≤ (Real.exp 1 * (B : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkB)
  let t : ℝ := (k : ℝ) / (B : ℝ)
  have ht_pos : 0 < t := div_pos hk_pos hB_pos
  have hterm : (B.choose k : ℝ) * t ^ k ≤ (t + 1) ^ B := by
    rw [add_pow]
    have hmem : k ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkB)
    have hle := Finset.single_le_sum
      (f := fun m => t ^ m * 1 ^ (B - m) * (B.choose m : ℝ))
      (fun m _ => by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have hexp : (t + 1) ^ B ≤ (Real.exp 1) ^ k := by
    calc (t + 1) ^ B ≤ (Real.exp t) ^ B :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) B
      _ = Real.exp ((B : ℝ) * t) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (k : ℝ) := by
          congr 1
          dsimp only [t]
          field_simp
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hcomb : (B.choose k : ℝ) * t ^ k ≤ (Real.exp 1) ^ k := hterm.trans hexp
  have htk_pos : 0 < t ^ k := pow_pos ht_pos k
  rw [← le_div_iff₀ htk_pos] at hcomb
  calc (B.choose k : ℝ) ≤ (Real.exp 1) ^ k / t ^ k := hcomb
    _ = (Real.exp 1 / t) ^ k := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (B : ℝ) / (k : ℝ)) ^ k := by
        congr 1
        dsimp only [t]
        field_simp

private lemma sum_log_primes_Ioc_le {A B : ℕ} (hAB : A < B) (hkA : B - A < A) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) ≤
      ((B - A : ℕ) : ℝ) * Real.log (Real.exp 1 * (B : ℝ) / ((B - A : ℕ) : ℝ)) := by
  let k := B - A
  have hk1 : 1 ≤ k := by omega
  have hkB : k ≤ B := Nat.sub_le B A
  let P := (Finset.Ioc A B).filter Nat.Prime
  have hdvd : ∏ p ∈ P, p ∣ B.choose k := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) fun p hp => ?_
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hAp, hpB⟩, hp_prime⟩ := hp
    have hmul : B.choose k * k.factorial * A.factorial = B.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hkB
      have hsub : B - k = A := by omega
      rwa [hsub] at h
    have hp_B : p ∣ B.factorial := hp_prime.dvd_factorial.mpr hpB
    have hp_nA : ¬ p ∣ A.factorial := fun h => by
      have := hp_prime.dvd_factorial.mp h; omega
    have hp_nk : ¬ p ∣ k.factorial := fun h => by
      have := hp_prime.dvd_factorial.mp h; omega
    rw [← hmul] at hp_B
    have h1 := (hp_prime.dvd_mul.mp hp_B).resolve_right hp_nA
    exact (hp_prime.dvd_mul.mp h1).resolve_right hp_nk
  have hchoose_pos : 0 < B.choose k := Nat.choose_pos hkB
  have hprod_le : (∏ p ∈ P, (p : ℝ)) ≤ (B.choose k : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hchoose_pos hdvd
  have hprod_pos : 0 < ∏ p ∈ P, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hbound := choose_le_exp_div_pow hk1 hkB
  have hlog : Real.log (∏ p ∈ P, (p : ℝ)) ≤
      Real.log ((Real.exp 1 * (B : ℝ) / (k : ℝ)) ^ k) :=
    Real.log_le_log hprod_pos (hprod_le.trans hbound)
  rw [Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos).ne'),
    Real.log_pow] at hlog
  exact hlog

private lemma interval_prime_LSeries_le {η β : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hβ : β = 1 + η) {r : ℕ} (hr : 4 / η ≤ β ^ r) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ (1 + s) ≤
      4 * η * Real.log (2 * Real.exp 1 / η) * β ^ (-(r : ℝ) * s) := by
  have hβ_gt1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβr_pos : 0 < β ^ r := pow_pos hβ_pos r
  have hβr_ge8 : 8 ≤ β ^ r := by
    have : (8 : ℝ) ≤ 4 / η := by
      rw [le_div_iff₀ hη₀]; linarith
    linarith
  have hηβr_ge4 : 4 ≤ η * β ^ r := by
    rwa [div_le_iff₀ hη₀, mul_comm] at hr
  let A := ⌊β ^ r⌋₊
  let B := ⌊β ^ (r + 1)⌋₊
  have hA_le : (A : ℝ) ≤ β ^ r := Nat.floor_le hβr_pos.le
  have hA_gt : β ^ r - 1 < (A : ℝ) := Nat.sub_one_lt_floor (β ^ r)
  have hA_ge : (3 / 4 : ℝ) * β ^ r ≤ (A : ℝ) := by linarith
  have hB_le : (B : ℝ) ≤ β ^ (r + 1) := Nat.floor_le (pow_pos hβ_pos _).le
  have hB_gt : β ^ (r + 1) - 1 < (B : ℝ) := Nat.sub_one_lt_floor (β ^ (r + 1))
  have hβr1 : β ^ (r + 1) = β ^ r + η * β ^ r := by
    rw [pow_succ, hβ]; ring
  have hAB_real : (A : ℝ) + 3 ≤ (B : ℝ) := by linarith
  have hAB : A < B := by exact_mod_cast (by linarith : (A : ℝ) < (B : ℝ))
  have hk_cast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub hAB.le
  have hk_ge : (3 / 4 : ℝ) * η * β ^ r ≤ ((B - A : ℕ) : ℝ) := by rw [hk_cast]; linarith
  have hk_le : ((B - A : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * η * β ^ r := by rw [hk_cast]; linarith
  have hkA : B - A < A := by
    have : ((B - A : ℕ) : ℝ) < (A : ℝ) := by
      have : (5 / 4 : ℝ) * η * β ^ r ≤ (5 / 8 : ℝ) * β ^ r := by nlinarith
      linarith
    exact_mod_cast this
  have hB_le_32 : (B : ℝ) ≤ (3 / 2 : ℝ) * β ^ r := by nlinarith
  have hlog_arg : Real.exp 1 * (B : ℝ) / ((B - A : ℕ) : ℝ) ≤ 2 * Real.exp 1 / η := by
    have hk_pos : (0 : ℝ) < ((B - A : ℕ) : ℝ) := by nlinarith
    rw [div_le_div_iff₀ hk_pos hη₀]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hBη : (B : ℝ) * η ≤ 2 * ((B - A : ℕ) : ℝ) := by nlinarith
    nlinarith
  have hlog_arg_pos : 0 < Real.exp 1 * (B : ℝ) / ((B - A : ℕ) : ℝ) := by
    have hk_pos : (0 : ℝ) < ((B - A : ℕ) : ℝ) := by nlinarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
    positivity
  have hlog_pos : 0 < Real.log (2 * Real.exp 1 / η) := by
    apply Real.log_pos
    have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [one_lt_div hη₀]; linarith
  have hsum_log : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) ≤
      (5 / 4 : ℝ) * η * β ^ r * Real.log (2 * Real.exp 1 / η) := by
    calc ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ((B - A : ℕ) : ℝ) * Real.log (Real.exp 1 * (B : ℝ) / ((B - A : ℕ) : ℝ)) :=
          sum_log_primes_Ioc_le hAB hkA
      _ ≤ ((B - A : ℕ) : ℝ) * Real.log (2 * Real.exp 1 / η) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hlog_arg_pos hlog_arg) (Nat.cast_nonneg _)
      _ ≤ (5 / 4 : ℝ) * η * β ^ r * Real.log (2 * Real.exp 1 / η) :=
          mul_le_mul_of_nonneg_right hk_le hlog_pos.le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hstep1 : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ^ (1 + s) ≤
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ)) / (A : ℝ) ^ (1 + s) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_ge : (A : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.1.1.le
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hp.2.one_lt.le)
    exact div_le_div_of_nonneg_left hlogp (Real.rpow_pos_of_pos hA_pos _)
      (Real.rpow_le_rpow hA_pos.le hp_ge (by linarith))
  have hA_pow : (9 / 16 : ℝ) * (β ^ r * β ^ ((r : ℝ) * s)) ≤ (A : ℝ) ^ (1 + s) := by
    have h1 : ((3 / 4 : ℝ) * β ^ r) ^ (1 + s) ≤ (A : ℝ) ^ (1 + s) :=
      Real.rpow_le_rpow (by positivity) hA_ge (by linarith)
    rw [Real.mul_rpow (by norm_num) hβr_pos.le] at h1
    have h34 : (9 / 16 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 + s) := by
      have h2 : (3 / 4 : ℝ) ^ (2 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 + s) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      norm_num at h2
      exact h2
    have hβrs : (β ^ r) ^ (1 + s) = β ^ r * β ^ ((r : ℝ) * s) := by
      rw [Real.rpow_add hβr_pos, Real.rpow_one, ← Real.rpow_natCast β r,
        ← Real.rpow_mul hβ_pos.le]
    rw [hβrs] at h1
    have hpos_prod : 0 < β ^ r * β ^ ((r : ℝ) * s) :=
      mul_pos hβr_pos (Real.rpow_pos_of_pos hβ_pos ((r : ℝ) * s))
    nlinarith
  have hdenom_pos : 0 < (9 / 16 : ℝ) * (β ^ r * β ^ ((r : ℝ) * s)) := by
    have := Real.rpow_pos_of_pos hβ_pos ((r : ℝ) * s)
    positivity
  calc ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (1 + s)
      ≤ (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ)) / (A : ℝ) ^ (1 + s) := hstep1
    _ ≤ ((5 / 4 : ℝ) * η * β ^ r * Real.log (2 * Real.exp 1 / η)) /
          ((9 / 16 : ℝ) * (β ^ r * β ^ ((r : ℝ) * s))) := by
        refine div_le_div₀ (by positivity) hsum_log hdenom_pos hA_pow
    _ = (20 / 9 : ℝ) * η * Real.log (2 * Real.exp 1 / η) * β ^ (-(r : ℝ) * s) := by
        rw [neg_mul, Real.rpow_neg hβ_pos.le]
        field_simp [hβr_pos.ne', (Real.rpow_pos_of_pos hβ_pos ((r : ℝ) * s)).ne']
        ring
    _ ≤ 4 * η * Real.log (2 * Real.exp 1 / η) * β ^ (-(r : ℝ) * s) := by
        have hpos_term : 0 < η * Real.log (2 * Real.exp 1 / η) * β ^ (-(r : ℝ) * s) := by
          positivity
        linarith

/- ### Finding a close pair of prime-rich intervals in an arithmetic progression -/

private lemma block_card_le_two {R : ℕ} {good : ℕ → Prop} [DecidablePred good]
    (hsep : ∀ r₁ r₂, good r₁ → good r₂ → r₁ + 2 ≤ r₂ → r₁ + 2 * R < r₂) (j : ℕ) :
    ((Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good).card ≤ 2 := by
  have hstep : 2 * R * (j + 1) = 2 * R * j + 2 * R := by ring
  let B := (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good
  have heven : (B.filter (fun r => r % 2 = 0)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : a + 2 ≤ b := by omega
      have := hsep a b ha.1.2 hb.1.2 h2
      omega
    · have h2 : b + 2 ≤ a := by omega
      have := hsep b a hb.1.2 ha.1.2 h2
      omega
  have hodd : (B.filter (fun r => ¬ r % 2 = 0)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : a + 2 ≤ b := by omega
      have := hsep a b ha.1.2 hb.1.2 h2
      omega
    · have h2 : b + 2 ≤ a := by omega
      have := hsep b a hb.1.2 ha.1.2 h2
      omega
  have hsplit : (B.filter (fun r => r % 2 = 0)).card +
      (B.filter (fun r => ¬ r % 2 = 0)).card = B.card :=
    Finset.card_filter_add_card_filter_not (fun r => r % 2 = 0)
  change B.card ≤ 2
  omega

private lemma bad_intervals_sum_le {M u K_need r₀ R J : ℕ} {β x : ℝ}
    (hβ_gt1 : 1 < β) (hx1 : 1 ≤ x) {good : ℕ → Prop} [DecidablePred good]
    (hbad_card : ∀ r, r₀ ≤ r → ¬ good r →
      ((Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M])).card ≤
        K_need) :
    ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter (fun r => ¬ good r),
      ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
        Real.log (p : ℝ) / (p : ℝ) ^ x ≤
      (K_need : ℝ) * 2 / (1 - β ^ (-(1 / 2 : ℝ))) := by
  have hβ_pos : 0 < β := by linarith
  let q_bad : ℝ := β ^ (-(1 / 2 : ℝ))
  have hq_bad_pos : 0 < q_bad := Real.rpow_pos_of_pos hβ_pos _
  have hq_bad_lt1 : q_bad < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hβ_gt1 (by norm_num)
  have hterm_bad : ∀ r ∈ (Finset.Ico r₀ (2 * R * J)).filter (fun r => ¬ good r),
      ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
        Real.log (p : ℝ) / (p : ℝ) ^ x ≤ (K_need : ℝ) * 2 * q_bad ^ r := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    have hcard_lt := hbad_card r hr.1.1 hr.2
    have heach : ∀ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter
        (fun p => p.Prime ∧ p ≡ u [MOD M]),
        Real.log (p : ℝ) / (p : ℝ) ^ x ≤ 2 * q_bad ^ r := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.1.pos
      have hp_gt : β ^ r < (p : ℝ) := (Nat.floor_lt (pow_nonneg hβ_pos.le r)).mp hp.1.1
      have h1 : Real.log (p : ℝ) / (p : ℝ) ^ x ≤ Real.log (p : ℝ) / (p : ℝ) := by
        refine div_le_div_of_nonneg_left
          (Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.one_lt.le)) hp_pos ?_
        conv_lhs => rw [← Real.rpow_one (p : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.2.1.pos) hx1
      have h2 : Real.log (p : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        have := Real.log_le_rpow_div hp_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have h3 : Real.log (p : ℝ) / (p : ℝ) ≤ 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc Real.log (p : ℝ) / (p : ℝ)
            ≤ (2 * (p : ℝ) ^ (1 / 2 : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right h2 hp_pos.le
          _ = 2 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one, mul_div_assoc]
          _ = 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_sub hp_pos]
              norm_num
      have h4 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ q_bad ^ r := by
        calc (p : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (β ^ r) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos hβ_pos r) hp_gt.le (by norm_num)
          _ = q_bad ^ r := by
              dsimp only [q_bad]
              rw [← Real.rpow_natCast β r, ← Real.rpow_mul hβ_pos.le,
                ← Real.rpow_natCast (β ^ (-(1 / 2 : ℝ))) r, ← Real.rpow_mul hβ_pos.le,
                mul_comm]
      linarith
    calc ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
          Real.log (p : ℝ) / (p : ℝ) ^ x
        ≤ ∑ _p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
            (2 * q_bad ^ r) := Finset.sum_le_sum heach
      _ = (((Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter
            (fun p => p.Prime ∧ p ≡ u [MOD M])).card : ℝ) * (2 * q_bad ^ r) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_need : ℝ) * (2 * q_bad ^ r) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_lt) (by positivity)
      _ = (K_need : ℝ) * 2 * q_bad ^ r := by ring
  calc ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter (fun r => ¬ good r),
        ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
          Real.log (p : ℝ) / (p : ℝ) ^ x
      ≤ ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter (fun r => ¬ good r),
          ((K_need : ℝ) * 2 * q_bad ^ r) := Finset.sum_le_sum hterm_bad
    _ ≤ ∑ r ∈ Finset.range (2 * R * J), ((K_need : ℝ) * 2 * q_bad ^ r) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by positivity
        intro r hr
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
    _ = (K_need : ℝ) * 2 * ∑ r ∈ Finset.range (2 * R * J), q_bad ^ r := by
        rw [← Finset.mul_sum]
    _ ≤ (K_need : ℝ) * 2 * (1 - q_bad)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq hq_bad_lt1.ne]
        have h1mq : 0 < 1 - q_bad := sub_pos.mpr hq_bad_lt1
        rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div, div_le_div_iff_of_pos_right h1mq]
        have : 0 ≤ q_bad ^ (2 * R * J) := pow_nonneg hq_bad_pos.le _
        linarith
    _ = (K_need : ℝ) * 2 / (1 - q_bad) := by rw [div_eq_mul_inv]

private lemma good_intervals_sum_le {M u d r₀ R J : ℕ} {η β s : ℝ}
    (hd_pos : 0 < d) (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) (hβ : β = 1 + η)
    (hr₀ : 4 / η ≤ β ^ r₀)
    (hR_ge : 32 * (d : ℝ) * Real.log (2 * Real.exp 1 / η) ≤ (R : ℝ)) (hR_pos : 0 < R)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hs_R : 2 * (R : ℝ) * s * Real.log β ≤ 1)
    {good : ℕ → Prop} [DecidablePred good]
    (hblock_card : ∀ j : ℕ, ((Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good).card ≤ 2) :
    ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good,
      ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
        Real.log (p : ℝ) / (p : ℝ) ^ (1 + s) ≤
      (2 * (d : ℝ))⁻¹ / s := by
  have hβ_gt1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlog_pos : 0 < Real.log (2 * Real.exp 1 / η) := by
    apply Real.log_pos
    have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [one_lt_div hη₀]; linarith
  have hlogβ_ge : η / 2 ≤ Real.log β := by
    have h1 : 1 - β⁻¹ ≤ Real.log β := Real.one_sub_inv_le_log_of_pos hβ_pos
    have h2 : η / 2 ≤ 1 - β⁻¹ := by
      rw [hβ, le_sub_iff_add_le, inv_eq_one_div]
      have hpos : 0 < 1 + η := by linarith
      rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
      nlinarith
    linarith
  have hlogβ_pos : 0 < Real.log β := by linarith
  let C_int : ℝ := 4 * η * Real.log (2 * Real.exp 1 / η)
  have hC_int_nn : 0 ≤ C_int := by positivity
  have hgood_step1 : ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good,
      ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
        Real.log (p : ℝ) / (p : ℝ) ^ (1 + s) ≤
      C_int * ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good, β ^ (-(r : ℝ) * s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_ge : r₀ ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
    have hβr : 4 / η ≤ β ^ r := hr₀.trans (pow_le_pow_right₀ hβ_gt1.le hr_ge)
    calc ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
          Real.log (p : ℝ) / (p : ℝ) ^ (1 + s)
        ≤ ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter Nat.Prime,
            Real.log (p : ℝ) / (p : ℝ) ^ (1 + s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
          · intro p hp
            simp only [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2.1⟩
          · have hpp := (Finset.mem_filter.mp hp).2
            exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_lt.le))
              (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      _ ≤ C_int * β ^ (-(r : ℝ) * s) :=
          interval_prime_LSeries_le hη₀ hη₁ hβ hβr hs₀ hs₁
  let q_blk : ℝ := β ^ (-(2 * (R : ℝ) * s))
  have hq_blk_pos : 0 < q_blk := Real.rpow_pos_of_pos hβ_pos _
  have hq_blk_lt1 : q_blk < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hβ_gt1 (neg_lt_zero.mpr (by positivity))
  have hblocks : ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good, β ^ (-(r : ℝ) * s) ≤
      ∑ j ∈ Finset.range J, 2 * q_blk ^ j := by
    have hsub : (Finset.Ico r₀ (2 * R * J)).filter good ⊆
        (Finset.range J).biUnion (fun j =>
          (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr
      let j := r / (2 * R)
      have hjJ : j < J := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * R)).mpr (by linarith)
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have h1 : 2 * R * j ≤ r := Nat.mul_div_le r (2 * R)
      have h2 : r < 2 * R * (j + 1) := by
        have := Nat.lt_mul_div_succ r (by omega : 0 < 2 * R)
        dsimp only [j]
        linarith
      exact ⟨⟨h1, h2⟩, hr.2⟩
    calc ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good, β ^ (-(r : ℝ) * s)
        ≤ ∑ r ∈ (Finset.range J).biUnion (fun j =>
            (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good),
            β ^ (-(r : ℝ) * s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
            Real.rpow_nonneg hβ_pos.le _
      _ ≤ ∑ j ∈ Finset.range J,
            ∑ r ∈ (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good,
              β ^ (-(r : ℝ) * s) :=
          sum_biUnion_le_of_nonneg fun _ _ _ _ => Real.rpow_nonneg hβ_pos.le _
      _ ≤ ∑ j ∈ Finset.range J, 2 * q_blk ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have heach : ∀ r ∈ (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good,
              β ^ (-(r : ℝ) * s) ≤ q_blk ^ j := by
            intro r hr
            have hrj : (2 * R * j : ℝ) ≤ (r : ℝ) := by
              exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
            calc β ^ (-(r : ℝ) * s)
                ≤ β ^ (-(2 * R * j : ℝ) * s) :=
                  Real.rpow_le_rpow_of_exponent_le hβ_gt1.le (by nlinarith)
              _ = q_blk ^ j := by
                  dsimp only [q_blk]
                  rw [← Real.rpow_natCast (β ^ (-(2 * (R : ℝ) * s))) j,
                    ← Real.rpow_mul hβ_pos.le]
                  congr 1; ring
          calc ∑ r ∈ (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good,
                β ^ (-(r : ℝ) * s)
              ≤ ∑ _r ∈ (Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good,
                  q_blk ^ j := Finset.sum_le_sum heach
            _ = (((Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good).card : ℝ) *
                  q_blk ^ j := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * q_blk ^ j :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hblock_card j) (by positivity)
  have hgeom : ∑ j ∈ Finset.range J, 2 * q_blk ^ j ≤ 2 / (1 - q_blk) := by
    rw [← Finset.mul_sum, geom_sum_eq hq_blk_lt1.ne]
    have h1mq : 0 < 1 - q_blk := sub_pos.mpr hq_blk_lt1
    rw [← neg_div_neg_eq (q_blk ^ J - 1) (q_blk - 1), neg_sub, neg_sub, ← mul_div_assoc,
      div_le_div_iff_of_pos_right h1mq]
    have : 0 ≤ q_blk ^ J := pow_nonneg hq_blk_pos.le J
    linarith
  have h1mq_ge : (R : ℝ) * s * Real.log β ≤ 1 - q_blk := by
    let y : ℝ := 2 * (R : ℝ) * s * Real.log β
    have hy₀ : 0 < y := by positivity
    have hq_eq : q_blk = Real.exp (-y) := by
      dsimp only [q_blk, y]
      rw [Real.rpow_def_of_pos hβ_pos]
      congr 1; ring
    rw [hq_eq]
    have hexp_ge : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hexp_neg : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) hexp_ge
    have hfrac : y / 2 ≤ 1 - 1 / (1 + y) := by
      have hpos : 0 < 1 + y := by linarith
      have hy1 : y ≤ 1 := hs_R
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
      nlinarith
    dsimp only [y] at hfrac
    linarith
  have hstep2 : 2 / (1 - q_blk) ≤ 4 / ((R : ℝ) * s * η) := by
    have hpos1 : 0 < (R : ℝ) * s * (η / 2) := by positivity
    have hle : (R : ℝ) * s * (η / 2) ≤ 1 - q_blk := by nlinarith
    calc 2 / (1 - q_blk) ≤ 2 / ((R : ℝ) * s * (η / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hpos1 hle
      _ = 4 / ((R : ℝ) * s * η) := by field_simp; ring
  calc ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good,
        ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
          Real.log (p : ℝ) / (p : ℝ) ^ (1 + s)
      ≤ C_int * (2 / (1 - q_blk)) :=
        hgood_step1.trans (mul_le_mul_of_nonneg_left (hblocks.trans hgeom) hC_int_nn)
    _ ≤ C_int * (4 / ((R : ℝ) * s * η)) :=
        mul_le_mul_of_nonneg_left hstep2 hC_int_nn
    _ = (16 * Real.log (2 * Real.exp 1 / η) / (R : ℝ)) / s := by
        dsimp only [C_int]
        field_simp [hη₀.ne', hs₀.ne', (Nat.cast_pos.mpr hR_pos).ne']
        ring
    _ ≤ (2 * (d : ℝ))⁻¹ / s := by
        refine div_le_div_of_nonneg_right ?_ hs₀.le
        rw [div_le_iff₀ (Nat.cast_pos.mpr hR_pos), inv_mul_eq_div,
          le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        linarith

private lemma exists_close_prime_rich_intervals {M u K_need r₀ R : ℕ} {η β : ℝ}
    (hM : 1 ≤ M) (hu : Nat.Coprime u M)
    (hη : η = 1 / ((10000 * (M.totient : ℝ) ^ 2) ^ 2))
    (hβ : β = 1 + η)
    (hR : R = ⌈32 * (M.totient : ℝ) * Real.log (2 * Real.exp 1 / η)⌉₊)
    (hr₀ : 4 / η ≤ β ^ r₀) :
    ∃ r₁ r₂ : ℕ,
      r₀ ≤ r₁ ∧ r₁ + 2 ≤ r₂ ∧ r₂ ≤ r₁ + 2 * R ∧
      K_need ≤ ((Finset.Ioc ⌊β ^ r₁⌋₊ ⌊β ^ (r₁ + 1)⌋₊).filter
        (fun p => p.Prime ∧ p ≡ u [MOD M])).card ∧
      K_need ≤ ((Finset.Ioc ⌊β ^ r₂⌋₊ ⌊β ^ (r₂ + 1)⌋₊).filter
        (fun p => p.Prime ∧ p ≡ u [MOD M])).card := by
  let d := M.totient
  have hd_pos : 0 < d := Nat.totient_pos.mpr hM
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
  have hη₀ : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 2 := by
    rw [hη, div_le_iff₀ (by positivity)]
    have h1 : (10000 : ℝ) ≤ 10000 * (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hβ_gt1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlog_pos : 0 < Real.log (2 * Real.exp 1 / η) := by
    apply Real.log_pos
    have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [one_lt_div hη₀]; linarith
  have hR_ge : 32 * (d : ℝ) * Real.log (2 * Real.exp 1 / η) ≤ (R : ℝ) := by
    rw [hR]; exact Nat.le_ceil _
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge
    exact_mod_cast this
  let good : ℕ → Prop := fun r =>
    r₀ ≤ r ∧
    K_need ≤ ((Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter
      (fun p => p.Prime ∧ p ≡ u [MOD M])).card
  by_contra hnone
  push Not at hnone
  have hsep : ∀ r₁ r₂, good r₁ → good r₂ → r₁ + 2 ≤ r₂ → r₁ + 2 * R < r₂ := by
    intro r₁ r₂ h1 h2 h12
    by_contra hle
    push Not at hle
    exact (hnone r₁ r₂ h1.1 h12 hle h1.2).not_ge h2.2
  have hblock_card : ∀ j : ℕ,
      ((Finset.Ico (2 * R * j) (2 * R * (j + 1))).filter good).card ≤ 2 :=
    block_card_le_two hsep
  have : NeZero M := ⟨by omega⟩
  let a : ZMod M := (u : ZMod M)
  have ha : IsUnit a := by
    have : IsCoprime (u : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hu
    simpa [a] using (ZMod.coe_int_isUnit_iff_isCoprime (u : ℤ) M).mpr this.symm
  obtain ⟨C₁, hC₁⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have hnp_summ := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ,
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let C_init : ℝ := ∑ n ∈ Finset.range (⌊β ^ r₀⌋₊ + 1), Real.log (n : ℝ) / (n : ℝ)
  let C_bad : ℝ := (K_need : ℝ) * 2 / (1 - β ^ (-(1 / 2 : ℝ)))
  let C_tot : ℝ := C₁ + C_np + C_init + C_bad
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ_gt1
  let s : ℝ := min 1 (min (1 / (2 * (R : ℝ) * Real.log β)) (1 / (4 * (d : ℝ) * (|C_tot| + 1))))
  have hs₀ : 0 < s := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hs_R : 2 * (R : ℝ) * s * Real.log β ≤ 1 := by
    have h1 : s ≤ 1 / (2 * (R : ℝ) * Real.log β) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < 2 * (R : ℝ) * Real.log β := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hs_C : s ≤ 1 / (4 * (d : ℝ) * (|C_tot| + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let x : ℝ := 1 + s
  have hx_mem : x ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith⟩
  have hlower : (d : ℝ)⁻¹ / s - C₁ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x := by
    have h := hC₁ hx_mem
    have hxs : x - 1 = s := by dsimp [x]; ring
    rwa [hxs] at h
  have hsumm_x : Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
        by exact_mod_cast hx_mem.1
  have hpartial : ∀ N_cut : ℕ,
      ∑ n ∈ Finset.range N_cut,
          ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
        C_np + C_init + C_bad + (2 * (d : ℝ))⁻¹ / s := by
    intro N_cut
    have hsplit : ∑ n ∈ Finset.range N_cut,
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x =
        (∑ n ∈ Finset.range N_cut,
          (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x) +
        (∑ n ∈ Finset.range N_cut,
          (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) /
            (n : ℝ) ^ x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    have hpart_np : ∑ n ∈ Finset.range N_cut,
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x ≤
        C_np := by
      calc ∑ n ∈ Finset.range N_cut,
            (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x
          ≤ ∑ n ∈ Finset.range N_cut,
              (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
                (n : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rcases n.eq_zero_or_pos with rfl | hn
            · simp
            · have hnum : 0 ≤
                  (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) := by
                split_ifs
                · exact le_rfl
                · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
              refine div_le_div_of_nonneg_left hnum (Nat.cast_pos.mpr hn) ?_
              conv_lhs => rw [← Real.rpow_one (n : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hx_mem.1.le
        _ ≤ C_np := hnp_summ.sum_le_tsum (Finset.range N_cut) fun n _ => by
            split_ifs
            · simp
            · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
                (Nat.cast_nonneg n)
    let P_all := (Finset.range N_cut).filter (fun p => p.Prime ∧ p ≡ u [MOD M])
    have hprime_eq : ∑ n ∈ Finset.range N_cut,
        (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x =
        ∑ p ∈ P_all, Real.log (p : ℝ) / (p : ℝ) ^ x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hnp : n.Prime
      · simp only [hnp, ↓reduceIte, true_and]
        by_cases hmod : n ≡ u [MOD M]
        · have hzm : (n : ZMod M) = a := by
            dsimp only [a]
            exact (ZMod.natCast_eq_natCast_iff n u M).mpr hmod
          simp [hmod, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem, hzm,
            ArithmeticFunction.vonMangoldt_apply_prime hnp]
        · have hzm : (n : ZMod M) ≠ a := by
            dsimp only [a]
            exact fun h => hmod ((ZMod.natCast_eq_natCast_iff n u M).mp h)
          simp [hmod, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem, hzm]
      · simp [hnp]
    rw [hprime_eq]
    let P_lo := P_all.filter (fun p => p ≤ ⌊β ^ r₀⌋₊)
    let P_hi := P_all.filter (fun p => ⌊β ^ r₀⌋₊ < p)
    have hP_split : ∑ p ∈ P_all, Real.log (p : ℝ) / (p : ℝ) ^ x =
        (∑ p ∈ P_lo, Real.log (p : ℝ) / (p : ℝ) ^ x) +
        (∑ p ∈ P_hi, Real.log (p : ℝ) / (p : ℝ) ^ x) := by
      rw [← Finset.sum_filter_add_sum_filter_not P_all (fun p => p ≤ ⌊β ^ r₀⌋₊)]
      congr 2; ext p; simp [P_hi]
    rw [hP_split]
    have hpart_init : ∑ p ∈ P_lo, Real.log (p : ℝ) / (p : ℝ) ^ x ≤ C_init := by
      calc ∑ p ∈ P_lo, Real.log (p : ℝ) / (p : ℝ) ^ x
          ≤ ∑ p ∈ P_lo, Real.log (p : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
            have hlogp : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_lt.le)
            refine div_le_div_of_nonneg_left hlogp (Nat.cast_pos.mpr hp_prime.pos) ?_
            conv_lhs => rw [← Real.rpow_one (p : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp_prime.pos) hx_mem.1.le
        _ ≤ ∑ n ∈ Finset.range (⌊β ^ r₀⌋₊ + 1), Real.log (n : ℝ) / (n : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
            · intro p hp
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
            · rcases n.eq_zero_or_pos with rfl | hn
              · simp
              · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Nat.cast_nonneg n)
    obtain ⟨K_top, hK_top⟩ := exists_pow_gt_real hβ_gt1 (max (N_cut + 1 : ℝ) (β ^ r₀ + 1))
    let J : ℕ := K_top + r₀ + 1
    have hJ_bound : (N_cut : ℝ) ≤ β ^ (2 * R * J) := by
      have hle : K_top ≤ 2 * R * J := by
        have h2R : 1 ≤ 2 * R := by omega
        calc K_top ≤ J := by omega
          _ = 1 * J := (one_mul J).symm
          _ ≤ (2 * R) * J := Nat.mul_le_mul_right J h2R
      calc (N_cut : ℝ) ≤ max (N_cut + 1 : ℝ) (β ^ r₀ + 1) := by
            linarith [le_max_left (N_cut + 1 : ℝ) (β ^ r₀ + 1)]
        _ ≤ β ^ K_top := hK_top.le
        _ ≤ β ^ (2 * R * J) := pow_le_pow_right₀ hβ_gt1.le hle
    have hP_hi_sub : P_hi ⊆ (Finset.Ico r₀ (2 * R * J)).biUnion (fun r =>
        (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M])) := by
      intro p hp
      simp only [P_hi, P_all, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpN, hpp, hpmod⟩, hplo⟩ := hp
      have hp_gt : β ^ r₀ < (p : ℝ) := (Nat.floor_lt (pow_nonneg hβ_pos.le r₀)).mp hplo
      have hp_le_top : (p : ℝ) ≤ β ^ (2 * R * J) :=
        (Nat.cast_le.mpr hpN.le).trans hJ_bound
      have hex : ∃ r, r₀ ≤ r ∧ r < 2 * R * J ∧ β ^ r < (p : ℝ) ∧ (p : ℝ) ≤ β ^ (r + 1) := by
        have hex_ge : ∃ t, (p : ℝ) ≤ β ^ t := ⟨2 * R * J, hp_le_top⟩
        let t := Nat.find hex_ge
        have ht_le : (p : ℝ) ≤ β ^ t := Nat.find_spec hex_ge
        have ht_le_top : t ≤ 2 * R * J := Nat.find_min' hex_ge hp_le_top
        have ht_gt_r0 : r₀ < t := by
          by_contra hle
          push Not at hle
          have := pow_le_pow_right₀ hβ_gt1.le hle
          linarith
        refine ⟨t - 1, by omega, by omega, ?_, ?_⟩
        · have hlt : t - 1 < t := by omega
          by_contra hnot
          push Not at hnot
          exact Nat.find_min hex_ge hlt hnot
        · have : t - 1 + 1 = t := by omega
          rwa [this]
      obtain ⟨r, hr_lo, hr_hi, hpr_lo, hpr_hi⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr_lo, hr_hi⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨(Nat.floor_lt (pow_nonneg hβ_pos.le r)).mpr hpr_lo,
        (Nat.le_floor_iff (pow_nonneg hβ_pos.le (r + 1))).mpr hpr_hi⟩, hpp, hpmod⟩
    have hhi_le_biUnion : ∑ p ∈ P_hi, Real.log (p : ℝ) / (p : ℝ) ^ x ≤
        ∑ r ∈ Finset.Ico r₀ (2 * R * J),
          ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
            Real.log (p : ℝ) / (p : ℝ) ^ x := by
      calc ∑ p ∈ P_hi, Real.log (p : ℝ) / (p : ℝ) ^ x
          ≤ ∑ p ∈ (Finset.Ico r₀ (2 * R * J)).biUnion (fun r =>
              (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M])),
              Real.log (p : ℝ) / (p : ℝ) ^ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_hi_sub fun p hp _ => by
              obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
              have hpp : p.Prime := (Finset.mem_filter.mp hpr).2.1
              exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_lt.le))
                (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        _ ≤ _ := sum_biUnion_le_of_nonneg fun r _ p hp => by
              have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
              exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hpp.one_lt.le))
                (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    have hsplit_rg : ∑ r ∈ Finset.Ico r₀ (2 * R * J),
          ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
            Real.log (p : ℝ) / (p : ℝ) ^ x =
        (∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter (fun r => ¬ good r),
          ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
            Real.log (p : ℝ) / (p : ℝ) ^ x) +
        (∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good,
          ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
            Real.log (p : ℝ) / (p : ℝ) ^ x) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not _ good _).symm
    have hbad_le : ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter (fun r => ¬ good r),
        ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
          Real.log (p : ℝ) / (p : ℝ) ^ x ≤ C_bad := by
      refine bad_intervals_sum_le hβ_gt1 hx_mem.1.le fun r hr₀r hng => ?_
      by_contra hge
      push Not at hge
      exact hng ⟨hr₀r, hge.le⟩
    have hgood_le : ∑ r ∈ (Finset.Ico r₀ (2 * R * J)).filter good,
        ∑ p ∈ (Finset.Ioc ⌊β ^ r⌋₊ ⌊β ^ (r + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M]),
          Real.log (p : ℝ) / (p : ℝ) ^ x ≤ (2 * (d : ℝ))⁻¹ / s :=
      good_intervals_sum_le hd_pos hη₀ hη₁ hβ hr₀ hR_ge hR_pos hs₀ hs₁ hs_R hblock_card
    linarith [hpart_np, hpart_init, hhi_le_biUnion, hsplit_rg, hbad_le, hgood_le]
  have hupper : ∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
      C_np + C_init + C_bad + (2 * (d : ℝ))⁻¹ / s :=
    le_of_tendsto hsumm_x.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)
  have hdiff : (2 * (d : ℝ))⁻¹ / s ≤ C_tot := by
    have h1 : (d : ℝ)⁻¹ / s - (2 * (d : ℝ))⁻¹ / s = (2 * (d : ℝ))⁻¹ / s := by
      field_simp [hs₀.ne', (Nat.cast_pos.mpr hd_pos).ne']
      ring
    dsimp only [C_tot]
    linarith
  have hstrict : C_tot < (2 * (d : ℝ))⁻¹ / s := by
    have hpos_C : 0 < |C_tot| + 1 := by positivity
    have h1 : 2 * (|C_tot| + 1) ≤ (2 * (d : ℝ))⁻¹ / s := by
      rw [le_div_iff₀ hs₀]
      have h2 : s * (4 * (d : ℝ) * (|C_tot| + 1)) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at hs_C
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
      have h3 : 2 * (|C_tot| + 1) * s = (s * (4 * (d : ℝ) * (|C_tot| + 1))) * (2 * (d : ℝ))⁻¹ := by
        field_simp [hd_ne]; ring
      rw [h3]
      nlinarith [inv_pos.mpr (show (0 : ℝ) < 2 * (d : ℝ) by positivity)]
    have hle_abs : C_tot ≤ |C_tot| := le_abs_self C_tot
    linarith
  linarith

/- ### Explicit constant bound `β ^ ((2 * R + 1) * d) ≤ 19 / 16` -/

private lemma beta_pow_le_19_16 {d R : ℕ} {η β : ℝ} (hd : 1 ≤ d)
    (hη : η = 1 / ((10000 * (d : ℝ) ^ 2) ^ 2))
    (hβ : β = 1 + η)
    (hR : R = ⌈32 * (d : ℝ) * Real.log (2 * Real.exp 1 / η)⌉₊) :
    β ^ ((2 * R + 1) * d) ≤ (19 / 16 : ℝ) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hη₀ : 0 < η := by rw [hη]; positivity
  have hβ_pos : 0 < β := by linarith
  have hlogβ_le : Real.log β ≤ η := by
    have := Real.log_le_sub_one_of_pos hβ_pos
    linarith
  have hlog_bound : Real.log (2 * Real.exp 1 / η) ≤ 5 * (10000 * (d : ℝ) ^ 2) := by
    have h1 := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * Real.exp 1 / η by positivity)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : (2 * Real.exp 1 / η) ^ (1 / 2 : ℝ) =
        Real.sqrt (2 * Real.exp 1) * (10000 * (d : ℝ) ^ 2) := by
      rw [hη, div_div_eq_mul_div, div_one, Real.mul_rpow (by positivity) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hsqrt : Real.sqrt (2 * Real.exp 1) ≤ 5 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    have h3 : (2 * Real.exp 1 / η) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) =
        2 * (Real.sqrt (2 * Real.exp 1) * (10000 * (d : ℝ) ^ 2)) := by
      rw [h2]; ring
    nlinarith
  have hR_lt : (R : ℝ) < 32 * (d : ℝ) * Real.log (2 * Real.exp 1 / η) + 1 := by
    rw [hR]
    exact Nat.ceil_lt_add_one (by
      have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hη1 : η ≤ 1 / 2 := by
        rw [hη, div_le_iff₀ (by positivity)]
        have h1 : (10000 : ℝ) ≤ 10000 * (d : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hlp : 0 ≤ Real.log (2 * Real.exp 1 / η) :=
        Real.log_nonneg (by rw [le_div_iff₀ hη₀]; linarith)
      positivity)
  have hexp_le : (((2 * R + 1) * d : ℕ) : ℝ) * Real.log β ≤ Real.log (19 / 16 : ℝ) := by
    have hlog1916 : (3 / 19 : ℝ) ≤ Real.log (19 / 16 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 19 / 16 by norm_num)
      norm_num at this
      exact this
    have hprod_le : (((2 * R + 1) * d : ℕ) : ℝ) * η ≤ 3 / 19 := by
      push_cast
      have h2R1 : 2 * (R : ℝ) + 1 ≤ 64 * (d : ℝ) * (5 * (10000 * (d : ℝ) ^ 2)) + 3 := by
        nlinarith
      have hdη : 0 ≤ (d : ℝ) * η := by positivity
      have hstep : (2 * (R : ℝ) + 1) * (d : ℝ) * η ≤
          (64 * (d : ℝ) * (5 * (10000 * (d : ℝ) ^ 2)) + 3) * (d : ℝ) * η := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h2R1 hdη
      have hval : (64 * (d : ℝ) * (5 * (10000 * (d : ℝ) ^ 2)) + 3) * (d : ℝ) * η ≤ 1 / 10 := by
        rw [hη]
        have hpos : (0 : ℝ) < (10000 * (d : ℝ) ^ 2) ^ 2 := by positivity
        rw [mul_one_div, div_le_iff₀ hpos]
        have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd_ge1
        have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by nlinarith
        nlinarith
      linarith
    have hnn : (0 : ℝ) ≤ (((2 * R + 1) * d : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (((2 * R + 1) * d : ℕ) : ℝ) * Real.log β
        ≤ (((2 * R + 1) * d : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_left hlogβ_le hnn
      _ ≤ 3 / 19 := hprod_le
      _ ≤ Real.log (19 / 16 : ℝ) := hlog1916
  rw [← Real.log_le_log_iff (pow_pos hβ_pos _) (by norm_num), Real.log_pow]
  exact hexp_le

/- ### Pigeonhole subdivision and Catalan divisibility from interval bounds -/

private lemma exists_pigeonhole_subinterval {S : Finset ℕ} {B γ : ℝ} {T K_max : ℕ}
    (hB : 0 < B) (hγ : 1 < γ) (hT : 0 < T) (hcard : T * K_max ≤ S.card)
    (hS : ∀ q ∈ S, B < (q : ℝ) ∧ (q : ℝ) ≤ B * γ ^ T) :
    ∃ t < T, K_max ≤
      (S.filter (fun q : ℕ => B * γ ^ t ≤ (q : ℝ) ∧ (q : ℝ) ≤ B * γ ^ (t + 1))).card := by
  have hγ_pos : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  let subS : ℕ → Finset ℕ := fun t =>
    S.filter (fun q : ℕ => B * γ ^ t ≤ (q : ℝ) ∧ (q : ℝ) ≤ B * γ ^ (t + 1))
  have hS_cov : S ⊆ (Finset.range T).biUnion subS := by
    intro q hq
    obtain ⟨hq_gt, hq_le⟩ := hS q hq
    have hq_pos : 0 < (q : ℝ) := lt_trans hB hq_gt
    let y : ℝ := Real.log ((q : ℝ) / B) / Real.log γ
    have hy_nn : 0 ≤ y :=
      div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hB]; linarith)) hlogγ_pos.le
    let t : ℕ := min (T - 1) ⌊y⌋₊
    have ht_lt : t < T := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hT zero_lt_one)
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
    simp only [subS, Finset.mem_filter]
    refine ⟨hq, ?_, ?_⟩
    · have ht_le_y : (t : ℝ) ≤ y :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hy_nn)
      have h1 : γ ^ t ≤ (q : ℝ) / B := by
        rw [← Real.log_le_log_iff (pow_pos hγ_pos t) (div_pos hq_pos hB), Real.log_pow]
        rwa [le_div_iff₀ hlogγ_pos] at ht_le_y
      rwa [le_div_iff₀ hB, mul_comm] at h1
    · by_cases hcase : ⌊y⌋₊ < T
      · have ht_eq : t = ⌊y⌋₊ := min_eq_right (by omega)
        have hy_lt : y < ((t + 1 : ℕ) : ℝ) := by
          rw [ht_eq]; push_cast; exact Nat.lt_floor_add_one y
        have h1 : (q : ℝ) / B ≤ γ ^ (t + 1) := by
          rw [← Real.log_le_log_iff (div_pos hq_pos hB) (pow_pos hγ_pos _), Real.log_pow]
          exact (div_le_iff₀ hlogγ_pos).mp hy_lt.le
        rwa [div_le_iff₀ hB, mul_comm] at h1
      · push Not at hcase
        have ht_eq : t = T - 1 := min_eq_left (by omega)
        have ht1 : t + 1 = T := by omega
        rw [ht1]
        exact hq_le
  by_contra hlt
  push Not at hlt
  have h1 : S.card ≤ ∑ t ∈ Finset.range T, (subS t).card :=
    (Finset.card_le_card hS_cov).trans Finset.card_biUnion_le
  have h2 : ∑ t ∈ Finset.range T, (subS t).card < ∑ _t ∈ Finset.range T, K_max :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT.ne') fun t ht =>
      hlt t (Finset.mem_range.mp ht)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  omega

private lemma p1_dvd_catalan_of_bounds {p₁ m n K₂ : ℕ} {B' γ : ℝ}
    (hp₁ : p₁.Prime) (hp₁_dvd : p₁ ∣ m) (hK₂ : 1 ≤ K₂)
    (hp₁_gt_n1 : n + 1 < p₁) (hp₁_gt_20 : (20 : ℝ) < (p₁ : ℝ))
    (hB' : 0 < B') (hγ : 1 < γ)
    (hρ_lo : (8 / 5 : ℝ) ≤ (B' / (p₁ : ℝ)) ^ K₂)
    (hρ_hi : (B' / (p₁ : ℝ)) ^ K₂ < (19 / 10 : ℝ))
    (hγK₂ : γ ^ K₂ ≤ (39 / 38 : ℝ))
    (hm_ge : (p₁ : ℝ) * B' ^ K₂ ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ (p₁ : ℝ) * (γ * B') ^ K₂) :
    p₁ ∣ catalan (m + n) := by
  let N : ℕ := m + n
  let K : ℕ := K₂ + 1
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
  have hndvd : ¬ p₁ ∣ N + 1 := by
    intro hd
    have h2 : p₁ ∣ n + 1 := by
      have : m + (n + 1) = N + 1 := by dsimp [N]; omega
      rw [← this] at hd
      exact (Nat.dvd_add_right hp₁_dvd).mp hd
    have := Nat.le_of_dvd (Nat.succ_pos n) h2
    omega
  have hlow_real : (3 / 2 : ℝ) * (p₁ : ℝ) ^ K ≤ (N : ℝ) := by
    have hpow : (p₁ : ℝ) * B' ^ K₂ = (p₁ : ℝ) ^ K * (B' / (p₁ : ℝ)) ^ K₂ := by
      dsimp only [K]
      rw [div_pow, pow_succ]
      field_simp [hp₁_pos.ne']
    have h1 : (8 / 5 : ℝ) * (p₁ : ℝ) ^ K ≤ (m : ℝ) := by
      nlinarith [hm_ge, hpow, pow_pos hp₁_pos K]
    have hN_cast : (N : ℝ) = (m : ℝ) + (n : ℝ) := by simp [N]
    nlinarith [pow_pos hp₁_pos K, Nat.cast_nonneg (α := ℝ) n]
  have hhi_real : (N : ℝ) < 2 * (p₁ : ℝ) ^ K := by
    have hpow : (p₁ : ℝ) * (γ * B') ^ K₂ = (p₁ : ℝ) ^ K * ((B' / (p₁ : ℝ)) ^ K₂ * γ ^ K₂) := by
      dsimp only [K]
      rw [mul_pow, div_pow, pow_succ]
      field_simp [hp₁_pos.ne']
    have hprod_lt : (B' / (p₁ : ℝ)) ^ K₂ * γ ^ K₂ < 39 / 20 := by
      calc (B' / (p₁ : ℝ)) ^ K₂ * γ ^ K₂
          ≤ (B' / (p₁ : ℝ)) ^ K₂ * (39 / 38 : ℝ) :=
            mul_le_mul_of_nonneg_left hγK₂ (pow_nonneg (div_nonneg hB'.le hp₁_pos.le) _)
        _ < (19 / 10 : ℝ) * (39 / 38 : ℝ) := by linarith
        _ = 39 / 20 := by norm_num
    have hm_hi : (m : ℝ) < (39 / 20 : ℝ) * (p₁ : ℝ) ^ K := by
      have hposK : 0 < (p₁ : ℝ) ^ K := pow_pos hp₁_pos K
      nlinarith [hm_le, hpow]
    have hn_small : (n : ℝ) < (1 / 20 : ℝ) * (p₁ : ℝ) ^ K := by
      have h1 : (n : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : n < p₁)
      have h2 : (20 : ℝ) * (p₁ : ℝ) < (p₁ : ℝ) ^ K := by
        have hK2 : 2 ≤ K := by omega
        calc (20 : ℝ) * (p₁ : ℝ) < (p₁ : ℝ) * (p₁ : ℝ) := by nlinarith
          _ = (p₁ : ℝ) ^ 2 := by ring
          _ ≤ (p₁ : ℝ) ^ K := pow_le_pow_right₀ (by linarith) hK2
      linarith
    have hN_cast : (N : ℝ) = (m : ℝ) + (n : ℝ) := by simp [N]
    linarith
  have hlow_nat : 3 * p₁ ^ K ≤ 2 * N := by
    have : (3 * p₁ ^ K : ℝ) ≤ (2 * N : ℝ) := by linarith
    exact_mod_cast this
  have hhi_nat : N < 2 * p₁ ^ K := by exact_mod_cast hhi_real
  have hmod_eq : N % p₁ ^ K = N - p₁ ^ K := by
    have hge : p₁ ^ K ≤ N := by omega
    have h1 : N = 1 * p₁ ^ K + (N - p₁ ^ K) := by omega
    conv_lhs => rw [h1]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact prime_dvd_catalan_of_carry (k := K) hp₁ (by omega)
    (by change p₁ ^ K ≤ 2 * (N % p₁ ^ K); rw [hmod_eq]; omega) hndvd

private lemma q_dvd_catalan_of_bounds {p₁ q m n K₂ : ℕ} {β B' γ : ℝ}
    (hp₁ : 0 < p₁) (hq : q.Prime) (hq_dvd : q ∣ m) (hK₂ : 1 ≤ K₂)
    (hq_gt_n1 : n + 1 < q) (hq_gt_20 : (20 : ℝ) < (q : ℝ))
    (hβ : 1 < β) (hB' : 0 < B') (hγ : 1 < γ)
    (hq_ge : B' ≤ (q : ℝ)) (hq_le : (q : ℝ) ≤ γ * B')
    (hρ_ge : β ≤ B' / (p₁ : ℝ)) (hρ_le : B' / (p₁ : ℝ) ≤ (19 / 16 : ℝ))
    (hγK : γ ^ (K₂ + 1) ≤ (39 / 38 : ℝ))
    (hγK₂ : γ ^ K₂ ≤ β ^ (1 / 2 : ℝ))
    (hq_gap : 1 / (1 - β ^ (-(1 / 2 : ℝ))) < (q : ℝ))
    (hm_ge : (p₁ : ℝ) * B' ^ K₂ ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ (p₁ : ℝ) * (γ * B') ^ K₂) :
    q ∣ catalan (m + n) := by
  let N : ℕ := m + n
  let K : ℕ := K₂ + 1
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hβ_pos : 0 < β := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hndvd : ¬ q ∣ N + 1 := by
    intro hd
    have h2 : q ∣ n + 1 := by
      have : m + (n + 1) = N + 1 := by dsimp [N]; omega
      rw [← this] at hd
      exact (Nat.dvd_add_right hq_dvd).mp hd
    have := Nat.le_of_dvd (Nat.succ_pos n) h2
    omega
  have hlow_real : (1 / 2 : ℝ) * (q : ℝ) ^ K ≤ (N : ℝ) := by
    have hqK_le : (q : ℝ) ^ K ≤ (γ * B') ^ K := pow_le_pow_left₀ hq_pos.le hq_le K
    have hratio : (γ * B') ^ K = ((B' / (p₁ : ℝ)) * γ ^ K) * ((p₁ : ℝ) * B' ^ K₂) := by
      dsimp only [K]
      rw [mul_pow, pow_succ B' K₂]
      field_simp [hp₁_pos.ne']
    have hprod_le : (B' / (p₁ : ℝ)) * γ ^ K ≤ 2 := by
      calc (B' / (p₁ : ℝ)) * γ ^ K ≤ (19 / 16 : ℝ) * (39 / 38 : ℝ) :=
            mul_le_mul hρ_le hγK (pow_nonneg hγ_pos.le _) (by norm_num)
        _ ≤ 2 := by norm_num
    have hm_ge' : (1 / 2 : ℝ) * (q : ℝ) ^ K ≤ (m : ℝ) := by
      have h1 : (q : ℝ) ^ K ≤ 2 * ((p₁ : ℝ) * B' ^ K₂) := by
        calc (q : ℝ) ^ K ≤ (γ * B') ^ K := hqK_le
          _ = ((B' / (p₁ : ℝ)) * γ ^ K) * ((p₁ : ℝ) * B' ^ K₂) := hratio
          _ ≤ 2 * ((p₁ : ℝ) * B' ^ K₂) :=
              mul_le_mul_of_nonneg_right hprod_le (by positivity)
      linarith
    have hN_cast : (N : ℝ) = (m : ℝ) + (n : ℝ) := by simp [N]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhi_real : (N : ℝ) < (q : ℝ) ^ K := by
    have hm_le_q : (m : ℝ) ≤ β ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ K := by
      have h1 : (p₁ : ℝ) * (γ * B') ^ K₂ = (γ ^ K₂ / (B' / (p₁ : ℝ))) * B' ^ K := by
        dsimp only [K]
        rw [mul_pow, pow_succ B' K₂]
        field_simp [hp₁_pos.ne', hB'.ne']
      have h2 : γ ^ K₂ / (B' / (p₁ : ℝ)) ≤ β ^ (-(1 / 2 : ℝ)) := by
        calc γ ^ K₂ / (B' / (p₁ : ℝ)) ≤ β ^ (1 / 2 : ℝ) / β :=
              div_le_div₀ (Real.rpow_nonneg hβ_pos.le _) hγK₂ hβ_pos hρ_ge
          _ = β ^ (-(1 / 2 : ℝ)) := by
              conv_lhs => arg 2; rw [← Real.rpow_one β]
              rw [← Real.rpow_sub hβ_pos]
              norm_num
      calc (m : ℝ) ≤ (p₁ : ℝ) * (γ * B') ^ K₂ := hm_le
        _ = (γ ^ K₂ / (B' / (p₁ : ℝ))) * B' ^ K := h1
        _ ≤ β ^ (-(1 / 2 : ℝ)) * B' ^ K :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hB'.le K)
        _ ≤ β ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB'.le hq_ge K)
              (Real.rpow_nonneg hβ_pos.le _)
    have hn_small : (n : ℝ) < (1 - β ^ (-(1 / 2 : ℝ))) * (q : ℝ) ^ K := by
      have hβ_inv_lt1 : β ^ (-(1 / 2 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hβ (by norm_num)
      have hgap_pos : 0 < 1 - β ^ (-(1 / 2 : ℝ)) := sub_pos.mpr hβ_inv_lt1
      have h2 : (1 : ℝ) < (1 - β ^ (-(1 / 2 : ℝ))) * (q : ℝ) := by
        rwa [div_lt_iff₀ hgap_pos, mul_comm] at hq_gap
      have h3 : (n : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : n < q)
      have h4 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ K :=
        pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ K)
      have h5 : (n : ℝ) < (1 - β ^ (-(1 / 2 : ℝ))) * (q : ℝ) ^ 2 := by
        calc (n : ℝ) < 1 * (q : ℝ) := by linarith
          _ < ((1 - β ^ (-(1 / 2 : ℝ))) * (q : ℝ)) * (q : ℝ) :=
              mul_lt_mul_of_pos_right h2 hq_pos
          _ = (1 - β ^ (-(1 / 2 : ℝ))) * (q : ℝ) ^ 2 := by ring
      nlinarith
    have hN_cast : (N : ℝ) = (m : ℝ) + (n : ℝ) := by simp [N]
    linarith
  have hlow_nat : q ^ K ≤ 2 * N := by
    have : (q ^ K : ℝ) ≤ (2 * N : ℝ) := by linarith
    exact_mod_cast this
  have hhi_nat : N < q ^ K := by exact_mod_cast hhi_real
  have hmod_eq : N % q ^ K = N := Nat.mod_eq_of_lt hhi_nat
  exact prime_dvd_catalan_of_carry (k := K) hq (by omega)
    (by change q ^ K ≤ 2 * (N % q ^ K); rw [hmod_eq]; omega) hndvd

/-- Conjecture: $a(n)$ exists for all $n > 0$.
Since $a(n)$ is defined as the infimum of a set of positive integers, existence is equivalent
to $0 < a(n)$. -/
theorem conjecture_proof (n : ℕ) (hn : 0 < n) : 0 < a n := by
  suffices hex : ∃ m : ℕ, 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n) by
    exact (Nat.sInf_mem hex).1
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨1, by norm_num, by norm_num, by norm_num [catalan_two]⟩
  have hn2 : 2 ≤ n := by omega
  obtain ⟨M, u, hM, _, hu_cop, hM_prop⟩ := exists_modulus_residue n hn2
  obtain ⟨d, hd_def⟩ : ∃ x : ℕ, x = M.totient := ⟨_, rfl⟩
  have hd_pos : 1 ≤ d := hd_def ▸ Nat.totient_pos.mpr hM
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = 1 / ((10000 * (d : ℝ) ^ 2) ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ x : ℝ, x = 1 + η := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ x : ℕ, x = ⌈32 * (d : ℝ) * Real.log (2 * Real.exp 1 / η)⌉₊ := ⟨_, rfl⟩
  have hη₀ : 0 < η := by rw [hη_def]; positivity
  have hβ_gt1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ_gt1
  have hβ_pow : β ^ ((2 * R + 1) * d) ≤ (19 / 16 : ℝ) :=
    beta_pow_le_19_16 hd_pos hη_def hβ_def hR_def
  let k_max : ℕ := ⌊Real.log (8 / 5 : ℝ) / ((d : ℝ) * Real.log β)⌋₊ + 1
  let K_max : ℕ := k_max * d
  have hK_max_pos : 1 ≤ K_max := Nat.mul_pos (Nat.succ_pos _) hd_pos
  let T : ℕ := max (2 * (K_max + 1)) (⌈39 * ((K_max + 1 : ℕ) : ℝ) * Real.log β⌉₊ + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hT_ge2 : 2 * (K_max + 1) ≤ T := le_max_left _ _
  have hT_ge39 : 39 * ((K_max + 1 : ℕ) : ℝ) * Real.log β ≤ (T : ℝ) := by
    have h1 : 39 * ((K_max + 1 : ℕ) : ℝ) * Real.log β ≤
        (⌈39 * ((K_max + 1 : ℕ) : ℝ) * Real.log β⌉₊ : ℝ) := Nat.le_ceil _
    have h2_nat : ⌈39 * ((K_max + 1 : ℕ) : ℝ) * Real.log β⌉₊ + 1 ≤ T := le_max_right _ _
    have h2 : (⌈39 * ((K_max + 1 : ℕ) : ℝ) * Real.log β⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by
      exact_mod_cast h2_nat
    linarith
  let γ : ℝ := β ^ (1 / (T : ℝ))
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hβ_gt1 (by positivity)
  have hγ_pos : 0 < γ := by linarith
  have hγ_pow_T : γ ^ T = β := by
    dsimp only [γ]
    rw [← Real.rpow_natCast (β ^ (1 / (T : ℝ))) T, ← Real.rpow_mul hβ_pos.le]
    have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
    simp [hTne]
  have hγ_pow_le_3938 : γ ^ (K_max + 1) ≤ (39 / 38 : ℝ) := by
    rw [← Real.log_le_log_iff (pow_pos hγ_pos _) (by norm_num), Real.log_pow]
    have hlogγ : Real.log γ = Real.log β / (T : ℝ) := by
      dsimp only [γ]; rw [Real.log_rpow hβ_pos]; ring
    rw [hlogγ]
    have h1 : (1 / 39 : ℝ) ≤ Real.log (39 / 38 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 39 / 38 by norm_num)
      norm_num at this; exact this
    have h2 : ((K_max + 1 : ℕ) : ℝ) * (Real.log β / (T : ℝ)) ≤ 1 / 39 := by
      rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hT_pos)]
      linarith
    linarith
  have hγ_pow_le_sqrt : γ ^ (K_max + 1) ≤ β ^ (1 / 2 : ℝ) := by
    dsimp only [γ]
    rw [← Real.rpow_natCast (β ^ (1 / (T : ℝ))) (K_max + 1), ← Real.rpow_mul hβ_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hβ_gt1.le ?_
    rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hT_pos)]
    have : 2 * ((K_max + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
    linarith
  let X_req : ℝ := max (4 / η) (max ((n + 2 : ℕ) : ℝ)
    (max 20 (1 / (1 - β ^ (-(1 / 2 : ℝ))) + 1)))
  obtain ⟨r₀, hr₀_gt⟩ := exists_pow_gt_real hβ_gt1 X_req
  have hr₀_4 : 4 / η ≤ β ^ r₀ := (le_max_left _ _).trans hr₀_gt.le
  have hr₀_n : ((n + 2 : ℕ) : ℝ) ≤ β ^ r₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hr₀_gt.le
  have hr₀_20 : (20 : ℝ) ≤ β ^ r₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr₀_gt.le
  have hr₀_gap : 1 / (1 - β ^ (-(1 / 2 : ℝ))) < β ^ r₀ := by
    have := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hr₀_gt.le
    linarith
  obtain ⟨r₁, r₂, hr₁_ge, hr₁₂_lo, hr₁₂_hi, hcard₁, hcard₂⟩ :=
    exists_close_prime_rich_intervals (K_need := T * K_max) hM hu_cop
      (hd_def ▸ hη_def) hβ_def (hd_def ▸ hR_def) hr₀_4
  let S₁ := (Finset.Ioc ⌊β ^ r₁⌋₊ ⌊β ^ (r₁ + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M])
  let S₂ := (Finset.Ioc ⌊β ^ r₂⌋₊ ⌊β ^ (r₂ + 1)⌋₊).filter (fun p => p.Prime ∧ p ≡ u [MOD M])
  have hS₁_ne : S₁.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos hT_pos hK_max_pos) hcard₁)
  obtain ⟨p₁, hp₁_mem⟩ := hS₁_ne
  have hp₁_info := Finset.mem_filter.mp hp₁_mem
  have hp₁_prime : p₁.Prime := hp₁_info.2.1
  have hp₁_mod : p₁ ≡ u [MOD M] := hp₁_info.2.2
  have hp₁_gt : β ^ r₁ < (p₁ : ℝ) :=
    (Nat.floor_lt (pow_nonneg hβ_pos.le r₁)).mp (Finset.mem_Ioc.mp hp₁_info.1).1
  have hp₁_le : (p₁ : ℝ) ≤ β ^ (r₁ + 1) :=
    (Nat.le_floor_iff (pow_nonneg hβ_pos.le (r₁ + 1))).mp (Finset.mem_Ioc.mp hp₁_info.1).2
  have hS₂_bounds : ∀ q ∈ S₂, β ^ r₂ < (q : ℝ) ∧ (q : ℝ) ≤ β ^ r₂ * γ ^ T := by
    intro q hq
    have hq_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    refine ⟨(Nat.floor_lt (pow_nonneg hβ_pos.le r₂)).mp hq_ioc.1, ?_⟩
    rw [hγ_pow_T, ← pow_succ]
    exact (Nat.le_floor_iff (pow_nonneg hβ_pos.le (r₂ + 1))).mp hq_ioc.2
  obtain ⟨t, ht_lt, hsub_card⟩ :=
    exists_pigeonhole_subinterval (pow_pos hβ_pos r₂) hγ_gt1 hT_pos hcard₂ hS₂_bounds
  let B' : ℝ := β ^ r₂ * γ ^ t
  have hB'_pos : 0 < B' := mul_pos (pow_pos hβ_pos r₂) (pow_pos hγ_pos t)
  have hB'_ge : β ^ r₂ ≤ B' :=
    le_mul_of_one_le_right (pow_nonneg hβ_pos.le r₂) (one_le_pow₀ hγ_gt1.le)
  have hB'_le : B' ≤ β ^ (r₂ + 1) := by
    dsimp only [B']
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hγ_gt1.le ht_lt.le).trans hγ_pow_T.le) (pow_nonneg hβ_pos.le r₂)
  let ρ : ℝ := B' / (p₁ : ℝ)
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_prime.pos
  have hρ_ge : β ≤ ρ := by
    dsimp only [ρ]
    rw [le_div_iff₀ hp₁_pos]
    calc β * (p₁ : ℝ) ≤ β * β ^ (r₁ + 1) := mul_le_mul_of_nonneg_left hp₁_le hβ_pos.le
      _ = β ^ (r₁ + 2) := by rw [← _root_.pow_succ', add_assoc]
      _ ≤ β ^ r₂ := pow_le_pow_right₀ hβ_gt1.le hr₁₂_lo
      _ ≤ B' := hB'_ge
  have hρ_gt1 : 1 < ρ := lt_of_lt_of_le hβ_gt1 hρ_ge
  have hρ_le : ρ ≤ β ^ (2 * R + 1) := by
    dsimp only [ρ]
    rw [div_le_iff₀ hp₁_pos]
    calc B' ≤ β ^ (r₂ + 1) := hB'_le
      _ ≤ β ^ (r₁ + (2 * R + 1)) := pow_le_pow_right₀ hβ_gt1.le (by omega)
      _ = β ^ (2 * R + 1) * β ^ r₁ := by rw [pow_add, mul_comm]
      _ ≤ β ^ (2 * R + 1) * (p₁ : ℝ) := mul_le_mul_of_nonneg_left hp₁_gt.le (pow_nonneg hβ_pos.le _)
  have hρ_d_le : ρ ^ d ≤ (19 / 16 : ℝ) := by
    calc ρ ^ d ≤ (β ^ (2 * R + 1)) ^ d := pow_le_pow_left₀ (by linarith) hρ_le d
      _ = β ^ ((2 * R + 1) * d) := by rw [← pow_mul]
      _ ≤ 19 / 16 := hβ_pow
  have hk_max_works : (8 / 5 : ℝ) ≤ ρ ^ (k_max * d) := by
    have hlogρ : Real.log β ≤ Real.log ρ := Real.log_le_log hβ_pos hρ_ge
    have hk_gt : Real.log (8 / 5 : ℝ) / ((d : ℝ) * Real.log β) < (k_max : ℝ) := by
      dsimp only [k_max]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : Real.log (8 / 5 : ℝ) < (k_max : ℝ) * ((d : ℝ) * Real.log β) :=
      (div_lt_iff₀ (by positivity)).mp hk_gt
    have h3 : (k_max : ℝ) * ((d : ℝ) * Real.log β) ≤ (k_max : ℝ) * ((d : ℝ) * Real.log ρ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogρ (Nat.cast_nonneg d))
        (Nat.cast_nonneg k_max)
    have h1 : Real.log (8 / 5 : ℝ) ≤ ((k_max * d : ℕ) : ℝ) * Real.log ρ := by
      push_cast; linarith
    rw [← Real.log_le_log_iff (by norm_num) (pow_pos (by linarith) _), Real.log_pow]
    exact h1
  have hex_k : ∃ k : ℕ, (8 / 5 : ℝ) ≤ ρ ^ (k * d) := ⟨k_max, hk_max_works⟩
  let k := Nat.find hex_k
  have hk_spec : (8 / 5 : ℝ) ≤ ρ ^ (k * d) := Nat.find_spec hex_k
  have hk_le_max : k ≤ k_max := Nat.find_min' hex_k hk_max_works
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    push Not at hk0
    have : k = 0 := by omega
    rw [this, zero_mul, pow_zero] at hk_spec
    norm_num at hk_spec
  have hρ_kd_lt : ρ ^ (k * d) < (19 / 10 : ℝ) := by
    have hprev : ρ ^ ((k - 1) * d) < (8 / 5 : ℝ) := by
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hex_k (by omega : k - 1 < k) hnot
    have hsplit : ρ ^ (k * d) = ρ ^ ((k - 1) * d) * ρ ^ d := by
      have hkd : k * d = (k - 1) * d + d := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hk']
        simp [Nat.succ_mul]
      rw [← pow_add, hkd]
    rw [hsplit]
    calc ρ ^ ((k - 1) * d) * ρ ^ d < (8 / 5 : ℝ) * (19 / 16 : ℝ) := by
          have h1 : ρ ^ ((k - 1) * d) * ρ ^ d ≤ ρ ^ ((k - 1) * d) * (19 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hρ_d_le (pow_nonneg (by linarith) _)
          linarith
      _ = 19 / 10 := by norm_num
  let K₂ : ℕ := k * d
  have hK₂_le : K₂ ≤ K_max := Nat.mul_le_mul_right d hk_le_max
  have hK₂_pos : 1 ≤ K₂ := Nat.mul_pos hk_pos hd_pos
  obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq (hK₂_le.trans hsub_card)
  let m : ℕ := p₁ * ∏ q ∈ Q, q
  have hQ_info : ∀ q ∈ Q, q.Prime ∧ q ≡ u [MOD M] ∧ B' ≤ (q : ℝ) ∧ (q : ℝ) ≤ γ * B' := by
    intro q hq
    have hmem := Finset.mem_filter.mp (hQ_sub hq)
    have hS₂_mem := Finset.mem_filter.mp hmem.1
    refine ⟨hS₂_mem.2.1, hS₂_mem.2.2, hmem.2.1, ?_⟩
    have : β ^ r₂ * γ ^ (t + 1) = γ * B' := by dsimp [B']; rw [pow_succ]; ring
    linarith [hmem.2.2]
  have hm_pos : 0 < m :=
    Nat.mul_pos hp₁_prime.pos (Finset.prod_pos fun q hq => (hQ_info q hq).1.pos)
  have hm_mod : m ≡ u [MOD M] := by
    have hprod_mod : ∏ q ∈ Q, q ≡ u ^ K₂ [MOD M] := by
      calc ∏ q ∈ Q, q ≡ ∏ _q ∈ Q, u [MOD M] :=
            modEq_finset_prod fun q hq => (hQ_info q hq).2.1
        _ = u ^ K₂ := by rw [Finset.prod_const, hQ_card]
    have htot : u ^ K₂ ≡ 1 [MOD M] := by
      dsimp only [K₂]
      rw [mul_comm, pow_mul, hd_def]
      simpa using (Nat.ModEq.pow_totient hu_cop).pow k
    have h1 : p₁ * ∏ q ∈ Q, q ≡ u * 1 [MOD M] := hp₁_mod.mul (hprod_mod.trans htot)
    simpa [m] using h1
  obtain ⟨hm_cop_n, hn_dvd_cat⟩ := hM_prop m hm_mod
  have hm_cast : (m : ℝ) = (p₁ : ℝ) * ∏ q ∈ Q, (q : ℝ) := by simp [m, Nat.cast_prod]
  have hm_ge_B' : (p₁ : ℝ) * B' ^ K₂ ≤ (m : ℝ) := by
    rw [hm_cast]
    refine mul_le_mul_of_nonneg_left ?_ hp₁_pos.le
    calc B' ^ K₂ = ∏ _q ∈ Q, B' := by rw [Finset.prod_const, hQ_card]
      _ ≤ ∏ q ∈ Q, (q : ℝ) :=
        Finset.prod_le_prod₀ (s := Q) (fun _ _ => hB'_pos.le) fun q hq => (hQ_info q hq).2.2.1
  have hm_le_B' : (m : ℝ) ≤ (p₁ : ℝ) * (γ * B') ^ K₂ := by
    rw [hm_cast]
    refine mul_le_mul_of_nonneg_left ?_ hp₁_pos.le
    calc ∏ q ∈ Q, (q : ℝ) ≤ ∏ _q ∈ Q, (γ * B') :=
          Finset.prod_le_prod₀ (s := Q) (fun q _ => Nat.cast_nonneg q) fun q hq => (hQ_info q hq).2.2.2
      _ = (γ * B') ^ K₂ := by rw [Finset.prod_const, hQ_card]
  have hp₁_gt_r0 : β ^ r₀ < (p₁ : ℝ) :=
    lt_of_le_of_lt (pow_le_pow_right₀ hβ_gt1.le hr₁_ge) hp₁_gt
  have hp₁_gt_n1 : n + 1 < p₁ := by
    have : n + 2 < p₁ := by exact_mod_cast lt_of_le_of_lt hr₀_n hp₁_gt_r0
    omega
  have hp₁_gt_20 : (20 : ℝ) < (p₁ : ℝ) := lt_of_le_of_lt hr₀_20 hp₁_gt_r0
  have hp₁_dvd_cat : p₁ ∣ catalan (m + n) :=
    p1_dvd_catalan_of_bounds hp₁_prime (dvd_mul_right p₁ _) hK₂_pos hp₁_gt_n1 hp₁_gt_20
      hB'_pos hγ_gt1 hk_spec hρ_kd_lt
      ((pow_le_pow_right₀ hγ_gt1.le (by omega : K₂ ≤ K_max + 1)).trans hγ_pow_le_3938)
      hm_ge_B' hm_le_B'
  have hQ_dvd_cat : ∀ q ∈ Q, q ∣ catalan (m + n) := by
    intro q hq
    obtain ⟨hq_prime, _, hq_ge, hq_le⟩ := hQ_info q hq
    have hp₁_lt_B' : (p₁ : ℝ) < B' := by
      have := hρ_gt1; dsimp only [ρ] at this; rwa [one_lt_div hp₁_pos] at this
    have hq_gt_r0 : β ^ r₀ < (q : ℝ) := by linarith
    have hq_gt_n1 : n + 1 < q := by
      have : n + 2 < q := by exact_mod_cast lt_of_le_of_lt hr₀_n hq_gt_r0
      omega
    have hρ_le_1916 : ρ ≤ (19 / 16 : ℝ) :=
      (le_self_pow₀ hρ_gt1.le (by omega)).trans hρ_d_le
    exact q_dvd_catalan_of_bounds hp₁_prime.pos hq_prime
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) p₁) hK₂_pos
      hq_gt_n1 (lt_of_le_of_lt hr₀_20 hq_gt_r0) hβ_gt1 hB'_pos hγ_gt1
      hq_ge hq_le hρ_ge hρ_le_1916
      ((pow_le_pow_right₀ hγ_gt1.le (by omega : K₂ + 1 ≤ K_max + 1)).trans hγ_pow_le_3938)
      ((pow_le_pow_right₀ hγ_gt1.le (by omega : K₂ ≤ K_max + 1)).trans hγ_pow_le_sqrt)
      (lt_trans hr₀_gap hq_gt_r0) hm_ge_B' hm_le_B'
  have hp₁_not_mem : p₁ ∉ Q := by
    intro hmem
    have h1 := (hQ_info p₁ hmem).2.2.1
    have h2 : (p₁ : ℝ) < B' := by
      have := hρ_gt1; dsimp only [ρ] at this; rwa [one_lt_div hp₁_pos] at this
    linarith
  have hm_dvd_cat : m ∣ catalan (m + n) := by
    have hm_eq : m = ∏ p ∈ insert p₁ Q, p := by rw [Finset.prod_insert hp₁_not_mem]
    nth_rw 1 [hm_eq]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hq
      · exact hp₁_prime.prime
      · exact (hQ_info p hq).1.prime
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hq
      · exact hp₁_dvd_cat
      · exact hQ_dvd_cat p hq
  exact ⟨m, hm_pos, hm_cop_n, hm_cop_n.mul_dvd_of_dvd_of_dvd hm_dvd_cat hn_dvd_cat⟩

end OeisA248123
