/-
Copyright 2026 Mira Leung.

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

public import OeisA046969Conjecture1.Defs
import Mathlib

/-!
# Proof of OEIS A046969 Conjecture I
-/

section OeisA46969Helpers


/-- If `p` and `2 * p - 1` are prime with `3 < p`, then the only primes `r` with
`r - 1 ∣ 2 * p` are `2` and `3`. -/
private lemma primes_sub_one_dvd_two_mul {p r : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime)
    (h3 : 3 < p) (hr : r.Prime) (hdvd : r - 1 ∣ 2 * p) : r = 2 ∨ r = 3 := by
  have hr2 : 2 ≤ r := hr.two_le
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hb with rfl | hbp
  · left; omega
  · exfalso
    rw [hbp] at hab
    have hr_eq : r = p + 1 := by omega
    have hodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hp).mp h2p with h | h <;> omega
      · exact h1
    have h2r : 2 ∣ r := by omega
    rcases (Nat.dvd_prime hr).mp h2r with h | h <;> omega
  · right; omega
  · exfalso
    rw [hbp] at hab
    have hr_eq : r = 2 * p + 1 := by omega
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).mp h3p with h | h <;> omega
    · have h3r : 3 ∣ r := by omega
      rcases (Nat.dvd_prime hr).mp h3r with h | h <;> omega
    · have h3p' : 3 ∣ 2 * p - 1 := by omega
      rcases (Nat.dvd_prime hp').mp h3p' with h | h <;> omega

private lemma sq_dvd_pow_sub_pow_of_dvd {r : ℕ} {a b : ℤ} (h : (r : ℤ) ∣ a - b) :
    (r : ℤ) ^ 2 ∣ a ^ r - b ^ r := by
  obtain ⟨c, hc⟩ := h
  have ha : a = (r : ℤ) * c + b := by linarith
  rw [ha, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun k _ => ?_
  rcases k with _ | k
  · simp only [zero_add, pow_one, Nat.choose_one_right]
    exact ⟨c * b ^ (r - 1), by ring⟩
  · have hpow : (r : ℤ) ^ 2 ∣ ((r : ℤ) * c) ^ (k + 2) := by
      rw [mul_pow, pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _

private lemma sum_Ico_two_mul_mod_eq {r : ℕ} (hr : r.Prime) (h3 : 3 < r) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Ico 1 r, f ((2 * j) % r) = ∑ j ∈ Finset.Ico 1 r, f j := by
  have hodd : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hr).mp h2r with h | h <;> omega
    · exact h1
  have h2inv : 2 * ((r + 1) / 2) = r + 1 := by omega
  have hr_pos : 0 < r := by omega
  refine Finset.sum_nbij' (fun j => (2 * j) % r) (fun j => ((r + 1) / 2 * j) % r)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    refine ⟨?_, Nat.mod_lt _ hr_pos⟩
    by_contra h0
    have hdvd : r ∣ 2 * j := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hr.dvd_mul.mp hdvd with h2 | hj'
    · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hj') (by omega)
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    refine ⟨?_, Nat.mod_lt _ hr_pos⟩
    by_contra h0
    have hdvd : r ∣ (r + 1) / 2 * j := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hr.dvd_mul.mp hdvd with h1 | hj'
    · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hj') (by omega)
  · intro j hj
    rw [Finset.mem_Ico] at hj
    calc
      ((r + 1) / 2 * ((2 * j) % r)) % r = ((r + 1) / 2 * (2 * j)) % r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (2 * ((r + 1) / 2) * j) % r := by ring_nf
      _ = (r * j + j) % r := by rw [h2inv]; ring_nf
      _ = j % r := by rw [Nat.mul_add_mod]
      _ = j := Nat.mod_eq_of_lt hj.2
  · intro j hj
    rw [Finset.mem_Ico] at hj
    calc
      (2 * (((r + 1) / 2 * j) % r)) % r = (2 * ((r + 1) / 2 * j)) % r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (2 * ((r + 1) / 2) * j) % r := by ring_nf
      _ = (r * j + j) % r := by rw [h2inv]; ring_nf
      _ = j % r := by rw [Nat.mul_add_mod]
      _ = j := Nat.mod_eq_of_lt hj.2

/-- For any prime `r > 3`, `r ^ 2` divides `∑ j ∈ Finset.Ico 1 r, j ^ (2 * r)`. -/
private lemma prime_sq_dvd_sum_pow_two_mul {r : ℕ} (hr : r.Prime) (h3 : 3 < r) :
    r ^ 2 ∣ ∑ j ∈ Finset.Ico 1 r, j ^ (2 * r) := by
  set S : ℕ := ∑ j ∈ Finset.Ico 1 r, j ^ (2 * r)
  have hsum_dvd : (r : ℤ) ^ 2 ∣
      ∑ j ∈ Finset.Ico 1 r,
        (((2 * j : ℕ) : ℤ) ^ (2 * r) - (((2 * j) % r : ℕ) : ℤ) ^ (2 * r)) := by
    refine Finset.dvd_sum fun j _ => ?_
    have hmod : (r : ℤ) ∣ ((2 * j : ℕ) : ℤ) - (((2 * j) % r : ℕ) : ℤ) := by
      refine ⟨((2 * j) / r : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod (2 * j) r
      omega
    have h1 := sq_dvd_pow_sub_pow_of_dvd hmod
    have hfac : ((2 * j : ℕ) : ℤ) ^ (2 * r) - (((2 * j) % r : ℕ) : ℤ) ^ (2 * r) =
        (((2 * j : ℕ) : ℤ) ^ r - (((2 * j) % r : ℕ) : ℤ) ^ r) *
        (((2 * j : ℕ) : ℤ) ^ r + (((2 * j) % r : ℕ) : ℤ) ^ r) := by
      rw [mul_comm 2 r, pow_mul, pow_mul]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_left h1 _
  have hS_mod :
      ∑ j ∈ Finset.Ico 1 r, (((2 * j) % r : ℕ) : ℤ) ^ (2 * r) = (S : ℤ) := by
    have hnat := sum_Ico_two_mul_mod_eq hr h3 (fun x => x ^ (2 * r))
    push_cast [S, ← hnat]
    rfl
  have hS_mul :
      ∑ j ∈ Finset.Ico 1 r, ((2 * j : ℕ) : ℤ) ^ (2 * r) =
        (2 : ℤ) ^ (2 * r) * (S : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← Finset.mul_sum]
    push_cast [S]
    rfl
  rw [Finset.sum_sub_distrib, hS_mul, hS_mod] at hsum_dvd
  have hprod_int : (r : ℤ) ^ 2 ∣ ((2 ^ (2 * r) - 1 : ℕ) : ℤ) * (S : ℤ) := by
    have h1 : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    convert hsum_dvd using 1
    ring
  have hprod : r ^ 2 ∣ (2 ^ (2 * r) - 1) * S := by
    exact_mod_cast hprod_int
  have hnot_dvd : ¬ r ∣ 2 ^ (2 * r) - 1 := by
    intro hdvd
    have : Fact r.Prime := ⟨hr⟩
    have hzero : ((2 ^ (2 * r) - 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have h1 : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hzero
    have hfermat : (2 : ZMod r) ^ (2 * r) = 4 := by
      rw [mul_comm 2 r, pow_mul, ZMod.pow_card]
      norm_num
    rw [hfermat] at hzero
    have h3zero : ((3 : ℕ) : ZMod r) = 0 := by
      convert hzero using 1
      norm_num
    have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3zero
    exact absurd (Nat.le_of_dvd (by omega) hr3) (by omega)
  have hcop : Nat.Coprime (r ^ 2) (2 ^ (2 * r) - 1) :=
    (hr.coprime_iff_not_dvd.mpr hnot_dvd).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hprod

private lemma prime_sq_dvd_sum_range_pow_two_mul {r : ℕ} (hr : r.Prime) (h3 : 3 < r) :
    r ^ 2 ∣ ∑ j ∈ Finset.range r, j ^ (2 * r) := by
  have heq : ∑ j ∈ Finset.range r, j ^ (2 * r) = ∑ j ∈ Finset.Ico 1 r, j ^ (2 * r) := by
    have hr_pos : 0 < r := by omega
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hr_pos]
    simp [zero_pow (show 2 * r ≠ 0 by omega)]
  rw [heq]
  exact prime_sq_dvd_sum_pow_two_mul hr h3

/-- `LocDvd ℓ d q` means `q ∈ ℚ` is `ℓ`-adically integral and `d ∣ q.num`. -/
private def LocDvd (ℓ d : ℕ) (q : ℚ) : Prop :=
  ¬ (ℓ ∣ q.den) ∧ (d : ℤ) ∣ q.num

private lemma locDvd_of_eq_div {ℓ d : ℕ} {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ ℓ ∣ b) (hb0 : b ≠ 0) (hcop : Nat.Coprime d b) (hq : q = (d * a : ℚ) / b) :
    LocDvd ℓ d q := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb0q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hmulq : (q.num : ℚ) * (b : ℚ) = (d : ℚ) * (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (d * a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    field_simp [hden0, hb0q] at h1
    linarith
  have hmul : q.num * (b : ℤ) = (d : ℤ) * a * (q.den : ℤ) := by
    exact_mod_cast hmulq
  have hden_dvd_b : q.den ∣ b := by
    have hdvd_int : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨(d : ℤ) * a, by linarith⟩
    have hcop_int : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced.symm
    have : (q.den : ℤ) ∣ (b : ℤ) := hcop_int.dvd_of_dvd_mul_left hdvd_int
    exact Int.ofNat_dvd.mp this
  have hnotdvd : ¬ ℓ ∣ q.den := fun h => hb (dvd_trans h hden_dvd_b)
  have hd_dvd_num : (d : ℤ) ∣ q.num := by
    have hdvd_int : (d : ℤ) ∣ q.num * (b : ℤ) := ⟨a * (q.den : ℤ), by linarith⟩
    have hcop_int : IsCoprime (d : ℤ) (b : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hcop
    exact hcop_int.dvd_of_dvd_mul_right hdvd_int
  exact ⟨hnotdvd, hd_dvd_num⟩

private lemma locDvd_zero {ℓ d : ℕ} (hℓ : ℓ.Prime) : LocDvd ℓ d 0 := by
  refine ⟨?_, dvd_zero _⟩
  simpa using hℓ.not_dvd_one

private lemma locDvd_neg {ℓ d : ℕ} {q : ℚ} (hq : LocDvd ℓ d q) : LocDvd ℓ d (-q) := by
  refine ⟨?_, ?_⟩
  · simpa using hq.1
  · simpa using dvd_neg.mpr hq.2

private lemma locDvd_coprime_den {ℓ d : ℕ} {q : ℚ} (hq : LocDvd ℓ d q) :
    Nat.Coprime d q.den := by
  have hd_abs : d ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hq.2
  exact q.reduced.coprime_dvd_left hd_abs

private lemma locDvd_add {ℓ d : ℕ} (hℓ : ℓ.Prime) {q₁ q₂ : ℚ}
    (h₁ : LocDvd ℓ d q₁) (h₂ : LocDvd ℓ d q₂) : LocDvd ℓ d (q₁ + q₂) := by
  rcases h₁.2 with ⟨c₁, hc₁⟩
  rcases h₂.2 with ⟨c₂, hc₂⟩
  have hb : ¬ ℓ ∣ q₁.den * q₂.den := fun h =>
    (hℓ.dvd_mul.mp h).elim h₁.1 h₂.1
  have hb0 : q₁.den * q₂.den ≠ 0 := mul_ne_zero q₁.den_nz q₂.den_nz
  have hcop : Nat.Coprime d (q₁.den * q₂.den) :=
    (locDvd_coprime_den h₁).mul_right (locDvd_coprime_den h₂)
  refine locDvd_of_eq_div hb hb0 hcop (a := c₁ * q₂.den + c₂ * q₁.den) ?_
  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
  have hq1 : q₁ = (d : ℚ) * (c₁ : ℚ) / (q₁.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₁]
    rw [hc₁]; push_cast; ring
  have hq2 : q₂ = (d : ℚ) * (c₂ : ℚ) / (q₂.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₂]
    rw [hc₂]; push_cast; ring
  conv_lhs => rw [hq1, hq2]
  push_cast
  field_simp [hd1, hd2]

private lemma locDvd_sub {ℓ d : ℕ} (hℓ : ℓ.Prime) {q₁ q₂ : ℚ}
    (h₁ : LocDvd ℓ d q₁) (h₂ : LocDvd ℓ d q₂) : LocDvd ℓ d (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact locDvd_add hℓ h₁ (locDvd_neg h₂)

private lemma locDvd_sum {ι : Type*} {ℓ d : ℕ} (hℓ : ℓ.Prime)
    (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, LocDvd ℓ d (f i)) : LocDvd ℓ d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using locDvd_zero hℓ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact locDvd_add hℓ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma locDvd_natCast {ℓ d : ℕ} (hℓ : ℓ.Prime) {n : ℕ} (hd : d ∣ n) :
    LocDvd ℓ d (n : ℚ) := by
  refine ⟨?_, ?_⟩
  · simpa using hℓ.not_dvd_one
  · simpa using Int.ofNat_dvd.mpr hd

private lemma locDvd_mul_pow {ℓ m n : ℕ} (hℓ : ℓ.Prime) {q₁ q₂ : ℚ}
    (h₁ : LocDvd ℓ (ℓ ^ m) q₁) (h₂ : LocDvd ℓ (ℓ ^ n) q₂) :
    LocDvd ℓ (ℓ ^ (m + n)) (q₁ * q₂) := by
  rcases h₁.2 with ⟨c₁, hc₁⟩
  rcases h₂.2 with ⟨c₂, hc₂⟩
  have hb : ¬ ℓ ∣ q₁.den * q₂.den := fun h =>
    (hℓ.dvd_mul.mp h).elim h₁.1 h₂.1
  have hb0 : q₁.den * q₂.den ≠ 0 := mul_ne_zero q₁.den_nz q₂.den_nz
  have hcop : Nat.Coprime (ℓ ^ (m + n)) (q₁.den * q₂.den) :=
    (hℓ.coprime_iff_not_dvd.mpr hb).pow_left (m + n)
  refine locDvd_of_eq_div hb hb0 hcop (a := c₁ * c₂) ?_
  have hq1 : q₁ = ((ℓ ^ m : ℕ) : ℚ) * (c₁ : ℚ) / (q₁.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₁]
    rw [hc₁]; push_cast; ring
  have hq2 : q₂ = ((ℓ ^ n : ℕ) : ℚ) * (c₂ : ℚ) / (q₂.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₂]
    rw [hc₂]; push_cast; ring
  conv_lhs => rw [hq1, hq2]
  push_cast
  rw [pow_add]
  ring

private lemma locDvd_of_mul_prime {ℓ m : ℕ} (hℓ : ℓ.Prime) {q : ℚ}
    (h : LocDvd ℓ (ℓ ^ (m + 1)) ((ℓ : ℚ) * q)) : LocDvd ℓ (ℓ ^ m) q := by
  rcases h.2 with ⟨c, hc⟩
  have hb : ¬ ℓ ∣ ((ℓ : ℚ) * q).den := h.1
  have hb0 : ((ℓ : ℚ) * q).den ≠ 0 := ((ℓ : ℚ) * q).den_nz
  have hcop : Nat.Coprime (ℓ ^ m) ((ℓ : ℚ) * q).den :=
    (hℓ.coprime_iff_not_dvd.mpr hb).pow_left m
  refine locDvd_of_eq_div hb hb0 hcop (a := c) ?_
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hmul : (ℓ : ℚ) * q =
      ((ℓ ^ (m + 1) : ℕ) : ℚ) * (c : ℚ) / (((ℓ : ℚ) * q).den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den ((ℓ : ℚ) * q)]
    rw [hc]; push_cast; ring
  have hmul' : (ℓ : ℚ) * q = (ℓ : ℚ) * (((ℓ ^ m : ℕ) : ℚ) * (c : ℚ) /
      (((ℓ : ℚ) * q).den : ℚ)) := by
    conv_lhs => rw [hmul]
    push_cast
    rw [pow_succ']
    ring
  exact mul_left_cancel₀ hℓ0 hmul'

private lemma not_prime_sq_dvd_den_of_locDvd {ℓ : ℕ} (hℓ : ℓ.Prime) {q : ℚ}
    (h : LocDvd ℓ 1 ((ℓ : ℚ) * q)) : ¬ (ℓ ^ 2 ∣ q.den) := by
  set r := (ℓ : ℚ) * q
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hr0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq : q = (r.num : ℚ) / ((ℓ * r.den : ℕ) : ℚ) := by
    have hr : (ℓ : ℚ) * q = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    push_cast
    field_simp [hℓ0, hr0] at hr ⊢
    linarith
  have hdvd : q.den ∣ ℓ * r.den := by
    have hmulq : (q.num : ℚ) * ((ℓ * r.den : ℕ) : ℚ) = (r.num : ℚ) * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) = (r.num : ℚ) / ((ℓ * r.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den, hq]
      have hb0 : ((ℓ * r.den : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero hℓ.ne_zero r.den_nz)
      field_simp [Nat.cast_ne_zero.mpr q.den_nz, hb0] at h1
      linarith
    have hmul : q.num * ((ℓ * r.den : ℕ) : ℤ) = r.num * (q.den : ℤ) := by
      exact_mod_cast hmulq
    have hdvd_int : (q.den : ℤ) ∣ q.num * ((ℓ * r.den : ℕ) : ℤ) :=
      ⟨r.num, by linarith⟩
    have hcop_int : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced.symm
    exact Int.ofNat_dvd.mp (hcop_int.dvd_of_dvd_mul_left hdvd_int)
  intro hsq
  have h1 : ℓ * ℓ ∣ ℓ * r.den := by
    rw [← sq]
    exact dvd_trans hsq hdvd
  exact h.1 ((Nat.mul_dvd_mul_iff_left hℓ.pos).mp h1)

private lemma faulhaber_bernoulli_diff (n k : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℚ) ^ k) - (n : ℚ) * bernoulli k =
      ∑ i ∈ Finset.range k,
        (k.choose i : ℚ) * bernoulli i * ((n : ℚ) ^ (k + 1 - i) / (k + 1 - i : ℚ)) := by
  rw [sum_range_pow n k, Finset.sum_range_succ]
  have hlast :
      bernoulli k * ((k + 1).choose k : ℚ) * (n : ℚ) ^ (k + 1 - k) / ((k : ℚ) + 1) =
        (n : ℚ) * bernoulli k := by
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
    push_cast
    field_simp [hk1]
  rw [hlast, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hm : ((k + 1 - i : ℕ) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  have hchoose_nat : (k + 1) * k.choose i = (k + 1).choose i * (k + 1 - i) := by
    rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_right_eq]
  have hchoose : ((k : ℚ) + 1) * (k.choose i : ℚ) =
      ((k + 1).choose i : ℚ) * ((k + 1 - i : ℕ) : ℚ) := by
    exact_mod_cast hchoose_nat
  have hcast : (k : ℚ) + 1 - (i : ℚ) = ((k + 1 - i : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : i ≤ k + 1)]
    push_cast
    ring
  rw [hcast]
  field_simp [hk1, hm]
  linear_combination bernoulli i * (n : ℚ) ^ (k + 1 - i) * hchoose.symm

private lemma pow_div_self_locDvd {ℓ m e : ℕ} (hℓ : ℓ.Prime) (hm : 0 < m)
    (he : m.factorization ℓ + e ≤ m - 1) :
    LocDvd ℓ (ℓ ^ e) ((ℓ : ℚ) ^ (m - 1) / (m : ℚ)) := by
  set v := m.factorization ℓ
  set b := m / ℓ ^ v
  have hmb : ℓ ^ v * b = m := Nat.ordProj_mul_ordCompl_eq_self m ℓ
  have hcop_b : ℓ.Coprime b := Nat.coprime_ordCompl hℓ hm.ne'
  have hb : ¬ ℓ ∣ b := hℓ.coprime_iff_not_dvd.mp hcop_b
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmb
    omega
  have hcop : Nat.Coprime (ℓ ^ e) b := hcop_b.pow_left e
  refine locDvd_of_eq_div hb hb0 hcop (a := (ℓ ^ (m - 1 - v - e) : ℕ)) ?_
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hb0q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hmbq : (m : ℚ) = (ℓ : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hmb.symm
  have hexp : m - 1 = v + e + (m - 1 - v - e) := by omega
  conv_lhs => rw [hmbq, hexp]
  push_cast
  rw [pow_add, pow_add]
  field_simp [hℓ0, hb0q]

private lemma add_one_le_pow {ℓ v : ℕ} (hℓ : 2 ≤ ℓ) : v + 1 ≤ ℓ ^ v := by
  induction v with
  | zero => simp
  | succ n ih =>
    have h1 : ℓ ^ n ≥ 1 := Nat.one_le_pow n ℓ (by omega)
    calc n + 1 + 1 ≤ ℓ ^ n + 1 := by omega
      _ ≤ ℓ ^ n + ℓ ^ n := by omega
      _ = 2 * ℓ ^ n := by ring
      _ ≤ ℓ * ℓ ^ n := Nat.mul_le_mul_right _ hℓ
      _ = ℓ ^ (n + 1) := by rw [pow_succ']

private lemma add_two_le_pow {ℓ v : ℕ} (hℓ : 2 ≤ ℓ) (hv : 2 ≤ v) :
    v + 2 ≤ ℓ ^ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  induction k with
  | zero =>
    calc 2 + 0 + 2 = 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left hℓ 2
  | succ n ih =>
    have h1 : ℓ ^ (2 + n) ≥ 1 := Nat.one_le_pow _ ℓ (by omega)
    calc 2 + (n + 1) + 2 = (2 + n + 2) + 1 := by omega
      _ ≤ ℓ ^ (2 + n) + ℓ ^ (2 + n) := by omega
      _ = 2 * ℓ ^ (2 + n) := by ring
      _ ≤ ℓ * ℓ ^ (2 + n) := Nat.mul_le_mul_right _ hℓ
      _ = ℓ ^ (2 + (n + 1)) := by rw [← Nat.add_assoc, pow_succ']

private lemma add_three_le_pow {r v : ℕ} (hr : 5 ≤ r) (hv : 2 ≤ v) : v + 3 ≤ r ^ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  induction k with
  | zero =>
    calc 2 + 0 + 3 = 5 := by norm_num
      _ ≤ 5 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
  | succ n ih =>
    have h1 : r ^ (2 + n) ≥ 1 := Nat.one_le_pow _ r (by omega)
    calc 2 + (n + 1) + 3 = (2 + n + 3) + 1 := by omega
      _ ≤ r ^ (2 + n) + r ^ (2 + n) := by omega
      _ = 2 * r ^ (2 + n) := by ring
      _ ≤ r * r ^ (2 + n) := Nat.mul_le_mul_right _ (by omega)
      _ = r ^ (2 + (n + 1)) := by rw [← Nat.add_assoc, pow_succ']

private lemma locDvd_prime_mul_bernoulli {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ k : ℕ, LocDvd ℓ 1 ((ℓ : ℚ) * bernoulli k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hdiff := faulhaber_bernoulli_diff ℓ k
    have hrhs : LocDvd ℓ 1 (∑ i ∈ Finset.range k,
        (k.choose i : ℚ) * bernoulli i * ((ℓ : ℚ) ^ (k + 1 - i) / (k + 1 - i : ℚ))) := by
      refine locDvd_sum hℓ _ _ fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      set m := k + 1 - i
      have hm2 : 2 ≤ m := by omega
      have hterm :
          (k.choose i : ℚ) * bernoulli i * ((ℓ : ℚ) ^ m / (m : ℚ)) =
            ((k.choose i : ℚ) * ((ℓ : ℚ) * bernoulli i)) *
              ((ℓ : ℚ) ^ (m - 1) / (m : ℚ)) := by
        have hpow : (ℓ : ℚ) ^ m = (ℓ : ℚ) * (ℓ : ℚ) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow]
        ring
      rw [show (k : ℚ) + 1 - (i : ℚ) = (m : ℚ) by
        rw [Nat.cast_sub (by omega : i ≤ k + 1)]; push_cast; ring]
      rw [hterm]
      have h1 : LocDvd ℓ (ℓ ^ 0) (k.choose i : ℚ) := by
        simpa using locDvd_natCast hℓ (one_dvd (k.choose i))
      have h2 : LocDvd ℓ (ℓ ^ 0) ((ℓ : ℚ) * bernoulli i) := by
        simpa using ih i hik
      have h3 : LocDvd ℓ (ℓ ^ 0) ((ℓ : ℚ) ^ (m - 1) / (m : ℚ)) := by
        refine pow_div_self_locDvd hℓ (by omega) ?_
        have hle : ℓ ^ m.factorization ℓ ≤ m :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m ℓ)
        have hpow : m.factorization ℓ + 1 ≤ ℓ ^ m.factorization ℓ :=
          add_one_le_pow hℓ.two_le
        omega
      simpa using locDvd_mul_pow hℓ (locDvd_mul_pow hℓ h1 h2) h3
    have hsum_int : LocDvd ℓ 1 (∑ j ∈ Finset.range ℓ, (j : ℚ) ^ k) := by
      have : (∑ j ∈ Finset.range ℓ, (j : ℚ) ^ k) =
          ((∑ j ∈ Finset.range ℓ, j ^ k : ℕ) : ℚ) := by
        push_cast; rfl
      rw [this]
      exact locDvd_natCast hℓ (one_dvd _)
    have heq : (ℓ : ℚ) * bernoulli k =
        (∑ j ∈ Finset.range ℓ, (j : ℚ) ^ k) -
          (∑ i ∈ Finset.range k,
            (k.choose i : ℚ) * bernoulli i *
              ((ℓ : ℚ) ^ (k + 1 - i) / (k + 1 - i : ℚ))) := by
      linarith
    rw [heq]
    exact locDvd_sub hℓ hsum_int hrhs

private lemma not_prime_sq_dvd_bernoulli_den {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    ¬ (ℓ ^ 2 ∣ (bernoulli k).den) :=
  not_prime_sq_dvd_den_of_locDvd hℓ (locDvd_prime_mul_bernoulli hℓ k)

private lemma bernoulli_mul_prime_sub_sum_dvd {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hk_even : Even k) (hk2 : 2 ≤ k) :
    LocDvd ℓ ℓ ((ℓ : ℚ) * bernoulli k - ∑ j ∈ Finset.range ℓ, (j : ℚ) ^ k) := by
  have hdiff := faulhaber_bernoulli_diff ℓ k
  have hneg : (ℓ : ℚ) * bernoulli k - ∑ j ∈ Finset.range ℓ, (j : ℚ) ^ k =
      -(∑ i ∈ Finset.range k,
        (k.choose i : ℚ) * bernoulli i * ((ℓ : ℚ) ^ (k + 1 - i) / (k + 1 - i : ℚ))) := by
    linarith
  rw [hneg]
  refine locDvd_neg (locDvd_sum hℓ _ _ fun i hi => ?_)
  have hik : i < k := Finset.mem_range.mp hi
  set m := k + 1 - i
  rw [show (k : ℚ) + 1 - (i : ℚ) = (m : ℚ) by
    rw [Nat.cast_sub (by omega : i ≤ k + 1)]; push_cast; ring]
  by_cases hm2 : m = 2
  · have hi_eq : i = k - 1 := by omega
    by_cases hk_eq2 : k = 2
    · have hi1 : i = 1 := by omega
      subst hk_eq2 hi1
      rw [hm2]
      have hval : (Nat.choose 2 1 : ℚ) * bernoulli 1 * ((ℓ : ℚ) ^ 2 / (2 : ℚ)) =
          -((ℓ : ℚ) ^ 2 / 2) := by
        rw [bernoulli_one]; norm_num
      rw [show ((2 : ℕ) : ℚ) = (2 : ℚ) by rfl, hval]
      refine locDvd_neg ?_
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        have : (((2 : ℕ) : ℚ) ^ 2 / 2) = ((2 : ℕ) : ℚ) := by norm_num
        rw [this]
        exact locDvd_natCast hℓ dvd_rfl
      · have hnot2 : ¬ ℓ ∣ 2 := fun h =>
          hℓ2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) hℓ.two_le)
        refine locDvd_of_eq_div hnot2 (by norm_num)
          (hℓ.coprime_iff_not_dvd.mpr hnot2) (a := ℓ) ?_
        push_cast; ring
    · have hi_odd : Odd i := by
        rcases hk_even with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      have hi_gt1 : 1 < i := by omega
      rw [bernoulli_eq_zero_of_odd hi_odd hi_gt1, mul_zero, zero_mul]
      exact locDvd_zero hℓ
  · have hm3 : 3 ≤ m := by omega
    have hterm :
        (k.choose i : ℚ) * bernoulli i * ((ℓ : ℚ) ^ m / (m : ℚ)) =
          ((k.choose i : ℚ) * ((ℓ : ℚ) * bernoulli i)) *
            ((ℓ : ℚ) ^ (m - 1) / (m : ℚ)) := by
      have hpow : (ℓ : ℚ) ^ m = (ℓ : ℚ) * (ℓ : ℚ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]
      ring
    rw [hterm]
    have h1 : LocDvd ℓ (ℓ ^ 0) (k.choose i : ℚ) := by
      simpa using locDvd_natCast hℓ (one_dvd (k.choose i))
    have h2 : LocDvd ℓ (ℓ ^ 0) ((ℓ : ℚ) * bernoulli i) := by
      simpa using locDvd_prime_mul_bernoulli hℓ i
    have h3 : LocDvd ℓ (ℓ ^ 1) ((ℓ : ℚ) ^ (m - 1) / (m : ℚ)) := by
      refine pow_div_self_locDvd hℓ (by omega) ?_
      set v := m.factorization ℓ
      by_cases hv : v ≤ 1
      · omega
      · have hle : ℓ ^ v ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m ℓ)
        have hpow : v + 2 ≤ ℓ ^ v := add_two_le_pow hℓ.two_le (by omega)
        omega
    simpa using locDvd_mul_pow hℓ (locDvd_mul_pow hℓ h1 h2) h3

private lemma sum_zmod_pow_eq_zero_iff {ℓ k : ℕ} [Fact ℓ.Prime] (hk : 1 ≤ k) :
    (∑ x : ZMod ℓ, x ^ k) = 0 ↔ ¬ ((ℓ - 1) ∣ k) := by
  have hℓ : ℓ.Prime := Fact.out
  constructor
  · intro hsum hdvd
    rcases hdvd with ⟨m, hm⟩
    have hval :
        ∑ x : ZMod ℓ, x ^ k =
          ∑ x ∈ (Finset.univ : Finset (ZMod ℓ)).erase 0, (1 : ZMod ℓ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ))]
      rw [zero_pow (by omega : k ≠ 0), zero_add]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [hm, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
    rw [hval, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hne : ((ℓ - 1 : ℕ) : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hpos : 0 < ℓ - 1 := by have := hℓ.two_le; omega
      have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd hpos hd
      omega
    exact hne hsum
  · intro hndvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
    have hord : orderOf g = ℓ - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hgk_ne : g ^ k ≠ 1 := by
      intro h1
      have : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at this
      exact hndvd this
    have hak_ne : ((g : ZMod ℓ) ^ k) ≠ 1 := by
      intro h1
      apply hgk_ne
      ext
      simpa using h1
    have hmul : (g : ZMod ℓ) ^ k * (∑ x : ZMod ℓ, x ^ k) = ∑ x : ZMod ℓ, x ^ k := by
      rw [Finset.mul_sum]
      have : ∀ x : ZMod ℓ, (g : ZMod ℓ) ^ k * x ^ k = ((g : ZMod ℓ) * x) ^ k :=
        fun x => (mul_pow _ _ _).symm
      simp_rw [this]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod ℓ) g.ne_zero) _ _ (fun _ => rfl)
    have hzero : ((g : ZMod ℓ) ^ k - 1) * (∑ x : ZMod ℓ, x ^ k) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hak_ne)

private lemma prime_dvd_sum_range_pow_iff {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) :
    ℓ ∣ (∑ j ∈ Finset.range ℓ, j ^ k) ↔ ¬ ((ℓ - 1) ∣ k) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hcast :
      ((∑ j ∈ Finset.range ℓ, j ^ k : ℕ) : ZMod ℓ) = ∑ x : ZMod ℓ, x ^ k := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun j => (j : ZMod ℓ) ^ k) ℓ]
    cases ℓ with
    | zero => exact absurd rfl hℓ.ne_zero
    | succ n =>
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ((j : ℕ) : ZMod (n + 1)) = (show ZMod (n + 1) from j) :=
        ZMod.natCast_zmod_val (show ZMod (n + 1) from j)
      exact congrArg (· ^ k) hj
  rw [hcast]
  exact sum_zmod_pow_eq_zero_iff hk

private lemma bernoulli_den_dvd_iff {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hk_even : Even k) (hk2 : 2 ≤ k) :
    ℓ ∣ (bernoulli k).den ↔ (ℓ - 1) ∣ k := by
  set S : ℕ := ∑ j ∈ Finset.range ℓ, j ^ k
  have hd : LocDvd ℓ ℓ ((ℓ : ℚ) * bernoulli k - (S : ℚ)) := by
    have hS : (S : ℚ) = ∑ j ∈ Finset.range ℓ, (j : ℚ) ^ k := by
      dsimp only [S]; push_cast; rfl
    rw [hS]
    exact bernoulli_mul_prime_sub_sum_dvd hℓ hk_even hk2
  have hiff : ℓ ∣ (bernoulli k).den ↔ ¬ (ℓ ∣ S) := by
    constructor
    · intro hden hdvdS
      have hS_loc : LocDvd ℓ ℓ (S : ℚ) := locDvd_natCast hℓ hdvdS
      have hmul_loc : LocDvd ℓ ℓ ((ℓ : ℚ) * bernoulli k) := by
        have : (ℓ : ℚ) * bernoulli k =
            ((ℓ : ℚ) * bernoulli k - (S : ℚ)) + (S : ℚ) := by ring
        rw [this]
        exact locDvd_add hℓ hd hS_loc
      have hB_loc : LocDvd ℓ 1 (bernoulli k) := by
        simpa using locDvd_of_mul_prime (m := 0) hℓ (by simpa using hmul_loc)
      exact hB_loc.1 hden
    · intro hndvdS
      by_contra hnden
      have hB_loc : LocDvd ℓ (ℓ ^ 0) (bernoulli k) := ⟨hnden, by simp⟩
      have hℓ_loc : LocDvd ℓ (ℓ ^ 1) (ℓ : ℚ) := by
        simpa using locDvd_natCast hℓ (dvd_refl ℓ)
      have hmul_loc : LocDvd ℓ ℓ ((ℓ : ℚ) * bernoulli k) := by
        simpa using locDvd_mul_pow hℓ hℓ_loc hB_loc
      have hS_loc : LocDvd ℓ ℓ (S : ℚ) := by
        have : (S : ℚ) =
            (ℓ : ℚ) * bernoulli k - ((ℓ : ℚ) * bernoulli k - (S : ℚ)) := by ring
        rw [this]
        exact locDvd_sub hℓ hmul_loc hd
      have hdvdS : ℓ ∣ S := Int.ofNat_dvd.mp (by simpa using hS_loc.2)
      exact hndvdS hdvdS
  rw [hiff, prime_dvd_sum_range_pow_iff hℓ (by omega), not_not]

private lemma faulhaber_mod_prime_sq {r k : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hk_even : Even k) (hk2 : 2 ≤ k) :
    LocDvd r (r ^ 2) ((r : ℚ) * bernoulli k - ∑ j ∈ Finset.range r, (j : ℚ) ^ k) := by
  have hr5 : 5 ≤ r := by
    have := hr.eq_two_or_odd
    omega
  have hdiff := faulhaber_bernoulli_diff r k
  have hneg : (r : ℚ) * bernoulli k - ∑ j ∈ Finset.range r, (j : ℚ) ^ k =
      -(∑ i ∈ Finset.range k,
        (k.choose i : ℚ) * bernoulli i * ((r : ℚ) ^ (k + 1 - i) / (k + 1 - i : ℚ))) := by
    linarith
  rw [hneg]
  refine locDvd_neg (locDvd_sum hr _ _ fun i hi => ?_)
  have hik : i < k := Finset.mem_range.mp hi
  set m := k + 1 - i
  rw [show (k : ℚ) + 1 - (i : ℚ) = (m : ℚ) by
    rw [Nat.cast_sub (by omega : i ≤ k + 1)]; push_cast; ring]
  by_cases hm2 : m = 2
  · have hi_eq : i = k - 1 := by omega
    by_cases hk_eq2 : k = 2
    · have hi1 : i = 1 := by omega
      subst hk_eq2 hi1
      rw [hm2]
      have hval : (Nat.choose 2 1 : ℚ) * bernoulli 1 * ((r : ℚ) ^ 2 / (2 : ℚ)) =
          -((r : ℚ) ^ 2 / 2) := by
        rw [bernoulli_one]; norm_num
      rw [show ((2 : ℕ) : ℚ) = (2 : ℚ) by rfl, hval]
      refine locDvd_neg ?_
      have hnot2 : ¬ r ∣ 2 := fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
      refine locDvd_of_eq_div hnot2 (by norm_num)
        ((hr.coprime_iff_not_dvd.mpr hnot2).pow_left 2) (a := 1) ?_
      push_cast; ring
    · have hi_odd : Odd i := by
        rcases hk_even with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      have hi_gt1 : 1 < i := by omega
      rw [bernoulli_eq_zero_of_odd hi_odd hi_gt1, mul_zero, zero_mul]
      exact locDvd_zero hr
  · have hm3 : 3 ≤ m := by omega
    have hterm :
        (k.choose i : ℚ) * bernoulli i * ((r : ℚ) ^ m / (m : ℚ)) =
          ((k.choose i : ℚ) * ((r : ℚ) * bernoulli i)) * ((r : ℚ) ^ (m - 1) / (m : ℚ)) := by
      have hpow : (r : ℚ) ^ m = (r : ℚ) * (r : ℚ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]
      ring
    rw [hterm]
    have h1 : LocDvd r (r ^ 0) (k.choose i : ℚ) := by
      simpa using locDvd_natCast hr (one_dvd (k.choose i))
    have h2 : LocDvd r (r ^ 0) ((r : ℚ) * bernoulli i) := by
      simpa using locDvd_prime_mul_bernoulli hr i
    have h3 : LocDvd r (r ^ 2) ((r : ℚ) ^ (m - 1) / (m : ℚ)) := by
      refine pow_div_self_locDvd hr (by omega) ?_
      set v := m.factorization r
      by_cases hv0 : v = 0
      · omega
      · by_cases hv1 : v = 1
        · have hle : r ^ v ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m r)
          rw [hv1, pow_one] at hle
          omega
        · have hle : r ^ v ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m r)
          have hpow : v + 3 ≤ r ^ v := add_three_le_pow hr5 (by omega)
          omega
    simpa using locDvd_mul_pow hr (locDvd_mul_pow hr h1 h2) h3

private lemma faulhaber_int_dvd_of_locDvd {r k : ℕ} (hr : r.Prime)
    (h : LocDvd r (r ^ 2) ((r : ℚ) * bernoulli k - ∑ j ∈ Finset.range r, (j : ℚ) ^ k)) :
    (r ^ 2 : ℤ) ∣
      ((bernoulli k).den : ℤ) * (∑ j ∈ Finset.range r, (j : ℤ) ^ k) -
      (r : ℤ) * (bernoulli k).num := by
  set b := bernoulli k
  set q := (r : ℚ) * b - ∑ j ∈ Finset.range r, (j : ℚ) ^ k
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hbden0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have hmulq : (q.num : ℚ) * (b.den : ℚ) =
      (q.den : ℚ) * ((r : ℚ) * (b.num : ℚ) -
        (b.den : ℚ) * (∑ j ∈ Finset.range r, (j : ℚ) ^ k)) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) =
        (r : ℚ) * ((b.num : ℚ) / (b.den : ℚ)) - ∑ j ∈ Finset.range r, (j : ℚ) ^ k := by
      rw [Rat.num_div_den q, Rat.num_div_den b]
    field_simp [hqden0, hbden0] at h1
    linarith
  have hmul : q.num * (b.den : ℤ) =
      (q.den : ℤ) * ((r : ℤ) * b.num -
        (b.den : ℤ) * (∑ j ∈ Finset.range r, (j : ℤ) ^ k)) := by
    exact_mod_cast hmulq
  have hdvd : (r ^ 2 : ℤ) ∣
      (q.den : ℤ) * ((r : ℤ) * b.num -
        (b.den : ℤ) * (∑ j ∈ Finset.range r, (j : ℤ) ^ k)) := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (by exact_mod_cast h.2) _
  have hcop : IsCoprime (r ^ 2 : ℤ) (q.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (hr.coprime_iff_not_dvd.mpr h.1).pow_left 2
  have hdvd' := hcop.dvd_of_dvd_mul_left hdvd
  simpa [neg_sub] using dvd_neg.mpr hdvd'

private lemma bernoulli_two_mul_den_eq_six (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime)
    (h3 : 3 < p) : (bernoulli (2 * p)).den = 6 := by
  have heven : Even (2 * p) := ⟨p, by ring⟩
  have h2le : 2 ≤ 2 * p := by omega
  have hprimes : ∀ r, r.Prime → r - 1 ∣ 2 * p → r = 2 ∨ r = 3 :=
    fun r hr hdvd => primes_sub_one_dvd_two_mul hp hp' h3 hr hdvd
  have hsqfree : ∀ ℓ, ℓ.Prime → ¬ ℓ ^ 2 ∣ (bernoulli (2 * p)).den :=
    fun ℓ hℓ => not_prime_sq_dvd_bernoulli_den hℓ (2 * p)
  have hdvd_iff : ∀ ℓ, ℓ.Prime → (ℓ ∣ (bernoulli (2 * p)).den ↔ ℓ - 1 ∣ 2 * p) :=
    fun ℓ hℓ => bernoulli_den_dvd_iff hℓ heven h2le
  set d := (bernoulli (2 * p)).den
  have hd_ne : d ≠ 0 := (bernoulli (2 * p)).den_nz
  have h2 : 2 ∣ d := (hdvd_iff 2 Nat.prime_two).mpr (one_dvd _)
  have h3d : 3 ∣ d := (hdvd_iff 3 Nat.prime_three).mpr (dvd_mul_right 2 p)
  have h6 : 6 ∣ d := by
    have hcop : Nat.Coprime 2 3 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h2 h3d
  rcases h6 with ⟨k, hk⟩
  have hk_eq : k = 1 := by
    by_contra hk1
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      exact hd_ne hk
    obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
    have hrd : r ∣ d := by
      rw [hk]
      exact dvd_mul_of_dvd_right hrk 6
    have hr23 : r = 2 ∨ r = 3 := hprimes r hr ((hdvd_iff r hr).mp hrd)
    rcases hr23 with rfl | rfl
    · apply hsqfree 2 Nat.prime_two
      rw [hk]
      rcases hrk with ⟨m, rfl⟩
      exact ⟨3 * m, by ring⟩
    · apply hsqfree 3 Nat.prime_three
      rw [hk]
      rcases hrk with ⟨m, rfl⟩
      exact ⟨2 * m, by ring⟩
  rw [hk, hk_eq, mul_one]

private lemma six_mul_sum_sq (n : ℕ) :
    6 * (∑ j ∈ Finset.range n, (j : ℤ) ^ 2) =
    ((n : ℤ) - 1) * (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_pow_succ_mod_prime_sq (q : ℕ) (hq : q.Prime)
    (hq2 : q ^ 2 ∣ ∑ j ∈ Finset.range q, j ^ (2 * q)) :
    (q ^ 2 : ℤ) ∣ 12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) - q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hterm : ∀ j ∈ Finset.range q,
      (q ^ 2 : ℤ) ∣ (j : ℤ) ^ (2 * q) - 2 * (j : ℤ) ^ (q + 1) + (j : ℤ) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      have h2q : 2 * q ≠ 0 := by omega
      simp [zero_pow h2q]
    · have hj_ne : (j : ZMod q) ≠ 0 := by
        intro hzero
        rw [ZMod.natCast_eq_zero_iff] at hzero
        exact hj0 (Nat.eq_zero_of_dvd_of_lt hzero hj)
      have hflt : (j : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hj_ne
      have hdvd_q : (q : ℤ) ∣ (j : ℤ) ^ (q - 1) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hflt, sub_self]
      have hdvd_q2 : (q ^ 2 : ℤ) ∣ ((j : ℤ) ^ (q - 1) - 1) ^ 2 := by
        rcases hdvd_q with ⟨c, hc⟩
        exact ⟨c ^ 2, by rw [hc]; ring⟩
      have hmul : (q ^ 2 : ℤ) ∣ (j : ℤ) ^ 2 * ((j : ℤ) ^ (q - 1) - 1) ^ 2 :=
        dvd_mul_of_dvd_right hdvd_q2 _
      have hexp : (j : ℤ) ^ 2 * ((j : ℤ) ^ (q - 1) - 1) ^ 2 =
          (j : ℤ) ^ (2 * q) - 2 * (j : ℤ) ^ (q + 1) + (j : ℤ) ^ 2 := by
        have h1 : (j : ℤ) ^ 2 * ((j : ℤ) ^ (q - 1)) ^ 2 = (j : ℤ) ^ (2 * q) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        have h2 : (j : ℤ) ^ 2 * (j : ℤ) ^ (q - 1) = (j : ℤ) ^ (q + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc (j : ℤ) ^ 2 * ((j : ℤ) ^ (q - 1) - 1) ^ 2
            = (j : ℤ) ^ 2 * ((j : ℤ) ^ (q - 1)) ^ 2 -
                2 * ((j : ℤ) ^ 2 * (j : ℤ) ^ (q - 1)) + (j : ℤ) ^ 2 := by ring
          _ = (j : ℤ) ^ (2 * q) - 2 * (j : ℤ) ^ (q + 1) + (j : ℤ) ^ 2 := by rw [h1, h2]
      rwa [hexp] at hmul
  have hsum := Finset.dvd_sum hterm
  have hsplit : ∑ j ∈ Finset.range q,
      ((j : ℤ) ^ (2 * q) - 2 * (j : ℤ) ^ (q + 1) + (j : ℤ) ^ 2) =
      (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) -
      2 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) +
      (∑ j ∈ Finset.range q, (j : ℤ) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit] at hsum
  have hsum6 : (q ^ 2 : ℤ) ∣
      6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) -
      12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) +
      6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2) := by
    have h := dvd_mul_of_dvd_right hsum 6
    have heq : 6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) -
        12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) +
        6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2) =
        6 * ((∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) -
        2 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) +
        (∑ j ∈ Finset.range q, (j : ℤ) ^ 2)) := by ring
    rw [heq]
    exact h
  have hq2_int : (q ^ 2 : ℤ) ∣ ∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q) := by
    have := Int.ofNat_dvd.mpr hq2
    simpa [Nat.cast_sum] using this
  have hsq : (q ^ 2 : ℤ) ∣ 6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2) - q := by
    rw [six_mul_sum_sq]
    exact ⟨2 * (q : ℤ) - 3, by ring⟩
  have hcomb : (q ^ 2 : ℤ) ∣
      (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) +
      (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2) - q)) -
      (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) -
      12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) +
      6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2)) :=
    dvd_sub (dvd_add (dvd_mul_of_dvd_right hq2_int 6) hsq) hsum6
  have heq : 12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) - q =
      (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) +
      (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2) - q)) -
      (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (2 * q)) -
      12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) +
      6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ 2)) := by ring
  rw [heq]
  exact hcomb

private lemma num_dvd_and_not_dvd (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p)
    (hden : (bernoulli (2 * p)).den = 6) :
    (p : ℤ) ∣ (bernoulli (2 * p)).num ∧
    ¬ ((2 * p - 1 : ℤ) ∣ (bernoulli (2 * p)).num) := by
  have heven : Even (2 * p) := ⟨p, by ring⟩
  have h2le : 2 ≤ 2 * p := by omega
  have hq3 : 3 < 2 * p - 1 := by omega
  have hfaul_p := faulhaber_int_dvd_of_locDvd hp (faulhaber_mod_prime_sq hp h3 heven h2le)
  have hfaul_q := faulhaber_int_dvd_of_locDvd hp' (faulhaber_mod_prime_sq hp' hq3 heven h2le)
  have hsum_p := prime_sq_dvd_sum_range_pow_two_mul hp h3
  have hsum_q := prime_sq_dvd_sum_range_pow_two_mul hp' hq3
  constructor
  · rw [hden] at hfaul_p
    norm_num at hfaul_p
    have hsum_p_int : (p ^ 2 : ℤ) ∣ ∑ j ∈ Finset.range p, (j : ℤ) ^ (2 * p) := by
      have := Int.ofNat_dvd.mpr hsum_p
      simpa [Nat.cast_sum] using this
    have hp2_num : (p ^ 2 : ℤ) ∣ (p : ℤ) * (bernoulli (2 * p)).num := by
      have hsub := dvd_sub (dvd_mul_of_dvd_right hsum_p_int 6) hfaul_p
      have heq : (p : ℤ) * (bernoulli (2 * p)).num =
          6 * (∑ j ∈ Finset.range p, (j : ℤ) ^ (2 * p)) -
          (6 * (∑ j ∈ Finset.range p, (j : ℤ) ^ (2 * p)) -
          (p : ℤ) * (bernoulli (2 * p)).num) := by ring
      rw [heq]
      exact hsub
    have hp_ne : (p : ℤ) ≠ 0 := by positivity
    rw [sq] at hp2_num
    exact (mul_dvd_mul_iff_left hp_ne).mp hp2_num
  · set q := 2 * p - 1 with hq_def
    have h2p_eq : 2 * p = q + 1 := by omega
    have hq_cast : (q : ℤ) = 2 * (p : ℤ) - 1 := by omega
    rw [hden, h2p_eq] at hfaul_q
    norm_num at hfaul_q
    have hfaul_q2 : (q ^ 2 : ℤ) ∣
        12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) -
        2 * (q : ℤ) * (bernoulli (q + 1)).num := by
      have h := dvd_mul_of_dvd_right hfaul_q 2
      have heq : 12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) -
          2 * (q : ℤ) * (bernoulli (q + 1)).num =
          2 * (6 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) -
          (q : ℤ) * (bernoulli (q + 1)).num) := by ring
      rw [heq]
      exact h
    have hpow := sum_pow_succ_mod_prime_sq q hp' hsum_q
    have hdiff : (q ^ 2 : ℤ) ∣ (q : ℤ) * (2 * (bernoulli (q + 1)).num - 1) := by
      have h := dvd_sub hpow hfaul_q2
      have heq : (q : ℤ) * (2 * (bernoulli (q + 1)).num - 1) =
          (12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) - (q : ℤ)) -
          (12 * (∑ j ∈ Finset.range q, (j : ℤ) ^ (q + 1)) -
          2 * (q : ℤ) * (bernoulli (q + 1)).num) := by ring
      rw [heq]
      exact h
    have hq_ne : (q : ℤ) ≠ 0 := by positivity
    have hq_dvd : (q : ℤ) ∣ 2 * (bernoulli (q + 1)).num - 1 := by
      rw [sq] at hdiff
      exact (mul_dvd_mul_iff_left hq_ne).mp hdiff
    intro hdvd
    rw [← hq_cast, h2p_eq] at hdvd
    have h1 : (q : ℤ) ∣ 1 := by
      have h := dvd_sub (dvd_mul_of_dvd_right hdvd 2) hq_dvd
      have heq : (1 : ℤ) = 2 * (bernoulli (q + 1)).num -
          (2 * (bernoulli (q + 1)).num - 1) := by ring
      rw [heq]
      exact h
    have hq_dvd_nat : q ∣ 1 := Int.ofNat_dvd.mp h1
    exact hp'.not_dvd_one hq_dvd_nat

private lemma bernoulli_div_den_eq (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p)
    (hden : (bernoulli (2 * p)).den = 6)
    (hdvd : (p : ℤ) ∣ (bernoulli (2 * p)).num)
    (hndvd : ¬ ((2 * p - 1 : ℤ) ∣ (bernoulli (2 * p)).num)) :
    (bernoulli (2 * p) / ((2 * p * (2 * p - 1) : ℕ) : ℚ)).den = 12 * (2 * p - 1) := by
  set b := bernoulli (2 * p)
  rcases hdvd with ⟨m, hm⟩
  have hq_pos : 0 < 2 * p - 1 := by omega
  have hp_pos : 0 < p := hp.pos
  have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
  have hdiv_eq : b / ((2 * p * (2 * p - 1) : ℕ) : ℚ) =
      (m : ℚ) / ((12 * (2 * p - 1) : ℕ) : ℚ) := by
    rw [hb_eq, hden, hm]
    push_cast
    have hp_ne : (p : ℚ) ≠ 0 := by positivity
    have hq_ne : ((2 * p - 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hdiv_eq]
  have hcop6 : Nat.Coprime m.natAbs 6 := by
    have hred : Nat.Coprime b.num.natAbs 6 := hden ▸ b.reduced
    have hmdvd : m.natAbs ∣ b.num.natAbs := by
      rw [hm, Int.natAbs_mul]
      exact dvd_mul_left _ _
    exact hred.coprime_dvd_left hmdvd
  have hcop2 : Nat.Coprime m.natAbs 2 := hcop6.coprime_dvd_right (by decide)
  have hcop12 : Nat.Coprime m.natAbs 12 := by
    have : 12 = 2 * 6 := by decide
    rw [this]
    exact hcop2.mul_right hcop6
  have hcop_q : Nat.Coprime m.natAbs (2 * p - 1) := by
    rw [Nat.coprime_comm]
    refine hp'.coprime_iff_not_dvd.mpr ?_
    intro hqm
    apply hndvd
    rw [hm]
    have hqm_int : ((2 * p - 1 : ℕ) : ℤ) ∣ m := Int.natCast_dvd.mpr hqm
    have hq_cast : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
    rw [hq_cast] at hqm_int
    exact dvd_mul_of_dvd_right hqm_int (p : ℤ)
  have hcop_all : Nat.Coprime m.natAbs (12 * (2 * p - 1)) := hcop12.mul_right hcop_q
  have hD_ne : (12 * (2 * p - 1) : ℕ) ≠ 0 := by omega
  let r : ℚ := ⟨m, 12 * (2 * p - 1), hD_ne, hcop_all⟩
  have hrat : (m : ℚ) / ((12 * (2 * p - 1) : ℕ) : ℚ) = r := Rat.num_div_den r
  rw [hrat]

end OeisA46969Helpers

@[expose] public section

namespace OeisA46969

theorem conjecture1_proof (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (a p / 12).Prime := by
  have hden := bernoulli_two_mul_den_eq_six p hp hp' h3
  obtain ⟨hdvd, hndvd⟩ := num_dvd_and_not_dvd p hp hp' h3 hden
  have ha : a p = 12 * (2 * p - 1) := by
    simp only [a, show p ≠ 0 by omega, ↓reduceIte]
    exact bernoulli_div_den_eq p hp hp' h3 hden hdvd hndvd
  rw [ha, Nat.mul_div_cancel_left _ (by decide : 0 < 12)]
  exact hp'

end OeisA46969
