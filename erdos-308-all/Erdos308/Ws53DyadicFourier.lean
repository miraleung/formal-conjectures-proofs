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

public import Erdos308.Defs

/-!
# Erdős Problem 308: Dyadic Prime-Chain Fourier Lemma in `ZMod p`

Proves that a fixed dyadic prime-chain reservoir `I₀ = {2^j * q : M_min < q ≤ M, q prime,
0 ≤ j ≤ a}` (and any coprime scaling `d • I₀`) covers `ZMod p` by inverse subset sums
via discrete Fourier orthogonality and the elementary double-cosine bound
`|cos(π u) cos(2 π u)| ≤ √6 / 9`.
-/

@[expose] public section

namespace Erdos308Ws53DyadicFourier

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! ### Section 1: Dyadic Prime-Chain Reservoir and Structural Bounds -/

/-- The primes in `(M_min, M]`. -/
def primeInterval (M_min M : ℕ) : Finset ℕ :=
  (Finset.Ioc M_min M).filter Nat.Prime

/-- The dyadic prime-chain reservoir `{2^j * q : M_min < q ≤ M, q prime, 0 ≤ j ≤ a}`. -/
def dyadicSet (M_min M a : ℕ) : Finset ℕ :=
  (primeInterval M_min M ×ˢ Finset.range (a + 1)).image (fun qj => 2 ^ qj.2 * qj.1)

lemma mem_primeInterval {M_min M q : ℕ} :
    q ∈ primeInterval M_min M ↔ M_min < q ∧ q ≤ M ∧ Nat.Prime q := by
  simp [primeInterval, Finset.mem_Ioc, and_assoc]

lemma mem_dyadicSet {M_min M a m : ℕ} :
    m ∈ dyadicSet M_min M a ↔
      ∃ q ∈ primeInterval M_min M, ∃ j ≤ a, 2 ^ j * q = m := by
  simp only [dyadicSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨q, j, ⟨hq, hj⟩, rfl⟩
    exact ⟨q, hq, j, hj, rfl⟩
  · rintro ⟨q, hq, j, hj, rfl⟩
    exact ⟨q, j, ⟨hq, hj⟩, rfl⟩

lemma dyadicSet_subset_Icc (M_min M a : ℕ) :
    dyadicSet M_min M a ⊆ Finset.Icc 1 (2 ^ a * M) := by
  intro m hm
  rcases mem_dyadicSet.mp hm with ⟨q, hq, j, hj, rfl⟩
  rcases mem_primeInterval.mp hq with ⟨_, hqM, hqp⟩
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hqp.pos
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hj) hqM

lemma dyadicSet_prime_dvd {M_min M a m r : ℕ} (hm : m ∈ dyadicSet M_min M a) (hr : r.Prime)
    (hrm : r ∣ m) : r = 2 ∨ r ∈ primeInterval M_min M := by
  rcases mem_dyadicSet.mp hm with ⟨q, hq, j, _, rfl⟩
  rcases mem_primeInterval.mp hq with ⟨_, _, hqp⟩
  rcases hr.dvd_mul.mp hrm with h2 | hq'
  · left
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)
  · right
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hq'
    rwa [hrq]

lemma dyadicSet_prime_dvd_le {M_min M a m r : ℕ} (hM : 2 ≤ M) (hm : m ∈ dyadicSet M_min M a)
    (hr : r.Prime) (hrm : r ∣ m) : r ≤ M := by
  rcases dyadicSet_prime_dvd hm hr hrm with rfl | hq
  · exact hM
  · exact (mem_primeInterval.mp hq).2.1

lemma dyadicSet_no_odd_sq_dvd {M_min M a m s r : ℕ} (hm : m ∈ dyadicSet M_min M a)
    (hr : r.Prime) (hr2 : r ≠ 2) : ¬ (r ^ 2 ∣ 2 ^ s * m) := by
  rcases mem_dyadicSet.mp hm with ⟨q, hq, j, _, rfl⟩
  rcases mem_primeInterval.mp hq with ⟨_, _, hqp⟩
  intro hdvd
  have hmul : 2 ^ s * (2 ^ j * q) = 2 ^ (s + j) * q := by ring
  rw [hmul] at hdvd
  have hcop : Nat.Coprime (r ^ 2) (2 ^ (s + j)) := by
    refine Nat.Coprime.pow _ _ ?_
    exact (hr.coprime_iff_not_dvd).mpr (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have hr2q : r ^ 2 ∣ q := hcop.dvd_of_dvd_mul_left hdvd
  have hrq : r ∣ q := dvd_trans (dvd_pow_self r (by norm_num)) hr2q
  have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
  subst heq
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd hqp.pos hr2q
  nlinarith [hr.two_le]

lemma dyadicSet_injOn {M_min M a : ℕ} (hMmin : 2 ≤ M_min) :
    Set.InjOn (fun qj : ℕ × ℕ => 2 ^ qj.2 * qj.1)
      (↑(primeInterval M_min M ×ˢ Finset.range (a + 1)) : Set (ℕ × ℕ)) := by
  rintro ⟨q₁, j₁⟩ h₁ ⟨q₂, j₂⟩ h₂ heq
  dsimp only at heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_primeInterval] at h₁ h₂
  have hq₁_odd : Odd q₁ := h₁.1.2.2.odd_of_ne_two (by omega)
  have hq₂_odd : Odd q₂ := h₂.1.2.2.odd_of_ne_two (by omega)
  have haux : ∀ {a₁ b₁ a₂ b₂ : ℕ}, Odd a₁ → b₁ < b₂ → 2 ^ b₁ * a₁ = 2 ^ b₂ * a₂ → False := by
    intro a₁ b₁ a₂ b₂ ha₁ hlt h
    have hpow : 2 ^ b₂ = 2 ^ b₁ * 2 ^ (b₂ - b₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hpow, mul_assoc] at h
    have ha : a₁ = 2 ^ (b₂ - b₁) * a₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have hdvd : 2 ∣ a₁ := by
      rw [ha]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) a₂
    exact Nat.not_even_iff_odd.mpr ha₁ (even_iff_two_dvd.mpr hdvd)
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heqj | hgt
    · exact False.elim (haux hq₁_odd hlt heq)
    · exact heqj
    · exact False.elim (haux hq₂_odd hgt heq.symm)
  subst hj
  have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left (by positivity) heq
  exact Prod.ext hq rfl

lemma dyadicSet_harm_eq {M_min M a : ℕ} (hMmin : 2 ≤ M_min) :
    ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m =
      (2 - (1 : ℝ) / 2 ^ a) * ∑ q ∈ primeInterval M_min M, (1 : ℝ) / q := by
  rw [dyadicSet, Finset.sum_image (dyadicSet_injOn hMmin), Finset.sum_product]
  have hinner : ∀ q : ℕ,
      ∑ j ∈ Finset.range (a + 1), (1 : ℝ) / ((2 ^ j * q : ℕ) : ℝ) =
        (2 - (1 : ℝ) / 2 ^ a) * ((1 : ℝ) / q) := by
    intro q
    have hrewrite :
        ∑ j ∈ Finset.range (a + 1), (1 : ℝ) / ((2 ^ j * q : ℕ) : ℝ) =
          (∑ j ∈ Finset.range (a + 1), ((1 / 2 : ℝ) ^ j)) * ((1 : ℝ) / q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [one_div_pow, one_div_mul_one_div]
    rw [hrewrite]
    congr 1
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    rw [one_div_pow]
    ring
  simp_rw [hinner]
  rw [← Finset.mul_sum]

lemma dyadicSet_harm_le {M_min M a : ℕ} (hMmin : 2 ≤ M_min) :
    ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m ≤
      2 * ∑ q ∈ primeInterval M_min M, (1 : ℝ) / q := by
  rw [dyadicSet_harm_eq hMmin]
  have hsum : 0 ≤ ∑ q ∈ primeInterval M_min M, (1 : ℝ) / q :=
    Finset.sum_nonneg fun q _ => by positivity
  have hcoef : 2 - (1 : ℝ) / 2 ^ a ≤ 2 := by
    have : (0 : ℝ) ≤ (1 : ℝ) / 2 ^ a := by positivity
    linarith
  nlinarith

/-! ### Section 2: Elementary Double-Cosine Bound -/

/-- For `u ∈ [1/4, 1/2]`, `|cos(π u) * cos(2 π u)| ≤ √6 / 9`. -/
lemma double_cos_bound {u : ℝ} (hu1 : (1 : ℝ) / 4 ≤ u) (hu2 : u ≤ 1 / 2) :
    |Real.cos (Real.pi * u) * Real.cos (2 * Real.pi * u)| ≤ Real.sqrt 6 / 9 := by
  set c : ℝ := Real.cos (Real.pi * u)
  have hcos2 : Real.cos (2 * Real.pi * u) = 2 * c ^ 2 - 1 := by
    have : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [this, Real.cos_two_mul]
  have hc_nonneg : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  have hc_le : c ≤ Real.sqrt 2 / 2 := by
    have hmono : Real.cos (Real.pi * u) ≤ Real.cos (Real.pi / 4) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    simpa [Real.cos_pi_div_four] using hmono
  have hc2 : c ^ 2 ≤ 1 / 2 := by
    have hsq : c ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by nlinarith
    have hrt : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hrhs_nonneg : 0 ≤ Real.sqrt 6 / 9 := by positivity
  rw [hcos2]
  have hsq_le : (c * (2 * c ^ 2 - 1)) ^ 2 ≤ (Real.sqrt 6 / 9) ^ 2 := by
    have hrt6 : (Real.sqrt 6 / 9) ^ 2 = 2 / 27 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [hrt6]
    have hident : 2 / 27 - (c * (2 * c ^ 2 - 1)) ^ 2 =
        (1 / 27 : ℝ) * (1 - 6 * c ^ 2) ^ 2 * (2 - 3 * c ^ 2) := by ring
    have hfac1 : 0 ≤ (1 - 6 * c ^ 2) ^ 2 := sq_nonneg _
    have hfac2 : 0 ≤ 2 - 3 * c ^ 2 := by linarith
    nlinarith
  have habs : |c * (2 * c ^ 2 - 1)| ^ 2 ≤ (Real.sqrt 6 / 9) ^ 2 := by
    rw [sq_abs]
    exact hsq_le
  nlinarith [abs_nonneg (c * (2 * c ^ 2 - 1))]

/-- Replacing an integer `m` by its canonical `ZMod p` representative preserves `|cos(π m / p)|`. -/
lemma abs_cos_zmod_int {p : ℕ} [NeZero p] (m : ℤ) :
    |Real.cos (Real.pi * (((m : ZMod p).val : ℝ) / p))| =
      |Real.cos (Real.pi * ((m : ℝ) / p))| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hdvd : (p : ℤ) ∣ ((m : ZMod p).val : ℤ) - m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    simp
  rcases hdvd with ⟨k, hk⟩
  have hreal : (((m : ZMod p).val : ℝ) / p) = (m : ℝ) / p + (k : ℝ) := by
    have hk' : ((m : ZMod p).val : ℝ) = (m : ℝ) + (p : ℝ) * (k : ℝ) := by
      exact_mod_cast (show ((m : ZMod p).val : ℤ) = m + p * k by linarith)
    field_simp [hp_pos.ne']
    linarith
  rw [hreal, mul_add, mul_comm Real.pi (k : ℝ), Real.cos_add_int_mul_pi]
  simp [abs_mul]

/-! ### Section 3: Discrete Fourier Orthogonality on `ZMod p` -/

/-- The additive character `x ↦ exp(2 π i x.val / p)` on `ZMod p`. -/
noncomputable def fourierE (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℝ) / p : ℝ) : ℂ))

lemma fourierE_zero (p : ℕ) : fourierE p 0 = 1 := by
  simp [fourierE]

lemma fourierE_eq_of_int {p : ℕ} [NeZero p] (m : ℤ) :
    fourierE p (m : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) / p : ℝ) : ℂ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hdvd : (p : ℤ) ∣ (((m : ZMod p).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    simp
  rcases hdvd with ⟨k, hk⟩
  have hreal : (((m : ZMod p).val : ℝ) / p) = (m : ℝ) / p + (k : ℝ) := by
    have hk' : ((m : ZMod p).val : ℝ) = (m : ℝ) + (p : ℝ) * (k : ℝ) := by
      exact_mod_cast (show ((m : ZMod p).val : ℤ) = m + p * k by linarith)
    field_simp [hp_pos.ne']
    linarith
  rw [fourierE, hreal]
  push_cast
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (p : ℂ) + (k : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (p : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma fourierE_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    fourierE p (x + y) = fourierE p x * fourierE p y := by
  have h1 : x + y = ((((x.val : ℤ) + (y.val : ℤ)) : ℤ) : ZMod p) := by
    push_cast
    simp
  rw [h1, fourierE_eq_of_int ((x.val : ℤ) + (y.val : ℤ)), fourierE, fourierE, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fourierE_sum {p : ℕ} [NeZero p] {ι : Type*} (S : Finset ι) (f : ι → ZMod p) :
    fourierE p (∑ i ∈ S, f i) = ∏ i ∈ S, fourierE p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fourierE_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, fourierE_add, ih]

lemma norm_fourierE (p : ℕ) (x : ZMod p) : ‖fourierE p x‖ = 1 := by
  rw [fourierE]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) / p : ℝ) : ℂ) =
      ((2 * Real.pi * ((x.val : ℝ) / p) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_one_add_fourierE {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖1 + fourierE p x‖ = 2 * |Real.cos (Real.pi * ((x.val : ℝ) / p))| := by
  set θ : ℝ := Real.pi * ((x.val : ℝ) / p)
  have hE : fourierE p x = Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [fourierE, ← Complex.exp_add]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hfac : 1 + fourierE p x =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) := by
    calc
      1 + fourierE p x
          = Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I) +
              Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [hE, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
      _ = Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) +
            Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [Complex.exp_add]
      _ = Complex.exp ((θ : ℂ) * Complex.I) *
            (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) := by
            ring
  have hcos : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    have hneg : -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I := by ring
    rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    rw [← Complex.ofReal_cos]
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hcos, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

lemma sum_fourierE_mul {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ∑ h : ZMod p, fourierE p (h * z) = if z = 0 then (p : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [fourierE_zero]
  · simp only [hz, ↓reduceIte]
    have hp : p.Prime := Fact.out
    have hmul_ne : fourierE p z ≠ 1 := by
      intro h1
      rw [fourierE, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : (((z.val : ℝ) / p : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hn]
        ring
      have hreal : (z.val : ℝ) / p = (n : ℝ) := by exact_mod_cast hcast
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hlt : (z.val : ℝ) / p < 1 := by
        rw [div_lt_one hp_pos]
        exact_mod_cast z.val_lt
      have hpos : 0 < (z.val : ℝ) / p := by
        apply div_pos _ hp_pos
        have hz_val : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz (by
          simpa using (ZMod.val_eq_zero z).mp h0))
        exact_mod_cast hz_val
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (hreal ▸ hpos)
      have hn1 : n < (1 : ℤ) := by exact_mod_cast (hreal ▸ hlt)
      omega
    have hshift : fourierE p z * ∑ h : ZMod p, fourierE p (h * z) =
        ∑ h : ZMod p, fourierE p (h * z) := by
      rw [Finset.mul_sum]
      have hterm : ∀ h : ZMod p, fourierE p z * fourierE p (h * z) = fourierE p ((h + 1) * z) := by
        intro h
        rw [← fourierE_add]
        congr 1
        ring
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun h => fourierE p (h * z))
    have hzero : (fourierE p z - 1) * ∑ h : ZMod p, fourierE p (h * z) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hmul_ne)

/-- Discrete Fourier criterion for subset sums in `ZMod p`. -/
theorem fourier_subset_sum_exists {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (r : ZMod p)
    (hbound : ∀ h : ZMod p, h ≠ 0 →
      ∏ x ∈ A, |Real.cos (Real.pi * (((h * x).val : ℝ) / p))| < (1 : ℝ) / p) :
    ∃ S ⊆ A, ∑ x ∈ S, x = r := by
  classical
  set C := (A.powerset.filter (fun S => ∑ x ∈ S, x = r)).card
  have hcount : (C : ℂ) * (p : ℂ) =
      ∑ h : ZMod p, fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x)) := by
    have h1 : (C : ℂ) * (p : ℂ) =
        ∑ S ∈ A.powerset, ∑ h : ZMod p, fourierE p (h * (∑ x ∈ S, x - r)) := by
      have hinner : ∀ S ∈ A.powerset,
          ∑ h : ZMod p, fourierE p (h * (∑ x ∈ S, x - r)) =
            if ∑ x ∈ S, x = r then (p : ℂ) else 0 := by
        intro S _
        rw [sum_fourierE_mul]
        simp [sub_eq_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hprod : ∏ x ∈ A, (1 + fourierE p (h * x)) =
        ∑ S ∈ A.powerset, ∏ x ∈ S, fourierE p (h * x) := by
      simpa using (Finset.prod_one_add (s := A) (f := fun x => fourierE p (h * x)))
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← fourierE_sum, ← fourierE_add]
    congr 1
    rw [← Finset.mul_sum, mul_sub, sub_eq_add_neg, mul_neg, add_comm]
  have hsplit : ∑ h : ZMod p, fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x)) =
      (2 : ℂ) ^ A.card +
        ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    simp [fourierE_zero, one_add_one_eq_two]
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq : C = 0 := Nat.eq_zero_of_not_pos hC0
    rw [hCeq, Nat.cast_zero, zero_mul, hsplit] at hcount
    have hnorm_eq :
        ‖∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x))‖ = (2 : ℝ) ^ A.card := by
      have hneg : ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x)) = -((2 : ℂ) ^ A.card) := by
        linear_combination -hcount
      rw [hneg, norm_neg, norm_pow, Complex.norm_ofNat]
    have hnorm_lt :
        ‖∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x))‖ < (2 : ℝ) ^ A.card := by
      calc
        ‖∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x))‖
            ≤ ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
                ‖fourierE p (h * (-r)) * ∏ x ∈ A, (1 + fourierE p (h * x))‖ := norm_sum_le _ _
        _ = ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
              (2 : ℝ) ^ A.card * ∏ x ∈ A, |Real.cos (Real.pi * (((h * x).val : ℝ) / p))| := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [norm_mul, norm_fourierE, one_mul, norm_prod]
            simp_rw [norm_one_add_fourierE]
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ < ∑ _h ∈ (Finset.univ : Finset (ZMod p)).erase 0, (2 : ℝ) ^ A.card * ((1 : ℝ) / p) := by
            have hne : ((Finset.univ : Finset (ZMod p)).erase 0).Nonempty := by
              refine ⟨(1 : ZMod p), Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
            refine Finset.sum_lt_sum_of_nonempty hne fun h hh => ?_
            exact mul_lt_mul_of_pos_left (hbound h (Finset.mem_erase.mp hh).1) (by positivity)
        _ = (((p - 1 : ℕ) : ℝ) / p) * (2 : ℝ) ^ A.card := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ZMod.card, nsmul_eq_mul]
            ring
        _ < 1 * (2 : ℝ) ^ A.card := by
            apply mul_lt_mul_of_pos_right _ (by positivity)
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
            rw [div_lt_one hp_pos]
            exact_mod_cast Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one
        _ = (2 : ℝ) ^ A.card := one_mul _
    linarith
  rcases Finset.card_pos.mp hC_pos with ⟨S, hS⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2⟩

/-! ### Section 4: Halving-Chain + Bucketed Bad-Prime Bound and Covering Theorems -/

/-- Threshold primorial lemma (zero sorting): if every element of `Q` is `≥ 1`,
`S ⊆ Q`, `∏ x ∈ S, x ≤ D`, and `D < ∏ x ∈ Q.filter (· ≤ c), x`, then
`S.card < (Q.filter (· ≤ c)).card`. -/
lemma card_lt_of_filter_le_prod_gt {Q S : Finset ℕ} (hSQ : S ⊆ Q) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (c D : ℕ) (hprod : ∏ x ∈ S, x ≤ D) (hU : D < ∏ x ∈ Q.filter (· ≤ c), x) :
    S.card < (Q.filter (· ≤ c)).card := by
  classical
  set U := Q.filter (· ≤ c)
  by_contra hge
  push Not at hge
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hc : c = 0 := by omega
    have hUempty : U = ∅ := by
      ext x
      simp only [U, Finset.mem_filter, hc, Nat.le_zero, Finset.notMem_empty, iff_false, not_and]
      intro hx hx0
      have := hpos x hx
      omega
    rw [hUempty, Finset.prod_empty] at hU
    have h1 : 1 ≤ ∏ x ∈ S, x := Finset.one_le_prod fun x hx => hpos x (hSQ hx)
    omega
  have hcard_le : (U \ S).card ≤ (S \ U).card := by
    have hUcard : (U \ S).card + (S ∩ U).card = U.card := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter U S
    have hScard : (S \ U).card + (S ∩ U).card = S.card :=
      Finset.card_sdiff_add_card_inter S U
    omega
  have hU_prod_le : ∏ x ∈ U \ S, x ≤ c ^ (U \ S).card := by
    calc
      ∏ x ∈ U \ S, x ≤ ∏ _x ∈ U \ S, c :=
        Finset.prod_le_prod fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      _ = c ^ (U \ S).card := Finset.prod_const c
  have hpow_le : c ^ (U \ S).card ≤ c ^ (S \ U).card :=
    Nat.pow_le_pow_right hc_pos hcard_le
  have hS_prod_ge : c ^ (S \ U).card ≤ ∏ x ∈ S \ U, x := by
    calc
      c ^ (S \ U).card = ∏ _x ∈ S \ U, c := (Finset.prod_const c).symm
      _ ≤ ∏ x ∈ S \ U, x := Finset.prod_le_prod fun x hx => by
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
        have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
        have hxQ : x ∈ Q := hSQ hxS
        simp only [U, Finset.mem_filter, hxQ, true_and, not_le] at hxU
        exact hxU.le
  have hU_le_S : ∏ x ∈ U, x ≤ ∏ x ∈ S, x := by
    have hdisjU : Disjoint (U \ S) (S ∩ U) := by
      rw [Finset.inter_comm]
      exact Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
    have hdisjS : Disjoint (S \ U) (S ∩ U) :=
      Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
    have hUeq : ∏ x ∈ U, x = (∏ x ∈ U \ S, x) * (∏ x ∈ S ∩ U, x) := by
      rw [← Finset.prod_union hdisjU, Finset.inter_comm, Finset.sdiff_union_inter]
    have hSeq : ∏ x ∈ S, x = (∏ x ∈ S \ U, x) * (∏ x ∈ S ∩ U, x) := by
      rw [← Finset.prod_union hdisjS, Finset.sdiff_union_inter]
    rw [hUeq, hSeq]
    exact Nat.mul_le_mul_right _ (hU_prod_le.trans (hpow_le.trans hS_prod_ge))
  omega

/-- Bijection `ℤ → ℕ` ordering integer multiples `m` by half-integer shells
`t * (p/2) ≤ |c₀ + m * p| ≤ (t + 1) * (p/2)` for `0 < c₀ ≤ p/2`. -/
def intToBucket (m : ℤ) : ℕ :=
  if m = 0 then 0
  else if m < 0 then 2 * m.natAbs - 1
  else 2 * m.natAbs

lemma intToBucket_injective : Function.Injective intToBucket := by
  intro m₁ m₂ h
  rcases lt_trichotomy m₁ 0 with h₁neg | rfl | h₁pos <;>
    rcases lt_trichotomy m₂ 0 with h₂neg | rfl | h₂pos
  · have ha₁ : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr (ne_of_lt h₁neg)
    have ha₂ : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr (ne_of_lt h₂neg)
    simp only [intToBucket, ne_of_lt h₁neg, ne_of_lt h₂neg, h₁neg, h₂neg, ↓reduceIte] at h
    omega
  · have ha₁ : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr (ne_of_lt h₁neg)
    simp only [intToBucket, ne_of_lt h₁neg, h₁neg, ↓reduceIte] at h
    omega
  · have ha₁ : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr (ne_of_lt h₁neg)
    have ha₂ : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr (ne_of_gt h₂pos)
    simp only [intToBucket, ne_of_lt h₁neg, ne_of_gt h₂pos, h₁neg, not_lt.mpr h₂pos.le, ↓reduceIte] at h
    omega
  · have ha₂ : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr (ne_of_lt h₂neg)
    simp only [intToBucket, ne_of_lt h₂neg, h₂neg, ↓reduceIte] at h
    omega
  · rfl
  · have ha₂ : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr (ne_of_gt h₂pos)
    simp only [intToBucket, ne_of_gt h₂pos, not_lt.mpr h₂pos.le, ↓reduceIte] at h
    omega
  · have ha₁ : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr (ne_of_gt h₁pos)
    have ha₂ : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr (ne_of_lt h₂neg)
    simp only [intToBucket, ne_of_gt h₁pos, ne_of_lt h₂neg, not_lt.mpr h₁pos.le, h₂neg, ↓reduceIte] at h
    omega
  · have ha₁ : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr (ne_of_gt h₁pos)
    simp only [intToBucket, ne_of_gt h₁pos, not_lt.mpr h₁pos.le, ↓reduceIte] at h
    omega
  · have ha₁ : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr (ne_of_gt h₁pos)
    have ha₂ : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr (ne_of_gt h₂pos)
    simp only [intToBucket, ne_of_gt h₁pos, ne_of_gt h₂pos, not_lt.mpr h₁pos.le,
      not_lt.mpr h₂pos.le, ↓reduceIte] at h
    omega

lemma bucket_bounds {c₀ p : ℕ} (hc₀_pos : 0 < c₀) (hc₀_le : 2 * c₀ ≤ p) (m : ℤ) :
    let D := ((c₀ : ℤ) + m * (p : ℤ)).natAbs
    0 < D ∧ intToBucket m * p ≤ 2 * D ∧ 2 * D ≤ (intToBucket m + 1) * p := by
  intro D
  have hp_pos : 0 < p := by omega
  rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
  · have hm_abs_pos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr (ne_of_lt hmneg)
    have hm_cast : (m.natAbs : ℤ) = -m := by omega
    have hlt : c₀ < m.natAbs * p := by nlinarith
    have hD : D = m.natAbs * p - c₀ := by
      have hneg : (c₀ : ℤ) + m * (p : ℤ) = -(((m.natAbs * p - c₀ : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hlt.le, Nat.cast_mul, hm_cast]
        ring
      simp only [D, hneg, Int.natAbs_neg, Int.natAbs_natCast]
    have hb : intToBucket m = 2 * m.natAbs - 1 := by
      simp [intToBucket, ne_of_lt hmneg, hmneg]
    rw [hD, hb]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (2 * m.natAbs - 1) * p = 2 * m.natAbs * p - p := by
        rw [Nat.sub_mul, one_mul]
      have h2 : 2 * (m.natAbs * p - c₀) = 2 * m.natAbs * p - 2 * c₀ := by
        rw [Nat.mul_sub, mul_assoc]
      omega
    · have h1 : (2 * m.natAbs - 1 + 1) * p = 2 * m.natAbs * p := by
        have : 2 * m.natAbs - 1 + 1 = 2 * m.natAbs := by omega
        rw [this]
      have h2 : 2 * (m.natAbs * p - c₀) = 2 * m.natAbs * p - 2 * c₀ := by
        rw [Nat.mul_sub, mul_assoc]
      omega
  · have hD : D = c₀ := by simp [D]
    have hb : intToBucket 0 = 0 := by simp [intToBucket]
    rw [hD, hb]
    refine ⟨hc₀_pos, by omega, by omega⟩
  · have hm_cast : (m.natAbs : ℤ) = m := by omega
    have hD : D = m.natAbs * p + c₀ := by
      have hval : (c₀ : ℤ) + m * (p : ℤ) = ((m.natAbs * p + c₀ : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, hm_cast]
        ring
      simp only [D, hval, Int.natAbs_natCast]
    have hb : intToBucket m = 2 * m.natAbs := by
      simp [intToBucket, ne_of_gt hmpos, not_lt.mpr hmpos.le]
    rw [hD, hb]
    refine ⟨by omega, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Default pure-`ℕ` bucket upper bound on the number of bad primes. -/
def badBoundNat (M_min M a p : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (M / 2 ^ a + 1),
    Nat.log (max (M_min + 1) (t * 2 ^ a))
      (min (((t + 1) * p) / 2) ((M * p) / 2 ^ (a + 1)))

lemma badBoundNat_mono_p {M_min M a p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    badBoundNat M_min M a p₁ ≤ badBoundNat M_min M a p₂ := by
  unfold badBoundNat
  refine Finset.sum_le_sum fun t _ => Nat.log_mono_right ?_
  exact min_le_min (Nat.div_le_div_right (Nat.mul_le_mul_left _ hp))
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hp))

/-- Product of distinct primes dividing `D` divides `D`. -/
lemma prod_primes_dvd {S : Finset ℕ} {D : ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hdvd : ∀ q ∈ S, q ∣ D) : (∏ q ∈ S, q) ∣ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq_prime : q.Prime := hprime q (Finset.mem_insert_self _ _)
    have hq_dvd : q ∣ D := hdvd q (Finset.mem_insert_self _ _)
    have hs_dvd : (∏ r ∈ s, r) ∣ D :=
      ih (fun r hr => hprime r (Finset.mem_insert_of_mem hr))
         (fun r hr => hdvd r (Finset.mem_insert_of_mem hr))
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hr_prime : r.Prime := hprime r (Finset.mem_insert_of_mem hr)
      have hne : q ≠ r := fun h => hqs (h ▸ hr)
      exact (Nat.coprime_primes hq_prime hr_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hs_dvd

/-- Core halving-chain + bucketed bad-prime Fourier product bound. -/
theorem dyadicSet_cos_prod_le {M_min M a p : ℕ} [Fact p.Prime]
    (hMmin : 2 ≤ M_min) (ha : 2 ≤ a) (hMp : 2 ^ a * M < p)
    (badBound : ℕ → ℕ)
    (hbadBound : ∀ t ∈ Finset.range (M / 2 ^ a + 1),
      ∀ S ⊆ (primeInterval M_min M).filter (fun q => t * 2 ^ a ≤ q),
        ∏ q ∈ S, q ≤ min (((t + 1) * p) / 2) ((M * p) / 2 ^ (a + 1)) →
          S.card ≤ badBound t)
    (h : ZMod p) (hh : h ≠ 0) :
    ∏ m ∈ dyadicSet M_min M a,
      |Real.cos (Real.pi * (((h * (m : ZMod p)⁻¹).val : ℝ) / p))| ≤
      (Real.sqrt 6 / 9) ^
        ((primeInterval M_min M).card -
          ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t) := by
  classical
  have hp : p.Prime := Fact.out
  -- If `primeInterval M_min M` is empty, both sides are 1.
  by_cases hP_empty : (primeInterval M_min M).card = 0
  · have hPe : primeInterval M_min M = ∅ := Finset.card_eq_zero.mp hP_empty
    simp [dyadicSet, hPe]
  have hM_pos : 0 < M := by
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hP_empty) with ⟨q, hq⟩
    have := (mem_primeInterval.mp hq).1
    have := (mem_primeInterval.mp hq).2.1
    omega
  have hp_odd : 2 < p := by
    have h2a : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    nlinarith
  have hp2 : p ≠ 2 := by omega
  have h2_ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h2a_ne : ((2 ^ a : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero a h2_ne
  -- WLOG `w = h * (2^a)⁻¹` has `2 * w.val ≤ p` (otherwise replace `h` by `-h`).
  suffices hmain : ∀ h' : ZMod p, h' ≠ 0 →
      2 * (h' * ((2 ^ a : ℕ) : ZMod p)⁻¹).val ≤ p →
      ∏ m ∈ dyadicSet M_min M a,
        |Real.cos (Real.pi * (((h' * (m : ZMod p)⁻¹).val : ℝ) / p))| ≤
        (Real.sqrt 6 / 9) ^
          ((primeInterval M_min M).card -
            ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t) by
    set w := h * ((2 ^ a : ℕ) : ZMod p)⁻¹
    by_cases hw : 2 * w.val ≤ p
    · exact hmain h hh hw
    · have hw_ne : w ≠ 0 := mul_ne_zero hh (inv_ne_zero h2a_ne)
      have hneg_w : (-h) * ((2 ^ a : ℕ) : ZMod p)⁻¹ = -w := by rw [neg_mul]
      have hneg_val : (-w).val = p - w.val := by
        simpa [hw_ne] using ZMod.neg_val w
      have hneg_le : 2 * ((-h) * ((2 ^ a : ℕ) : ZMod p)⁻¹).val ≤ p := by
        rw [hneg_w, hneg_val]
        omega
      have heq_prod :
          ∏ m ∈ dyadicSet M_min M a,
            |Real.cos (Real.pi * (((h * (m : ZMod p)⁻¹).val : ℝ) / p))| =
          ∏ m ∈ dyadicSet M_min M a,
            |Real.cos (Real.pi * ((((-h) * (m : ZMod p)⁻¹).val : ℝ) / p))| := by
        refine Finset.prod_congr rfl fun m _ => ?_
        set z : ZMod p := h * (m : ZMod p)⁻¹
        have hnz : (-h) * (m : ZMod p)⁻¹ = -z := by rw [neg_mul]
        rw [hnz]
        have hneg_cast : -z = ((-(z.val : ℤ) : ℤ) : ZMod p) := by
          push_cast; simp
        rw [hneg_cast, abs_cos_zmod_int]
        push_cast
        have harg : Real.pi * (-(z.val : ℝ) / p) = -(Real.pi * ((z.val : ℝ) / p)) := by ring
        rw [harg, Real.cos_neg]
      rw [heq_prod]
      exact hmain (-h) (neg_ne_zero.mpr hh) hneg_le
  -- Now prove the main bound assuming `2 * w.val ≤ p`.
  intro h hh hw_le
  set P := primeInterval M_min M
  set w : ZMod p := h * ((2 ^ a : ℕ) : ZMod p)⁻¹
  set c₀ : ℕ := w.val
  have hw_ne : w ≠ 0 := mul_ne_zero hh (inv_ne_zero h2a_ne)
  have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero (fun h0 => hw_ne ((ZMod.val_eq_zero w).mp h0))
  -- Rewrite the product over `dyadicSet` as a double product over `q ∈ P` and `j ∈ range (a + 1)`.
  have hprod_split :
      ∏ m ∈ dyadicSet M_min M a,
        |Real.cos (Real.pi * (((h * (m : ZMod p)⁻¹).val : ℝ) / p))| =
      ∏ q ∈ P, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| := by
    rw [dyadicSet, Finset.prod_image (dyadicSet_injOn hMmin), Finset.prod_product]
  rw [hprod_split]
  -- Define centered lift `z_q : ℤ` of `y_q = w * (q : ZMod p)⁻¹`.
  let y : ℕ → ZMod p := fun q => w * (q : ZMod p)⁻¹
  let z : ℕ → ℤ := fun q =>
    if 2 * (y q).val ≤ p then ((y q).val : ℤ) else ((y q).val : ℤ) - (p : ℤ)
  have hz_cast : ∀ q : ℕ, ((z q : ℤ) : ZMod p) = y q := by
    intro q
    simp only [z]
    split_ifs <;> simp
  have hz_le : ∀ q : ℕ, 2 * (z q).natAbs ≤ p := by
    intro q
    simp only [z]
    split_ifs with hle
    · simpa only [Int.natAbs_natCast] using hle
    · have hlt : (y q).val < p := (y q).val_lt
      have hneg : ((y q).val : ℤ) - p = -(((p - (y q).val : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hlt.le]
        ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
      omega
  have hq_ne : ∀ q ∈ P, (q : ZMod p) ≠ 0 := by
    intro q hq
    have hqM : q ≤ M := (mem_primeInterval.mp hq).2.1
    have hqpos : 0 < q := (mem_primeInterval.mp hq).2.2.pos
    have hqp : q < p := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hqpos hqp
  -- Partition `P` into `P_good` and `P_bad`.
  set P_bad := P.filter (fun q => 2 ^ (a + 1) * (z q).natAbs ≤ p)
  set P_good := P.filter (fun q => ¬ (2 ^ (a + 1) * (z q).natAbs ≤ p))
  -- Step 1: Every `q ∈ P_good` has chain product ≤ `√6 / 9`, and every `q ∈ P` has chain product ≤ `1`.
  have hchain_le_one : ∀ q ∈ P,
      ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| ≤ 1 := by
    intro q _
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
  have hchain_good : ∀ q ∈ P_good,
      ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| ≤
      Real.sqrt 6 / 9 := by
    intro q hqG
    have hgt : p < 2 ^ (a + 1) * (z q).natAbs := by
      have := (Finset.mem_filter.mp hqG).2
      omega
    have hzabs_le : 2 * (z q).natAbs ≤ p := hz_le q
    -- Find minimal `j ∈ {0, ..., a - 1}` with `p ≤ 4 * 2 ^ j * (z q).natAbs`.
    have hex : ∃ j, p ≤ 4 * 2 ^ j * (z q).natAbs := by
      refine ⟨a - 1, ?_⟩
      have hpow : 4 * 2 ^ (a - 1) = 2 ^ (a + 1) := by
        have : a + 1 = 2 + (a - 1) := by omega
        rw [this, pow_add]
        norm_num
      rw [hpow]
      exact hgt.le
    let j := Nat.find hex
    have hj_spec : p ≤ 4 * 2 ^ j * (z q).natAbs := Nat.find_spec hex
    have hj_lt_a : j < a := by
      have hle : j ≤ a - 1 := Nat.find_min' hex (by
        have hpow : 4 * 2 ^ (a - 1) = 2 ^ (a + 1) := by
          have : a + 1 = 2 + (a - 1) := by omega
          rw [this, pow_add]
          norm_num
        rw [hpow]
        exact hgt.le)
      omega
    have hj_upper : 2 * 2 ^ j * (z q).natAbs ≤ p := by
      by_cases hj0 : j = 0
      · simpa [hj0] using hzabs_le
      · have hmin : ¬ (p ≤ 4 * 2 ^ (j - 1) * (z q).natAbs) :=
          Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.zero_lt_one)
        have hpow : 2 * 2 ^ j = 4 * 2 ^ (j - 1) := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hpow]
        omega
    -- Take the two distinct indices `k₁ = a - j` and `k₂ = a - j - 1` in `range (a + 1)`.
    set k₁ := a - j
    set k₂ := a - j - 1
    have hk₁_mem : k₁ ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
    have hk₂_mem : k₂ ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
    have hk_ne : k₁ ≠ k₂ := by omega
    have hpair_sub : ({k₁, k₂} : Finset ℕ) ⊆ Finset.range (a + 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hk₁_mem
      · rw [Finset.mem_singleton.mp hx2]; exact hk₂_mem
    have hprod_le_pair :
        ∏ k ∈ Finset.range (a + 1),
          |Real.cos (Real.pi * (((h * ((2 ^ k * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| ≤
        |Real.cos (Real.pi * (((h * ((2 ^ k₁ * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| *
        |Real.cos (Real.pi * (((h * ((2 ^ k₂ * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| := by
      have hsplit2 := (Finset.prod_sdiff hpair_sub (f := fun k =>
        |Real.cos (Real.pi * (((h * ((2 ^ k * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))|)).symm
      rw [hsplit2]
      have hrest : ∏ k ∈ Finset.range (a + 1) \ {k₁, k₂},
          |Real.cos (Real.pi * (((h * ((2 ^ k * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
      have hpair_eq : ∏ k ∈ ({k₁, k₂} : Finset ℕ),
          |Real.cos (Real.pi * (((h * ((2 ^ k * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| =
        |Real.cos (Real.pi * (((h * ((2 ^ k₁ * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| *
        |Real.cos (Real.pi * (((h * ((2 ^ k₂ * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| := by
        rw [Finset.prod_pair hk_ne]
      rw [hpair_eq]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hrest
    -- Identify the two residues in `ZMod p`.
    have hres_shift : ∀ (k t : ℕ), k + t = a →
        h * ((2 ^ k * q : ℕ) : ZMod p)⁻¹ = (((2 ^ t : ℤ) * z q : ℤ) : ZMod p) := by
      intro k t hkt
      rw [Int.cast_mul, hz_cast q]
      simp only [y, w]
      have h2t_ne : ((2 ^ t : ℕ) : ZMod p) ≠ 0 := by
        rw [Nat.cast_pow]; exact pow_ne_zero t h2_ne
      have h2a_eq : ((2 ^ a : ℕ) : ZMod p) = ((2 ^ k : ℕ) : ZMod p) * ((2 ^ t : ℕ) : ZMod p) := by
        rw [← Nat.cast_mul, ← pow_add, hkt]
      rw [Nat.cast_mul, mul_inv, h2a_eq, mul_inv]
      have hpow_int : ((2 ^ t : ℤ) : ZMod p) = ((2 ^ t : ℕ) : ZMod p) := by norm_cast
      rw [hpow_int]
      calc
        h * (((2 ^ k : ℕ) : ZMod p)⁻¹ * (q : ZMod p)⁻¹)
            = h * (((2 ^ k : ℕ) : ZMod p)⁻¹ * (((2 ^ t : ℕ) : ZMod p)⁻¹ * ((2 ^ t : ℕ) : ZMod p))) *
                (q : ZMod p)⁻¹ := by
              rw [inv_mul_cancel₀ h2t_ne, mul_one, mul_assoc]
        _ = ((2 ^ t : ℕ) : ZMod p) * (h * (((2 ^ k : ℕ) : ZMod p)⁻¹ * ((2 ^ t : ℕ) : ZMod p)⁻¹) *
                (q : ZMod p)⁻¹) := by ring
    have h1eq := hres_shift k₁ j (by omega)
    have h2eq := hres_shift k₂ (j + 1) (by omega)
    rw [h1eq, h2eq, abs_cos_zmod_int, abs_cos_zmod_int] at hprod_le_pair
    -- Convert to `u = 2 ^ j * (z q).natAbs / p ∈ [1/4, 1/2]`.
    set u : ℝ := (2 ^ j * (z q).natAbs : ℝ) / p
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hu1 : (1 : ℝ) / 4 ≤ u := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hp_pos]
      have : (p : ℝ) ≤ 4 * (2 ^ j : ℝ) * ((z q).natAbs : ℝ) := by exact_mod_cast hj_spec
      linarith
    have hu2 : u ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
      have : 2 * (2 ^ j : ℝ) * ((z q).natAbs : ℝ) ≤ (p : ℝ) := by exact_mod_cast hj_upper
      linarith
    have hcos_eq1 : |Real.cos (Real.pi * ((((2 ^ j : ℤ) * z q : ℤ) : ℝ) / p))| =
        |Real.cos (Real.pi * u)| := by
      rcases Int.natAbs_eq (z q) with hpos_z | hneg_z
      · have hzR : (z q : ℝ) = ((z q).natAbs : ℝ) := by
          simpa using congrArg (Int.cast (R := ℝ)) hpos_z
        congr 2
        simp only [u]
        push_cast
        rw [hzR]
      · have hzR : (z q : ℝ) = -((z q).natAbs : ℝ) := by
          simpa using congrArg (Int.cast (R := ℝ)) hneg_z
        have harg : Real.pi * ((((2 ^ j : ℤ) * z q : ℤ) : ℝ) / p) = -(Real.pi * u) := by
          simp only [u]
          push_cast
          rw [hzR]
          ring
        rw [harg, Real.cos_neg]
    have hcos_eq2 : |Real.cos (Real.pi * ((((2 ^ (j + 1) : ℤ) * z q : ℤ) : ℝ) / p))| =
        |Real.cos (2 * Real.pi * u)| := by
      rcases Int.natAbs_eq (z q) with hpos_z | hneg_z
      · have hzR : (z q : ℝ) = ((z q).natAbs : ℝ) := by
          simpa using congrArg (Int.cast (R := ℝ)) hpos_z
        congr 2
        simp only [u]
        push_cast
        rw [hzR, pow_succ]
        ring
      · have hzR : (z q : ℝ) = -((z q).natAbs : ℝ) := by
          simpa using congrArg (Int.cast (R := ℝ)) hneg_z
        have harg : Real.pi * ((((2 ^ (j + 1) : ℤ) * z q : ℤ) : ℝ) / p) = -(2 * Real.pi * u) := by
          simp only [u]
          push_cast
          rw [hzR, pow_succ]
          ring
        rw [harg, Real.cos_neg]
    rw [hcos_eq1, hcos_eq2, ← abs_mul] at hprod_le_pair
    exact hprod_le_pair.trans (double_cos_bound hu1 hu2)
  -- Step 2: Bound `P_bad.card ≤ ∑ t ∈ range (M / 2^a + 1), badBound t`.
  have hbad_card : P_bad.card ≤ ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t := by
    -- For each `q ∈ P_bad`, there exists `m : ℤ` with `(q : ℤ) * z q = c₀ + m * p`.
    have hm_exists : ∀ q ∈ P_bad, ∃ m : ℤ, (q : ℤ) * z q = (c₀ : ℤ) + m * (p : ℤ) := by
      intro q hqB
      have hqP : q ∈ P := (Finset.mem_filter.mp hqB).1
      have hcong : ((((q : ℤ) * z q - (c₀ : ℤ)) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hz_cast q]
        simp only [y, c₀, ZMod.natCast_zmod_val]
        rw [mul_left_comm, mul_inv_cancel₀ (hq_ne q hqP), mul_one, sub_self]
      have hdvd : (p : ℤ) ∣ ((q : ℤ) * z q - (c₀ : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
      rcases hdvd with ⟨m, hm⟩
      exact ⟨m, by linarith⟩
    -- Assign each `q ∈ P_bad` its bucket `t = intToBucket m`.
    let mOf : ℕ → ℤ := fun q => if hqB : q ∈ P_bad then Classical.choose (hm_exists q hqB) else 0
    have hmOf_spec : ∀ q ∈ P_bad, (q : ℤ) * z q = (c₀ : ℤ) + mOf q * (p : ℤ) := by
      intro q hqB
      simp only [mOf, dite_eq_left hqB]
      exact Classical.choose_spec (hm_exists q hqB)
    let bucketOf : ℕ → ℕ := fun q => intToBucket (mOf q)
    have hbucket_mem : ∀ q ∈ P_bad, bucketOf q ∈ Finset.range (M / 2 ^ a + 1) := by
      intro q hqB
      have hqP : q ∈ P := (Finset.mem_filter.mp hqB).1
      have hqM : q ≤ M := (mem_primeInterval.mp hqP).2.1
      have hz_small : 2 ^ (a + 1) * (z q).natAbs ≤ p := (Finset.mem_filter.mp hqB).2
      have hD_eq : ((c₀ : ℤ) + mOf q * (p : ℤ)).natAbs = q * (z q).natAbs := by
        rw [← hmOf_spec q hqB, Int.natAbs_mul, Int.natAbs_natCast]
      have hb := bucket_bounds hc₀_pos hw_le (mOf q)
      have h1 : bucketOf q * p ≤ 2 * (q * (z q).natAbs) := by
        simpa [bucketOf, hD_eq] using hb.2.1
      have h2 : bucketOf q * 2 ^ a * p ≤ q * p := by
        calc
          bucketOf q * 2 ^ a * p = 2 ^ a * (bucketOf q * p) := by ring
          _ ≤ 2 ^ a * (2 * (q * (z q).natAbs)) := Nat.mul_le_mul_left _ h1
          _ = q * (2 ^ (a + 1) * (z q).natAbs) := by rw [pow_succ]; ring
          _ ≤ q * p := Nat.mul_le_mul_left _ hz_small
      have h3 : bucketOf q * 2 ^ a ≤ q := Nat.le_of_mul_le_mul_right h2 hp.pos
      have h4 : bucketOf q ≤ M / 2 ^ a :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (h3.trans hqM)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le h4)
    have hcard_fiber : P_bad.card =
        ∑ t ∈ Finset.range (M / 2 ^ a + 1), (P_bad.filter (fun q => bucketOf q = t)).card := by
      exact Finset.card_eq_sum_card_fiberwise hbucket_mem
    rw [hcard_fiber]
    refine Finset.sum_le_sum fun t ht => ?_
    set S := P_bad.filter (fun q => bucketOf q = t)
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    rcases Finset.nonempty_iff_ne_empty.mpr hS_empty with ⟨q₀, hq₀S⟩
    have hq₀B : q₀ ∈ P_bad := (Finset.mem_filter.mp hq₀S).1
    have hq₀t : bucketOf q₀ = t := (Finset.mem_filter.mp hq₀S).2
    set m₀ : ℤ := mOf q₀
    set D₀ : ℕ := ((c₀ : ℤ) + m₀ * (p : ℤ)).natAbs
    have hb₀ := bucket_bounds hc₀_pos hw_le m₀
    have hD₀_pos : 0 < D₀ := hb₀.1
    -- Every `q ∈ S` has `mOf q = m₀` (by injectivity of `intToBucket`), so `q ∣ D₀`, `t * 2^a ≤ q`.
    have hS_sub : S ⊆ P.filter (fun q => t * 2 ^ a ≤ q) := by
      intro q hqS
      have hqB : q ∈ P_bad := (Finset.mem_filter.mp hqS).1
      have hqt : bucketOf q = t := (Finset.mem_filter.mp hqS).2
      have hqP : q ∈ P := (Finset.mem_filter.mp hqB).1
      have hz_small : 2 ^ (a + 1) * (z q).natAbs ≤ p := (Finset.mem_filter.mp hqB).2
      have hD_eq : ((c₀ : ℤ) + mOf q * (p : ℤ)).natAbs = q * (z q).natAbs := by
        rw [← hmOf_spec q hqB, Int.natAbs_mul, Int.natAbs_natCast]
      have hb := bucket_bounds hc₀_pos hw_le (mOf q)
      have h1 : t * p ≤ 2 * (q * (z q).natAbs) := by
        simpa [bucketOf, hqt, hD_eq] using hb.2.1
      have h2 : t * 2 ^ a * p ≤ q * p := by
        calc
          t * 2 ^ a * p = 2 ^ a * (t * p) := by ring
          _ ≤ 2 ^ a * (2 * (q * (z q).natAbs)) := Nat.mul_le_mul_left _ h1
          _ = q * (2 ^ (a + 1) * (z q).natAbs) := by rw [pow_succ]; ring
          _ ≤ q * p := Nat.mul_le_mul_left _ hz_small
      exact Finset.mem_filter.mpr ⟨hqP, Nat.le_of_mul_le_mul_right h2 hp.pos⟩
    have hprod_dvd : (∏ q ∈ S, q) ∣ D₀ := by
      refine prod_primes_dvd ?_ ?_
      · intro q hqS
        exact (mem_primeInterval.mp (Finset.mem_filter.mp (hS_sub hqS)).1).2.2
      · intro q hqS
        have hqB : q ∈ P_bad := (Finset.mem_filter.mp hqS).1
        have hqt : bucketOf q = t := (Finset.mem_filter.mp hqS).2
        have hm_eq : mOf q = m₀ := intToBucket_injective (hqt.trans hq₀t.symm)
        have hD_eq : D₀ = q * (z q).natAbs := by
          simp only [D₀, ← hm_eq, ← hmOf_spec q hqB, Int.natAbs_mul, Int.natAbs_natCast]
        rw [hD_eq]
        exact dvd_mul_right q _
    have hprod_le_D₀ : ∏ q ∈ S, q ≤ D₀ := Nat.le_of_dvd hD₀_pos hprod_dvd
    have hD₀_le1 : D₀ ≤ ((t + 1) * p) / 2 := by
      have h2le : 2 * D₀ ≤ (t + 1) * p := by
        simpa [D₀, m₀, bucketOf, hq₀t] using hb₀.2.2
      omega
    have hD₀_le2 : D₀ ≤ (M * p) / 2 ^ (a + 1) := by
      have hq₀P : q₀ ∈ P := (Finset.mem_filter.mp hq₀B).1
      have hq₀M : q₀ ≤ M := (mem_primeInterval.mp hq₀P).2.1
      have hz₀_small : 2 ^ (a + 1) * (z q₀).natAbs ≤ p := (Finset.mem_filter.mp hq₀B).2
      have hD₀_eq : D₀ = q₀ * (z q₀).natAbs := by
        simp only [D₀, m₀, ← hmOf_spec q₀ hq₀B, Int.natAbs_mul, Int.natAbs_natCast]
      have hmul : 2 ^ (a + 1) * D₀ ≤ M * p := by
        calc
          2 ^ (a + 1) * D₀ = q₀ * (2 ^ (a + 1) * (z q₀).natAbs) := by rw [hD₀_eq]; ring
          _ ≤ q₀ * p := Nat.mul_le_mul_left _ hz₀_small
          _ ≤ M * p := Nat.mul_le_mul_right _ hq₀M
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hmul)
    exact hbadBound t ht S hS_sub (hprod_le_D₀.trans (le_min hD₀_le1 hD₀_le2))
  -- Step 3: Combine `P_good` and `P_bad`.
  have hpart : P_good.card + P_bad.card = P.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hg_le : P.card - ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t ≤ P_good.card := by
    omega
  have hprod_part :
      ∏ q ∈ P, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| =
      (∏ q ∈ P_bad, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))|) *
      (∏ q ∈ P_good, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))|) := by
    exact (Finset.prod_filter_mul_prod_filter_not P _ _).symm
  rw [hprod_part]
  have hbad_le1 :
      ∏ q ∈ P_bad, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (fun q hq => hchain_le_one q (Finset.mem_filter.mp hq).1)
  have hgood_nonneg :
      0 ≤ ∏ q ∈ P_good, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hgood_le :
      ∏ q ∈ P_good, ∏ j ∈ Finset.range (a + 1),
        |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))| ≤
      (Real.sqrt 6 / 9) ^ P_good.card := by
    calc
      ∏ q ∈ P_good, ∏ j ∈ Finset.range (a + 1),
          |Real.cos (Real.pi * (((h * ((2 ^ j * q : ℕ) : ZMod p)⁻¹).val : ℝ) / p))|
          ≤ ∏ _q ∈ P_good, (Real.sqrt 6 / 9) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _) hchain_good
      _ = (Real.sqrt 6 / 9) ^ P_good.card := Finset.prod_const _
  have hc_le1 : Real.sqrt 6 / 9 ≤ 1 := by
    have h6 : Real.sqrt 6 ≤ 9 := by
      have : (6 : ℝ) ≤ 9 ^ 2 := by norm_num
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
    linarith
  have hc_nonneg : 0 ≤ Real.sqrt 6 / 9 := by positivity
  have hpow_mono :
      (Real.sqrt 6 / 9) ^ P_good.card ≤
      (Real.sqrt 6 / 9) ^ (P.card - ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t) :=
    pow_le_pow_of_le_one hc_nonneg hc_le1 hg_le
  nlinarith

/-- Helper converting the pure-`ℕ` inequality `2 ^ g * p ^ 2 < 27 ^ g` into
`(√6 / 9) ^ g < 1 / p`. -/
lemma sqrt6_div_9_pow_lt_inv {g p : ℕ} (hp : 0 < p) (hineq : 2 ^ g * p ^ 2 < 27 ^ g) :
    (Real.sqrt 6 / 9) ^ g < (1 : ℝ) / p := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsq : ((Real.sqrt 6 / 9) ^ g) ^ 2 < ((1 : ℝ) / p) ^ 2 := by
    have hbase : (Real.sqrt 6 / 9) ^ 2 = (2 : ℝ) / 27 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [← pow_mul, mul_comm g 2, pow_mul, hbase, div_pow, div_pow, one_pow]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hineqR : (2 : ℝ) ^ g * (p : ℝ) ^ 2 < (27 : ℝ) ^ g := by exact_mod_cast hineq
    linarith
  have h1 : 0 ≤ (Real.sqrt 6 / 9) ^ g := by positivity
  have h2 : 0 ≤ (1 : ℝ) / p := by positivity
  nlinarith

/-- General abstract-`badBound` covering theorem for `d • dyadicSet M_min M a` in `ZMod p`. -/
theorem dyadicSet_scaled_covers_zmod_of_badBound {M_min M a p d : ℕ} [Fact p.Prime]
    (hMmin : 2 ≤ M_min) (ha : 2 ≤ a) (hMp : 2 ^ a * M < p)
    (hd0 : d ≠ 0) (hdp : ¬ p ∣ d)
    (badBound : ℕ → ℕ)
    (hbadBound : ∀ t ∈ Finset.range (M / 2 ^ a + 1),
      ∀ S ⊆ (primeInterval M_min M).filter (fun q => t * 2 ^ a ≤ q),
        ∏ q ∈ S, q ≤ min (((t + 1) * p) / 2) ((M * p) / 2 ^ (a + 1)) →
          S.card ≤ badBound t)
    (hg : 2 ^ ((primeInterval M_min M).card -
            ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t) * p ^ 2 <
          27 ^ ((primeInterval M_min M).card -
            ∑ t ∈ Finset.range (M / 2 ^ a + 1), badBound t))
    (r : ZMod p) :
    ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => d * m) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = r := by
  classical
  have hp : p.Prime := Fact.out
  have hd_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hdp
  -- Embed `dyadicSet M_min M a` into `ZMod p` via `m ↦ (m : ZMod p)⁻¹`.
  have hinj_inv : Set.InjOn (fun m : ℕ => (m : ZMod p)⁻¹) (dyadicSet M_min M a : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁_bounds := Finset.mem_Icc.mp (dyadicSet_subset_Icc M_min M a hm₁)
    have hm₂_bounds := Finset.mem_Icc.mp (dyadicSet_subset_Icc M_min M a hm₂)
    have hcast : (m₁ : ZMod p) = (m₂ : ZMod p) := inv_injective heq
    have hlt₁ : m₁ < p := lt_of_le_of_lt hm₁_bounds.2 hMp
    have hlt₂ : m₂ < p := lt_of_le_of_lt hm₂_bounds.2 hMp
    have hv₁ : (m₁ : ZMod p).val = m₁ := ZMod.val_natCast_of_lt hlt₁
    have hv₂ : (m₂ : ZMod p).val = m₂ := ZMod.val_natCast_of_lt hlt₂
    rw [← hv₁, ← hv₂, hcast]
  set A : Finset (ZMod p) := (dyadicSet M_min M a).image (fun m : ℕ => (m : ZMod p)⁻¹)
  have hcov : ∃ T ⊆ A, ∑ x ∈ T, x = (d : ZMod p) * r := by
    apply fourier_subset_sum_exists A ((d : ZMod p) * r)
    intro h hh
    rw [Finset.prod_image hinj_inv]
    exact (dyadicSet_cos_prod_le hMmin ha hMp badBound hbadBound h hh).trans_lt
      (sqrt6_div_9_pow_lt_inv hp.pos hg)
  rcases hcov with ⟨T, hTA, hTsum⟩
  -- Pull `T` back to `S₀ ⊆ dyadicSet M_min M a`.
  set S₀ : Finset ℕ := (dyadicSet M_min M a).filter (fun m => (m : ZMod p)⁻¹ ∈ T)
  have hS₀_img : S₀.image (fun m : ℕ => (m : ZMod p)⁻¹) = T := by
    ext x
    simp only [S₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨m, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hxT
      rcases Finset.mem_image.mp (hTA hxT) with ⟨m, hm, rfl⟩
      exact ⟨m, ⟨hm, hxT⟩, rfl⟩
  have hS₀_sum : ∑ m ∈ S₀, (m : ZMod p)⁻¹ = (d : ZMod p) * r := by
    have hinj' : Set.InjOn (fun m : ℕ => (m : ZMod p)⁻¹) (S₀ : Set ℕ) :=
      hinj_inv.mono (Finset.filter_subset _ _)
    have hsum_img : ∑ x ∈ S₀.image (fun m : ℕ => (m : ZMod p)⁻¹), x =
        ∑ m ∈ S₀, (m : ZMod p)⁻¹ :=
      Finset.sum_image (f := id) hinj'
    rw [← hsum_img, hS₀_img, hTsum]
  refine ⟨S₀.image (fun m : ℕ => d * m), Finset.image_subset_image (Finset.filter_subset _ _), ?_⟩
  have hmul_inj : Function.Injective (fun m : ℕ => d * m) :=
    mul_right_injective₀ hd0
  rw [Finset.sum_image (fun x _ y _ h => hmul_inj h)]
  have hterm : ∀ m ∈ S₀, ((d * m : ℕ) : ZMod p)⁻¹ = (d : ZMod p)⁻¹ * (m : ZMod p)⁻¹ := by
    intro m _
    rw [Nat.cast_mul, mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS₀_sum, inv_mul_cancel_left₀ hd_ne]

/-- Default `badBoundNat` covering theorem for `d • dyadicSet M_min M a` in `ZMod p`. -/
theorem dyadicSet_scaled_covers_zmod {M_min M a p d : ℕ} [Fact p.Prime]
    (hMmin : 2 ≤ M_min) (ha : 2 ≤ a) (hMp : 2 ^ a * M < p)
    (hd0 : d ≠ 0) (hdp : ¬ p ∣ d)
    (hg : 2 ^ ((primeInterval M_min M).card - badBoundNat M_min M a p) * p ^ 2 <
          27 ^ ((primeInterval M_min M).card - badBoundNat M_min M a p))
    (r : ZMod p) :
    ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => d * m) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = r := by
  apply dyadicSet_scaled_covers_zmod_of_badBound hMmin ha hMp hd0 hdp
    (fun t => Nat.log (max (M_min + 1) (t * 2 ^ a))
      (min (((t + 1) * p) / 2) ((M * p) / 2 ^ (a + 1))))
  · intro t _ S hS hprod
    set b := max (M_min + 1) (t * 2 ^ a)
    have hb2 : 1 < b := by omega
    by_cases hS0 : S.card = 0
    · omega
    have hpow : b ^ S.card ≤ ∏ q ∈ S, q := by
      calc
        b ^ S.card = ∏ _q ∈ S, b := (Finset.prod_const b).symm
        _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod fun q hq => by
          have hq' := Finset.mem_filter.mp (hS hq)
          have hq1 : M_min + 1 ≤ q := (mem_primeInterval.mp hq'.1).1
          exact max_le hq1 hq'.2
    exact Nat.le_log_of_pow_le hb2 (hpow.trans hprod)
  · simpa [badBoundNat] using hg

/-- Specialization to dyadic scaling `d = 2 ^ s` (automatically coprime to odd prime `p`). -/
theorem dyadicSet_pow2_scaled_covers_zmod {M_min M a p s : ℕ} [Fact p.Prime]
    (hMmin : 2 ≤ M_min) (ha : 2 ≤ a) (hMp : 2 ^ a * M < p) (hMpos : 1 ≤ M)
    (hg : 2 ^ ((primeInterval M_min M).card - badBoundNat M_min M a p) * p ^ 2 <
          27 ^ ((primeInterval M_min M).card - badBoundNat M_min M a p))
    (r : ZMod p) :
    ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => 2 ^ s * m) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = r := by
  have hp : p.Prime := Fact.out
  have h2a : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hp2 : p ≠ 2 := by nlinarith
  have hndvd : ¬ p ∣ 2 ^ s := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  exact dyadicSet_scaled_covers_zmod hMmin ha hMp (by positivity) hndvd hg r

/-! ### Section 5: Verified Parameter Certificates (`2^32 ≤ N ≤ 2^333`) and Asymptotic Regime -/

/-- The 15 primes `≤ 47`; since `53 ^ 2 = 2809 > 2808`, trial division by these 15 primes is an
exact primality test on `[0, 2808]`. -/
def smallPrimes15 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- Fast kernel-decidable primality predicate on `[0, 2808]`. -/
def isPrimeLe2808 (n : ℕ) : Bool :=
  if n ≤ 47 then smallPrimes15.contains n
  else if n ≤ 2808 then
    (n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0) &&
    (n % 11 != 0) && (n % 13 != 0) && (n % 17 != 0) && (n % 19 != 0) &&
    (n % 23 != 0) && (n % 29 != 0) && (n % 31 != 0) && (n % 37 != 0) &&
    (n % 41 != 0) && (n % 43 != 0) && (n % 47 != 0)
  else false

private lemma smallPrimes15_le_47 : ∀ q ∈ smallPrimes15, 2 ≤ q ∧ q ≤ 47 := by
  decide

private lemma prime_le_52_mem_smallPrimes15 : ∀ k : Fin 53, Nat.Prime k.val → k.val ∈ smallPrimes15 := by
  decide

private lemma smallPrimes15_contains_iff_prime_le_47 :
    ∀ k : Fin 48, smallPrimes15.contains k.val = true ↔ Nat.Prime k.val := by
  decide

private lemma not_dvd_smallPrimes15_iff (n : ℕ) :
    ((n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0) &&
     (n % 11 != 0) && (n % 13 != 0) && (n % 17 != 0) && (n % 19 != 0) &&
     (n % 23 != 0) && (n % 29 != 0) && (n % 31 != 0) && (n % 37 != 0) &&
     (n % 41 != 0) && (n % 43 != 0) && (n % 47 != 0)) = true ↔
      ∀ q ∈ smallPrimes15, n % q ≠ 0 := by
  simp [smallPrimes15, Bool.and_eq_true, bne_iff_ne, and_assoc]

lemma isPrimeLe2808_iff {n : ℕ} (hn : n ≤ 2808) :
    isPrimeLe2808 n = true ↔ Nat.Prime n := by
  unfold isPrimeLe2808
  by_cases h47 : n ≤ 47
  · simp only [h47, ↓reduceIte]
    exact smallPrimes15_contains_iff_prime_le_47 ⟨n, by omega⟩
  · simp only [h47, hn, ↓reduceIte, not_dvd_smallPrimes15_iff]
    constructor
    · intro hall
      by_contra hnp
      have hn1 : n ≠ 1 := by omega
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_lt : n.minFac < 53 := by nlinarith
      have hmf_mem : n.minFac ∈ smallPrimes15 :=
        prime_le_52_mem_smallPrimes15 ⟨n.minFac, hmf_lt⟩ hmf_prime
      exact hall n.minFac hmf_mem (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
    · intro hp q hq hmod
      have hq_bounds := smallPrimes15_le_47 q hq
      have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

/-- Computable list of primes in `(M_min, M]` (exact for `M ≤ 2808`). -/
def primeListIoc (M_min M : ℕ) : List ℕ :=
  ((List.range (M - M_min)).map (fun k => k + (M_min + 1))).filter isPrimeLe2808

lemma primeListIoc_nodup (M_min M : ℕ) : (primeListIoc M_min M).Nodup := by
  unfold primeListIoc
  refine List.Nodup.filter _ (List.Nodup.map ?_ List.nodup_range)
  intro a b h
  dsimp only at h
  omega

lemma primeListIoc_toFinset {M_min M : ℕ} (hM : M ≤ 2808) :
    (primeListIoc M_min M).toFinset = primeInterval M_min M := by
  ext q
  simp only [List.mem_toFinset, primeListIoc, List.mem_filter, List.mem_map, List.mem_range,
    mem_primeInterval]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hp⟩
    have hq_le : k + (M_min + 1) ≤ M := by omega
    exact ⟨by omega, hq_le, (isPrimeLe2808_iff (hq_le.trans hM)).mp hp⟩
  · rintro ⟨h1, h2, hp⟩
    refine ⟨⟨q - (M_min + 1), by omega, by omega⟩, (isPrimeLe2808_iff (h2.trans hM)).mpr hp⟩

lemma primeInterval_card_eq_length {M_min M : ℕ} (hM : M ≤ 2808) :
    (primeInterval M_min M).card = (primeListIoc M_min M).length := by
  rw [← primeListIoc_toFinset hM, List.toFinset_card_of_nodup (primeListIoc_nodup M_min M)]

/-- Divide-and-conquer computation of `(card, ∑ (1000000 / q + 1))` over primes in `(lo, hi]`
with recursion depth `≤ 12` for `hi ≤ 2808` (zero kernel `maxRecDepth` pressure). -/
def primeCountMicro : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi =>
    if lo < hi then
      if isPrimeLe2808 hi then (1, 1000000 / hi + 1) else (0, 0)
    else (0, 0)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then (0, 0)
    else if hi = lo + 1 then
      if isPrimeLe2808 hi then (1, 1000000 / hi + 1) else (0, 0)
    else
      let mid := (lo + hi) / 2
      let p1 := primeCountMicro fuel lo mid
      let p2 := primeCountMicro fuel mid hi
      (p1.1 + p2.1, p1.2 + p2.2)

lemma primeCountMicro_eq {fuel lo hi : ℕ} (hhi : hi ≤ 2808) (hfuel : hi - lo ≤ 2 ^ fuel) :
    primeCountMicro fuel lo hi =
      ((primeInterval lo hi).card, ∑ q ∈ primeInterval lo hi, (1000000 / q + 1)) := by
  induction fuel generalizing lo hi with
  | zero =>
    have hle : hi - lo ≤ 1 := by simpa using hfuel
    unfold primeCountMicro
    by_cases hlt : lo < hi
    · have hIoc : Finset.Ioc lo hi = {hi} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      simp only [hlt, ↓reduceIte, primeInterval, hIoc]
      by_cases hp : isPrimeLe2808 hi = true
      · have hp' : Nat.Prime hi := (isPrimeLe2808_iff hhi).mp hp
        simp [hp, Finset.filter_singleton, hp']
      · have hp' : ¬ Nat.Prime hi := fun h => hp ((isPrimeLe2808_iff hhi).mpr h)
        simp [hp, Finset.filter_singleton, hp']
    · have hIoc : Finset.Ioc lo hi = ∅ := Finset.Ioc_eq_empty (by omega)
      simp [hlt, primeInterval, hIoc]
  | succ fuel ih =>
    unfold primeCountMicro
    by_cases hle : hi ≤ lo
    · simp [hle, primeInterval]
    · by_cases h1 : hi = lo + 1
      · simp only [h1, ↓reduceIte, primeInterval]
        have hIoc' : Finset.Ioc lo (lo + 1) = {lo + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [hIoc']
        by_cases hp : isPrimeLe2808 (lo + 1) = true
        · have hp' : Nat.Prime (lo + 1) := (isPrimeLe2808_iff (by omega)).mp hp
          simp [hp, Finset.filter_singleton, hp']
        · have hp' : ¬ Nat.Prime (lo + 1) := fun h => hp ((isPrimeLe2808_iff (by omega)).mpr h)
          simp [hp, Finset.filter_singleton, hp']
      · simp only [hle, h1, ↓reduceIte]
        set mid := (lo + hi) / 2
        have hlo_mid : lo ≤ mid := by omega
        have hmid_hi : mid ≤ hi := by omega
        have hmid_le : mid ≤ 2808 := hmid_hi.trans hhi
        have hf1 : mid - lo ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
          omega
        have hf2 : hi - mid ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
          omega
        rw [ih hmid_le hf1, ih hhi hf2]
        have hunion : primeInterval lo hi = primeInterval lo mid ∪ primeInterval mid hi := by
          simp only [primeInterval, ← Finset.filter_union]
          congr 1
          exact (Finset.Ioc_union_Ioc_eq_Ioc hlo_mid hmid_hi).symm
        have hdisj : Disjoint (primeInterval lo mid) (primeInterval mid hi) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (mem_primeInterval.mp hx1).2.1
          have := (mem_primeInterval.mp hx2).1
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj]

/-- Split `2 ^ n` as `2 ^ (n / 2) * 2 ^ (n - n / 2)` so exponents stay `≤ 256` for `n ≤ 512`. -/
def pow2Split (n : ℕ) : ℕ :=
  2 ^ (n / 2) * 2 ^ (n - n / 2)

lemma pow2Split_eq (n : ℕ) : pow2Split n = 2 ^ n := by
  unfold pow2Split
  rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self n 2)]

/-- Micro-unit integer upper bound check certifying `∑_{m ∈ dyadicSet} 1/m ≤ H_num / 1000`. -/
lemma dyadicSet_harm_le_of_micro_sum {M_min M a H_num : ℕ}
    (hMmin : 2 ≤ M_min)
    (hcheck : (2 * 2 ^ a - 1) * (∑ q ∈ primeInterval M_min M, (1000000 / q + 1)) ≤
      H_num * (1000 * 2 ^ a)) :
    ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m ≤ (H_num : ℝ) / 1000 := by
  rw [dyadicSet_harm_eq hMmin]
  have hsum_le :
      ∑ q ∈ primeInterval M_min M, (1 : ℝ) / (q : ℝ) ≤
        ((∑ q ∈ primeInterval M_min M, (1000000 / q + 1) : ℕ) : ℝ) / 1000000 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : 0 < q := (mem_primeInterval.mp hq).2.2.pos
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    rw [div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 1000000)]
    have hnat : 1000000 ≤ (1000000 / q + 1) * q := by
      have hlt := Nat.lt_mul_div_succ 1000000 hq_pos
      linarith
    have hreal : (1000000 : ℝ) ≤ ((1000000 / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hcoef_eq : (2 - (1 : ℝ) / 2 ^ a) = ((2 * 2 ^ a - 1 : ℕ) : ℝ) / (2 ^ a : ℝ) := by
    have hge1 : 1 ≤ 2 * 2 ^ a := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hpos : (2 : ℝ) ^ a ≠ 0 := by positivity
    field_simp [hpos]
  have hcoef_nonneg : 0 ≤ (2 - (1 : ℝ) / 2 ^ a) := by
    rw [hcoef_eq]
    positivity
  calc
    (2 - (1 : ℝ) / 2 ^ a) * ∑ q ∈ primeInterval M_min M, (1 : ℝ) / q
        ≤ (2 - (1 : ℝ) / 2 ^ a) *
            (((∑ q ∈ primeInterval M_min M, (1000000 / q + 1) : ℕ) : ℝ) / 1000000) :=
          mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
    _ = (((2 * 2 ^ a - 1 : ℕ) : ℝ) *
          ((∑ q ∈ primeInterval M_min M, (1000000 / q + 1) : ℕ) : ℝ)) /
          ((1000000 : ℝ) * (2 ^ a : ℝ)) := by
        rw [hcoef_eq]
        ring
    _ ≤ ((H_num * (1000 * 2 ^ a) : ℕ) : ℝ) / ((1000000 : ℝ) * (2 ^ a : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hcheck
    _ = (H_num : ℝ) / 1000 := by
        push_cast
        have hpos : (2 : ℝ) ^ a ≠ 0 := by positivity
        field_simp [hpos]
        ring

/-- Primorial bucket upper bound computed on `primeListIoc` using cutoff `c`. -/
def primBucketBound (M_min M a P_max t c : ℕ) : ℕ :=
  let ps := (primeListIoc M_min M).filter (fun q => decide (t * 2 ^ a ≤ q))
  let D := min (((t + 1) * P_max) / 2) ((M * P_max) / 2 ^ (a + 1))
  let U := ps.filter (fun q => decide (q ≤ c))
  if D < U.prod then U.length - 1 else ps.length

/-- Boolean certificate checker for a primorial-bounded parameter tuple `(M_min, M, a, H_num)`
valid for all `p ≤ P_max` (used for small `M ≤ 200`). -/
def checkPrimCert (M_min M a P_max H_num : ℕ) (cuts : List ℕ) : Bool :=
  decide (2 ≤ M_min) && decide (2 ≤ a) && decide (1 ≤ M) && decide (M ≤ 2808) &&
  (let cm := primeCountMicro 12 M_min M
   let B := ((List.range (M / 2 ^ a + 1)).map
     (fun t => primBucketBound M_min M a P_max t (cuts.getD t 0))).sum
   let g := cm.1 - B
   decide (2 ^ g * P_max ^ 2 < 27 ^ g) &&
   decide ((2 * 2 ^ a - 1) * cm.2 ≤ H_num * (1000 * 2 ^ a)))

/-- Soundness of `checkPrimCert`: certifies covering for EVERY prime `2^a * M < p ≤ P_max` and
coprime scaling `d`, plus the exact harmonic sum bound `≤ H_num / 1000`. -/
theorem checkPrimCert_sound {M_min M a P_max H_num : ℕ} {cuts : List ℕ}
    (hcert : checkPrimCert M_min M a P_max H_num cuts = true) :
    (∀ (p d : ℕ) [Fact p.Prime], 2 ^ a * M < p → p ≤ P_max → d ≠ 0 → ¬ p ∣ d →
      ∀ r : ZMod p, ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => d * m) ∧
        ∑ n ∈ S, (n : ZMod p)⁻¹ = r) ∧
    ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m ≤ (H_num : ℝ) / 1000 := by
  unfold checkPrimCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hMmin, ha⟩, hM1⟩, hM2808⟩, ⟨hg_max, hharm⟩⟩
  have hcm : primeCountMicro 12 M_min M =
      ((primeInterval M_min M).card, ∑ q ∈ primeInterval M_min M, (1000000 / q + 1)) :=
    primeCountMicro_eq hM2808 (by omega)
  have hcm1 : (primeCountMicro 12 M_min M).1 = (primeInterval M_min M).card := by rw [hcm]
  have hcm2 : (primeCountMicro 12 M_min M).2 = ∑ q ∈ primeInterval M_min M, (1000000 / q + 1) := by
    rw [hcm]
  rw [hcm1] at hg_max
  rw [hcm2] at hharm
  refine ⟨?_, dyadicSet_harm_le_of_micro_sum hMmin hharm⟩
  intro p d _ hMp hp_le hd0 hdp r
  let badB : ℕ → ℕ := fun t => primBucketBound M_min M a P_max t (cuts.getD t 0)
  have hsum_eq :
      ∑ t ∈ Finset.range (M / 2 ^ a + 1), badB t =
        ((List.range (M / 2 ^ a + 1)).map badB).sum := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext x
    simp
  apply dyadicSet_scaled_covers_zmod_of_badBound hMmin ha hMp hd0 hdp badB
  · intro t _ S hS hprod
    set c := cuts.getD t 0
    set ps := (primeListIoc M_min M).filter (fun q => decide (t * 2 ^ a ≤ q))
    set D_max := min (((t + 1) * P_max) / 2) ((M * P_max) / 2 ^ (a + 1))
    set U := ps.filter (fun q => decide (q ≤ c))
    have hps_nodup : ps.Nodup := (primeListIoc_nodup M_min M).filter _
    have hps_toFinset : ps.toFinset = (primeInterval M_min M).filter (fun q => t * 2 ^ a ≤ q) := by
      ext q
      simp only [ps, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
        ← primeListIoc_toFinset hM2808]
    have hU_nodup : U.Nodup := hps_nodup.filter _
    have hU_toFinset : U.toFinset = ps.toFinset.filter (· ≤ c) := by
      ext q
      simp [U]
    have hD_le : min (((t + 1) * p) / 2) ((M * p) / 2 ^ (a + 1)) ≤ D_max :=
      min_le_min (Nat.div_le_div_right (Nat.mul_le_mul_left _ hp_le))
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ hp_le))
    have hS_sub_ps : S ⊆ ps.toFinset := by rwa [hps_toFinset]
    change S.card ≤ if D_max < U.prod then U.length - 1 else ps.length
    split_ifs with hlt
    · have hprod_U : ∏ x ∈ ps.toFinset.filter (· ≤ c), x = U.prod := by
        rw [← hU_toFinset, List.prod_toFinset _ hU_nodup]
        simp
      have hpos_ps : ∀ x ∈ ps.toFinset, 1 ≤ x := by
        intro x hx
        rw [hps_toFinset] at hx
        exact (mem_primeInterval.mp (Finset.mem_filter.mp hx).1).2.2.one_le
      have hcard_lt : S.card < (ps.toFinset.filter (· ≤ c)).card :=
        card_lt_of_filter_le_prod_gt hS_sub_ps hpos_ps c D_max (hprod.trans hD_le)
          (by rwa [hprod_U])
      have hU_card : (ps.toFinset.filter (· ≤ c)).card = U.length := by
        rw [← hU_toFinset, List.toFinset_card_of_nodup hU_nodup]
      omega
    · have hle := Finset.card_le_card hS_sub_ps
      rwa [List.toFinset_card_of_nodup hps_nodup] at hle
  · rw [hsum_eq]
    have hp_sq : p ^ 2 ≤ P_max ^ 2 := Nat.pow_le_pow_left hp_le 2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp_sq) hg_max

/-- Boolean certificate checker for a pure-power witness list `bnds` (uses `primeCountMicro 12`
and `pow2Split`, zero `Nat.log` reduction, zero `maxRecDepth` / `exponentiation.threshold` issues). -/
def checkNatCert (hi M_min M a H_num : ℕ) (bnds : List ℕ) : Bool :=
  let P_max := pow2Split hi / (2 ^ a * M)
  decide (2 ≤ M_min) && decide (2 ≤ a) && decide (1 ≤ M) && decide (M ≤ 2808) &&
  ((List.range (M / 2 ^ a + 1)).all (fun t =>
    let b := max (M_min + 1) (t * 2 ^ a)
    let D := min (((t + 1) * P_max) / 2) ((M * P_max) / 2 ^ (a + 1))
    decide (D < b ^ (bnds.getD t 0 + 1)))) &&
  (let cm := primeCountMicro 12 M_min M
   let B := ((List.range (M / 2 ^ a + 1)).map (fun t => bnds.getD t 0)).sum
   let g := cm.1 - B
   decide (2 ^ g * P_max ^ 2 < 27 ^ g) &&
   decide ((2 * 2 ^ a - 1) * cm.2 ≤ H_num * (1000 * 2 ^ a)))

/-- Verified certificate bundle on `N ∈ [2^lo, 2^hi]`. -/
def IntervalCertValid (hi M_min M a H_num : ℕ) : Prop :=
  (∀ (p d : ℕ) [Fact p.Prime], 2 ^ a * M < p → p ≤ 2 ^ hi / (2 ^ a * M) → d ≠ 0 → ¬ p ∣ d →
    ∀ r : ZMod p, ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => d * m) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = r) ∧
  ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m ≤ (H_num : ℝ) / 1000

/-- Soundness of `checkNatCert`: certifies `IntervalCertValid hi M_min M a H_num`. -/
theorem checkNatCert_sound {hi M_min M a H_num : ℕ} {bnds : List ℕ}
    (hcert : checkNatCert hi M_min M a H_num bnds = true) :
    IntervalCertValid hi M_min M a H_num := by
  unfold checkNatCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hMmin, ha⟩, hM1⟩, hM2808⟩, hbnds⟩, ⟨hg_max, hharm⟩⟩
  have hcm : primeCountMicro 12 M_min M =
      ((primeInterval M_min M).card, ∑ q ∈ primeInterval M_min M, (1000000 / q + 1)) :=
    primeCountMicro_eq hM2808 (by omega)
  have hcm1 : (primeCountMicro 12 M_min M).1 = (primeInterval M_min M).card := by rw [hcm]
  have hcm2 : (primeCountMicro 12 M_min M).2 = ∑ q ∈ primeInterval M_min M, (1000000 / q + 1) := by
    rw [hcm]
  rw [hcm1] at hg_max
  rw [hcm2] at hharm
  set P_max := 2 ^ hi / (2 ^ a * M)
  have hP_eq : pow2Split hi / (2 ^ a * M) = P_max := by rw [pow2Split_eq]
  rw [hP_eq] at hbnds hg_max
  refine ⟨?_, dyadicSet_harm_le_of_micro_sum hMmin hharm⟩
  intro p d _ hMp hp_le hd0 hdp r
  let badB : ℕ → ℕ := fun t => bnds.getD t 0
  have hsum_eq :
      ∑ t ∈ Finset.range (M / 2 ^ a + 1), badB t =
        ((List.range (M / 2 ^ a + 1)).map badB).sum := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext x
    simp
  apply dyadicSet_scaled_covers_zmod_of_badBound hMmin ha hMp hd0 hdp badB
  · intro t ht S hS hprod
    have ht_list : t ∈ List.range (M / 2 ^ a + 1) := List.mem_range.mpr (Finset.mem_range.mp ht)
    have hlt := hbnds t ht_list
    set b := max (M_min + 1) (t * 2 ^ a)
    have hb2 : 1 < b := by omega
    have hD_le : min (((t + 1) * p) / 2) ((M * p) / 2 ^ (a + 1)) ≤
        min (((t + 1) * P_max) / 2) ((M * P_max) / 2 ^ (a + 1)) :=
      min_le_min (Nat.div_le_div_right (Nat.mul_le_mul_left _ hp_le))
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ hp_le))
    have hpow : b ^ S.card ≤ ∏ q ∈ S, q := by
      calc
        b ^ S.card = ∏ _q ∈ S, b := (Finset.prod_const b).symm
        _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod fun q hq => by
          have hq' := Finset.mem_filter.mp (hS hq)
          have hq1 : M_min + 1 ≤ q := (mem_primeInterval.mp hq'.1).1
          exact max_le hq1 hq'.2
    have hpow_lt : b ^ S.card < b ^ (badB t + 1) := lt_of_le_of_lt (hpow.trans (hprod.trans hD_le)) hlt
    have hcard_lt : S.card < badB t + 1 := (Nat.pow_lt_pow_iff_right hb2).mp hpow_lt
    omega
  · rw [hsum_eq]
    have hp_sq : p ^ 2 ≤ P_max ^ 2 := Nat.pow_le_pow_left hp_le 2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp_sq) hg_max

theorem cert_32_33 : IntervalCertValid 33 11 113 5 1148 :=
  checkPrimCert_sound (cuts := [29, 47, 79, 107]) (by decide)

theorem cert_33_34 : IntervalCertValid 34 5 113 5 1608 :=
  checkPrimCert_sound (cuts := [23, 53, 79, 107]) (by decide)

theorem cert_34_35 : IntervalCertValid 35 5 127 5 1623 :=
  checkPrimCert_sound (cuts := [23, 53, 79, 107]) (by decide)

theorem cert_35_36 : IntervalCertValid 36 17 157 5 978 :=
  checkPrimCert_sound (cuts := [37, 53, 79, 107, 149]) (by decide)

theorem cert_36_37 : IntervalCertValid 37 7 157 5 1425 :=
  checkPrimCert_sound (cuts := [29, 53, 83, 107, 149]) (by decide)

theorem cert_37_38 : IntervalCertValid 38 7 163 5 1437 :=
  checkPrimCert_sound (cuts := [29, 53, 83, 107, 149, 0]) (by decide)

theorem cert_38_40 : IntervalCertValid 40 11 109 6 1139 :=
  checkPrimCert_sound (cuts := [31, 83]) (by decide)

theorem cert_40_43 : IntervalCertValid 43 11 127 6 1172 :=
  checkPrimCert_sound (cuts := [37, 83]) (by decide)

theorem cert_43_47 : IntervalCertValid 47 13 167 6 1127 :=
  checkPrimCert_sound (cuts := [41, 89, 151]) (by decide)

theorem cert_47_52 : IntervalCertValid 52 17 239 6 1137 :=
  checkNatCert_sound (bnds := [8, 6, 5, 5]) (by decide)

theorem cert_52_58 : IntervalCertValid 58 41 359 6 846 :=
  checkNatCert_sound (bnds := [7, 7, 6, 5, 5, 5]) (by decide)

theorem cert_58_66 : IntervalCertValid 66 37 491 6 997 :=
  checkNatCert_sound (bnds := [9, 8, 7, 6, 6, 6, 6, 6]) (by decide)

theorem cert_66_76 : IntervalCertValid 76 31 349 7 940 :=
  checkNatCert_sound (bnds := [11, 8, 7]) (by decide)

theorem cert_76_90 : IntervalCertValid 90 29 467 7 1106 :=
  checkNatCert_sound (bnds := [14, 10, 9, 8]) (by decide)

theorem cert_90_110 : IntervalCertValid 110 47 761 7 995 :=
  checkNatCert_sound (bnds := [16, 13, 11, 10, 10, 10]) (by decide)

theorem cert_110_140 : IntervalCertValid 140 29 719 8 1234 :=
  checkNatCert_sound (bnds := [24, 15, 13]) (by decide)

theorem cert_140_180 : IntervalCertValid 180 53 1223 8 1092 :=
  checkNatCert_sound (bnds := [27, 20, 18, 16, 16]) (by decide)

theorem cert_180_240 : IntervalCertValid 240 61 2521 8 1214 :=
  checkNatCert_sound (bnds := [36, 27, 24, 23, 22, 21, 21, 20, 20, 19]) (by decide)

theorem cert_240_333 : IntervalCertValid 333 61 2417 9 1208 :=
  checkNatCert_sound (bnds := [52, 34, 31, 29, 28]) (by decide)

/-- Asymptotic zero-PNT covering theorem (for `N ≥ 2^333` and any large `p`):
whenever `31 ≤ M_min`, `M < 2 ^ a` (single bucket `t = 0`), and
`Nat.log 2 p + 1 ≤ (primeInterval M_min M).card`, every coprime scaling `d • dyadicSet M_min M a`
covers `ZMod p` by inverse subset sums. -/
theorem dyadicSet_asymptotic_covers_zmod {M_min M a p d : ℕ} [Fact p.Prime]
    (hMmin : 31 ≤ M_min) (ha : 2 ≤ a) (hMlt : M < 2 ^ a) (hMp : 2 ^ a * M < p)
    (hd0 : d ≠ 0) (hdp : ¬ p ∣ d)
    (hP : Nat.log 2 p + 1 ≤ (primeInterval M_min M).card)
    (r : ZMod p) :
    ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => d * m) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = r := by
  have hp : p.Prime := Fact.out
  have hMdiv : M / 2 ^ a = 0 := Nat.div_eq_of_lt hMlt
  have hbad_eq : badBoundNat M_min M a p =
      Nat.log (M_min + 1) (min (p / 2) ((M * p) / 2 ^ (a + 1))) := by
    simp [badBoundNat, hMdiv]
  have hbad_le_log : badBoundNat M_min M a p ≤ Nat.log (M_min + 1) (p / 2) := by
    rw [hbad_eq]
    exact Nat.log_mono_right (min_le_left _ _)
  set b := Nat.log 2 p
  set k := Nat.log (M_min + 1) (p / 2)
  have hk_le : 5 * k ≤ b := by
    by_cases hk0 : k = 0
    · omega
    have hpow_le : (M_min + 1) ^ k ≤ p / 2 :=
      Nat.pow_log_le_self (M_min + 1) (by
        have hp2 : 2 ≤ p := hp.two_le
        omega)
    have h32_le : 2 ^ (5 * k) ≤ (M_min + 1) ^ k := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega : 2 ^ 5 ≤ M_min + 1) k
    have hp_lt : p < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hlt : 2 ^ (5 * k) < 2 ^ (b + 1) := by omega
    have hexp : 5 * k < b + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  set g := (primeInterval M_min M).card - badBoundNat M_min M a p
  have hg_ge : 2 * b + 2 ≤ 3 * g := by omega
  have hg_pos : 1 ≤ g := by omega
  have hpow_ineq : 2 ^ g * p ^ 2 < 27 ^ g := by
    have hp_lt : p < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hp2_lt : p ^ 2 < 2 ^ (2 * b + 2) := by
      have : p ^ 2 < (2 ^ (b + 1)) ^ 2 := Nat.pow_lt_pow_left hp_lt (by norm_num)
      rwa [← pow_mul, show (b + 1) * 2 = 2 * b + 2 by ring] at this
    have hstep1 : 2 ^ g * p ^ 2 < 2 ^ g * 2 ^ (2 * b + 2) :=
      Nat.mul_lt_mul_of_pos_left hp2_lt (by positivity)
    have hstep2 : 2 ^ g * 2 ^ (2 * b + 2) ≤ 2 ^ g * 2 ^ (3 * g) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hg_ge)
    have hstep3 : 2 ^ g * 2 ^ (3 * g) = 16 ^ g := by
      rw [← pow_add, show g + 3 * g = 4 * g by ring, pow_mul]
      norm_num
    have hstep4 : 16 ^ g < 27 ^ g :=
      Nat.pow_lt_pow_left (by norm_num : 16 < 27) (by omega)
    exact lt_of_lt_of_le hstep1 (hstep2.trans (by rw [hstep3]; exact hstep4.le))
  exact dyadicSet_scaled_covers_zmod (by omega) ha hMp hd0 hdp hpow_ineq r

/-- Helper: scaled `dyadicSet` stays in `[1, d * (2^a * M)]`. -/
lemma dyadicSet_scaled_subset_Icc {M_min M a d : ℕ} (hd : 1 ≤ d) :
    (dyadicSet M_min M a).image (fun m : ℕ => d * m) ⊆ Finset.Icc 1 (d * (2 ^ a * M)) := by
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  have hmb := Finset.mem_Icc.mp (dyadicSet_subset_Icc M_min M a hm)
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hmb.1, Nat.mul_le_mul_left d hmb.2⟩

/-- Helper: harmonic sum of scaled `dyadicSet`. -/
lemma dyadicSet_scaled_harm_eq {M_min M a d : ℕ} (hd0 : d ≠ 0) :
    ∑ n ∈ (dyadicSet M_min M a).image (fun m : ℕ => d * m), (1 : ℝ) / n =
      (1 : ℝ) / d * ∑ m ∈ dyadicSet M_min M a, (1 : ℝ) / m := by
  have hinj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ hd0
  rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [one_div_mul_one_div]

/-- Helper: no odd prime square divides any element of `2^s • dyadicSet`. -/
lemma dyadicSet_pow2_scaled_no_odd_sq_dvd {M_min M a s n r : ℕ}
    (hn : n ∈ (dyadicSet M_min M a).image (fun m : ℕ => 2 ^ s * m))
    (hr : r.Prime) (hr2 : r ≠ 2) : ¬ (r ^ 2 ∣ n) := by
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  exact dyadicSet_no_odd_sq_dvd hm hr hr2

/-- Helper: apply `IntervalCertValid` to any `N ≤ 2 ^ hi` and prime `p` with `p * (2^a * M) ≤ N`. -/
lemma IntervalCertValid.covers_of_le {hi M_min M a H_num N p d : ℕ} [Fact p.Prime]
    (h : IntervalCertValid hi M_min M a H_num) (hMpos : 1 ≤ M) (hN : N ≤ 2 ^ hi)
    (hMp : 2 ^ a * M < p) (hpN : p * (2 ^ a * M) ≤ N) (hd0 : d ≠ 0) (hdp : ¬ p ∣ d)
    (r : ZMod p) :
    ∃ S : Finset ℕ, S ⊆ (dyadicSet M_min M a).image (fun m : ℕ => d * m) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = r := by
  have hL0_pos : 0 < 2 ^ a * M := Nat.mul_pos (by positivity) hMpos
  have hp_le : p ≤ 2 ^ hi / (2 ^ a * M) :=
    (Nat.le_div_iff_mul_le hL0_pos).mpr (hpN.trans hN)
  exact h.1 p d hMp hp_le hd0 hdp r

end Erdos308Ws53DyadicFourier
