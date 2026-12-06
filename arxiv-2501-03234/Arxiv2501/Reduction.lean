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
public import Arxiv2501.Defs

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Reduction of $S(p)$ to Weighted Digamma Fluctuations

*References:* Robert Renneson ([hexagon:2611.01493v1](https://hexagonmath.org/2611.01493)),
proving Conjecture 4.4 of Berndt–Bhat–Meyer–Xie–Zaharescu ([arXiv:2501.03234](https://arxiv.org/abs/2501.03234)).
This file adapts Section 2 of Renneson's reduction of $S(p)$ to
$M(p) + \Phi_{\mathrm{head}}(p) + \Phi_{\mathrm{mid}}(p) + O(1)$
without Weil's Kloosterman bound.
-/

@[expose] public section


namespace Arxiv.«2501.03234».Reduction

section Definitions

open Nat Finset BigOperators

/-- The set of odd positive integers less than `p`. -/
def O_p (p : ℕ) : Finset ℕ := (Finset.Ico 1 p).filter Odd

/-- Sign of the least nonnegative residue modulo `p`. -/
def lam (p : ℕ) (a : ZMod p) : ℝ := if a.val % 2 = 0 then 1 else -1

/-- The sign matrix $E_p(u, n) = -\lambda_p(u n^{-1})$. -/
def E_p (p u n : ℕ) : ℝ := - lam p ((u : ZMod p) * (n : ZMod p)⁻¹)

/-- Least nonnegative residue of $-p^{-1} \pmod n$. -/
def c_n (p n : ℕ) : ℕ := (-(p : ZMod n)⁻¹).val

/-- Periodic sign sequence $\epsilon_n(v)$. -/
def eps (p n v : ℕ) : ℝ :=
  if n = 1 then 1 else if (v * c_n p n) % n % 2 = 0 then 1 else -1

/-- Normalized cotangent weight $b_p(n) = \frac{\pi}{2p} \cot\frac{\pi n}{2p}$. -/
noncomputable def b_p (p n : ℕ) : ℝ :=
  (Real.pi / (2 * p)) * (Real.tan (Real.pi * n / (2 * p)))⁻¹

/-- Regularized digamma function $\psi(y) + \gamma$. -/
noncomputable def rpsi0 (y : ℝ) : ℝ :=
  -(1 / y) + ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y))

/-- Head contribution $\Phi_{\mathrm{head}}(p, Z)$ for odd $3 \le n \le Z$. -/
noncomputable def Phi_head (p Z : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 1 Z).filter Odd,
    (-(1 / (2 * (n : ℝ) ^ 2)) *
      ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd, eps p n v * rpsi0 ((v : ℝ) / (2 * n)))

/-- Middle contribution $\Phi_{\mathrm{mid}}(p, Z)$ for odd $Z < n < p$. -/
noncomputable def Phi_mid (p Z : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd,
    (-(1 / (2 * (n : ℝ) ^ 2)) *
      ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd, eps p n v * rpsi0 ((v : ℝ) / (2 * n)))

/-- Harmonic double sum $D(p) = \sum_{u, n \in O_p} E_p(u, n) / (u n)$. -/
noncomputable def D_p (p : ℕ) : ℝ :=
  ∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n / ((u : ℝ) * n)

end Definitions

section DoubleOddSum

open Nat Finset BigOperators

private lemma natFloor_mul_div_eq (h j p : ℕ) :
    ⌊(h * j : ℚ) / p⌋₊ = (h * j) / p := by
  rw [show (h * j : ℚ) / p = ((h * j : ℕ) : ℚ) / (p : ℕ) by push_cast; rfl]
  exact Nat.floor_div_eq_div (h * j) p

private lemma div_sub_mul_eq (h j p : ℕ) (hp : p.Prime)
    (hh1 : 1 ≤ h) (hhp : h < p) (hj1 : 1 ≤ j) (hjp : j < p) :
    ((p - h) * j) / p = j - 1 - (h * j) / p := by
  have hp0 : 0 < p := hp.pos
  have hndvd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact (Nat.not_dvd_of_pos_of_lt hh1 hhp) h1
    · exact (Nat.not_dvd_of_pos_of_lt hj1 hjp) h2
  have hmod_pos : 0 < (h * j) % p :=
    Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hmod_lt : (h * j) % p < p := Nat.mod_lt _ hp0
  have hdiv : h * j = p * ((h * j) / p) + (h * j) % p := (Nat.div_add_mod (h * j) p).symm
  have hle_j : (h * j) / p + 1 ≤ j := by
    have hlt : h * j < p * j := Nat.mul_lt_mul_of_pos_right hhp hj1
    nlinarith
  have h_eq : (p - h) * j = p * (j - 1 - (h * j) / p) + (p - (h * j) % p) := by
    have h1N : (p - h) * j = p * j - h * j := Nat.sub_mul p h j
    have h1 : (((p - h) * j : ℕ) : ℤ) = (p : ℤ) * j - h * j := by
      rw [h1N, Nat.cast_sub (Nat.mul_le_mul_right j hhp.le)]
      push_cast; ring
    have hdivZ : (h * j : ℤ) = p * ↑((h * j) / p) + ↑((h * j) % p) := by
      exact_mod_cast hdiv
    have h_rhs : ((p * (j - 1 - (h * j) / p) + (p - (h * j) % p) : ℕ) : ℤ) =
        p * ((j : ℤ) - 1 - ↑((h * j) / p)) + (p - ↑((h * j) % p)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : (h * j) / p ≤ j - 1),
        Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub hmod_lt.le]
      ring
    exact Nat.cast_injective
      (by linarith [h1, hdivZ, h_rhs] :
        (((p - h) * j : ℕ) : ℤ) =
          ((p * (j - 1 - (h * j) / p) + (p - (h * j) % p) : ℕ) : ℤ))
  rw [h_eq, add_comm, mul_comm p _, Nat.add_mul_div_right _ _ hp0,
    Nat.div_eq_of_lt (by omega), zero_add]

private lemma neg_one_pow_add_sub_eq (a b : ℕ) (h : b ≤ a) :
    ((-1 : ℝ) ^ (a - b)) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  have h1 : (-1 : ℝ) ^ a = (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have h2 : ((-1 : ℝ) ^ b) * ((-1 : ℝ) ^ b) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (a - b)
      = (-1 : ℝ) ^ (a - b) * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) := by rw [h2, mul_one]
    _ = ((-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by rw [← h1]

/-- Reduction of `S(p)` to the double sum over odd integers in `(0, p)`. -/
theorem S_eq_double_odd_sum (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    (Arxiv.«2501.03234».S p : ℝ) =
      2 * ∑ h ∈ O_p p, ∑ j ∈ O_p p, ((-1 : ℝ) ^ ((h * j) / p)) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  push_cast
  simp_rw [natFloor_mul_div_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Ico 1 p,
      (∑ h ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (j + 1 + (h * j) / p)) =
        if Odd j then 2 * ∑ h ∈ O_p p, (-1 : ℝ) ^ ((h * j) / p) else 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rcases Nat.even_or_odd j with hj_even | hj_odd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hj_even)]
      have hpair : ∑ h ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (j + 1 + (h * j) / p) =
          ∑ h ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (j + 1 + ((p - h) * j) / p) := by
        refine Finset.sum_bij (fun h _ => p - h) ?_ ?_ ?_ ?_
        · intro h hh; rw [Finset.mem_Ico] at hh ⊢; omega
        · intro h1 hh1 h2 hh2 heq; rw [Finset.mem_Ico] at hh1 hh2; omega
        · intro h hh
          rw [Finset.mem_Ico] at hh
          exact ⟨p - h, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro h hh; rw [Finset.mem_Ico] at hh; rw [Nat.sub_sub_self hh.2.le]
      have hneg : ∀ h ∈ Finset.Ico 1 p,
          (-1 : ℝ) ^ (j + 1 + ((p - h) * j) / p) = -((-1 : ℝ) ^ (j + 1 + (h * j) / p)) := by
        intro h hh
        rw [Finset.mem_Ico] at hh
        rw [div_sub_mul_eq h j p hp hh.1 hh.2 hj.1 hj.2]
        have hle : (h * j) / p ≤ j - 1 := by
          have hlt : h * j < p * j := Nat.mul_lt_mul_of_pos_right hh.2 hj.1
          have : (h * j) / p < j := Nat.div_lt_of_lt_mul (by linarith)
          omega
        have h1 : j + 1 + (j - 1 - (h * j) / p) = 2 * j - (h * j) / p := by omega
        rw [h1, neg_one_pow_add_sub_eq (2 * j) ((h * j) / p) (by omega)]
        rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
        rw [pow_add, pow_add, pow_one]
        obtain ⟨k, hk⟩ := hj_even
        rw [hk, ← two_mul, pow_mul]; norm_num
      have hsum_neg : ∑ h ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (j + 1 + ((p - h) * j) / p) =
          - ∑ h ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (j + 1 + (h * j) / p) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hneg
      linarith
    · rw [ite_eq_left hj_odd]
      have hsimp : ∀ h ∈ Finset.Ico 1 p,
          (-1 : ℝ) ^ (j + 1 + (h * j) / p) = (-1 : ℝ) ^ ((h * j) / p) := by
        intro h _
        rw [pow_add, pow_add, pow_one]
        obtain ⟨k, hk⟩ := hj_odd
        rw [hk, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one]
        ring
      rw [Finset.sum_congr rfl hsimp]
      have hsplit : Finset.Ico 1 p = O_p p ∪ (Finset.Ico 1 p).filter Even := by
        ext h; simp only [O_p, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · intro hh
          rcases Nat.even_or_odd h with he | ho
          · right; exact ⟨hh, he⟩
          · left; exact ⟨hh, ho⟩
        · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
      have hdisj : Disjoint (O_p p) ((Finset.Ico 1 p).filter Even) := by
        unfold O_p
        rw [Finset.disjoint_filter]
        intro h _ ho he
        exact (Nat.not_odd_iff_even.mpr he) ho
      rw [hsplit, Finset.sum_union hdisj]
      have heven_eq : ∑ h ∈ (Finset.Ico 1 p).filter Even, (-1 : ℝ) ^ ((h * j) / p) =
          ∑ h ∈ O_p p, (-1 : ℝ) ^ ((h * j) / p) := by
        refine Finset.sum_bij (fun h _ => p - h) ?_ ?_ ?_ ?_
        · intro h hh
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hh ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          obtain ⟨a, ha⟩ := hp_odd
          obtain ⟨b, hb⟩ := hh.2
          exact ⟨a - b, by omega⟩
        · intro h1 hh1 h2 hh2 heq
          simp only [Finset.mem_filter, Finset.mem_Ico] at hh1 hh2
          omega
        · intro h hh
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hh ⊢
          refine ⟨p - h, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          obtain ⟨a, ha⟩ := hp_odd
          obtain ⟨b, hb⟩ := hh.2
          exact ⟨a - b, by omega⟩
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_Ico] at hh
          rw [div_sub_mul_eq h j p hp hh.1.1 hh.1.2 hj.1 hj.2]
          have hle : (h * j) / p ≤ j - 1 := by
            have hlt : h * j < p * j := Nat.mul_lt_mul_of_pos_right hh.1.2 hj.1
            have : (h * j) / p < j := Nat.div_lt_of_lt_mul (by linarith)
            omega
          rw [neg_one_pow_add_sub_eq (j - 1) ((h * j) / p) hle]
          obtain ⟨k, hk⟩ := hj_odd
          rw [show j - 1 = 2 * k by omega, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow,
            one_mul]
      rw [heven_eq, two_mul]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_filter]
  simp only [O_p, ← Finset.mul_sum]
  rw [Finset.sum_comm]

end DoubleOddSum

section CotangentMatrix

open Nat Finset BigOperators

private noncomputable def q_p (p : ℕ) (r : ℤ) : ℝ :=
  if r % (2 * p : ℤ) = 0 ∨ r % (2 * p : ℤ) = p then 0
  else if r % (2 * p : ℤ) < p then 1 else -1

private lemma neg_one_pow_div_eq_q_p (p : ℕ) (hp : p.Prime) (_hp_odd : Odd p)
    (h j : ℕ) (hh : h ∈ O_p p) (hj : j ∈ O_p p) :
    (-1 : ℝ) ^ ((h * j) / p) = q_p p (h * j : ℕ) := by
  simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hh hj
  have hp0 : 0 < p := hp.pos
  have hndvd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact (Nat.not_dvd_of_pos_of_lt hh.1.1 hh.1.2) h1
    · exact (Nat.not_dvd_of_pos_of_lt hj.1.1 hj.1.2) h2
  set m := (h * j) / p
  set s := (h * j) % p
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hs_lt : s < p := Nat.mod_lt _ hp0
  have hdiv : h * j = p * m + s := (Nat.div_add_mod (h * j) p).symm
  have hhj_odd : Odd (h * j) := hh.2.mul hj.2
  have hmod2 : ((h * j : ℕ) : ℤ) % (2 * p : ℤ) =
      if m % 2 = 0 then (s : ℤ) else (p : ℤ) + s := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [ite_eq_left hm]
      have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
      obtain ⟨k, hk⟩ := hm2
      have heq : ((h * j : ℕ) : ℤ) = (2 * p : ℤ) * k + s := by
        exact_mod_cast (by nlinarith [hdiv, hk] : h * j = 2 * p * k + s)
      rw [heq, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod_of_dvd]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
      · exact ⟨1, by ring⟩
    · rw [ite_eq_right (by omega)]
      have heq : ((h * j : ℕ) : ℤ) = (2 * p : ℤ) * (m / 2 : ℕ) + (p + s) := by
        have hm' : m = 2 * (m / 2) + 1 := by omega
        exact_mod_cast (by nlinarith [hdiv, hm'] : h * j = 2 * p * (m / 2) + (p + s))
      rw [heq, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod_of_dvd]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
      · exact ⟨1, by ring⟩
  unfold q_p
  rw [hmod2]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · simp only [hm, ↓reduceIte]
    have h1 : ¬ ((s : ℤ) = 0 ∨ (s : ℤ) = p) := by omega
    have h2 : (s : ℤ) < p := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
    rw [hk, pow_mul]; norm_num
  · simp only [hm, one_ne_zero, ↓reduceIte]
    have h1 : ¬ ((p : ℤ) + s = 0 ∨ (p : ℤ) + s = p) := by omega
    have h2 : ¬ ((p : ℤ) + s < p) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have hm' : m = 2 * (m / 2) + 1 := by omega
    rw [hm', pow_add, pow_mul, pow_one]; norm_num

private lemma exp_I_pi_mul_div_ne_one (p : ℕ) (hp0 : 0 < p) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    Complex.exp (Complex.I * (Real.pi * a / p)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have him := congrArg Complex.im hn
  rw [show Complex.I * (↑Real.pi * ↑a / ↑p) = Complex.I * ↑(Real.pi * a / p) by push_cast; rfl,
    show (n : ℂ) * (2 * ↑Real.pi * Complex.I) = Complex.I * ↑((n : ℝ) * (2 * Real.pi)) by
      push_cast; ring] at him
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    one_mul, mul_zero] at him
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have h1 : (a : ℝ) / p = 2 * n := by
    apply mul_left_cancel₀ hpi
    linear_combination him
  have h2 : (a : ℝ) = ((2 * n * p : ℤ) : ℝ) := by
    push_cast; field_simp [hpR] at h1 ⊢; linarith
  have h3 : a = 2 * n * p := Int.cast_injective h2
  exact ha ⟨2 * n, by linarith⟩

private lemma exp_I_pi_mul_int (a : ℤ) :
    Complex.exp (Complex.I * (Real.pi * a)) = if Even a then 1 else -1 := by
  rw [show Complex.I * (Real.pi * (a : ℂ)) = ↑(a * Real.pi) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [ite_eq_left ⟨k, hk⟩, hk]
    push_cast; rw [← two_mul, zpow_mul]; norm_num
  · rw [ite_eq_right (Int.not_even_iff_odd.mpr ⟨k, hk⟩), hk]
    push_cast; rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num

private lemma geom_sum_exp_Ico (p : ℕ) (hp0 : 0 < p) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∑ k ∈ Finset.Ico 1 p, Complex.exp (Complex.I * (Real.pi * a * k / p)) =
      (1 - Complex.exp (Complex.I * (Real.pi * a))) /
        (1 - Complex.exp (Complex.I * (Real.pi * a / p))) - 1 := by
  set z := Complex.exp (Complex.I * (Real.pi * a / p))
  have hz : z ≠ 1 := exp_I_pi_mul_div_ne_one p hp0 a ha
  have hrange : ∑ k ∈ Finset.range p, Complex.exp (Complex.I * (Real.pi * a * k / p)) =
      (1 - Complex.exp (Complex.I * (Real.pi * a))) / (1 - z) := by
    have hpow : ∀ k : ℕ, Complex.exp (Complex.I * (Real.pi * a * k / p)) = z ^ k := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow, geom_sum_eq hz]
    have hzp : z ^ p = Complex.exp (Complex.I * (Real.pi * a)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
      field_simp [hpC]
    rw [hzp]
    have h1z : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have h1z' : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    field_simp [h1z, h1z']; ring
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, mul_zero, zero_div, mul_zero,
    Complex.exp_zero] at hrange
  linear_combination hrange

private lemma sin_cos_sum_Ico_even (p : ℕ) (hp0 : 0 < p) (a : ℤ)
    (ha_even : Even a) (ha : ¬ (p : ℤ) ∣ a) :
    (∑ k ∈ Finset.Ico 1 p, Real.sin (Real.pi * a * k / p) = 0) ∧
    (∑ k ∈ Finset.Ico 1 p, Real.cos (Real.pi * a * k / p) = -1) := by
  have h := geom_sum_exp_Ico p hp0 a ha
  rw [exp_I_pi_mul_int a, ite_eq_left ha_even, sub_self, zero_div, zero_sub] at h
  have hsum : ∀ k : ℕ, Complex.exp (Complex.I * (Real.pi * a * k / p)) =
      Complex.cos (Real.pi * a * k / p) + Complex.I * Complex.sin (Real.pi * a * k / p) := by
    intro k
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    simp [mul_comm]
  have him : (∑ k ∈ Finset.Ico 1 p, Complex.exp (Complex.I * (Real.pi * a * k / p))).im = 0 := by
    rw [h]; simp
  have hre : (∑ k ∈ Finset.Ico 1 p, Complex.exp (Complex.I * (Real.pi * a * k / p))).re = -1 := by
    rw [h]; simp
  simp only [Complex.im_sum, Complex.re_sum] at him hre
  have him' : ∀ k ∈ Finset.Ico 1 p,
      (Complex.exp (Complex.I * (Real.pi * a * k / p))).im =
        Real.sin (Real.pi * a * k / p) := by
    intro k _
    rw [show Complex.I * (Real.pi * (a : ℂ) * k / p) =
      ((Real.pi * a * k / p : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_im]
  have hre' : ∀ k ∈ Finset.Ico 1 p,
      (Complex.exp (Complex.I * (Real.pi * a * k / p))).re =
        Real.cos (Real.pi * a * k / p) := by
    intro k _
    rw [show Complex.I * (Real.pi * (a : ℂ) * k / p) =
      ((Real.pi * a * k / p : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl him'] at him
  rw [Finset.sum_congr rfl hre'] at hre
  exact ⟨by linarith, hre⟩

private lemma sin_cos_sum_Ico_odd (p : ℕ) (hp0 : 0 < p) (a : ℤ)
    (ha_odd : Odd a) (ha : ¬ (p : ℤ) ∣ a) :
    (∑ k ∈ Finset.Ico 1 p, Real.sin (Real.pi * a * k / p) =
      (Real.tan (Real.pi * a / (2 * p)))⁻¹) ∧
    (∑ k ∈ Finset.Ico 1 p, Real.cos (Real.pi * a * k / p) = 0) := by
  have h := geom_sum_exp_Ico p hp0 a ha
  rw [exp_I_pi_mul_int a, ite_eq_right (Int.not_even_iff_odd.mpr ha_odd)] at h
  set x : ℝ := Real.pi * a / p
  have hpi_eq : Complex.I * (Real.pi * (a : ℂ) / p) = Complex.I * ↑x := by
    dsimp [x]; push_cast; rfl
  have hx_exp : Complex.exp (Complex.I * x) = Real.cos x + Complex.I * Real.sin x := by
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]; ring
  have hcos_ne : 1 - Real.cos x ≠ 0 := by
    intro h0
    have hc1 : Real.cos x = 1 := by linarith
    have hs0 : Real.sin x = 0 := by
      have := Real.sin_sq_add_cos_sq x
      rw [hc1] at this; nlinarith
    apply exp_I_pi_mul_div_ne_one p hp0 a ha
    rw [hpi_eq, hx_exp, hc1, hs0]; simp
  have hval : (1 - (-1 : ℂ)) / (1 - Complex.exp (Complex.I * x)) - 1 =
      Complex.I * ↑(Real.sin x / (1 - Real.cos x)) := by
    rw [hx_exp]
    have hneC : (1 : ℂ) - (Real.cos x + Complex.I * Real.sin x) ≠ 0 := by
      intro h0
      have hre0 := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_zero, add_zero, Complex.zero_re] at hre0
      exact hcos_ne hre0
    apply mul_left_cancel₀ hneC
    calc (1 - (Real.cos x + Complex.I * Real.sin x)) *
          ((1 - (-1 : ℂ)) / (1 - (Real.cos x + Complex.I * Real.sin x)) - 1)
        = 2 - (1 - (Real.cos x + Complex.I * Real.sin x)) := by
          rw [mul_sub, mul_div_cancel₀ _ hneC]; ring
      _ = 1 + Real.cos x + Complex.I * Real.sin x := by ring
      _ = (1 - (Real.cos x + Complex.I * Real.sin x)) *
            (Complex.I * ↑(Real.sin x / (1 - Real.cos x))) := by
          have hcos_neC : (1 - (Real.cos x : ℂ)) ≠ 0 := by exact_mod_cast hcos_ne
          rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
          field_simp [hcos_neC]
          have hsq : (Real.sin x : ℂ) ^ 2 = 1 - (Real.cos x : ℂ) ^ 2 := by
            exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq x] :
              Real.sin x ^ 2 = 1 - Real.cos x ^ 2)
          ring_nf; rw [Complex.I_sq]; linear_combination -hsq
  have him : (∑ k ∈ Finset.Ico 1 p, Complex.exp (Complex.I * (Real.pi * a * k / p))).im =
      Real.sin x / (1 - Real.cos x) := by
    rw [h, hpi_eq, hval]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : (∑ k ∈ Finset.Ico 1 p, Complex.exp (Complex.I * (Real.pi * a * k / p))).re = 0 := by
    rw [h, hpi_eq, hval]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [Complex.im_sum, Complex.re_sum] at him hre
  have him' : ∀ k ∈ Finset.Ico 1 p,
      (Complex.exp (Complex.I * (Real.pi * a * k / p))).im =
        Real.sin (Real.pi * a * k / p) := by
    intro k _
    rw [show Complex.I * (Real.pi * (a : ℂ) * k / p) =
      ((Real.pi * a * k / p : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_im]
  have hre' : ∀ k ∈ Finset.Ico 1 p,
      (Complex.exp (Complex.I * (Real.pi * a * k / p))).re =
        Real.cos (Real.pi * a * k / p) := by
    intro k _
    rw [show Complex.I * (Real.pi * (a : ℂ) * k / p) =
      ((Real.pi * a * k / p : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl him'] at him
  rw [Finset.sum_congr rfl hre'] at hre
  refine ⟨?_, hre⟩
  rw [him]
  have hsin_half : Real.sin (x / 2) ≠ 0 := by
    intro h0
    apply hcos_ne
    have : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at this
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [this, h0]; ring
  have h1 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    have := Real.sin_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this; exact this
  have h2 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1, h2, Real.tan_eq_sin_div_cos, inv_div]
  have hx2 : x / 2 = Real.pi * a / (2 * p) := by dsimp [x]; ring
  rw [← hx2]
  field_simp [hsin_half]

private lemma sin_sum_O_p (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) (a : ℤ)
    (ha_odd : Odd a) (ha : ¬ (p : ℤ) ∣ a) :
    ∑ h ∈ O_p p, Real.sin (Real.pi * a * h / p) =
      (1 / 2) * (Real.tan (Real.pi * a / (2 * p)))⁻¹ := by
  have hp0 : 0 < p := hp.pos
  have htot := (sin_cos_sum_Ico_odd p hp0 a ha_odd ha).1
  have hsplit : Finset.Ico 1 p = O_p p ∪ (Finset.Ico 1 p).filter Even := by
    ext h; simp only [O_p, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro hh
      rcases Nat.even_or_odd h with he | ho
      · right; exact ⟨hh, he⟩
      · left; exact ⟨hh, ho⟩
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
  have hdisj : Disjoint (O_p p) ((Finset.Ico 1 p).filter Even) := by
    unfold O_p; rw [Finset.disjoint_filter]
    intro h _ ho he; exact (Nat.not_odd_iff_even.mpr he) ho
  have heven : ∑ h ∈ (Finset.Ico 1 p).filter Even, Real.sin (Real.pi * a * h / p) =
      ∑ h ∈ O_p p, Real.sin (Real.pi * a * h / p) := by
    refine Finset.sum_bij (fun h _ => p - h) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hh ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨u, hu⟩ := hp_odd; obtain ⟨v, hv⟩ := hh.2; exact ⟨u - v, by omega⟩
    · intro h1 hh1 h2 hh2 heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hh1 hh2; omega
    · intro h hh
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hh ⊢
      refine ⟨p - h, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      obtain ⟨u, hu⟩ := hp_odd; obtain ⟨v, hv⟩ := hh.2; exact ⟨u - v, by omega⟩
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_Ico] at hh ⊢
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
      have harg : Real.pi * a * ((p - h : ℕ) : ℝ) / p =
          Real.pi * a - Real.pi * a * h / p := by
        rw [Nat.cast_sub hh.1.2.le]; field_simp [hpR]
      rw [harg]
      obtain ⟨k, hk⟩ := ha_odd
      rw [show Real.pi * (a : ℝ) - Real.pi * a * h / p =
        (Real.pi - Real.pi * a * h / p) + (k : ℤ) * (2 * Real.pi) by
          push_cast [hk]; ring]
      rw [Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  rw [hsplit, Finset.sum_union hdisj, heven] at htot
  linarith

private lemma cos_sum_Ico_p (p : ℕ) (hp_odd : Odd p) :
    ∑ ν ∈ Finset.Ico 1 p, Real.cos (Real.pi * p * ν / p) = 0 := by
  have hp0 : 0 < p := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hterm : ∀ ν ∈ Finset.Ico 1 p,
      Real.cos (Real.pi * p * ν / p) = (-1 : ℝ) ^ ν := by
    intro ν _
    rw [show Real.pi * p * ν / p = (ν : ℕ) * Real.pi by field_simp [hpR]]
    exact Real.cos_nat_mul_pi ν
  rw [Finset.sum_congr rfl hterm]
  have hpair : ∑ ν ∈ Finset.Ico 1 p, (-1 : ℝ) ^ ν =
      ∑ ν ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (p - ν) := by
    refine Finset.sum_bij (fun ν _ => p - ν) ?_ ?_ ?_ ?_
    · intro ν hν; rw [Finset.mem_Ico] at hν ⊢; omega
    · intro ν1 h1 ν2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro ν hν; rw [Finset.mem_Ico] at hν
      exact ⟨p - ν, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro ν hν; rw [Finset.mem_Ico] at hν; rw [Nat.sub_sub_self hν.2.le]
  have hneg : ∀ ν ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (p - ν) = -((-1 : ℝ) ^ ν) := by
    intro ν hν; rw [Finset.mem_Ico] at hν
    rw [neg_one_pow_add_sub_eq p ν hν.2.le]
    obtain ⟨k, hk⟩ := hp_odd
    rw [hk, pow_add, pow_mul]; norm_num
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hpair
  linarith

private lemma q_p_eq_fourier (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) (r : ℤ) :
    q_p p r = (2 / p) * ∑ ν ∈ O_p p,
      (Real.tan (Real.pi * ν / (2 * p)))⁻¹ * Real.sin (Real.pi * ν * r / p) := by
  have hp0 : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hbase : ∀ s : ℕ, 1 ≤ s → s < p →
      (1 : ℝ) = (2 / p) * ∑ ν ∈ O_p p,
        (Real.tan (Real.pi * ν / (2 * p)))⁻¹ * Real.sin (Real.pi * ν * s / p) := by
    intro s hs1 hsp
    have hsplit_nu : ∀ ν ∈ Finset.Ico 1 p,
        (∑ k ∈ Finset.Ico 1 p, Real.sin (Real.pi * ν * k / p)) *
          Real.sin (Real.pi * ν * s / p) =
        if Odd ν then (Real.tan (Real.pi * ν / (2 * p)))⁻¹ *
          Real.sin (Real.pi * ν * s / p) else 0 := by
      intro ν hν
      rw [Finset.mem_Ico] at hν
      have hndvd : ¬ (p : ℤ) ∣ ν := by
        intro ⟨k, hk⟩
        have : (p : ℤ) ∣ (ν : ℤ) := ⟨k, hk⟩
        have := Int.ofNat_dvd.mp this
        exact Nat.not_dvd_of_pos_of_lt hν.1 hν.2 this
      rcases Nat.even_or_odd ν with he | ho
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
        have heZ : Even (ν : ℤ) := by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
        have hsin0 := (sin_cos_sum_Ico_even p hp0 ν heZ hndvd).1
        simp only [Int.cast_natCast] at hsin0
        rw [hsin0, zero_mul]
      · rw [ite_eq_left ho]
        have hoZ : Odd (ν : ℤ) := by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
        have hsin1 := (sin_cos_sum_Ico_odd p hp0 ν hoZ hndvd).1
        simp only [Int.cast_natCast] at hsin1
        rw [hsin1]
    have hsum_nu : ∑ ν ∈ O_p p,
        (Real.tan (Real.pi * ν / (2 * p)))⁻¹ * Real.sin (Real.pi * ν * s / p) =
        ∑ ν ∈ Finset.Ico 1 p, (∑ k ∈ Finset.Ico 1 p, Real.sin (Real.pi * ν * k / p)) *
          Real.sin (Real.pi * ν * s / p) := by
      rw [Finset.sum_congr rfl hsplit_nu, ← Finset.sum_filter]
      rfl
    rw [hsum_nu]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.Ico 1 p,
        ∑ ν ∈ Finset.Ico 1 p,
          Real.sin (Real.pi * ν * k / p) * Real.sin (Real.pi * ν * s / p) =
        if k = s then (p : ℝ) / 2 else 0 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hprod : ∀ ν ∈ Finset.Ico 1 p,
          Real.sin (Real.pi * ν * k / p) * Real.sin (Real.pi * ν * s / p) =
          (1 / 2) * (Real.cos (Real.pi * (k - s : ℤ) * ν / p) -
            Real.cos (Real.pi * (k + s : ℤ) * ν / p)) := by
        intro ν _
        have h1 : Real.pi * (k - s : ℤ) * ν / p =
            Real.pi * ν * k / p - Real.pi * ν * s / p := by push_cast; ring
        have h2 : Real.pi * (k + s : ℤ) * ν / p =
            Real.pi * ν * k / p + Real.pi * ν * s / p := by push_cast; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
      rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, Finset.sum_sub_distrib]
      by_cases hks : k = s
      · rw [ite_eq_left hks, hks]
        have hc1 : ∑ ν ∈ Finset.Ico 1 p, Real.cos (Real.pi * (s - s : ℤ) * ν / p) =
            (p : ℝ) - 1 := by
          simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
            Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hndvd2 : ¬ (p : ℤ) ∣ (s + s : ℤ) := by
          intro ⟨m, hm⟩
          have : p ∣ 2 * s := Int.ofNat_dvd.mp ⟨m, by push_cast; linarith⟩
          rcases hp.dvd_mul.mp this with h2 | hs
          · have hp2 : p ≤ 2 := Nat.le_of_dvd (by omega) h2
            have := hp.two_le; obtain ⟨u, hu⟩ := hp_odd; omega
          · exact Nat.not_dvd_of_pos_of_lt hs1 hsp hs
        have heven2 : Even (s + s : ℤ) := ⟨s, by ring⟩
        have hc2 := (sin_cos_sum_Ico_even p hp0 (s + s : ℤ) heven2 hndvd2).2
        rw [hc1, hc2]; ring
      · rw [ite_eq_right hks]
        have hndvd_sub : ¬ (p : ℤ) ∣ (k - s : ℤ) := by
          intro ⟨m, hm⟩
          have h1 : (k - s : ℤ) = 0 := by
            have hm0 : m = 0 := by
              nlinarith [show (k : ℤ) < p from by omega, show (s : ℤ) < p from by omega]
            rw [hm, hm0, mul_zero]
          exact hks (by omega)
        by_cases hsum_p : k + s = p
        · have hodd_sub : Odd (k - s : ℤ) := by
            obtain ⟨u, hu⟩ := hp_odd
            exact ⟨u - s, by omega⟩
          have hc1 := (sin_cos_sum_Ico_odd p hp0 (k - s : ℤ) hodd_sub hndvd_sub).2
          have hc2 := cos_sum_Ico_p p hp_odd
          have hks_eq : (k + s : ℤ) = p := by exact_mod_cast hsum_p
          rw [hks_eq]; push_cast at hc1 ⊢; rw [hc1, hc2]; ring
        · have hndvd_add : ¬ (p : ℤ) ∣ (k + s : ℤ) := by
            intro ⟨m, hm⟩
            have : m = 1 := by nlinarith [show (k : ℤ) < p from by omega,
              show (s : ℤ) < p from by omega]
            subst this; exact hsum_p (by omega)
          rcases Int.even_or_odd (k - s : ℤ) with he | ho
          · have he2 : Even (k + s : ℤ) := by
              obtain ⟨m, hm⟩ := he
              exact ⟨m + s, by omega⟩
            have hc1 := (sin_cos_sum_Ico_even p hp0 (k - s : ℤ) he hndvd_sub).2
            have hc2 := (sin_cos_sum_Ico_even p hp0 (k + s : ℤ) he2 hndvd_add).2
            rw [hc1, hc2]; ring
          · have ho2 : Odd (k + s : ℤ) := by
              obtain ⟨m, hm⟩ := ho
              exact ⟨m + s, by omega⟩
            have hc1 := (sin_cos_sum_Ico_odd p hp0 (k - s : ℤ) ho hndvd_sub).2
            have hc2 := (sin_cos_sum_Ico_odd p hp0 (k + s : ℤ) ho2 hndvd_add).2
            rw [hc1, hc2]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [Finset.mem_Ico, hs1, hsp, and_self, ↓reduceIte]
    field_simp [hpR]
  set m := r % (2 * p : ℤ)
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg r (by positivity)
  have hm_lt : m < 2 * p := Int.emod_lt_of_pos r (by positivity)
  have hper : ∀ ν ∈ O_p p,
      Real.sin (Real.pi * ν * r / p) = Real.sin (Real.pi * ν * m / p) := by
    intro ν _
    have hr : r = m + (r / (2 * p : ℤ)) * (2 * p : ℤ) := by
      have := Int.mul_ediv_add_emod r (2 * p : ℤ); linarith
    rw [hr]
    have harg : Real.pi * ν * ((m + r / (2 * p : ℤ) * (2 * p : ℤ) : ℤ) : ℝ) / p =
        Real.pi * ν * m / p + (((ν : ℤ) * (r / (2 * p : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hpR]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hrhs_per : (2 / p) * ∑ ν ∈ O_p p,
      (Real.tan (Real.pi * ν / (2 * p)))⁻¹ * Real.sin (Real.pi * ν * r / p) =
      (2 / p) * ∑ ν ∈ O_p p,
      (Real.tan (Real.pi * ν / (2 * p)))⁻¹ * Real.sin (Real.pi * ν * m / p) := by
    congr 1; exact Finset.sum_congr rfl (fun ν hν => by rw [hper ν hν])
  rw [hrhs_per]
  unfold q_p
  change (if m = 0 ∨ m = p then 0 else if m < p then 1 else -1) = _
  by_cases hm0 : m = 0 ∨ m = p
  · rw [ite_eq_left hm0]
    have hsin0 : ∀ ν ∈ O_p p, Real.sin (Real.pi * ν * m / p) = 0 := by
      intro ν _
      rcases hm0 with h0 | hp_eq
      · simp [h0]
      · rw [hp_eq]; push_cast
        rw [show Real.pi * ν * p / p = (ν : ℕ) * Real.pi by field_simp [hpR]]
        exact Real.sin_nat_mul_pi ν
    rw [Finset.sum_congr rfl (fun ν hν => by rw [hsin0 ν hν, mul_zero])]; simp
  · rw [ite_eq_right hm0]
    by_cases hmp : m < p
    · rw [ite_eq_left hmp]
      lift m to ℕ using hm_nonneg with s
      have hs1 : 1 ≤ s := by omega
      have hsp : s < p := by omega
      exact hbase s hs1 hsp
    · rw [ite_eq_right hmp]
      have h2p_sub : 1 ≤ 2 * p - m.toNat ∧ 2 * p - m.toNat < p := by omega
      have hbase_s := hbase (2 * p - m.toNat) h2p_sub.1 h2p_sub.2
      have hsin_neg : ∀ ν ∈ O_p p,
          Real.sin (Real.pi * ν * m / p) =
            - Real.sin (Real.pi * ν * ((2 * p - m.toNat : ℕ) : ℝ) / p) := by
        intro ν _
        have hm_eq : (m : ℝ) = (2 * p : ℝ) - ((2 * p - m.toNat : ℕ) : ℝ) := by
          have hm_le : m.toNat ≤ 2 * p := by omega
          have hm_nat : (m : ℝ) = (m.toNat : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg hm_nonneg).symm
          rw [hm_nat, Nat.cast_sub hm_le]; push_cast; ring
        rw [hm_eq]
        have harg : Real.pi * ν * (2 * p - ((2 * p - m.toNat : ℕ) : ℝ)) / p =
            -(Real.pi * ν * ((2 * p - m.toNat : ℕ) : ℝ) / p) +
              (ν : ℤ) * (2 * Real.pi) := by
          push_cast; field_simp [hpR]; ring
        rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      have hsum_neg : ∑ ν ∈ O_p p,
          (Real.tan (Real.pi * ν / (2 * p)))⁻¹ * Real.sin (Real.pi * ν * m / p) =
          - ∑ ν ∈ O_p p, (Real.tan (Real.pi * ν / (2 * p)))⁻¹ *
            Real.sin (Real.pi * ν * ((2 * p - m.toNat : ℕ) : ℝ) / p) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun ν hν => by rw [hsin_neg ν hν]; ring)
      rw [hsum_neg]; linarith

private lemma cot_mul_eq_E_p (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (ν : ℕ) (hν : ν ∈ O_p p) :
    ∑ j ∈ O_p p, (Real.tan (Real.pi * ((ν * j : ℕ) : ℝ) / (2 * p)))⁻¹ =
      ∑ u ∈ O_p p, E_p p u ν * (Real.tan (Real.pi * u / (2 * p)))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hν
  have hν_ne : (ν : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hν.1.1 hν.1.2
  let f : ℕ → ℕ := fun j =>
    let r := ((ν : ZMod p) * (j : ZMod p)).val
    if r % 2 = 1 then r else p - r
  let g : ℕ → ℕ := fun u =>
    let r := ((u : ZMod p) * (ν : ZMod p)⁻¹).val
    if r % 2 = 1 then r else p - r
  have hf_mem : ∀ j ∈ O_p p, f j ∈ O_p p := by
    intro j hj
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    have hj_ne : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hj.1.1 hj.1.2
    have hmul_ne : (ν : ZMod p) * (j : ZMod p) ≠ 0 := mul_ne_zero hν_ne hj_ne
    have hval_pos : 0 < ((ν : ZMod p) * (j : ZMod p)).val :=
      Nat.pos_of_ne_zero (fun h0 => hmul_ne (ZMod.val_injective p (by simpa using h0)))
    have hval_lt : ((ν : ZMod p) * (j : ZMod p)).val < p := ZMod.val_lt _
    dsimp [f]
    split_ifs with hodd
    · exact ⟨⟨hval_pos, hval_lt⟩, Nat.odd_iff.mpr hodd⟩
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      have hev : ((ν : ZMod p) * (j : ZMod p)).val % 2 = 0 := by omega
      exact Nat.odd_iff.mpr (by omega)
  have hg_mem : ∀ u ∈ O_p p, g u ∈ O_p p := by
    intro u hu
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
    have hu_ne : (u : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hu.1.1 hu.1.2
    have hmul_ne : (u : ZMod p) * (ν : ZMod p)⁻¹ ≠ 0 :=
      mul_ne_zero hu_ne (inv_ne_zero hν_ne)
    have hval_pos : 0 < ((u : ZMod p) * (ν : ZMod p)⁻¹).val :=
      Nat.pos_of_ne_zero (fun h0 => hmul_ne (ZMod.val_injective p (by simpa using h0)))
    have hval_lt : ((u : ZMod p) * (ν : ZMod p)⁻¹).val < p := ZMod.val_lt _
    dsimp [g]
    split_ifs with hodd
    · exact ⟨⟨hval_pos, hval_lt⟩, Nat.odd_iff.mpr hodd⟩
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      have hev : ((u : ZMod p) * (ν : ZMod p)⁻¹).val % 2 = 0 := by omega
      exact Nat.odd_iff.mpr (by omega)
  have hgf : ∀ j ∈ O_p p, g (f j) = j := by
    intro j hj
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hj
    have hj_odd : j % 2 = 1 := Nat.odd_iff.mp hj.2
    by_cases hodd : ((ν : ZMod p) * (j : ZMod p)).val % 2 = 1
    · have heq : (((((ν : ZMod p) * (j : ZMod p)).val : ℕ) : ZMod p) *
          (ν : ZMod p)⁻¹) = (j : ZMod p) := by
        rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (j : ZMod p), ← mul_assoc,
          mul_inv_cancel₀ hν_ne, one_mul]
      have hval : (((((ν : ZMod p) * (j : ZMod p)).val : ℕ) : ZMod p) *
          (ν : ZMod p)⁻¹).val = j := by
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hj.1.2]
      simp only [f, g, ite_eq_left hodd, hval, ite_eq_left hj_odd]
    · have heq : ((((p - ((ν : ZMod p) * (j : ZMod p)).val : ℕ) : ZMod p)) *
          (ν : ZMod p)⁻¹) = -(j : ZMod p) := by
        have hle : ((ν : ZMod p) * (j : ZMod p)).val ≤ p := (ZMod.val_lt _).le
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [neg_mul, mul_assoc, mul_comm (j : ZMod p), ← mul_assoc,
          mul_inv_cancel₀ hν_ne, one_mul]
      have hj0 : (j : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hj.1.1 hj.1.2
      have hval_neg : ((((p - ((ν : ZMod p) * (j : ZMod p)).val : ℕ) : ZMod p)) *
          (ν : ZMod p)⁻¹).val = p - j := by
        rw [heq, ZMod.neg_val, ite_eq_right hj0, ZMod.val_natCast, Nat.mod_eq_of_lt hj.1.2]
      obtain ⟨k, hk⟩ := hp_odd
      have hr_lt : ((ν : ZMod p) * (j : ZMod p)).val < p := ZMod.val_lt _
      simp only [f, g, ite_eq_right hodd, hval_neg, ite_eq_right (by omega : ¬ (p - j) % 2 = 1)]
      omega
  have hfg : ∀ u ∈ O_p p, f (g u) = u := by
    intro u hu
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
    have hu_odd : u % 2 = 1 := Nat.odd_iff.mp hu.2
    by_cases hodd : ((u : ZMod p) * (ν : ZMod p)⁻¹).val % 2 = 1
    · have heq : (ν : ZMod p) *
          ((((u : ZMod p) * (ν : ZMod p)⁻¹).val : ℕ) : ZMod p) = (u : ZMod p) := by
        rw [ZMod.natCast_zmod_val, mul_comm (u : ZMod p), ← mul_assoc,
          mul_inv_cancel₀ hν_ne, one_mul]
      have hval : ((ν : ZMod p) *
          ((((u : ZMod p) * (ν : ZMod p)⁻¹).val : ℕ) : ZMod p)).val = u := by
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hu.1.2]
      simp only [f, g, ite_eq_left hodd, hval, ite_eq_left hu_odd]
    · have heq : (ν : ZMod p) *
          (((p - ((u : ZMod p) * (ν : ZMod p)⁻¹).val : ℕ) : ZMod p)) = -(u : ZMod p) := by
        have hle : ((u : ZMod p) * (ν : ZMod p)⁻¹).val ≤ p := (ZMod.val_lt _).le
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [mul_neg, mul_comm (u : ZMod p), ← mul_assoc, mul_inv_cancel₀ hν_ne, one_mul]
      have hu0 : (u : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hu.1.1 hu.1.2
      have hval_neg : ((ν : ZMod p) *
          (((p - ((u : ZMod p) * (ν : ZMod p)⁻¹).val : ℕ) : ZMod p))).val = p - u := by
        rw [heq, ZMod.neg_val, ite_eq_right hu0, ZMod.val_natCast, Nat.mod_eq_of_lt hu.1.2]
      obtain ⟨k, hk⟩ := hp_odd
      have hr_lt : ((u : ZMod p) * (ν : ZMod p)⁻¹).val < p := ZMod.val_lt _
      simp only [f, g, ite_eq_right hodd, hval_neg, ite_eq_right (by omega : ¬ (p - u) % 2 = 1)]
      omega
  refine Finset.sum_bij (fun j _ => f j) hf_mem ?_ ?_ ?_
  · intro j1 hj1 j2 hj2 heq
    have := congrArg g heq
    rwa [hgf j1 hj1, hgf j2 hj2] at this
  · intro u hu
    exact ⟨g u, hg_mem u hu, hfg u hu⟩
  · intro j hj
    have hj_mem := hj
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hj
    set r := ((ν : ZMod p) * (j : ZMod p)).val
    have hr_mod : (ν * j) % p = r := by
      dsimp [r]; rw [← ZMod.val_natCast]; push_cast; rfl
    have hdiv : ν * j = p * ((ν * j) / p) + r := by
      rw [← hr_mod]; exact (Nat.div_add_mod (ν * j) p).symm
    have hmul_odd : Odd (ν * j) := hν.2.mul hj.2
    dsimp [f]
    split_ifs with hodd
    · have hE : E_p p r ν = 1 := by
        unfold E_p lam
        have heq : ((r : ZMod p) * (ν : ZMod p)⁻¹) = (j : ZMod p) := by
          dsimp [r]; rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (j : ZMod p), ← mul_assoc,
            mul_inv_cancel₀ hν_ne, one_mul]
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hj.1.2, ite_eq_right (by
          have := Nat.odd_iff.mp hj.2; omega)]
        norm_num
      rw [hE, one_mul]
      have hm_even : ((ν * j) / p) % 2 = 0 := by
        have hmod : (ν * j) % 2 = (p * ((ν * j) / p) + r) % 2 := congrArg (· % 2) hdiv
        have hmul1 : (ν * j) % 2 = 1 := Nat.odd_iff.mp hmul_odd
        have hp1 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
        rw [hmul1, Nat.add_mod, Nat.mul_mod, hp1] at hmod
        omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm_even
      have harg : Real.pi * ((ν * j : ℕ) : ℝ) / (2 * p) =
          Real.pi * r / (2 * p) + k * Real.pi := by
        have hnat : ν * j = p * (2 * k) + r := by nlinarith [hdiv, hk]
        have : ((ν * j : ℕ) : ℝ) = p * (2 * k) + r := by exact_mod_cast hnat
        rw [this]; field_simp [hpR]; ring
      rw [harg, Real.tan_add_nat_mul_pi]
    · have hE : E_p p (p - r) ν = -1 := by
        unfold E_p lam
        have hle : r ≤ p := (ZMod.val_lt _).le
        have heq : (((p - r : ℕ) : ZMod p) * (ν : ZMod p)⁻¹) = -(j : ZMod p) := by
          rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
          dsimp [r]; rw [ZMod.natCast_zmod_val, neg_mul, mul_assoc, mul_comm (j : ZMod p),
            ← mul_assoc, mul_inv_cancel₀ hν_ne, one_mul]
        have hj0 : (j : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt hj.1.1 hj.1.2
        rw [heq, ZMod.neg_val, ite_eq_right hj0, ZMod.val_natCast, Nat.mod_eq_of_lt hj.1.2]
        obtain ⟨a, ha⟩ := hp_odd; have hj_odd := Nat.odd_iff.mp hj.2
        rw [ite_eq_left (by omega)]
      rw [hE, neg_one_mul]
      have hm_odd : ((ν * j) / p) % 2 = 1 := by
        have hmod : (ν * j) % 2 = (p * ((ν * j) / p) + r) % 2 := congrArg (· % 2) hdiv
        have hmul1 : (ν * j) % 2 = 1 := Nat.odd_iff.mp hmul_odd
        have hp1 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
        rw [hmul1, Nat.add_mod, Nat.mul_mod, hp1] at hmod
        omega
      set k := ((ν * j) / p) / 2
      have hk : (ν * j) / p = 2 * k + 1 := by omega
      have hle : r ≤ p := (ZMod.val_lt _).le
      have harg : Real.pi * ((ν * j : ℕ) : ℝ) / (2 * p) =
          -(Real.pi * ((p - r : ℕ) : ℝ) / (2 * p)) + (k + 1 : ℕ) * Real.pi := by
        have hnat : ν * j = p * (2 * k + 1) + r := by nlinarith [hdiv, hk]
        have h1 : ((ν * j : ℕ) : ℝ) = p * (2 * k + 1) + r := by exact_mod_cast hnat
        have h2 : ((p - r : ℕ) : ℝ) = p - r := by rw [Nat.cast_sub hle]
        rw [h1, h2]; push_cast; field_simp [hpR]; ring
      rw [harg, Real.tan_add_nat_mul_pi, Real.tan_neg, inv_neg]

/-- Cotangent matrix identity for `S(p)`. -/
theorem S_eq_cotangent_matrix (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    (Real.pi ^ 2 / 8) * (Arxiv.«2501.03234».S p : ℝ) / p =
      ∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * b_p p u * b_p p n := by
  have hp0 : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  rw [S_eq_double_odd_sum p hp hp_odd]
  have hS : ∑ h ∈ O_p p, ∑ j ∈ O_p p, (-1 : ℝ) ^ ((h * j) / p) =
      (1 / p) * ∑ n ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
        ∑ u ∈ O_p p, E_p p u n * (Real.tan (Real.pi * u / (2 * p)))⁻¹ := by
    have h1 : ∀ h ∈ O_p p, ∀ j ∈ O_p p,
        (-1 : ℝ) ^ ((h * j) / p) = (2 / p) * ∑ n ∈ O_p p,
          (Real.tan (Real.pi * n / (2 * p)))⁻¹ * Real.sin (Real.pi * n * (h * j : ℕ) / p) := by
      intro h hh j hj
      rw [neg_one_pow_div_eq_q_p p hp hp_odd h j hh hj, q_p_eq_fourier p hp hp_odd (h * j : ℕ)]
      push_cast; rfl
    calc ∑ h ∈ O_p p, ∑ j ∈ O_p p, (-1 : ℝ) ^ ((h * j) / p)
        = ∑ h ∈ O_p p, ∑ j ∈ O_p p, (2 / p) * ∑ n ∈ O_p p,
            (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
              Real.sin (Real.pi * n * (h * j : ℕ) / p) := by
          refine Finset.sum_congr rfl (fun h hh => Finset.sum_congr rfl (fun j hj => h1 h hh j hj))
      _ = (2 / p) * ∑ j ∈ O_p p, ∑ n ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
            ∑ h ∈ O_p p, Real.sin (Real.pi * (n * j : ℕ) * h / p) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun h hh => ?_)
          congr 1; push_cast; ring
      _ = (2 / p) * ∑ j ∈ O_p p, ∑ n ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
            ((1 / 2) * (Real.tan (Real.pi * (n * j : ℕ) / (2 * p)))⁻¹) := by
          congr 1
          refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun n hn => ?_))
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hj hn
          have hodd_nj : Odd (n * j : ℤ) := by
            obtain ⟨k, hk⟩ := hn.2.mul hj.2; exact ⟨k, by omega⟩
          have hndvd_nj : ¬ (p : ℤ) ∣ (n * j : ℤ) := by
            intro ⟨m, hm⟩
            have : p ∣ n * j := Int.ofNat_dvd.mp ⟨m, hm⟩
            rcases hp.dvd_mul.mp this with h1 | h2
            · exact Nat.not_dvd_of_pos_of_lt hn.1.1 hn.1.2 h1
            · exact Nat.not_dvd_of_pos_of_lt hj.1.1 hj.1.2 h2
          have hsin := sin_sum_O_p p hp hp_odd (n * j : ℤ) hodd_nj hndvd_nj
          push_cast at hsin ⊢
          rw [hsin]
      _ = (1 / p) * ∑ n ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
            ∑ j ∈ O_p p, (Real.tan (Real.pi * ((n * j : ℕ) : ℝ) / (2 * p)))⁻¹ := by
          rw [Finset.sum_comm]
          have hpull : ∀ n ∈ O_p p,
              ∑ j ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
                ((1 / 2) * (Real.tan (Real.pi * ((n * j : ℕ) : ℝ) / (2 * p)))⁻¹) =
              (1 / 2) * ((Real.tan (Real.pi * n / (2 * p)))⁻¹ *
                ∑ j ∈ O_p p, (Real.tan (Real.pi * ((n * j : ℕ) : ℝ) / (2 * p)))⁻¹) := by
            intro n _
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
          ring
      _ = (1 / p) * ∑ n ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
            ∑ u ∈ O_p p, E_p p u n * (Real.tan (Real.pi * u / (2 * p)))⁻¹ := by
          congr 1
          refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [cot_mul_eq_E_p p hp hp_odd n hn]
  rw [hS]
  unfold b_p
  have hrhs : ∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n *
      ((Real.pi / (2 * p)) * (Real.tan (Real.pi * u / (2 * p)))⁻¹) *
      ((Real.pi / (2 * p)) * (Real.tan (Real.pi * n / (2 * p)))⁻¹) =
      (Real.pi ^ 2 / (4 * p ^ 2)) * ∑ n ∈ O_p p, (Real.tan (Real.pi * n / (2 * p)))⁻¹ *
        ∑ u ∈ O_p p, E_p p u n * (Real.tan (Real.pi * u / (2 * p)))⁻¹ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  rw [hrhs]
  field_simp [hpR]
  ring

end CotangentMatrix

section CotangentToHarmonic

open Nat Finset BigOperators

private noncomputable def d_p (p n : ℕ) : ℝ := 1 / (n : ℝ) - b_p p n

private lemma d_fn_nonneg (x : ℝ) (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    0 ≤ 1 / x - Real.cos x / Real.sin x := by
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  rw [div_sub_div _ _ hx0.ne' hsin_pos.ne']
  apply div_nonneg _ (mul_pos hx0 hsin_pos).le
  have hmono : MonotoneOn (fun t => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · fun_prop
    · fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv : HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * -Real.sin t) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
        have hd := h1.fun_sub h2
        rw [show Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t by ring] at hd
        exact hd
      rw [hderiv.deriv]
      exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2]))
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hx_mem : x ∈ Set.Icc 0 (Real.pi / 2) := ⟨hx0.le, hxpi⟩
  have hle := hmono h0 hx_mem hx0.le
  simp only [Real.sin_zero, zero_mul, sub_zero] at hle
  linarith

private lemma d_fn_mono :
    MonotoneOn (fun x => 1 / x - Real.cos x / Real.sin x) (Set.Ioc 0 (Real.pi / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2))
  · refine ContinuousOn.sub (continuousOn_const.div continuousOn_id (fun x hx => hx.1.ne')) ?_
    refine Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn ?_
    intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
  · intro x hx
    rw [interior_Ioc] at hx
    have hsin : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    have hd : HasDerivAt (fun t => 1 / t - Real.cos t / Real.sin t)
        (-(1 / x ^ 2) + 1 / Real.sin x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
        simpa [one_div] using hasDerivAt_inv hx.1.ne'
      have h2 : HasDerivAt (fun t => Real.cos t / Real.sin t) (-(1 / Real.sin x ^ 2)) x := by
        have hdiv := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin
        have hsc := Real.sin_sq_add_cos_sq x
        have heq : (-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 =
            -(1 / Real.sin x ^ 2) := by
          field_simp; linear_combination -hsc
        rwa [heq] at hdiv
      have hsub := h1.sub h2
      rwa [sub_neg_eq_add] at hsub
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hd : HasDerivAt (fun t => 1 / t - Real.cos t / Real.sin t)
        (-(1 / x ^ 2) + 1 / Real.sin x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
        simpa [one_div] using hasDerivAt_inv hx.1.ne'
      have h2 : HasDerivAt (fun t => Real.cos t / Real.sin t) (-(1 / Real.sin x ^ 2)) x := by
        have hdiv := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin_pos.ne'
        have hsc := Real.sin_sq_add_cos_sq x
        have heq : (-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 =
            -(1 / Real.sin x ^ 2) := by
          field_simp; linear_combination -hsc
        rwa [heq] at hdiv
      have hsub := h1.sub h2
      rwa [sub_neg_eq_add] at hsub
    rw [hd.deriv]
    have hsin_le : Real.sin x ≤ x := Real.sin_le hx.1.le
    have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith [hsin_pos]
    rw [show -(1 / x ^ 2) + 1 / Real.sin x ^ 2 = 1 / Real.sin x ^ 2 - 1 / x ^ 2 by ring,
      sub_nonneg, one_div_le_one_div (sq_pos_of_pos hx.1) (sq_pos_of_pos hsin_pos)]
    exact hsq

private lemma d_p_bounds (p u v : ℕ) (hu1 : 1 ≤ u) (huv : u ≤ v) (hvp : v < p) :
    0 ≤ b_p p u ∧ 0 ≤ d_p p u ∧ d_p p u ≤ d_p p v ∧ d_p p v ≤ 1 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  set xu := Real.pi * u / (2 * p)
  set xv := Real.pi * v / (2 * p)
  have hxu0 : 0 < xu := by dsimp [xu]; positivity
  have hxv0 : 0 < xv := by dsimp [xv]; positivity
  have hxupi : xu ≤ Real.pi / 2 := by
    dsimp [xu]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos, show (u : ℝ) ≤ p from by exact_mod_cast hvp.le.trans' (by omega)]
  have hxvpi : xv ≤ Real.pi / 2 := by
    dsimp [xv]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos, show (v : ℝ) ≤ p from by exact_mod_cast hvp.le]
  have hxu_lt : xu < Real.pi / 2 := by
    dsimp [xu]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos, show (u : ℝ) < p from by exact_mod_cast (by omega : u < p)]
  have htanu : 0 < Real.tan xu := Real.tan_pos_of_pos_of_lt_pi_div_two hxu0 hxu_lt
  have hb_nonneg : 0 ≤ b_p p u := by unfold b_p; positivity
  have hd_eq : ∀ w : ℕ, 0 < w →
      d_p p w = (Real.pi / (2 * p)) *
        (1 / (Real.pi * w / (2 * p)) -
          Real.cos (Real.pi * w / (2 * p)) / Real.sin (Real.pi * w / (2 * p))) := by
    intro w hw
    have hwR : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
    unfold d_p b_p
    rw [Real.tan_eq_sin_div_cos, inv_div]
    field_simp [hwR, Real.pi_ne_zero, hp0.ne']
  have hdu_nonneg : 0 ≤ d_p p u := by
    rw [hd_eq u (by omega)]
    exact mul_nonneg (by positivity) (d_fn_nonneg xu hxu0 hxupi)
  have hduv : d_p p u ≤ d_p p v := by
    rw [hd_eq u (by omega), hd_eq v (by omega)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact d_fn_mono ⟨hxu0, hxupi⟩ ⟨hxv0, hxvpi⟩ (by
      dsimp [xu, xv]; gcongr)
  have hdv_le : d_p p v ≤ 1 / (p : ℝ) := by
    rw [hd_eq v (by omega)]
    have hpi2 : Real.pi / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
    have hle := d_fn_mono ⟨hxv0, hxvpi⟩ hpi2 hxvpi
    dsimp only at hle
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div, sub_zero] at hle
    have hpi2_eq : 1 / (Real.pi / 2) = 2 / Real.pi := by ring
    rw [hpi2_eq] at hle
    calc (Real.pi / (2 * p)) * (1 / xv - Real.cos xv / Real.sin xv)
        ≤ (Real.pi / (2 * p)) * (2 / Real.pi) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / (p : ℝ) := by field_simp [Real.pi_ne_zero, hp0.ne']
  exact ⟨hb_nonneg, hdu_nonneg, hduv, hdv_le⟩

private lemma E_p_eq_eps (p u n : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hu : u ∈ O_p p) (hn : n ∈ O_p p) :
    E_p p u n = eps p n u := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu hn
  by_cases hn1 : n = 1
  · subst hn1
    unfold E_p lam eps
    simp only [Nat.cast_one, inv_one, mul_one, ↓reduceIte]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu.1.2]
    have hu_odd : u % 2 = 1 := Nat.odd_iff.mp hu.2
    rw [ite_eq_right (by omega)]; norm_num
  · have hn3 : 3 ≤ n := by have := Nat.odd_iff.mp hn.2; omega
    have hn0 : 0 < n := by omega
    have : NeZero n := ⟨hn0.ne'⟩
    have hcop : Nat.Coprime p n :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn.1.1 hn.1.2)
    have hp_unit : IsUnit (p : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hcop
    set c := c_n p n
    have hn_dvd : n ∣ 1 + c * p := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have hc_val : (c : ZMod n) = -(p : ZMod n)⁻¹ := ZMod.natCast_zmod_val _
      rw [hc_val, neg_mul, ZMod.inv_mul_of_unit _ hp_unit, add_neg_cancel]
    set m := (1 + c * p) / n
    have hm_mul : m * n = 1 + c * p := Nat.div_mul_cancel hn_dvd
    have hn_inv : (n : ZMod p)⁻¹ = (m : ZMod p) := by
      have hn_ne : (n : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hn.1.1 hn.1.2
      apply inv_eq_of_mul_eq_one_right
      have : (n : ZMod p) * (m : ZMod p) = ((m * n : ℕ) : ZMod p) := by push_cast; ring
      rw [this, hm_mul]; simp
    set a := (u * c) / n
    set s := (u * c) % n
    have huc : u * c = a * n + s := by
      have h := (Nat.div_add_mod (u * c) n).symm; dsimp [a, s]; linarith
    have hs_lt : s < n := Nat.mod_lt _ hn0
    have hdvd_r : n ∣ u + s * p := by
      have h1 : u * (1 + c * p) = a * n * p + (u + s * p) := by nlinarith [huc]
      have h2 : n ∣ u * (1 + c * p) := dvd_mul_of_dvd_right hn_dvd u
      have h3 : n ∣ a * n * p := ⟨a * p, by ring⟩
      exact (Nat.dvd_add_right h3).mp (h1 ▸ h2)
    set r := (u + s * p) / n
    have hr_mul : r * n = u + s * p := Nat.div_mul_cancel hdvd_r
    have hum : u * m = a * p + r := by
      have : (u * m) * n = (a * p + r) * n := by nlinarith [hm_mul, huc, hr_mul]
      exact Nat.eq_of_mul_eq_mul_right hn0 this
    have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_r) hn0
    have hr_lt : r < p := by
      by_contra hge
      have h1 : n * p ≤ r * n := by nlinarith [show p ≤ r by omega, hn0]
      nlinarith [hr_mul, hu.1.2, hs_lt]
    have hval_eq : ((u : ZMod p) * (n : ZMod p)⁻¹).val = r := by
      rw [hn_inv]
      have : (u : ZMod p) * (m : ZMod p) = ((u * m : ℕ) : ZMod p) := by push_cast; rfl
      rw [this, hum]
      have : ((a * p + r : ℕ) : ZMod p) = (r : ZMod p) := by push_cast; simp
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    have hpar : (r % 2 = 0) ↔ (s % 2 = 1) := by
      have h1 : (r * n) % 2 = (u + s * p) % 2 := congrArg (· % 2) hr_mul
      have hn1' : n % 2 = 1 := Nat.odd_iff.mp hn.2
      have hu1' : u % 2 = 1 := Nat.odd_iff.mp hu.2
      have hp1' : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      rw [Nat.mul_mod, hn1', Nat.add_mod, Nat.mul_mod s p 2, hu1', hp1'] at h1
      omega
    unfold E_p lam eps
    rw [ite_eq_right hn1, hval_eq]
    by_cases hr0 : r % 2 = 0
    · have hs1 : s % 2 = 1 := hpar.mp hr0
      change -(if r % 2 = 0 then (1 : ℝ) else -1) = if s % 2 = 0 then 1 else -1
      rw [ite_eq_left hr0, ite_eq_right (by omega)]
    · have hs0 : s % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · exact h0
        · exfalso; exact hr0 (hpar.mpr h1)
      change -(if r % 2 = 0 then (1 : ℝ) else -1) = if s % 2 = 0 then 1 else -1
      rw [ite_eq_right hr0, ite_eq_left hs0]; norm_num

private lemma eps_period_sum (p n : ℕ) (hp : p.Prime) (_hp_odd : Odd p)
    (hn : n ∈ O_p p) (hn1 : n ≠ 1) :
    ∑ k ∈ Finset.range n, eps p n (2 * k + 1) = 1 := by
  simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hcop_p : Nat.Coprime p n :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn.1.1 hn.1.2)
  have hcop_2 : Nat.Coprime 2 n := by
    have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn.2
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (Nat.coprime_two_left.mpr hn.2)
  have hp_unit : IsUnit (p : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hcop_p
  have h2_unit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop_2
  have hc_unit : IsUnit (c_n p n : ZMod n) :=
    IsUnit.of_mul_eq_one (-(p : ZMod n)) (by
      dsimp [c_n]
      rw [ZMod.natCast_zmod_val, neg_mul_neg, ZMod.inv_mul_of_unit _ hp_unit])
  let f : ℕ → ℕ := fun k => ((2 * k + 1) * c_n p n) % n
  have hf_bij : ∑ k ∈ Finset.range n, eps p n (2 * k + 1) =
      ∑ r ∈ Finset.range n, (if r % 2 = 0 then (1 : ℝ) else -1) := by
    refine Finset.sum_bij (fun k _ => f k) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_range]; exact Nat.mod_lt _ hn0
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_range] at hk1 hk2
      have hz : ((f k1 : ℕ) : ZMod n) = ((f k2 : ℕ) : ZMod n) := by rw [heq]
      dsimp [f] at hz
      rw [ZMod.natCast_mod, ZMod.natCast_mod] at hz
      push_cast at hz
      have hz1 : ((2 : ZMod n) * k1 + 1) = ((2 : ZMod n) * k2 + 1) :=
        hc_unit.mul_right_cancel hz
      have hz2 : (2 : ZMod n) * k1 = (2 : ZMod n) * k2 := add_right_cancel hz1
      have hz3 : (k1 : ZMod n) = (k2 : ZMod n) := h2_unit.mul_left_cancel hz2
      have hval := congrArg ZMod.val hz3
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hval
    · intro r hr
      simp only [Finset.mem_range] at hr
      set z : ZMod n := (((r : ZMod n) * (c_n p n : ZMod n)⁻¹ - 1) * (2 : ZMod n)⁻¹)
      refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
      have hzc : ((2 * z.val + 1) * c_n p n : ZMod n) = (r : ZMod n) := by
        calc ((2 * z.val + 1) * c_n p n : ZMod n)
            = ((2 : ZMod n) * z + 1) * (c_n p n : ZMod n) := by
              rw [ZMod.natCast_zmod_val]
          _ = (r : ZMod n) * ((c_n p n : ZMod n)⁻¹ * (c_n p n : ZMod n)) := by
              dsimp [z]
              rw [mul_comm (2 : ZMod n), mul_assoc, ZMod.inv_mul_of_unit _ h2_unit, mul_one,
                sub_add_cancel, mul_assoc]
          _ = (r : ZMod n) := by rw [ZMod.inv_mul_of_unit _ hc_unit, mul_one]
      have hzc' : (((2 * z.val + 1) * c_n p n : ℕ) : ZMod n) = (r : ZMod n) := by
        push_cast; exact hzc
      have hval := congrArg ZMod.val hzc'
      dsimp [f]
      rw [← ZMod.val_natCast (n := n) ((2 * z.val + 1) * c_n p n)]
      rw [hval, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
    · intro k _
      unfold eps
      rw [ite_eq_right hn1]
  rw [hf_bij]
  have hsum_alt : ∀ m : ℕ,
      ∑ r ∈ Finset.range (2 * m + 1), (if r % 2 = 0 then (1 : ℝ) else -1) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      rw [ite_eq_right (by omega), ite_eq_left h2]
      ring
  obtain ⟨m, hm⟩ := hn.2
  rw [hm]
  exact hsum_alt m

private lemma eps_partial_sum_bound (p n : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hn : n ∈ O_p p) (hn1 : n ≠ 1) (K : ℕ) :
    |∑ k ∈ Finset.range K, eps p n (2 * k + 1)| ≤ (K : ℝ) / n + n := by
  simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn
  have hn0 : 0 < n := by omega
  have hper : ∀ k : ℕ, eps p n (2 * (k + n) + 1) = eps p n (2 * k + 1) := by
    intro k
    unfold eps
    rw [ite_eq_right hn1, ite_eq_right hn1]
    have hmod : ((2 * (k + n) + 1) * c_n p n) % n = ((2 * k + 1) * c_n p n) % n := by
      rw [show (2 * (k + n) + 1) * c_n p n = (2 * k + 1) * c_n p n + n * (2 * c_n p n) by ring]
      rw [Nat.add_mul_mod_self_left]
    rw [hmod]
  have hper_mul : ∀ q k : ℕ, eps p n (2 * (q * n + k) + 1) = eps p n (2 * k + 1) := by
    intro q k
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * n + k = (q * n + k) + n by ring, hper, ih]
  set q := K / n
  set r := K % n
  have hK : K = q * n + r := by
    dsimp [q, r]; linarith [Nat.div_add_mod K n]
  have hsplit : ∑ k ∈ Finset.range K, eps p n (2 * k + 1) =
      (q : ℝ) + ∑ k ∈ Finset.range r, eps p n (2 * k + 1) := by
    have hq_sum : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m * n), eps p n (2 * k + 1) = (m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show (m + 1) * n = m * n + n by ring, Finset.sum_range_add, ihm]
        have hblk : ∑ x ∈ Finset.range n, eps p n (2 * (m * n + x) + 1) = 1 := by
          simp_rw [hper_mul]
          exact eps_period_sum p n hp hp_odd (by simpa [O_p] using hn) hn1
        rw [hblk]; push_cast; ring
    rw [hK, Finset.sum_range_add, hq_sum q]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hper_mul q k)
  rw [hsplit]
  have hr_lt : r < n := Nat.mod_lt K hn0
  have hr_bound : |∑ k ∈ Finset.range r, eps p n (2 * k + 1)| ≤ (r : ℝ) := by
    calc |∑ k ∈ Finset.range r, eps p n (2 * k + 1)|
        ≤ ∑ k ∈ Finset.range r, |eps p n (2 * k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _k ∈ Finset.range r, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold eps; split_ifs <;> norm_num
      _ = r := by simp
  have hq_le : (q : ℝ) ≤ (K : ℝ) / n := by
    rw [le_div_iff₀ (by exact_mod_cast hn0)]
    exact_mod_cast Nat.div_mul_le_self K n
  calc |(q : ℝ) + ∑ k ∈ Finset.range r, eps p n (2 * k + 1)|
      ≤ |(q : ℝ)| + |∑ k ∈ Finset.range r, eps p n (2 * k + 1)| := abs_add_le _ _
    _ = (q : ℝ) + |∑ k ∈ Finset.range r, eps p n (2 * k + 1)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg q)]
    _ ≤ (K : ℝ) / n + r := add_le_add hq_le hr_bound
    _ ≤ (K : ℝ) / n + n := by gcongr

private lemma abel_summation_bound (a d : ℕ → ℝ) (M : ℕ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd0 : 0 ≤ d 0)
    (hd_mono : ∀ k, k + 1 < M → d k ≤ d (k + 1))
    (hd_le : ∀ k < M, d k ≤ B)
    (ha_bound : ∀ K ≤ M, |∑ k ∈ Finset.range K, a k| ≤ C) :
    |∑ k ∈ Finset.range M, d k * a k| ≤ 2 * B * C := by
  by_cases hM : M = 0
  · subst hM; simp; positivity
  let A : ℕ → ℝ := fun K => ∑ k ∈ Finset.range K, a k
  have hsum_parts : ∀ m : ℕ, m ≤ M → m ≥ 1 →
      ∑ k ∈ Finset.range m, d k * a k =
        d (m - 1) * A m - ∑ k ∈ Finset.range (m - 1), (d (k + 1) - d k) * A (k + 1) := by
    intro m hm hm1
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [A]
      · have hm1' : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rw [Finset.sum_range_succ, ih (by omega) hm1']
        have hAm : a m = A (m + 1) - A m := by
          dsimp [A]; rw [Finset.sum_range_succ]; ring
        rw [hAm]
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsum_m : ∑ k ∈ Finset.range m, (d (k + 1) - d k) * A (k + 1) =
            (∑ k ∈ Finset.range (m - 1), (d (k + 1) - d k) * A (k + 1)) +
              (d ((m - 1) + 1) - d (m - 1)) * A ((m - 1) + 1) := by
          conv_lhs => rw [hm_eq, Finset.sum_range_succ]
        conv_rhs => rw [show m + 1 - 1 = m by omega]
        rw [hsum_m, ← hm_eq]; ring
  rw [hsum_parts M le_rfl (Nat.pos_of_ne_zero hM)]
  have h_abs1 : |d (M - 1) * A M| ≤ d (M - 1) * C := by
    rw [abs_mul]
    have hd_nn : 0 ≤ d (M - 1) := by
      have h0M : ∀ k < M, 0 ≤ d k := by
        intro k hk
        induction k with
        | zero => exact hd0
        | succ k ihk => exact (ihk (by omega)).trans (hd_mono k hk)
      exact h0M (M - 1) (by omega)
    rw [abs_of_nonneg hd_nn]
    exact mul_le_mul_of_nonneg_left (ha_bound M le_rfl) hd_nn
  have h_abs2 : |∑ k ∈ Finset.range (M - 1), (d (k + 1) - d k) * A (k + 1)| ≤
      (d (M - 1) - d 0) * C := by
    calc |∑ k ∈ Finset.range (M - 1), (d (k + 1) - d k) * A (k + 1)|
        ≤ ∑ k ∈ Finset.range (M - 1), |(d (k + 1) - d k) * A (k + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (M - 1), (d (k + 1) - d k) * C := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          have hdiff : 0 ≤ d (k + 1) - d k := sub_nonneg.mpr (hd_mono k (by omega))
          rw [abs_mul, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left (ha_bound (k + 1) (by omega)) hdiff
      _ = (∑ k ∈ Finset.range (M - 1), (d (k + 1) - d k)) * C := by rw [← Finset.sum_mul]
      _ = (d (M - 1) - d 0) * C := by
          rw [Finset.sum_range_sub d (M - 1)]
  calc |d (M - 1) * A M - ∑ k ∈ Finset.range (M - 1), (d (k + 1) - d k) * A (k + 1)|
      ≤ |d (M - 1) * A M| + |∑ k ∈ Finset.range (M - 1), (d (k + 1) - d k) * A (k + 1)| :=
        abs_sub _ _
    _ ≤ d (M - 1) * C + (d (M - 1) - d 0) * C := add_le_add h_abs1 h_abs2
    _ = (2 * d (M - 1) - d 0) * C := by ring
    _ ≤ (2 * B) * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        linarith [hd_le (M - 1) (by omega)]
    _ = 2 * B * C := by ring

private lemma harmonic_le_log_add_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / k ≤ Real.log m + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hlog : (1 : ℝ) / (m + 1 : ℕ) ≤ Real.log (m + 1 : ℕ) - Real.log m := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
        have hpos : (0 : ℝ) < m / (m + 1) := by positivity
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hmR.ne' (by positivity)] at hle
        have : (m : ℝ) / (m + 1) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [← hcast] at hle this
        linarith
      linarith [ih hm1]

private lemma odd_harmonic_upper_bound (p : ℕ) (hp_odd : Odd p) :
    ∑ u ∈ O_p p, 1 / (u : ℝ) ≤ (1 / 2) * Real.log p + 2 := by
  obtain ⟨M, hM⟩ := hp_odd
  have hbij : ∑ u ∈ O_p p, 1 / (u : ℝ) = ∑ k ∈ Finset.range M, 1 / ((2 * k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun u _ => u / 2) ?_ ?_ ?_ ?_
    · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
      have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu.2
      simp only [Finset.mem_range]; omega
    · intro u1 hu1 u2 hu2 heq
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu1 hu2
      have := Nat.odd_iff.mp hu1.2; have := Nat.odd_iff.mp hu2.2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨2 * k + 1, ?_, by omega⟩
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
      have := Nat.odd_iff.mp hu.2
      congr 2; omega
  rw [hbij]
  by_cases hM0 : M = 0
  · subst hM0; simp
    have hp1 : p = 1 := by omega
    rw [hp1]; simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range (M - 1), 1 / ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤
        (1 / 2) * ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / k := by
      have hshift : ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / k =
          ∑ k ∈ Finset.range (M - 1), (1 : ℝ) / (k + 1 : ℕ) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk
          congr 2; omega
      rw [hshift, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      rw [show (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 / (2 * ((k + 1 : ℕ) : ℝ)) by ring]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    by_cases hM1' : M = 1
    · subst hM1'; simp
      have hp3 : p = 3 := by omega
      rw [hp3]
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      linarith
    · have hM2 : 2 ≤ M := by omega
      have hharm : ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / k ≤ Real.log (M - 1 : ℕ) + 1 := by
        have := harmonic_le_log_add_one (M - 1) (by omega)
        rwa [show M - 1 + 1 = M by omega] at this
      have hlog_le : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log p := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < M - 1))
        exact_mod_cast (by omega : M - 1 ≤ p)
      have h0 : 1 / ((2 * 0 + 1 : ℕ) : ℝ) = 1 := by norm_num
      linarith

private lemma O_p_card (p : ℕ) (hp_odd : Odd p) :
    (O_p p).card = (p - 1) / 2 := by
  obtain ⟨M, hM⟩ := hp_odd
  have hbij : (O_p p).card = (Finset.range M).card := by
    refine Finset.card_bij (fun u _ => u / 2) ?_ ?_ ?_
    · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
      have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu.2
      simp only [Finset.mem_range]; omega
    · intro u1 hu1 u2 hu2 heq
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu1 hu2
      have := Nat.odd_iff.mp hu1.2; have := Nat.odd_iff.mp hu2.2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨2 * k + 1, ?_, by omega⟩
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_range]; omega

private lemma sum_d_p_le_half (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    ∑ n ∈ O_p p, d_p p n ≤ 1 / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc ∑ n ∈ O_p p, d_p p n
      ≤ ∑ _n ∈ O_p p, (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn
        exact (d_p_bounds p n n hn.1.1 le_rfl hn.1.2).2.2.2
    _ = ((O_p p).card : ℝ) / p := by simp [Finset.sum_const, div_eq_mul_inv]
    _ ≤ 1 / 2 := by
        rw [O_p_card p hp_odd, div_le_div_iff₀ hp0 (by norm_num)]
        have hle : (p - 1) / 2 * 2 ≤ 1 * p := by omega
        exact_mod_cast hle

private lemma sum_inv_sq_odd_ge3_le (p : ℕ) (hp_odd : Odd p) :
    ∑ n ∈ (O_p p).erase 1, 1 / ((n : ℝ) ^ 2) ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := hp_odd
  by_cases hM1 : M ≤ 1
  · have hsub : (O_p p).erase 1 = ∅ := by
      ext n; simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico,
        Finset.notMem_empty, iff_false, not_and]
      rintro hn1 ⟨_, _⟩ hodd; have := Nat.odd_iff.mp hodd; omega
    rw [hsub, Finset.sum_empty]; norm_num
  · have hM2 : 2 ≤ M := by omega
    have hbij : ∑ n ∈ (O_p p).erase 1, 1 / ((n : ℝ) ^ 2) =
        ∑ k ∈ Finset.Ico 1 M, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico] at hn
        have := Nat.odd_iff.mp hn.2.2
        rw [Finset.mem_Ico]; omega
      · intro n1 h1 n2 h2 heq
        simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico] at h1 h2
        have := Nat.odd_iff.mp h1.2.2; have := Nat.odd_iff.mp h2.2.2; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        refine ⟨2 * k + 1, ?_, by omega⟩
        simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨by omega, ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
      · intro n hn
        simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico] at hn
        have := Nat.odd_iff.mp hn.2.2
        congr 3; omega
    rw [hbij]
    have htele : ∀ k ∈ Finset.Ico 1 M,
        1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 / 2) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) := by
      intro k hk; rw [Finset.mem_Ico] at hk
      have hk1 : 1 ≤ k := hk.1
      have h1 : (0 : ℝ) < (2 * k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k - 1)
      have h2 : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
      have hdiff : ((2 * k + 1 : ℕ) : ℝ) - ((2 * k - 1 : ℕ) : ℝ) = 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      have hsub : (1 / 2) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) =
          1 / (((2 * k - 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ h1.ne' h2.ne']
        simp only [one_mul, mul_one, hdiff]
        ring
      rw [hsub]
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ h2.le
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; linarith
    calc ∑ k ∈ Finset.Ico 1 M, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ico 1 M,
            (1 / 2) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum htele
      _ = (1 / 2) * ∑ k ∈ Finset.Ico 1 M,
            (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (1 / 2) * (1 / ((2 * 1 - 1 : ℕ) : ℝ) - 1 / ((2 * M - 1 : ℕ) : ℝ)) := by
          congr 1
          have hshift : ∑ k ∈ Finset.Ico 1 M,
              (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) =
              ∑ k ∈ Finset.range (M - 1),
                (1 / ((2 * k + 1 : ℕ) : ℝ) - 1 / ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
            · intro k1 h1 k2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Ico] at hk
              congr 2 <;> congr 2 <;> congr 1 <;> omega
          rw [hshift, Finset.sum_range_sub' (fun k => 1 / ((2 * k + 1 : ℕ) : ℝ)) (M - 1)]
          rw [show 2 * 0 + 1 = 2 * 1 - 1 by rfl, show 2 * (M - 1) + 1 = 2 * M - 1 by omega]
      _ ≤ 1 / 2 := by
          have hpos : 0 ≤ 1 / ((2 * M - 1 : ℕ) : ℝ) := by positivity
          norm_num at *

/-- Lower bound replacing cotangents by reciprocals without Weil's bound. -/
theorem cotangent_to_harmonic_lower_bound (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    (Real.pi ^ 2 / 8) * (Arxiv.«2501.03234».S p : ℝ) / p ≥
      D_p p - (1 / 4) * Real.log p - 20 := by
  rw [S_eq_cotangent_matrix p hp hp_odd]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiff : D_p p - ∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * b_p p u * b_p p n =
      (∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * b_p p u * d_p p n) +
        (∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * d_p p u * (1 / (n : ℝ))) := by
    unfold D_p
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold d_p
    ring
  have hE_abs : ∀ u n : ℕ, |E_p p u n| = 1 := by
    intro u n; unfold E_p lam; split_ifs <;> norm_num
  have hterm1 : |∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * b_p p u * d_p p n| ≤
      (1 / 4) * Real.log p + 1 := by
    calc |∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * b_p p u * d_p p n|
        ≤ ∑ u ∈ O_p p, ∑ n ∈ O_p p, |E_p p u n * b_p p u * d_p p n| := by
          calc |∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * b_p p u * d_p p n|
              ≤ ∑ u ∈ O_p p, |∑ n ∈ O_p p, E_p p u n * b_p p u * d_p p n| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u ∈ O_p p, ∑ n ∈ O_p p, |E_p p u n * b_p p u * d_p p n| :=
                Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ u ∈ O_p p, ∑ n ∈ O_p p, (1 / (u : ℝ)) * d_p p n := by
          refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun n hn => ?_))
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu hn
          have hbu := d_p_bounds p u u hu.1.1 le_rfl hu.1.2
          have hdn := d_p_bounds p n n hn.1.1 le_rfl hn.1.2
          have hbu_le : b_p p u ≤ 1 / (u : ℝ) := by
            have := hbu.2.1; unfold d_p at this; linarith
          rw [abs_mul, abs_mul, hE_abs, one_mul, abs_of_nonneg hbu.1, abs_of_nonneg hdn.2.1]
          exact mul_le_mul_of_nonneg_right hbu_le hdn.2.1
      _ = (∑ u ∈ O_p p, 1 / (u : ℝ)) * (∑ n ∈ O_p p, d_p p n) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
      _ ≤ ((1 / 2) * Real.log p + 2) * (1 / 2) := by
          apply mul_le_mul (odd_harmonic_upper_bound p hp_odd) (sum_d_p_le_half p hp hp_odd)
          · exact Finset.sum_nonneg (fun n hn => by
              simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn
              exact (d_p_bounds p n n hn.1.1 le_rfl hn.1.2).2.1)
          · have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
            linarith
      _ = (1 / 4) * Real.log p + 1 := by ring
  have hterm2 : |∑ u ∈ O_p p, ∑ n ∈ O_p p, E_p p u n * d_p p u * (1 / (n : ℝ))| ≤ 2 := by
    rw [Finset.sum_comm]
    have hpull : ∀ n ∈ O_p p,
        ∑ u ∈ O_p p, E_p p u n * d_p p u * (1 / (n : ℝ)) =
          (1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n := by
      intro n _; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [Finset.sum_congr rfl hpull]
    have h1_mem : 1 ∈ O_p p := by
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨le_rfl, hp.one_lt⟩, ⟨0, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have h_n1 : |(1 / ((1 : ℕ) : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u 1| ≤ 1 / 2 := by
      rw [Nat.cast_one, div_one, one_mul]
      calc |∑ u ∈ O_p p, d_p p u * E_p p u 1|
          ≤ ∑ u ∈ O_p p, |d_p p u * E_p p u 1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ O_p p, d_p p u := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
            rw [abs_mul, hE_abs, mul_one,
              abs_of_nonneg (d_p_bounds p u u hu.1.1 le_rfl hu.1.2).2.1]
        _ ≤ 1 / 2 := sum_d_p_le_half p hp hp_odd
    have h_n_ge3 : ∀ n ∈ (O_p p).erase 1,
        |(1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n| ≤
          1 / ((n : ℝ) ^ 2) + 2 / (p : ℝ) := by
      intro n hn
      have hn_Op : n ∈ O_p p := (Finset.mem_erase.mp hn).2
      have hn_mem := hn_Op
      have hn1 := (Finset.mem_erase.mp hn).1
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn_mem
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_mem.1.1
      have hp_odd_copy := hp_odd
      obtain ⟨M, hM⟩ := hp_odd_copy
      have hbij : ∑ u ∈ O_p p, d_p p u * E_p p u n =
          ∑ k ∈ Finset.range M, d_p p (2 * k + 1) * eps p n (2 * k + 1) := by
        refine Finset.sum_bij (fun u _ => u / 2) ?_ ?_ ?_ ?_
        · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
          have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu.2
          simp only [Finset.mem_range]; omega
        · intro u1 h1 u2 h2 heq
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at h1 h2
          have := Nat.odd_iff.mp h1.2; have := Nat.odd_iff.mp h2.2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨2 * k + 1, ?_, by omega⟩
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
        · intro u hu
          have hu' := hu
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu'
          have hu_odd := Nat.odd_iff.mp hu'.2
          rw [E_p_eq_eps p u n hp hp_odd hu hn_Op]
          congr 1 <;> congr 1 <;> omega
      rw [hbij, abs_mul, abs_of_nonneg (by positivity)]
      have habel := abel_summation_bound (fun k => eps p n (2 * k + 1))
        (fun k => d_p p (2 * k + 1)) M (1 / (p : ℝ)) ((p : ℝ) / (2 * n) + n)
        (by positivity) (by positivity)
        (d_p_bounds p 1 1 le_rfl le_rfl hp.one_lt).2.1
        (fun k hk => (d_p_bounds p (2 * k + 1) (2 * (k + 1) + 1) (by omega)
          (by omega) (by omega)).2.2.1)
        (fun k hk => (d_p_bounds p (2 * k + 1) (2 * k + 1) (by omega) le_rfl
          (by omega)).2.2.2)
        (fun K hK => by
          have h1 := eps_partial_sum_bound p n hp hp_odd hn_Op hn1 K
          have hKM : (K : ℝ) / n ≤ (p : ℝ) / (2 * n) := by
            rw [div_le_div_iff₀ hn0 (by positivity)]
            have : K * 2 ≤ p := by omega
            have hK2 : (K : ℝ) * 2 ≤ p := by exact_mod_cast this
            nlinarith
          linarith)
      calc (1 / (n : ℝ)) * |∑ k ∈ Finset.range M, d_p p (2 * k + 1) * eps p n (2 * k + 1)|
          ≤ (1 / (n : ℝ)) * (2 * (1 / (p : ℝ)) * ((p : ℝ) / (2 * n) + n)) :=
            mul_le_mul_of_nonneg_left habel (by positivity)
        _ = 1 / ((n : ℝ) ^ 2) + 2 / (p : ℝ) := by
            field_simp [hn0.ne', hp0.ne']
    have h_tail_sum : |∑ n ∈ (O_p p).erase 1,
        (1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n| ≤ 3 / 2 := by
      calc |∑ n ∈ (O_p p).erase 1, (1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n|
          ≤ ∑ n ∈ (O_p p).erase 1, |(1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ (O_p p).erase 1, (1 / ((n : ℝ) ^ 2) + 2 / (p : ℝ)) :=
            Finset.sum_le_sum h_n_ge3
        _ = ∑ n ∈ (O_p p).erase 1, 1 / ((n : ℝ) ^ 2) +
              ∑ _n ∈ (O_p p).erase 1, (2 / (p : ℝ)) := Finset.sum_add_distrib
        _ ≤ 1 / 2 + 1 := by
            apply add_le_add (sum_inv_sq_odd_ge3_le p hp_odd)
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((O_p p).erase 1).card ≤ (O_p p).card := Finset.card_erase_le
            have hle : (((O_p p).erase 1).card : ℝ) * (2 / (p : ℝ)) ≤
                ((p - 1) / 2 : ℕ) * (2 / (p : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hcard.trans (O_p_card p hp_odd).le
            have hle2 : (((p - 1) / 2 : ℕ) : ℝ) * (2 / (p : ℝ)) ≤ 1 := by
              rw [mul_div_assoc', div_le_one hp0]
              exact_mod_cast (by omega : (p - 1) / 2 * 2 ≤ p)
            linarith
        _ = 3 / 2 := by norm_num
    calc |(1 / ((1 : ℕ) : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u 1 +
          ∑ n ∈ (O_p p).erase 1, (1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n|
        ≤ |(1 / ((1 : ℕ) : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u 1| +
          |∑ n ∈ (O_p p).erase 1, (1 / (n : ℝ)) * ∑ u ∈ O_p p, d_p p u * E_p p u n| :=
          abs_add_le _ _
      _ ≤ 1 / 2 + 3 / 2 := add_le_add h_n1 h_tail_sum
      _ = 2 := by norm_num
  have h1 := (abs_le.mp hterm1).2
  have h2 := (abs_le.mp hterm2).2
  linarith

end CotangentToHarmonic

section DigammaDecomposition

private lemma harmonic_ge_log (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m + 1 : ℕ) ≤ ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hlog : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) hm1R.ne'] at hle
        have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have ih' := ih hm1
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      linarith

private lemma odd_harmonic_lower_bound (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    (1 / 2) * Real.log p - 1 / 2 ≤ ∑ u ∈ O_p p, (1 : ℝ) / u := by
  obtain ⟨M, hM⟩ := hp_odd
  have hM1 : 1 ≤ M := by omega
  have hbij : ∑ u ∈ O_p p, (1 : ℝ) / u = ∑ k ∈ Finset.range M, 1 / ((2 * k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun u _ => u / 2) ?_ ?_ ?_ ?_
    · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
      have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu.2
      simp only [Finset.mem_range]; omega
    · intro u1 h1 u2 h2 heq
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at h1 h2
      have := Nat.odd_iff.mp h1.2; have := Nat.odd_iff.mp h2.2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨2 * k + 1, ?_, by omega⟩
      simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
      have := Nat.odd_iff.mp hu.2
      congr 2; omega
  rw [hbij]
  have hge_even : (1 / 2) * ∑ k ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / k ≤
      ∑ k ∈ Finset.range M, 1 / ((2 * k + 1 : ℕ) : ℝ) := by
    have hshift : ∑ k ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / k =
        ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℕ) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 h1 k2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; congr 2; omega
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [show (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 / ((2 * k + 2 : ℕ) : ℝ) by
      push_cast; field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlog_ge : Real.log p - 1 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have hp_le : (p : ℝ) / 2 ≤ ((M + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : p ≤ (M + 1) * 2)
    have h1 : Real.log ((p : ℝ) / 2) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hp_le
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hharm := harmonic_ge_log M hM1
  linarith

private lemma tsum_odd_inv_sq :
    ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
  have hzeta := hasSum_zeta_two
  have hsum_nat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hzeta.summable
  have hsum_even : Summable (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) :=
    hsum_nat.comp_injective (fun a b h => by omega)
  have hsum_odd : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hsum_nat.comp_injective (fun a b h => by omega)
  have hsplit : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 =
      (∑' k : ℕ, 1 / ((2 * k : ℕ) : ℝ) ^ 2) + ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), 1 / (n : ℝ) ^ 2 =
        (∑ k ∈ Finset.range N, 1 / ((2 * k : ℕ) : ℝ) ^ 2) +
          ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        ring
    have htL : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), 1 / (n : ℝ) ^ 2)
        Filter.atTop (nhds (∑' n : ℕ, 1 / (n : ℝ) ^ 2)) :=
      hsum_nat.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) Filter.tendsto_id)
    have htR : Filter.Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, 1 / ((2 * k : ℕ) : ℝ) ^ 2) +
          ∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
        Filter.atTop (nhds ((∑' k : ℕ, 1 / ((2 * k : ℕ) : ℝ) ^ 2) +
          ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)) :=
      hsum_even.hasSum.tendsto_sum_nat.add hsum_odd.hasSum.tendsto_sum_nat
    simp_rw [hpart] at htL
    exact tendsto_nhds_unique htL htR
  have heven_val : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℝ) ^ 2 = (1 / 4) * (Real.pi ^ 2 / 6) := by
    have h1 : ∀ k : ℕ, 1 / ((2 * k : ℕ) : ℝ) ^ 2 = (1 / 4) * (1 / (k : ℝ) ^ 2) := by
      intro k; push_cast; ring
    simp_rw [h1, tsum_mul_left, hzeta.tsum_eq]
  rw [hzeta.tsum_eq, heven_val] at hsplit
  linarith

private lemma sum_inv_sq_odd_ge3_ge (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    Real.pi ^ 2 / 8 - 1 - 1 / ((p - 1 : ℕ) : ℝ) ≤
      ∑ n ∈ (O_p p).erase 1, 1 / ((n : ℝ) ^ 2) := by
  obtain ⟨M, hM⟩ := hp_odd
  have hM1 : 1 ≤ M := by omega
  have hbij : ∑ n ∈ (O_p p).erase 1, 1 / ((n : ℝ) ^ 2) =
      ∑ k ∈ Finset.Ico 1 M, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico] at hn
      have := Nat.odd_iff.mp hn.2.2
      rw [Finset.mem_Ico]; omega
    · intro n1 h1 n2 h2 heq
      simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico] at h1 h2
      have := Nat.odd_iff.mp h1.2.2; have := Nat.odd_iff.mp h2.2.2; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      refine ⟨2 * k + 1, ?_, by omega⟩
      simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨by omega, ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    · intro n hn
      simp only [Finset.mem_erase, O_p, Finset.mem_filter, Finset.mem_Ico] at hn
      have := Nat.odd_iff.mp hn.2.2
      congr 3; omega
  have hsum_odd : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective (fun a b h => by omega)
  have hsplit := hsum_odd.sum_add_tsum_nat_add M
  rw [tsum_odd_inv_sq] at hsplit
  have hrange : ∑ k ∈ Finset.range M, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      1 + ∑ k ∈ Finset.Ico 1 M, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
    have h0 : 1 / ((2 * 0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro k1 _ k2 _ heq; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp
  have htele_sum : HasSum (fun k : ℕ => (1 / 4 : ℝ) * (1 / ((k + M : ℕ) : ℝ) -
      1 / ((k + M + 1 : ℕ) : ℝ))) (1 / (4 * (M : ℝ))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (1 / 4 : ℝ) * (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) =
          1 / (4 * (M : ℝ)) - 1 / (4 * ((N + M : ℕ) : ℝ)) := by
        intro N
        rw [← Finset.mul_sum]
        have hsub := Finset.sum_range_sub' (fun k => 1 / ((k + M : ℕ) : ℝ)) N
        simp only [zero_add] at hsub
        simp_rw [add_right_comm _ 1 M] at hsub
        rw [hsub]; ring
      simp_rw [hpart]
      have htend : Filter.Tendsto (fun N : ℕ => 1 / (4 * ((N + M : ℕ) : ℝ)))
          Filter.atTop (nhds 0) := by
        have hadd : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + M)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (M : ℝ) tendsto_natCast_atTop_atTop
        have hmul : Filter.Tendsto (fun N : ℕ => 4 * ((N : ℝ) + M)) Filter.atTop Filter.atTop :=
          hadd.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hmul
        simpa [div_eq_mul_inv, Nat.cast_add] using hdiv
      simpa using tendsto_const_nhds.sub htend
    · intro k
      apply mul_nonneg (by norm_num)
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k + M))
      exact_mod_cast (by omega : k + M ≤ k + M + 1)
  have htail_le : ∑' k : ℕ, 1 / ((2 * (k + M) + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((p - 1 : ℕ) : ℝ) := by
    have hle_term : ∀ k : ℕ, 1 / ((2 * (k + M) + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 4 : ℝ) * (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) := by
      intro k
      have hkM : 1 ≤ k + M := by omega
      have h1 : (0 : ℝ) < (k + M : ℕ) := by exact_mod_cast hkM
      have h2 : (0 : ℝ) < (k + M + 1 : ℕ) := by positivity
      have hdiff : ((k + M + 1 : ℕ) : ℝ) - ((k + M : ℕ) : ℝ) = 1 := by push_cast; ring
      have heq : (1 / 4 : ℝ) * (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) =
          1 / (4 * ((k + M : ℕ) : ℝ) * ((k + M + 1 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ h1.ne' h2.ne']
        simp only [one_mul, mul_one, hdiff]; ring
      rw [heq]
      apply one_div_le_one_div_of_le (by positivity)
      have hsq_ge : 4 * (k + M) * (k + M + 1) ≤ (2 * (k + M) + 1) ^ 2 := by nlinarith
      exact_mod_cast hsq_ge
    have htsum_le := (hsum_odd.comp_injective (fun a b h => by omega)).tsum_le_tsum hle_term
      htele_sum.summable
    rw [htele_sum.tsum_eq] at htsum_le
    have hM_eq : 1 / (4 * (M : ℝ)) ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < p - 1))
      exact_mod_cast (by omega : p - 1 ≤ 4 * M)
    exact htsum_le.trans hM_eq
  rw [hbij]
  linarith

private lemma rpsi0_summable_and_bound (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Summable (fun k : ℕ => y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y))) ∧
      0 ≤ ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) ∧
      ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) ≤ 2 ∧
      |rpsi0 y| ≤ 1 / y + 2 := by
  have htele : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have htend : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using hdiv
      simpa using tendsto_const_nhds.sub htend
    · intro k
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmaj : ∀ k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) ≤
      if k = 0 then 1 else 1 / ((k : ℝ)) - 1 / ((k : ℝ) + 1) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
      rw [div_le_one (by positivity)]
      nlinarith
    · rw [ite_eq_right hk]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have heq : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [div_sub_div _ _ hk0.ne' (by positivity)]; ring
      rw [heq]
      calc y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y))
          ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) :=
            div_le_div_of_nonneg_right hy1 (by positivity)
        _ ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
  have hsum_maj : Summable (fun k : ℕ =>
      if k = 0 then (1 : ℝ) else 1 / ((k : ℝ)) - 1 / ((k : ℝ) + 1)) := by
    have hshift : Summable (fun k : ℕ =>
        1 / (((k - 1 : ℕ) : ℝ) + 1) - 1 / (((k - 1 : ℕ) : ℝ) + 2)) := by
      have h1 := htele.summable
      rw [← summable_nat_add_iff 1]
      simpa using h1
    refine (summable_nat_add_iff 1).mp ?_
    have h1 := htele.summable
    rw [show (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + (1 + 1)) from
      funext (fun k => by ring)] at h1
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h1
  have hsum : Summable (fun k : ℕ => y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hmaj hsum_maj
  have hnonneg : 0 ≤ ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) :=
    tsum_nonneg (fun k => by positivity)
  have hsplit := hsum.tsum_eq_zero_add
  have htail : ∑' k : ℕ, y / (((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1 + y))) ≤ 1 := by
    have hle1 : ∀ k : ℕ, y / (((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1 + y))) ≤
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      intro k
      have hk1 := hmaj (k + 1)
      rw [ite_eq_right (by omega)] at hk1
      push_cast at hk1 ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hk1 ⊢
      exact hk1
    have hts := ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum hle1 htele.summable
    rwa [htele.tsum_eq] at hts
  have hle2 : ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) ≤ 2 := by
    rw [hsplit]
    have h0'' : y / ((((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1 + y)) ≤ 1 := by
      simp; rw [div_le_one (by positivity)]; linarith
    linarith
  have habs : |rpsi0 y| ≤ 1 / y + 2 := by
    unfold rpsi0
    calc |-(1 / y) + ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y))|
        ≤ |-(1 / y)| + |∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y))| := abs_add_le _ _
      _ = 1 / y + ∑' k : ℕ, y / (((k : ℝ) + 1) * ((k : ℝ) + 1 + y)) := by
          rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hnonneg]
      _ ≤ 1 / y + 2 := by linarith
  exact ⟨hsum, hnonneg, hle2, habs⟩

private lemma harmonic_shift_eq_rpsi0 (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (J : ℕ) (hJ : 1 ≤ J) :
    ∑ k ∈ Finset.range J, 1 / ((k : ℝ) + y) =
      (∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k) - rpsi0 y +
        ∑' k : ℕ, y / (((k : ℝ) + J) * ((k : ℝ) + J + y)) := by
  have hsum := (rpsi0_summable_and_bound y hy0 hy1).1
  have hsplit := hsum.sum_add_tsum_nat_add (J - 1)
  have htsum_eq : ∑' k : ℕ, y / (((((k + (J - 1) : ℕ) : ℝ) + 1) *
      (((k + (J - 1) : ℕ) : ℝ) + 1 + y))) =
      ∑' k : ℕ, y / (((k : ℝ) + J) * ((k : ℝ) + J + y)) := by
    congr 1; ext k
    have h1 : (((k + (J - 1) : ℕ) : ℝ) + 1) = (k : ℝ) + J := by
      rw [Nat.cast_add, Nat.cast_sub hJ]; ring
    rw [h1]
  have hfin : ∑ k ∈ Finset.range J, 1 / ((k : ℝ) + y) =
      (∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k) + 1 / y -
        ∑ m ∈ Finset.range (J - 1), y / (((m : ℝ) + 1) * ((m : ℝ) + 1 + y)) := by
    conv_lhs => rw [show J = (J - 1) + 1 by omega, Finset.sum_range_succ']
    have h0 : 1 / (((0 : ℕ) : ℝ) + y) = 1 / y := by simp
    rw [h0]
    have hshift : ∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k =
        ∑ m ∈ Finset.range (J - 1), (1 : ℝ) / ((m : ℝ) + 1) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 h1 k2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        rw [Nat.cast_sub hk.1]; ring
    rw [hshift, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hterm : ∀ m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) + y) =
        1 / ((m : ℝ) + 1) - y / (((m : ℝ) + 1) * ((m : ℝ) + 1 + y)) := by
      intro m
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmy : (0 : ℝ) < (m : ℝ) + 1 + y := by positivity
      push_cast
      field_simp [hm1.ne', hmy.ne']; ring
    simp_rw [hterm]
  rw [hfin]
  unfold rpsi0
  rw [← htsum_eq]
  linarith [hsplit]

private lemma rpsi0_tail_bound (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (J : ℕ) (hJ : 1 ≤ J) :
    0 ≤ ∑' k : ℕ, y / (((k : ℝ) + J) * ((k : ℝ) + J + y)) ∧
      ∑' k : ℕ, y / (((k : ℝ) + J) * ((k : ℝ) + J + y)) ≤ 2 / (J : ℝ) := by
  have hsum := (rpsi0_summable_and_bound y hy0 hy1).1
  have hsum_tail : Summable (fun k : ℕ => y / (((k : ℝ) + J) * ((k : ℝ) + J + y))) := by
    have h1 := (summable_nat_add_iff (J - 1)).mpr hsum
    have heq : (fun k : ℕ => y / (((k : ℝ) + J) * ((k : ℝ) + J + y))) =
        fun k : ℕ => y / (((((k + (J - 1) : ℕ) : ℝ) + 1) *
          (((k + (J - 1) : ℕ) : ℝ) + 1 + y))) := by
      ext k; have h1 : (((k + (J - 1) : ℕ) : ℝ) + 1) = (k : ℝ) + J := by
        rw [Nat.cast_add, Nat.cast_sub hJ]; ring
      rw [h1]
    rwa [heq]
  have hnonneg : 0 ≤ ∑' k : ℕ, y / (((k : ℝ) + J) * ((k : ℝ) + J + y)) :=
    tsum_nonneg (fun k => by positivity)
  have htele : HasSum (fun k : ℕ => 1 / ((k : ℝ) + J) - 1 / ((k : ℝ) + J + 1)) (1 / (J : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (1 / ((k : ℝ) + J) - 1 / ((k : ℝ) + J + 1)) =
          1 / (J : ℝ) - 1 / ((N : ℝ) + J) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have htend : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + J)) Filter.atTop (nhds 0) := by
        have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (J : ℝ) tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using hdiv
      simpa using tendsto_const_nhds.sub htend
    · intro k; rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k + J)) (by linarith)
  have hsplit := hsum_tail.tsum_eq_zero_add
  have h0' : y / ((((0 : ℕ) : ℝ) + J) * (((0 : ℕ) : ℝ) + J + y)) ≤ 1 / (J : ℝ) := by
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    rw [Nat.cast_zero, zero_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htail_le : ∑' k : ℕ, y / (((((k + 1 : ℕ) : ℝ) + J) * (((k + 1 : ℕ) : ℝ) + J + y))) ≤
      1 / (J : ℝ) := by
    have hle1 : ∀ k : ℕ, y / (((((k + 1 : ℕ) : ℝ) + J) * (((k + 1 : ℕ) : ℝ) + J + y))) ≤
        1 / ((k : ℝ) + J) - 1 / ((k : ℝ) + J + 1) := by
      intro k
      have hkJ : (0 : ℝ) < (k : ℝ) + J := by exact_mod_cast (by omega : 0 < k + J)
      have heq : 1 / ((k : ℝ) + J) - 1 / ((k : ℝ) + J + 1) =
          1 / (((k : ℝ) + J) * ((k : ℝ) + J + 1)) := by
        rw [div_sub_div _ _ hkJ.ne' (by positivity)]; ring
      rw [heq]
      calc y / (((((k + 1 : ℕ) : ℝ) + J) * (((k + 1 : ℕ) : ℝ) + J + y)))
          ≤ 1 / (((((k + 1 : ℕ) : ℝ) + J) * (((k + 1 : ℕ) : ℝ) + J + y))) :=
            div_le_div_of_nonneg_right hy1 (by positivity)
        _ ≤ 1 / (((k : ℝ) + J) * ((k : ℝ) + J + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            push_cast; nlinarith
    have hts := ((summable_nat_add_iff 1).mpr hsum_tail).tsum_le_tsum hle1 htele.summable
    rwa [htele.tsum_eq] at hts
  simp only [Nat.cast_zero, zero_add] at h0'
  have hle_sum : y / ((J : ℝ) * (J + y)) +
      ∑' k : ℕ, y / (((((k + 1 : ℕ) : ℝ) + J) * (((k + 1 : ℕ) : ℝ) + J + y))) ≤
      2 / (J : ℝ) := by
    have h1 := add_le_add h0' htail_le
    have h2 : 1 / (J : ℝ) + 1 / (J : ℝ) = 2 / (J : ℝ) := by ring
    exact h1.trans_eq h2
  exact ⟨hnonneg, by rw [hsplit]; simp only [Nat.cast_zero, zero_add]; exact hle_sum⟩

private lemma log_two_mul_div_sq_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (2 * (n : ℝ)) / (n : ℝ) ^ 2 ≤
      24 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsqn1 : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ 4 * Real.sqrt n := by
    have h2n : 2 * (n : ℝ) = (Real.sqrt (2 * (n : ℝ))) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have h1 : Real.log (2 * (n : ℝ)) = 2 * Real.log (Real.sqrt (2 * (n : ℝ))) := by
      conv_lhs => rw [h2n]
      rw [Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt (2 * (n : ℝ))) ≤ Real.sqrt (2 * (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
    have h3 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt n)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hn0.le]
      linarith
    linarith
  have hdiff_ge : 1 / (6 * (n : ℝ) * Real.sqrt n) ≤
      1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ) := by
    rw [div_sub_div _ _ hsqn.ne' hsqn1.ne', one_mul, mul_one]
    have hmul : (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) *
        (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) = 1 := by
      have h1 : Real.sqrt (n + 1 : ℕ) ^ 2 - Real.sqrt n ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hn0.le]; push_cast; ring
      linarith
    have hle_sum : Real.sqrt (n + 1 : ℕ) ≤ 2 * Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt n)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hn0.le]
      push_cast; exact_mod_cast (by omega : n + 1 ≤ 2 ^ 2 * n)
    have hden : Real.sqrt n * Real.sqrt (n + 1 : ℕ) *
        (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) ≤ 6 * (n : ℝ) * Real.sqrt n := by
      have h1 : Real.sqrt n * Real.sqrt (n + 1 : ℕ) ≤ 2 * (n : ℝ) := by
        calc Real.sqrt n * Real.sqrt (n + 1 : ℕ)
            ≤ Real.sqrt n * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left hle_sum hsqn.le
          _ = 2 * (Real.sqrt n) ^ 2 := by ring
          _ = 2 * (n : ℝ) := by rw [Real.sq_sqrt hn0.le]
      have h2 : Real.sqrt (n + 1 : ℕ) + Real.sqrt n ≤ 3 * Real.sqrt n := by linarith
      calc Real.sqrt n * Real.sqrt (n + 1 : ℕ) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n)
          ≤ (2 * (n : ℝ)) * (3 * Real.sqrt n) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 6 * (n : ℝ) * Real.sqrt n := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (Real.sqrt n * Real.sqrt (n + 1 : ℕ))
        = (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) *
            (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) * (Real.sqrt n * Real.sqrt (n + 1 : ℕ)) := by
          rw [hmul, one_mul]
      _ ≤ (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * (6 * (n : ℝ) * Real.sqrt n) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by
            rw [sub_nonneg]; exact Real.sqrt_le_sqrt (by push_cast; linarith))
  calc Real.log (2 * (n : ℝ)) / (n : ℝ) ^ 2
      ≤ (4 * Real.sqrt n) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = 4 / ((n : ℝ) * Real.sqrt n) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc 4 * Real.sqrt n * ((n : ℝ) * Real.sqrt n)
            = 4 * (n : ℝ) * (Real.sqrt n) ^ 2 := by ring
          _ = 4 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn0.le]; ring
    _ = 24 * (1 / (6 * (n : ℝ) * Real.sqrt n)) := by ring
    _ ≤ 24 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by norm_num)

private lemma Phi_head_abs_le (p Z : ℕ) (hZ3 : 3 ≤ Z) :
    |Phi_head p Z| ≤ 100 * (Real.log (Z : ℝ) + 1) ^ 2 := by
  have hterm : ∀ n ∈ (Finset.Ioc 1 Z).filter Odd,
      |-(1 / (2 * (n : ℝ) ^ 2)) *
        ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
          eps p n v * rpsi0 ((v : ℝ) / (2 * n))| ≤
        (Real.log (Z : ℝ) + 8) / (2 * (n : ℝ)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsum_v : |∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
        eps p n v * rpsi0 ((v : ℝ) / (2 * n))| ≤
        (n : ℝ) * (Real.log (Z : ℝ) + 8) := by
      calc |∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
              eps p n v * rpsi0 ((v : ℝ) / (2 * n))|
          ≤ ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
              |eps p n v * rpsi0 ((v : ℝ) / (2 * n))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
              (2 * (n : ℝ) / (v : ℝ) + 2) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            simp only [Finset.mem_filter, Finset.mem_Ico] at hv
            have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.1.1
            have hy0 : 0 < (v : ℝ) / (2 * n) := by positivity
            have hy1 : (v : ℝ) / (2 * n) ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact_mod_cast hv.1.2.le
            have heps : |eps p n v| = 1 := by unfold eps; split_ifs <;> norm_num
            rw [abs_mul, heps, one_mul]
            have habs := (rpsi0_summable_and_bound _ hy0 hy1).2.2.2
            rwa [one_div_div] at habs
        _ = 2 * (n : ℝ) * (∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd, 1 / (v : ℝ)) +
              2 * (((Finset.Ico 1 (2 * n)).filter Odd).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl (fun v _ => by ring)
            · ring
        _ ≤ 2 * (n : ℝ) * ((1 / 2) * Real.log ((2 * n + 1 : ℕ) : ℝ) + 2) + 2 * (n : ℝ) := by
            have hset : (Finset.Ico 1 (2 * n)).filter Odd = O_p (2 * n + 1) := by
              ext v; simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
              constructor
              · rintro ⟨⟨h1, h2⟩, ho⟩; exact ⟨⟨h1, by omega⟩, ho⟩
              · rintro ⟨⟨h1, h2⟩, ho⟩
                have hv1 : v % 2 = 1 := Nat.odd_iff.mp ho
                exact ⟨⟨h1, by omega⟩, ho⟩
            have hodd_bound := odd_harmonic_upper_bound (2 * n + 1) ⟨n, rfl⟩
            have hcard : ((Finset.Ico 1 (2 * n)).filter Odd).card = n := by
              rw [hset, O_p_card (2 * n + 1) ⟨n, rfl⟩]; omega
            rw [hcard, hset]
            have h1 := mul_le_mul_of_nonneg_left hodd_bound (by positivity : 0 ≤ 2 * (n : ℝ))
            linarith
        _ ≤ (n : ℝ) * (Real.log (Z : ℝ) + 8) := by
            have hlog_le : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ Real.log (Z : ℝ) + 2 := by
              have h1 : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ Real.log (3 * (Z : ℝ)) :=
                Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * Z))
              rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))] at h1
              have hlog3 : Real.log 3 ≤ 2 := by
                have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
              linarith
            nlinarith
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc (1 / (2 * (n : ℝ) ^ 2)) *
          |∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd, eps p n v * rpsi0 ((v : ℝ) / (2 * n))|
        ≤ (1 / (2 * (n : ℝ) ^ 2)) * ((n : ℝ) * (Real.log (Z : ℝ) + 8)) :=
          mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = (Real.log (Z : ℝ) + 8) / (2 * (n : ℝ)) := by
          field_simp [hn0.ne']
  have hlogZ0 : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
  calc |Phi_head p Z|
      ≤ ∑ n ∈ (Finset.Ioc 1 Z).filter Odd,
          |-(1 / (2 * (n : ℝ) ^ 2)) *
            ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
              eps p n v * rpsi0 ((v : ℝ) / (2 * n))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Ioc 1 Z).filter Odd, (Real.log (Z : ℝ) + 8) / (2 * (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Ico 1 (Z + 1), (Real.log (Z : ℝ) + 8) / (2 * (n : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hn ⊢; omega
    _ = ((Real.log (Z : ℝ) + 8) / 2) * ∑ n ∈ Finset.Ico 1 (Z + 1), (1 : ℝ) / n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => by ring)
    _ ≤ ((Real.log (Z : ℝ) + 8) / 2) * (Real.log (Z : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log_add_one Z (by omega)) (by positivity)
    _ ≤ 100 * (Real.log (Z : ℝ) + 1) ^ 2 := by nlinarith

/-- Digamma decomposition of `D_p p` into main term, `Phi_head`, `Phi_mid`, and `O(1)` error,
together with the bound on `|Phi_head p Z|`. -/
theorem digamma_decomposition (p Z : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hZ3 : 3 ≤ Z) (hZp : Z < p) :
    D_p p ≥ (Real.pi ^ 2 / 16) * Real.log p + Phi_head p Z + Phi_mid p Z - 100 ∧
      |Phi_head p Z| ≤ 100 * (Real.log (Z : ℝ) + 1) ^ 2 := by
  refine ⟨?_, Phi_head_abs_le p Z hZ3⟩
  have hp3 : 3 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1_mem : 1 ∈ O_p p := by
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_rfl, hp.one_lt⟩, ⟨0, rfl⟩⟩
  have hD_split : D_p p = (∑ u ∈ O_p p, (1 : ℝ) / u) +
      ∑ n ∈ (O_p p).erase 1, (1 / (n : ℝ)) * ∑ u ∈ O_p p, eps p n u / (u : ℝ) := by
    unfold D_p
    rw [Finset.sum_comm]
    have hpull : ∀ n ∈ O_p p,
        ∑ u ∈ O_p p, E_p p u n / ((u : ℝ) * n) =
          (1 / (n : ℝ)) * ∑ u ∈ O_p p, E_p p u n / (u : ℝ) := by
      intro n _; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [Finset.sum_congr rfl hpull, ← Finset.add_sum_erase _ _ h1_mem]
    congr 1
    · rw [Nat.cast_one, div_one, one_mul]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [E_p_eq_eps p u 1 hp hp_odd hu h1_mem]
      unfold eps; rw [ite_eq_left rfl, one_div]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      congr 1
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [E_p_eq_eps p u n hp hp_odd hu (Finset.mem_erase.mp hn).2]
  have hPhi_union : Phi_head p Z + Phi_mid p Z =
      ∑ n ∈ (O_p p).erase 1, (-(1 / (2 * (n : ℝ) ^ 2)) *
        ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
          eps p n v * rpsi0 ((v : ℝ) / (2 * n))) := by
    unfold Phi_head Phi_mid
    rw [← Finset.sum_union]
    · congr 1
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_erase, O_p,
        Finset.mem_Ico]
      constructor
      · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩) <;> exact ⟨by omega, ⟨by omega, by omega⟩, ho⟩
      · rintro ⟨hn1, ⟨h1, h2⟩, ho⟩
        by_cases hleZ : n ≤ Z
        · left; exact ⟨⟨by omega, hleZ⟩, ho⟩
        · right; exact ⟨⟨by omega, by omega⟩, ho⟩
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn1 hn2
      omega
  have h_n_ge3 : ∀ n ∈ (O_p p).erase 1,
      (1 / (2 * (n : ℝ) ^ 2)) * Real.log p - Real.log (2 * (n : ℝ)) / (2 * (n : ℝ) ^ 2) -
        (1 / (2 * (n : ℝ) ^ 2)) *
          ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd, eps p n v * rpsi0 ((v : ℝ) / (2 * n)) -
        (1 / (p : ℝ) + 2 / (p : ℝ)) ≤
        (1 / (n : ℝ)) * ∑ u ∈ O_p p, eps p n u / (u : ℝ) := by
    intro n hn
    have hn_Op : n ∈ O_p p := (Finset.mem_erase.mp hn).2
    have hn1 := (Finset.mem_erase.mp hn).1
    have hn_mem := hn_Op
    simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn_mem
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_mem.1.1
    set J := (p - 1) / (2 * n) + 1
    have hJ1 : 1 ≤ J := Nat.succ_pos _
    have hp_le_2nJ : p ≤ 2 * n * J := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      have hdiv := Nat.div_add_mod (p - 1) (2 * n)
      have hmod : (p - 1) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
      dsimp [J]; rw [mul_add, mul_one]; linarith
    have h2nJ_lt : 2 * n * (J - 1) ≤ p - 1 := by
      rw [show J - 1 = (p - 1) / (2 * n) from Nat.add_sub_cancel _ 1]
      exact Nat.mul_div_le (p - 1) (2 * n)
    let V_n := (Finset.Ico 1 (2 * n)).filter Odd
    have hV_card : V_n.card = n := by
      have hset : V_n = O_p (2 * n + 1) := by
        ext v; simp only [V_n, O_p, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, ho⟩; exact ⟨⟨h1, by omega⟩, ho⟩
        · rintro ⟨⟨h1, h2⟩, ho⟩; have := Nat.odd_iff.mp ho; exact ⟨⟨h1, by omega⟩, ho⟩
      rw [hset, O_p_card (2 * n + 1) ⟨n, rfl⟩]; omega
    have heps_per : ∀ j v : ℕ, eps p n (2 * n * j + v) = eps p n v := by
      intro j v
      unfold eps
      rw [ite_eq_right hn1, ite_eq_right hn1]
      have hmod : ((2 * n * j + v) * c_n p n) % n = (v * c_n p n) % n := by
        rw [show (2 * n * j + v) * c_n p n = v * c_n p n + n * (2 * j * c_n p n) by ring]
        rw [Nat.add_mul_mod_self_left]
      rw [hmod]
    have heps_sum_V : ∑ v ∈ V_n, eps p n v = 1 := by
      have hbij : ∑ v ∈ V_n, eps p n v = ∑ k ∈ Finset.range n, eps p n (2 * k + 1) := by
        refine Finset.sum_bij (fun v _ => v / 2) ?_ ?_ ?_ ?_
        · intro v hv; simp only [V_n, Finset.mem_filter, Finset.mem_Ico] at hv
          have hv1 := Nat.odd_iff.mp hv.2; simp only [Finset.mem_range]; omega
        · intro v1 h1 v2 h2 heq
          simp only [V_n, Finset.mem_filter, Finset.mem_Ico] at h1 h2
          have := Nat.odd_iff.mp h1.2; have := Nat.odd_iff.mp h2.2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨2 * k + 1, ?_, by omega⟩
          simp only [V_n, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
        · intro v hv; simp only [V_n, Finset.mem_filter, Finset.mem_Ico] at hv
          have := Nat.odd_iff.mp hv.2; congr 1; omega
      rw [hbij]
      exact eps_period_sum p n hp hp_odd hn_Op hn1
    have hdiff_trunc : |∑ u ∈ O_p p, eps p n u / (u : ℝ) -
        ∑ j ∈ Finset.range J, ∑ v ∈ V_n, eps p n v / ((2 * n * j + v : ℕ) : ℝ)| ≤
        (n : ℝ) / p := by
      let S_all := (Finset.range J) ×ˢ V_n
      let S_lt := S_all.filter (fun q : ℕ × ℕ => 2 * n * q.1 + q.2 < p)
      let S_ge := S_all.filter (fun q : ℕ × ℕ => p ≤ 2 * n * q.1 + q.2)
      have hS_lt_eq : ∑ u ∈ O_p p, eps p n u / (u : ℝ) =
          ∑ q ∈ S_lt, eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun u _ => (u / (2 * n), u % (2 * n))) ?_ ?_ ?_ ?_
        · intro u hu; simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hu
          simp only [S_lt, S_all, V_n, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_Ico]
          have hdiv_lt : u / (2 * n) < J := by
            by_contra hge
            have : 2 * n * J ≤ 2 * n * (u / (2 * n)) := Nat.mul_le_mul_left (2 * n) (by omega)
            have : 2 * n * (u / (2 * n)) ≤ u := Nat.mul_div_le u (2 * n)
            omega
          have hmod_odd : Odd (u % (2 * n)) := by
            have hdiv := Nat.div_add_mod u (2 * n)
            have hu1 := Nat.odd_iff.mp hu.2
            have hmod2 : (2 * n * (u / (2 * n)) + u % (2 * n)) % 2 = u % (2 * n) % 2 := by
              rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right, zero_add, Nat.mod_mod]
            rw [hdiv] at hmod2
            exact Nat.odd_iff.mpr (by omega)
          have hmod_pos : 1 ≤ u % (2 * n) := by
            have := Nat.odd_iff.mp hmod_odd; omega
          have hmod_lt : u % (2 * n) < 2 * n := Nat.mod_lt u (by omega)
          have hrec : 2 * n * (u / (2 * n)) + u % (2 * n) = u := Nat.div_add_mod u (2 * n)
          refine ⟨⟨hdiv_lt, ⟨⟨hmod_pos, hmod_lt⟩, hmod_odd⟩⟩, ?_⟩
          rw [hrec]; exact hu.1.2
        · intro u1 _ u2 _ heq
          have h1 : 2 * n * (u1 / (2 * n)) + u1 % (2 * n) =
              2 * n * (u2 / (2 * n)) + u2 % (2 * n) :=
            congrArg (fun a => 2 * n * a.1 + a.2) heq
          rw [Nat.div_add_mod u1 (2 * n), Nat.div_add_mod u2 (2 * n)] at h1
          exact h1
        · intro q hq
          simp only [S_lt, S_all, V_n, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_Ico] at hq
          refine ⟨2 * n * q.1 + q.2, ?_, ?_⟩
          · simp only [O_p, Finset.mem_filter, Finset.mem_Ico]
            have hq2 := Nat.odd_iff.mp hq.1.2.2
            have hodd_sum : Odd (2 * n * q.1 + q.2) := by
              rw [Nat.odd_iff, Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right, zero_add, Nat.mod_mod]
              exact hq2
            exact ⟨⟨by omega, hq.2⟩, hodd_sum⟩
          · ext
            · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * n),
                Nat.div_eq_of_lt hq.1.2.1.2]; omega
            · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.1.2.1.2]
        · intro u _
          have hrec : 2 * n * (u / (2 * n)) + u % (2 * n) = u := Nat.div_add_mod u (2 * n)
          conv_lhs => rw [← hrec, heps_per]
      have hS_all_eq : ∑ j ∈ Finset.range J, ∑ v ∈ V_n,
          eps p n v / ((2 * n * j + v : ℕ) : ℝ) =
          ∑ q ∈ S_all, eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ) := by
        rw [Finset.sum_product]
      have hS_split : ∑ q ∈ S_all, eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ) =
          (∑ q ∈ S_lt, eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ)) +
            ∑ q ∈ S_ge, eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ) := by
        exact (Finset.sum_filter_add_sum_filter_not S_all
          (fun q : ℕ × ℕ => 2 * n * q.1 + q.2 < p) _).symm.trans (by
            congr 1; refine Finset.sum_congr (by ext q; simp [S_ge]) (fun _ _ => rfl))
      rw [hS_lt_eq, hS_all_eq, hS_split, sub_add_cancel_left, abs_neg]
      calc |∑ q ∈ S_ge, eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ)|
          ≤ ∑ q ∈ S_ge, |eps p n q.2 / ((2 * n * q.1 + q.2 : ℕ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ S_ge, (1 / (p : ℝ)) := by
            refine Finset.sum_le_sum (fun q hq => ?_)
            simp only [S_ge, S_all, V_n, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_Ico] at hq
            have heps : |eps p n q.2| = 1 := by unfold eps; split_ifs <;> norm_num
            rw [abs_div, heps, abs_of_nonneg (by positivity), one_div, ← one_div]
            have hle : (p : ℝ) ≤ ((2 * n * q.1 + q.2 : ℕ) : ℝ) := by exact_mod_cast hq.2
            exact one_div_le_one_div_of_le hp0 hle
        _ = (S_ge.card : ℝ) / p := by simp [Finset.sum_const, div_eq_mul_inv]
        _ ≤ (n : ℝ) / p := by
            apply div_le_div_of_nonneg_right _ hp0.le
            have hsub : S_ge ⊆ {J - 1} ×ˢ V_n := by
              intro q hq
              simp only [S_ge, S_all, V_n, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
                Finset.mem_Ico] at hq
              simp only [Finset.mem_product, Finset.mem_singleton, V_n, Finset.mem_filter,
                Finset.mem_Ico]
              refine ⟨?_, hq.1.2⟩
              by_contra hne
              have hlt : q.1 + 1 ≤ J - 1 := by omega
              have : 2 * n * q.1 + q.2 < 2 * n * (q.1 + 1) := by nlinarith [hq.1.2.1.2]
              have : 2 * n * (q.1 + 1) ≤ 2 * n * (J - 1) := Nat.mul_le_mul_left (2 * n) hlt
              omega
            have hcard : S_ge.card ≤ ({J - 1} ×ˢ V_n).card := Finset.card_le_card hsub
            rw [Finset.card_product, Finset.card_singleton, one_mul, hV_card] at hcard
            exact_mod_cast hcard
    have hmain_id : ∑ j ∈ Finset.range J, ∑ v ∈ V_n,
        eps p n v / ((2 * n * j + v : ℕ) : ℝ) =
        (1 / (2 * (n : ℝ))) * (∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k) -
          (1 / (2 * (n : ℝ))) *
            ∑ v ∈ V_n, eps p n v * rpsi0 ((v : ℝ) / (2 * n)) +
          (1 / (2 * (n : ℝ))) * ∑ v ∈ V_n, eps p n v *
            ∑' k : ℕ, ((v : ℝ) / (2 * n)) /
              (((k : ℝ) + J) * ((k : ℝ) + J + (v : ℝ) / (2 * n))) := by
      rw [Finset.sum_comm]
      have hinner_v : ∀ v ∈ V_n,
          ∑ j ∈ Finset.range J, eps p n v / ((2 * n * j + v : ℕ) : ℝ) =
            (1 / (2 * (n : ℝ))) * (eps p n v * (∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k)) -
            (1 / (2 * (n : ℝ))) * (eps p n v * rpsi0 ((v : ℝ) / (2 * n))) +
            (1 / (2 * (n : ℝ))) * (eps p n v * ∑' k : ℕ, ((v : ℝ) / (2 * n)) /
              (((k : ℝ) + J) * ((k : ℝ) + J + (v : ℝ) / (2 * n)))) := by
        intro v hv
        simp only [V_n, Finset.mem_filter, Finset.mem_Ico] at hv
        have hy0 : 0 < (v : ℝ) / (2 * n) := by
          have : (0 : ℝ) < v := by exact_mod_cast hv.1.1
          positivity
        have hy1 : (v : ℝ) / (2 * n) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hv.1.2.le
        have hshift := harmonic_shift_eq_rpsi0 ((v : ℝ) / (2 * n)) hy0 hy1 J hJ1
        have hfactor : ∑ j ∈ Finset.range J, eps p n v / ((2 * n * j + v : ℕ) : ℝ) =
            (1 / (2 * (n : ℝ))) * eps p n v *
              ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + (v : ℝ) / (2 * n)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          push_cast; field_simp [hn0.ne']
        rw [hfactor, hshift]; ring
      rw [Finset.sum_congr rfl hinner_v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, heps_sum_V,
        one_mul]
    have hH_ge : Real.log p - Real.log (2 * (n : ℝ)) ≤ ∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k := by
      by_cases hJ2 : 2 ≤ J
      · have h1 := harmonic_ge_log (J - 1) (by omega)
        rw [show J - 1 + 1 = J by omega] at h1
        have h2 : Real.log p - Real.log (2 * (n : ℝ)) ≤ Real.log (J : ℝ) := by
          rw [← Real.log_div hp0.ne' (by positivity)]
          apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          exact_mod_cast (by linarith [hp_le_2nJ] : p ≤ J * (2 * n))
        exact h2.trans h1
      · have hJ_eq : J = 1 := by omega
        rw [hJ_eq, show Finset.Ico 1 1 = ∅ by rfl, Finset.sum_empty]
        have hp_lt : (p : ℝ) ≤ 2 * n := by
          have : p ≤ 2 * n := by rw [hJ_eq, mul_one] at hp_le_2nJ; exact hp_le_2nJ
          exact_mod_cast this
        have := Real.log_le_log hp0 hp_lt
        linarith
    have htail_abs : |(1 / (2 * (n : ℝ))) * ∑ v ∈ V_n, eps p n v *
        ∑' k : ℕ, ((v : ℝ) / (2 * n)) /
          (((k : ℝ) + J) * ((k : ℝ) + J + (v : ℝ) / (2 * n)))| ≤
        2 * (n : ℝ) / p := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (2 * (n : ℝ))) * |∑ v ∈ V_n, eps p n v *
            ∑' k : ℕ, ((v : ℝ) / (2 * n)) /
              (((k : ℝ) + J) * ((k : ℝ) + J + (v : ℝ) / (2 * n)))|
          ≤ (1 / (2 * (n : ℝ))) * ∑ v ∈ V_n, |eps p n v *
              ∑' k : ℕ, ((v : ℝ) / (2 * n)) /
                (((k : ℝ) + J) * ((k : ℝ) + J + (v : ℝ) / (2 * n)))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (2 * (n : ℝ))) * ∑ _v ∈ V_n, (2 / (J : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum (fun v hv => ?_)
            simp only [V_n, Finset.mem_filter, Finset.mem_Ico] at hv
            have hy0 : 0 < (v : ℝ) / (2 * n) := by
              have : (0 : ℝ) < v := by exact_mod_cast hv.1.1
              positivity
            have hy1 : (v : ℝ) / (2 * n) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast hv.1.2.le
            have hb := rpsi0_tail_bound ((v : ℝ) / (2 * n)) hy0 hy1 J hJ1
            have heps : |eps p n v| = 1 := by unfold eps; split_ifs <;> norm_num
            rw [abs_mul, heps, one_mul, abs_of_nonneg hb.1]
            exact hb.2
        _ = (1 / (2 * (n : ℝ))) * ((n : ℝ) * (2 / (J : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hV_card]
        _ = 1 / (J : ℝ) := by field_simp [hn0.ne']
        _ ≤ 2 * (n : ℝ) / p := by
            rw [div_le_div_iff₀ (by positivity) hp0]
            exact_mod_cast (by linarith [hp_le_2nJ] : 1 * p ≤ 2 * n * J)
    have h1 := (abs_le.mp hdiff_trunc).1
    have h2 := (abs_le.mp htail_abs).1
    rw [hmain_id] at h1
    have h3 : (1 / (2 * (n : ℝ))) * (Real.log p - Real.log (2 * (n : ℝ))) ≤
        (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.Ico 1 J, (1 : ℝ) / k :=
      mul_le_mul_of_nonneg_left hH_ge (by positivity)
    have h_inner_ge : (1 / (2 * (n : ℝ))) * (Real.log p - Real.log (2 * (n : ℝ))) -
        (1 / (2 * (n : ℝ))) * ∑ v ∈ V_n, eps p n v * rpsi0 ((v : ℝ) / (2 * n)) -
        ((n : ℝ) / p + 2 * (n : ℝ) / p) ≤
        ∑ u ∈ O_p p, eps p n u / (u : ℝ) := by linarith
    have h_mul_n := mul_le_mul_of_nonneg_left h_inner_ge (by positivity : 0 ≤ 1 / (n : ℝ))
    have heq1 : (1 / (n : ℝ)) * ((1 / (2 * (n : ℝ))) * (Real.log p - Real.log (2 * (n : ℝ))) -
        (1 / (2 * (n : ℝ))) * ∑ v ∈ V_n, eps p n v * rpsi0 ((v : ℝ) / (2 * n)) -
        ((n : ℝ) / p + 2 * (n : ℝ) / p)) =
        (1 / (2 * (n : ℝ) ^ 2)) * Real.log p - Real.log (2 * (n : ℝ)) / (2 * (n : ℝ) ^ 2) -
        (1 / (2 * (n : ℝ) ^ 2)) * ∑ v ∈ V_n, eps p n v * rpsi0 ((v : ℝ) / (2 * n)) -
        (1 / (p : ℝ) + 2 / (p : ℝ)) := by
      field_simp [hn0.ne', hp0.ne']
    linarith [h_mul_n, heq1]
  have hsum_ge3 := Finset.sum_le_sum h_n_ge3
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_ge3
  have hsum_log : ∑ n ∈ (O_p p).erase 1, (1 / (2 * (n : ℝ) ^ 2)) * Real.log p ≥
      ((Real.pi ^ 2 / 16 - 1 / 2) * Real.log p - 1 / 2) := by
    rw [← Finset.sum_mul]
    have hsq := sum_inv_sq_odd_ge3_ge p hp_odd hp3
    have hhalf : (1 / 2 : ℝ) * (Real.pi ^ 2 / 8 - 1 - 1 / ((p - 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ (O_p p).erase 1, 1 / (2 * (n : ℝ) ^ 2) := by
      rw [show ∑ n ∈ (O_p p).erase 1, 1 / (2 * (n : ℝ) ^ 2) =
        (1 / 2) * ∑ n ∈ (O_p p).erase 1, 1 / ((n : ℝ) ^ 2) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)]
      linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hmul := mul_le_mul_of_nonneg_right hhalf hlog0
    have hlog_div : Real.log p / ((p - 1 : ℕ) : ℝ) ≤ 1 := by
      have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
      rw [div_le_one hp1_pos, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      exact Real.log_le_sub_one_of_pos hp0
    have heq : (1 / 2 : ℝ) * (Real.pi ^ 2 / 8 - 1 - 1 / ((p - 1 : ℕ) : ℝ)) * Real.log p =
        (Real.pi ^ 2 / 16 - 1 / 2) * Real.log p - (1 / 2) * (Real.log p / ((p - 1 : ℕ) : ℝ)) := by
      ring
    linarith [hmul, heq]
  have hsum_log2n : ∑ n ∈ (O_p p).erase 1, Real.log (2 * (n : ℝ)) / (2 * (n : ℝ) ^ 2) ≤ 12 := by
    calc ∑ n ∈ (O_p p).erase 1, Real.log (2 * (n : ℝ)) / (2 * (n : ℝ) ^ 2)
        ≤ ∑ n ∈ (O_p p).erase 1, 12 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn_mem := (Finset.mem_erase.mp hn).2
          simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at hn_mem
          have h1 := log_two_mul_div_sq_le n hn_mem.1.1
          rw [show Real.log (2 * (n : ℝ)) / (2 * (n : ℝ) ^ 2) =
            (1 / 2) * (Real.log (2 * (n : ℝ)) / (n : ℝ) ^ 2) by ring]
          linarith
      _ ≤ ∑ n ∈ Finset.Ico 1 p, 12 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
          · intro n hn; have := (Finset.mem_erase.mp hn).2
            simp only [O_p, Finset.mem_filter, Finset.mem_Ico] at this
            exact Finset.mem_Ico.mpr this.1
          · rw [Finset.mem_Ico] at hn
            apply mul_nonneg (by norm_num)
            rw [sub_nonneg]
            apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn.1))
            exact Real.sqrt_le_sqrt (by push_cast; linarith)
      _ = 12 * (1 / Real.sqrt (1 : ℕ) - 1 / Real.sqrt (p : ℕ)) := by
          rw [← Finset.mul_sum]
          congr 1
          have hshift : ∑ n ∈ Finset.Ico 1 p, (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) =
              ∑ k ∈ Finset.range (p - 1),
                (1 / Real.sqrt (k + 1 : ℕ) - 1 / Real.sqrt (k + 1 + 1 : ℕ)) := by
            refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
            · intro n1 h1 n2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn; rw [Finset.mem_Ico] at hn
              congr 2 <;> congr 2 <;> congr 1 <;> omega
          rw [hshift, Finset.sum_range_sub' (fun k => 1 / Real.sqrt (k + 1 : ℕ)) (p - 1)]
          simp only [zero_add, Nat.sub_add_cancel hp.one_lt.le]
      _ ≤ 12 := by
          have hsqrt1 : Real.sqrt (1 : ℕ) = 1 := by simp
          have hpos : 0 ≤ 1 / Real.sqrt (p : ℕ) := by positivity
          rw [hsqrt1, div_one]; linarith
  have hsum_err : ∑ _n ∈ (O_p p).erase 1, (1 / (p : ℝ) + 2 / (p : ℝ)) ≤ 3 / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((O_p p).erase 1).card ≤ (O_p p).card := Finset.card_erase_le
    have hle1 : (((O_p p).erase 1).card : ℝ) * (1 / (p : ℝ) + 2 / (p : ℝ)) ≤
        ((p - 1) / 2 : ℕ) * (3 / (p : ℝ)) := by
      rw [show (1 / (p : ℝ) + 2 / (p : ℝ)) = 3 / (p : ℝ) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard.trans (O_p_card p hp_odd).le
    have hle2 : (((p - 1) / 2 : ℕ) : ℝ) * (3 / (p : ℝ)) ≤ 3 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hp0 (by norm_num)]
      exact_mod_cast (by omega : (p - 1) / 2 * 3 * 2 ≤ 3 * p)
    exact hle1.trans hle2
  have hn1_ge := odd_harmonic_lower_bound p hp_odd hp3
  rw [hD_split]
  rw [show ∑ n ∈ (O_p p).erase 1,
      (1 / (2 * (n : ℝ) ^ 2)) * ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
        eps p n v * rpsi0 ((v : ℝ) / (2 * n)) = -(Phi_head p Z + Phi_mid p Z) by
    rw [hPhi_union, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)] at hsum_ge3
  linarith

end DigammaDecomposition

end Arxiv.«2501.03234».Reduction
