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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Small-Numerator Bound for the Theta Arithmetic Sum

*References:* Robert Renneson ([hexagon:2611.01493v1](https://hexagonmath.org/2611.01493)),
proving Conjecture 4.4 of Berndt–Bhat–Meyer–Xie–Zaharescu ([arXiv:2501.03234](https://arxiv.org/abs/2501.03234)).
Self-contained formalization of Section 8 of Renneson: elementary bilinear prime-box bound,
prime selection, Bonferroni sieve, smoothed half-interval indicator, and the
explicit bound on `T_small`.
-/

@[expose] public section

namespace Arxiv.«2501.03234».SmallNum

section SmallNum


open scoped BigOperators

/-- Sign function `λ_p(a)` on `ZMod p`. -/
def lam (p : ℕ) (a : ZMod p) : ℝ := if a.val % 2 = 0 then 1 else -1

/-- Modular inverse parameter `c_n = [-p⁻¹]_n`. -/
def c_n (p n : ℕ) : ℕ := (-(p : ZMod n)⁻¹).val

/-- Sign `ε_n(v)` for `n, v`. -/
def eps (p n v : ℕ) : ℝ :=
  if n = 1 then 1 else if (v * c_n p n) % n % 2 = 0 then 1 else -1

/-- Small-numerator pole contribution `T_small(p, Z, B)` summed up to `p - 1`. -/
noncomputable def T_small (p Z B : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd,
    (1 / (n : ℝ)) * ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v / (v : ℝ)

/-- Additive character `e_p(t) = exp(2πi t.val / p)` on `ZMod p`. -/
noncomputable def ep (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℝ) / p)

lemma ep_norm (p : ℕ) (t : ZMod p) : ‖ep p t‖ = 1 := by
  unfold ep
  have h : (2 * Real.pi * Complex.I * (t.val : ℝ) / p) =
      ((2 * Real.pi * (t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ep_zero (p : ℕ) : ep p 0 = 1 := by
  simp [ep]

lemma ep_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    ep p (a + b) = ep p a * ep p b := by
  unfold ep
  rw [← Complex.exp_add]
  have hmod : ((a + b).val : ℤ) ≡ (a.val : ℤ) + (b.val : ℤ) [ZMOD p] := by
    rw [ZMod.val_add]
    push_cast
    exact Int.mod_modEq _ _
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  have hdiff : (((a + b).val : ℂ) - ((a.val : ℂ) + (b.val : ℂ))) = (k : ℂ) * p := by
    have := congrArg (Int.cast (R := ℂ)) hk
    push_cast at this ⊢
    linear_combination this
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have harg : 2 * Real.pi * Complex.I * ((a + b).val : ℂ) / p =
      (2 * Real.pi * Complex.I * (a.val : ℂ) / p +
        2 * Real.pi * Complex.I * (b.val : ℂ) / p) + k * (2 * Real.pi * Complex.I) := by
    have h1 : 2 * Real.pi * Complex.I * ((a + b).val : ℂ) / p -
        (2 * Real.pi * Complex.I * (a.val : ℂ) / p +
          2 * Real.pi * Complex.I * (b.val : ℂ) / p) =
        2 * Real.pi * Complex.I *
          (((a + b).val : ℂ) - ((a.val : ℂ) + (b.val : ℂ))) / p := by
      ring
    have h2 : 2 * Real.pi * Complex.I *
          (((a + b).val : ℂ) - ((a.val : ℂ) + (b.val : ℂ))) / p =
        k * (2 * Real.pi * Complex.I) := by
      rw [hdiff]; field_simp
    linear_combination h1 + h2
  push_cast at harg ⊢
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma ep_neg (p : ℕ) [NeZero p] (a : ZMod p) :
    ep p (-a) = star (ep p a) := by
  have h1 : ep p (-a) * ep p a = 1 := by
    rw [← ep_add, neg_add_cancel, ep_zero]
  have h2 : star (ep p a) * ep p a = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ep_norm]
    norm_num
  exact mul_right_cancel₀ (fun h => by simpa [h] using ep_norm p a) (h1.trans h2.symm)

lemma ep_ne_one (p : ℕ) [NeZero p] {u : ZMod p} (hu : u ≠ 0) :
    ep p u ≠ 1 := by
  intro heq
  unfold ep at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hu0 : 0 < u.val := ZMod.val_pos.mpr hu
  have hup : u.val < p := ZMod.val_lt u
  have hreal : (u.val : ℝ) / p = k := by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (((u.val : ℝ) / p : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * Complex.I * (((u.val : ℝ) / p : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * (u.val : ℝ) / p := by push_cast; ring
        _ = k * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    exact Complex.ofReal_inj.mp (by simpa using h2)
  have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hreal]; positivity
  have h1 : (k : ℝ) < 1 := by
    rw [← hreal, div_lt_one (Nat.cast_pos.mpr (NeZero.pos p))]
    exact Nat.cast_lt.mpr hup
  have hk0 : (0 : ℤ) < k := Int.cast_pos.mp h0
  have hk1 : k < 1 := Int.cast_lt.mp (by simpa using h1)
  omega

lemma sum_ep_mul_eq (p : ℕ) [NeZero p] (u : ZMod p) :
    ∑ w : ZMod p, ep p (u * w) = if u = 0 then (p : ℂ) else 0 := by
  split_ifs with hu
  · subst hu
    simp [ep_zero, Finset.card_univ, ZMod.card]
  · have hmul : ep p u * ∑ w : ZMod p, ep p (u * w) = ∑ w : ZMod p, ep p (u * w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.addLeft 1) (fun _ => by simp) (fun w _ => ?_)
      rw [← ep_add]
      congr 1
      simp [Equiv.coe_addLeft, mul_add]
    have hdiff : (ep p u - 1) * ∑ w : ZMod p, ep p (u * w) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (ep_ne_one p hu))

/-- Uniqueness of `k`-tuple reciprocal sums modulo `p` when `2k X^(2k-1) < p` and `a > k`. -/
lemma tuple_recip_sum_unique {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {X : ℝ} (hX : 0 < X) {A : Finset ℕ}
    (hA : ∀ a ∈ A, a.Prime ∧ a < p ∧ k < a ∧ (a : ℝ) ≤ X)
    (hXp : 2 * (k : ℝ) * X ^ (2 * k - 1) < p)
    {f g : Fin k → ℕ} (hf : ∀ i, f i ∈ A) (hg : ∀ i, g i ∈ A)
    (hsum : ∑ i : Fin k, (f i : ZMod p)⁻¹ = ∑ i : Fin k, (g i : ZMod p)⁻¹) :
    Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
  have : Fact p.Prime := ⟨hp⟩
  let M : ℕ := (∏ i : Fin k, f i) * (∏ i : Fin k, g i)
  have hM_pos : 0 < M := mul_pos
    (Finset.prod_pos fun i _ => (hA _ (hf i)).1.pos)
    (Finset.prod_pos fun i _ => (hA _ (hg i)).1.pos)
  have hf_dvd : ∀ i, f i ∣ M := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _
  have hg_dvd : ∀ i, g i ∣ M := fun i =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem g (Finset.mem_univ i)) _
  let Nf : ℕ := ∑ i : Fin k, M / f i
  let Ng : ℕ := ∑ i : Fin k, M / g i
  have hNf_mod : (Nf : ZMod p) = (M : ZMod p) * ∑ i : Fin k, (f i : ZMod p)⁻¹ := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfi_pos := (hA _ (hf i)).1.pos
    have hfi_lt := (hA _ (hf i)).2.1
    have hfi_ne : (f i : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hfi_pos h0) (not_le_of_gt hfi_lt)
    apply mul_right_cancel₀ hfi_ne
    calc ((M / f i : ℕ) : ZMod p) * (f i : ZMod p)
        = ((M / f i * f i : ℕ) : ZMod p) := by push_cast; rfl
      _ = (M : ZMod p) := by rw [Nat.div_mul_cancel (hf_dvd i)]
      _ = (M : ZMod p) * ((f i : ZMod p)⁻¹ * (f i : ZMod p)) := by
          rw [inv_mul_cancel₀ hfi_ne, mul_one]
      _ = (M : ZMod p) * (f i : ZMod p)⁻¹ * (f i : ZMod p) := by ring
  have hNg_mod : (Ng : ZMod p) = (M : ZMod p) * ∑ i : Fin k, (g i : ZMod p)⁻¹ := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgi_pos := (hA _ (hg i)).1.pos
    have hgi_lt := (hA _ (hg i)).2.1
    have hgi_ne : (g i : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hgi_pos h0) (not_le_of_gt hgi_lt)
    apply mul_right_cancel₀ hgi_ne
    calc ((M / g i : ℕ) : ZMod p) * (g i : ZMod p)
        = ((M / g i * g i : ℕ) : ZMod p) := by push_cast; rfl
      _ = (M : ZMod p) := by rw [Nat.div_mul_cancel (hg_dvd i)]
      _ = (M : ZMod p) * ((g i : ZMod p)⁻¹ * (g i : ZMod p)) := by
          rw [inv_mul_cancel₀ hgi_ne, mul_one]
      _ = (M : ZMod p) * (g i : ZMod p)⁻¹ * (g i : ZMod p) := by ring
  have hN_mod : (Nf : ZMod p) = (Ng : ZMod p) := by
    rw [hNf_mod, hNg_mod, hsum]
  have hNf_bound : (Nf : ℝ) ≤ (k : ℝ) * X ^ (2 * k - 1) := by
    have hterm : ∀ i : Fin k, ((M / f i : ℕ) : ℝ) ≤ X ^ (2 * k - 1) := by
      intro i
      have hdiv : M / f i = (∏ j ∈ Finset.univ.erase i, f j) * (∏ j : Fin k, g j) := by
        have hprod : ∏ j : Fin k, f j = f i * ∏ j ∈ Finset.univ.erase i, f j :=
          (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
        rw [show M = f i * ((∏ j ∈ Finset.univ.erase i, f j) * ∏ j : Fin k, g j) by
          dsimp [M]; rw [hprod]; ring]
        exact Nat.mul_div_right _ (hA _ (hf i)).1.pos
      rw [hdiv]
      push_cast
      have h1 : (∏ j ∈ Finset.univ.erase i, (f j : ℝ)) ≤ X ^ (k - 1) := by
        calc ∏ j ∈ Finset.univ.erase i, (f j : ℝ)
            ≤ ∏ _j ∈ Finset.univ.erase i, X := Finset.prod_le_prod₀
              (fun j _ => Nat.cast_nonneg _) (fun j _ => (hA _ (hf j)).2.2.2)
          _ = X ^ (Finset.univ.erase i : Finset (Fin k)).card := Finset.prod_const X
          _ = X ^ (k - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have h2 : (∏ j : Fin k, (g j : ℝ)) ≤ X ^ k := by
        calc ∏ j : Fin k, (g j : ℝ)
            ≤ ∏ _j : Fin k, X := Finset.prod_le_prod₀
              (fun j _ => Nat.cast_nonneg _) (fun j _ => (hA _ (hg j)).2.2.2)
          _ = X ^ k := by rw [Finset.prod_const, Finset.card_fin]
      calc (∏ j ∈ Finset.univ.erase i, (f j : ℝ)) * (∏ j : Fin k, (g j : ℝ))
          ≤ X ^ (k - 1) * X ^ k := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = X ^ (k - 1 + k) := (pow_add X (k - 1) k).symm
        _ = X ^ (2 * k - 1) := by congr 1; omega
    calc (Nf : ℝ) = ∑ i : Fin k, ((M / f i : ℕ) : ℝ) := by dsimp [Nf]; push_cast; rfl
      _ ≤ ∑ _i : Fin k, X ^ (2 * k - 1) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (k : ℝ) * X ^ (2 * k - 1) := by simp
  have hNg_bound : (Ng : ℝ) ≤ (k : ℝ) * X ^ (2 * k - 1) := by
    have hterm : ∀ i : Fin k, ((M / g i : ℕ) : ℝ) ≤ X ^ (2 * k - 1) := by
      intro i
      have hdiv : M / g i = (∏ j : Fin k, f j) * (∏ j ∈ Finset.univ.erase i, g j) := by
        have hprod : ∏ j : Fin k, g j = g i * ∏ j ∈ Finset.univ.erase i, g j :=
          (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)).symm
        rw [show M = g i * ((∏ j : Fin k, f j) * ∏ j ∈ Finset.univ.erase i, g j) by
          dsimp [M]; rw [hprod]; ring]
        exact Nat.mul_div_right _ (hA _ (hg i)).1.pos
      rw [hdiv]
      push_cast
      have h1 : (∏ j : Fin k, (f j : ℝ)) ≤ X ^ k := by
        calc ∏ j : Fin k, (f j : ℝ)
            ≤ ∏ _j : Fin k, X := Finset.prod_le_prod₀
              (fun j _ => Nat.cast_nonneg _) (fun j _ => (hA _ (hf j)).2.2.2)
          _ = X ^ k := by rw [Finset.prod_const, Finset.card_fin]
      have h2 : (∏ j ∈ Finset.univ.erase i, (g j : ℝ)) ≤ X ^ (k - 1) := by
        calc ∏ j ∈ Finset.univ.erase i, (g j : ℝ)
            ≤ ∏ _j ∈ Finset.univ.erase i, X := Finset.prod_le_prod₀
              (fun j _ => Nat.cast_nonneg _) (fun j _ => (hA _ (hg j)).2.2.2)
          _ = X ^ (Finset.univ.erase i : Finset (Fin k)).card := Finset.prod_const X
          _ = X ^ (k - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      calc (∏ j : Fin k, (f j : ℝ)) * (∏ j ∈ Finset.univ.erase i, (g j : ℝ))
          ≤ X ^ k * X ^ (k - 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = X ^ (k + (k - 1)) := (pow_add X k (k - 1)).symm
        _ = X ^ (2 * k - 1) := by congr 1; omega
    calc (Ng : ℝ) = ∑ i : Fin k, ((M / g i : ℕ) : ℝ) := by dsimp [Ng]; push_cast; rfl
      _ ≤ ∑ _i : Fin k, X ^ (2 * k - 1) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (k : ℝ) * X ^ (2 * k - 1) := by simp
  have hNf_lt : Nf < p := by
    rw [← @Nat.cast_lt ℝ]
    have hkx : (k : ℝ) * X ^ (2 * k - 1) < p := by
      have : 0 ≤ (k : ℝ) * X ^ (2 * k - 1) := by positivity
      linarith
    linarith
  have hNg_lt : Ng < p := by
    rw [← @Nat.cast_lt ℝ]
    have hkx : (k : ℝ) * X ^ (2 * k - 1) < p := by
      have : 0 ≤ (k : ℝ) * X ^ (2 * k - 1) := by positivity
      linarith
    linarith
  have hN_eq : Nf = Ng := by
    have hval := congrArg ZMod.val hN_mod
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hNf_lt,
      Nat.mod_eq_of_lt hNg_lt] at hval
  have hQ_eq : ∑ i : Fin k, (1 : ℚ) / f i = ∑ i : Fin k, (1 : ℚ) / g i := by
    have h1 : (M : ℚ) * ∑ i : Fin k, (1 : ℚ) / f i = (Nf : ℚ) := by
      rw [Finset.mul_sum]
      push_cast [Nf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one_div, div_eq_iff (Nat.cast_ne_zero.mpr (hA _ (hf i)).1.pos.ne'), eq_comm]
      exact_mod_cast Nat.div_mul_cancel (hf_dvd i)
    have h2 : (M : ℚ) * ∑ i : Fin k, (1 : ℚ) / g i = (Ng : ℚ) := by
      rw [Finset.mul_sum]
      push_cast [Ng]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one_div, div_eq_iff (Nat.cast_ne_zero.mpr (hA _ (hg i)).1.pos.ne'), eq_comm]
      exact_mod_cast Nat.div_mul_cancel (hg_dvd i)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne')
    rw [h1, h2, hN_eq]
  let U : Finset ℕ := Finset.univ.image f ∪ Finset.univ.image g
  let P : ℕ := ∏ r ∈ U, r
  have hU_mem : ∀ r ∈ U, r ∈ A := by
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr <;>
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    · exact hf i
    · exact hg i
  have hf_U : ∀ i, f i ∈ U := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hg_U : ∀ i, g i ∈ U := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
  have hP_sum : ∑ i : Fin k, P / f i = ∑ i : Fin k, P / g i := by
    rw [← @Nat.cast_inj ℚ]
    push_cast
    have h1 : ∑ i : Fin k, ((P / f i : ℕ) : ℚ) =
        (P : ℚ) * ∑ i : Fin k, (1 : ℚ) / f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one_div, eq_comm, div_eq_iff (Nat.cast_ne_zero.mpr (hA _ (hf i)).1.pos.ne')]
      exact_mod_cast (Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (hf_U i))).symm
    have h2 : ∑ i : Fin k, ((P / g i : ℕ) : ℚ) =
        (P : ℚ) * ∑ i : Fin k, (1 : ℚ) / g i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one_div, eq_comm, div_eq_iff (Nat.cast_ne_zero.mpr (hA _ (hg i)).1.pos.ne')]
      exact_mod_cast (Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (hg_U i))).symm
    rw [h1, h2, hQ_eq]
  ext q
  by_cases hq : q ∈ U
  · have hqA := hA q (hU_mem q hq)
    have : Fact q.Prime := ⟨hqA.1⟩
    let P' : ℕ := ∏ r ∈ U.erase q, r
    have hP_eq : P = q * P' := (Finset.mul_prod_erase U id hq).symm
    have hmod_f : ((∑ i : Fin k, P / f i : ℕ) : ZMod q) =
        ((Finset.univ.filter (fun i : Fin k => f i = q)).card : ZMod q) * (P' : ZMod q) := by
      rw [Nat.cast_sum]
      have hterm : ∀ i : Fin k, ((P / f i : ℕ) : ZMod q) =
          if f i = q then (P' : ZMod q) else 0 := by
        intro i
        split_ifs with hi
        · rw [hi, hP_eq, Nat.mul_div_right _ hqA.1.pos]
        · have hdvd : q ∣ P / f i := by
            have hP_er : P / f i = q * ∏ r ∈ (U.erase (f i)).erase q, r := by
              have h1 : P = f i * ∏ r ∈ U.erase (f i), r :=
                (Finset.mul_prod_erase U id (hf_U i)).symm
              have hq_er : q ∈ U.erase (f i) := Finset.mem_erase.mpr ⟨Ne.symm hi, hq⟩
              have h2 : ∏ r ∈ U.erase (f i), r = q * ∏ r ∈ (U.erase (f i)).erase q, r :=
                (Finset.mul_prod_erase (U.erase (f i)) id hq_er).symm
              rw [h1, h2, Nat.mul_div_right _ (hA _ (hf i)).1.pos]
            exact ⟨_, hP_er⟩
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hmod_g : ((∑ i : Fin k, P / g i : ℕ) : ZMod q) =
        ((Finset.univ.filter (fun i : Fin k => g i = q)).card : ZMod q) * (P' : ZMod q) := by
      rw [Nat.cast_sum]
      have hterm : ∀ i : Fin k, ((P / g i : ℕ) : ZMod q) =
          if g i = q then (P' : ZMod q) else 0 := by
        intro i
        split_ifs with hi
        · rw [hi, hP_eq, Nat.mul_div_right _ hqA.1.pos]
        · have hdvd : q ∣ P / g i := by
            have hP_er : P / g i = q * ∏ r ∈ (U.erase (g i)).erase q, r := by
              have h1 : P = g i * ∏ r ∈ U.erase (g i), r :=
                (Finset.mul_prod_erase U id (hg_U i)).symm
              have hq_er : q ∈ U.erase (g i) := Finset.mem_erase.mpr ⟨Ne.symm hi, hq⟩
              have h2 : ∏ r ∈ U.erase (g i), r = q * ∏ r ∈ (U.erase (g i)).erase q, r :=
                (Finset.mul_prod_erase (U.erase (g i)) id hq_er).symm
              rw [h1, h2, Nat.mul_div_right _ (hA _ (hg i)).1.pos]
            exact ⟨_, hP_er⟩
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hP'_ne : (P' : ZMod q) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hcop : Nat.Coprime q P' := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_er := Finset.mem_erase.mp hr
        have hr_prime := (hA r (hU_mem r hr_er.2)).1
        exact (Nat.coprime_primes hqA.1 hr_prime).mpr (Ne.symm hr_er.1)
      have := Nat.dvd_gcd (dvd_refl q) h0
      rw [hcop.gcd_eq_one] at this
      exact hqA.1.ne_one (Nat.dvd_one.mp this)
    have hcnt_mod : ((Finset.univ.filter (fun i : Fin k => f i = q)).card : ZMod q) =
        ((Finset.univ.filter (fun i : Fin k => g i = q)).card : ZMod q) := by
      apply mul_right_cancel₀ hP'_ne
      rw [← hmod_f, ← hmod_g, hP_sum]
    have hcnt_f_lt : (Finset.univ.filter (fun i : Fin k => f i = q)).card < q :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hqA.2.2.1
    have hcnt_g_lt : (Finset.univ.filter (fun i : Fin k => g i = q)).card < q :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hqA.2.2.1
    have hcnt_eq : (Finset.univ.filter (fun i : Fin k => f i = q)).card =
        (Finset.univ.filter (fun i : Fin k => g i = q)).card := by
      have hval := congrArg ZMod.val hcnt_mod
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hcnt_f_lt,
        Nat.mod_eq_of_lt hcnt_g_lt] at hval
    have hcf : Multiset.count q (Multiset.map f Finset.univ.val) =
        (Finset.univ.filter (fun i : Fin k => f i = q)).card := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      simp only [Function.comp_def, eq_comm]
      rfl
    have hcg : Multiset.count q (Multiset.map g Finset.univ.val) =
        (Finset.univ.filter (fun i : Fin k => g i = q)).card := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      simp only [Function.comp_def, eq_comm]
      rfl
    rw [hcf, hcg, hcnt_eq]
  · have hcf : Multiset.count q (Multiset.map f Finset.univ.val) = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨i, _, rfl⟩
      exact hq (hf_U i)
    have hcg : Multiset.count q (Multiset.map g Finset.univ.val) = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨i, _, rfl⟩
      exact hq (hg_U i)
    rw [hcf, hcg]

lemma card_le_of_dyadic {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) {A : Finset ℕ}
    (hA : ∀ a ∈ A, k < a ∧ X / 2 < (a : ℝ) ∧ (a : ℝ) ≤ X) :
    (A.card : ℝ) ≤ X := by
  by_cases hX2 : X < 2
  · have hA_empty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have ha_prop := hA a ha
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
      linarith
    simp [hA_empty, hX.le]
  · push Not at hX2
    have hsub : A ⊆ Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊ := by
      intro a ha
      have ha_prop := hA a ha
      rw [Finset.mem_Ioc]
      refine ⟨?_, Nat.le_floor ha_prop.2.2⟩
      exact Nat.floor_lt (by linarith) |>.mpr ha_prop.2.1
    have hcard : A.card ≤ ⌊X⌋₊ - ⌊X / 2⌋₊ :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc])
    have hle : ((⌊X⌋₊ - ⌊X / 2⌋₊ : ℕ) : ℝ) ≤ X := by
      have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX.le
      have h2 : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (X / 2)
        linarith
      by_cases hle2 : ⌊X / 2⌋₊ ≤ ⌊X⌋₊
      · rw [Nat.cast_sub hle2]; linarith
      · push Not at hle2
        rw [Nat.sub_eq_zero_of_le hle2.le, Nat.cast_zero]
        exact hX.le
    exact (Nat.cast_le.mpr hcard).trans hle

lemma sum_pow_le_card_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ s, f i) ^ k ≤ (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, f i ^ k := by
  by_cases hs : s.Nonempty
  · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hconv := (convexOn_pow k).map_sum_le (t := s)
      (w := fun _ => (1 : ℝ) / s.card) (p := f)
      (fun _ _ => by positivity) (by simp [hcard_pos.ne'])
      (fun i hi => Set.mem_Ici.mpr (hf i hi))
    simp only [smul_eq_mul, ← Finset.mul_sum, one_div] at hconv
    rw [mul_comm ((s.card : ℝ)⁻¹), ← div_eq_mul_inv, div_pow, mul_comm ((s.card : ℝ)⁻¹),
      ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hcard_pos k) hcard_pos] at hconv
    have hmul : (∑ i ∈ s, f i) ^ k * (s.card : ℝ) ≤
        (∑ i ∈ s, f i ^ k) * (s.card : ℝ) ^ k := hconv
    have hpow : (s.card : ℝ) ^ k = (s.card : ℝ) ^ (k - 1) * (s.card : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow, ← mul_assoc] at hmul
    exact (mul_le_mul_iff_left₀ hcard_pos).mp hmul |>.trans (le_of_eq (mul_comm _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [zero_pow (by omega : k ≠ 0)]

lemma count_recip_sq_le {p k : ℕ} [NeZero p] (hp : p.Prime) (hk : 1 ≤ k)
    {X : ℝ} (hX : 0 < X) {A : Finset ℕ}
    (hA : ∀ a ∈ A, a.Prime ∧ a < p ∧ k < a ∧ (a : ℝ) ≤ X)
    (hXp : 2 * (k : ℝ) * X ^ (2 * k - 1) < p) :
    let F := fun w : ZMod p =>
      (Fintype.piFinset fun _ : Fin k => A).filter
        (fun f => ∑ i : Fin k, (f i : ZMod p)⁻¹ = w)
    ∑ w : ZMod p, ((F w).card : ℝ) ^ 2 ≤ (k.factorial : ℝ) * (A.card : ℝ) ^ k := by
  intro F
  have hle_fac : ∀ w : ZMod p, (F w).card ≤ k.factorial := by
    intro w
    by_cases hne : (F w).Nonempty
    · obtain ⟨f, hf⟩ := hne
      have hf_mem := (Finset.mem_filter.mp hf).1
      have hf_sum := (Finset.mem_filter.mp hf).2
      have hfA : ∀ i, f i ∈ A := fun i => (Fintype.mem_piFinset.mp hf_mem i)
      have hsub : F w ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin k) => f ∘ σ) := by
        intro g hg
        have hg_mem := (Finset.mem_filter.mp hg).1
        have hg_sum := (Finset.mem_filter.mp hg).2
        have hgA : ∀ i, g i ∈ A := fun i => (Fintype.mem_piFinset.mp hg_mem i)
        have hms := tuple_recip_sum_unique hp hk hX
          (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1, (hA a ha).2.2.1, (hA a ha).2.2.2⟩)
          hXp hgA hfA (hg_sum.trans hf_sum.symm)
        have hcnt : ∀ x : ℕ, Fintype.card {i : Fin k // g i = x} =
            Fintype.card {i : Fin k // f i = x} := by
          intro x
          have h1 := congrArg (Multiset.count x) hms
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map] at h1
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map] at h1
          simp only [Fintype.card_subtype, Function.comp_def, eq_comm] at h1 ⊢
          exact h1
        let e : (x : ℕ) → {i : Fin k // g i = x} ≃ {i : Fin k // f i = x} :=
          fun x => Fintype.equivOfCardEq (hcnt x)
        let σ : Equiv.Perm (Fin k) :=
          (Equiv.sigmaFiberEquiv g).symm.trans
            ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
        rw [Finset.mem_image]
        refine ⟨σ, Finset.mem_univ _, ?_⟩
        ext i
        simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
        have hgi : (Equiv.sigmaFiberEquiv g).symm i = ⟨g i, ⟨i, rfl⟩⟩ := rfl
        rw [hgi]
        exact ((e (g i)) ⟨i, rfl⟩).2
      calc (F w).card
          ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin k) => f ∘ σ)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
        _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum_F : ∑ w : ZMod p, ((F w).card : ℝ) = (A.card : ℝ) ^ k := by
    have hdisj : (Finset.univ : Finset (ZMod p)).biUnion F =
        Fintype.piFinset fun _ : Fin k => A := by
      ext f
      simp [F, Finset.mem_biUnion, Finset.mem_filter]
    have hcard : ∑ w : ZMod p, (F w).card = (Fintype.piFinset fun _ : Fin k => A).card := by
      rw [← hdisj, Finset.card_biUnion]
      intro w₁ _ w₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      exact hne (h1.symm.trans h2)
    rw [← Nat.cast_sum, hcard, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
      Nat.cast_pow]
  calc ∑ w : ZMod p, ((F w).card : ℝ) ^ 2
      ≤ ∑ w : ZMod p, (k.factorial : ℝ) * ((F w).card : ℝ) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle_fac w)) (Nat.cast_nonneg _)
    _ = (k.factorial : ℝ) * ∑ w : ZMod p, ((F w).card : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = (k.factorial : ℝ) * (A.card : ℝ) ^ k := by rw [hsum_F]

lemma sum_ep_orthog {p : ℕ} [NeZero p] (hp : p.Prime) (t : ZMod p) (ht : t ≠ 0)
    (b : ZMod p → ℂ) :
    ∑ w : ZMod p, ‖∑ u : ZMod p, b u * ep p (t * w * u)‖ ^ 2 =
      (p : ℝ) * ∑ u : ZMod p, ‖b u‖ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hre : ∀ w : ZMod p,
      ‖∑ u : ZMod p, b u * ep p (t * w * u)‖ ^ 2 =
        ((∑ u : ZMod p, b u * ep p (t * w * u)) *
          star (∑ u : ZMod p, b u * ep p (t * w * u))).re := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hre]
  have hre_sum :
      (∑ w : ZMod p,
        ((∑ u : ZMod p, b u * ep p (t * w * u)) *
          star (∑ u : ZMod p, b u * ep p (t * w * u))).re) =
      (∑ w : ZMod p,
        (∑ u : ZMod p, b u * ep p (t * w * u)) *
          star (∑ u : ZMod p, b u * ep p (t * w * u))).re :=
    (Complex.re_sum Finset.univ _).symm
  rw [hre_sum]
  have hC : ∑ w : ZMod p, (∑ u : ZMod p, b u * ep p (t * w * u)) *
        star (∑ u : ZMod p, b u * ep p (t * w * u)) =
      (p : ℂ) * ∑ u : ZMod p, b u * star (b u) := by
    simp only [star_sum, star_mul, ← ep_neg, Finset.sum_mul, Finset.mul_sum]
    have hswap : (∑ w : ZMod p, ∑ u₂ : ZMod p, ∑ u₁ : ZMod p,
        b u₁ * ep p (t * w * u₁) * (ep p (-(t * w * u₂)) * star (b u₂))) =
        ∑ u₁ : ZMod p, ∑ u₂ : ZMod p, b u₁ * star (b u₂) *
          ∑ w : ZMod p, ep p ((t * (u₁ - u₂)) * w) := by
      rw [Finset.sum_comm]
      calc ∑ u₂ : ZMod p, ∑ w : ZMod p, ∑ u₁ : ZMod p,
            b u₁ * ep p (t * w * u₁) * (ep p (-(t * w * u₂)) * star (b u₂))
          = ∑ u₂ : ZMod p, ∑ u₁ : ZMod p, ∑ w : ZMod p,
              b u₁ * star (b u₂) * ep p (t * (u₁ - u₂) * w) := by
            refine Finset.sum_congr rfl fun u₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun w _ => ?_
            have hmul : b u₁ * ep p (t * w * u₁) * (ep p (-(t * w * u₂)) * star (b u₂)) =
                b u₁ * star (b u₂) * (ep p (t * w * u₁) * ep p (-(t * w * u₂))) := by ring
            rw [hmul, ← ep_add]
            congr 2
            ring
        _ = ∑ u₁ : ZMod p, ∑ u₂ : ZMod p, b u₁ * star (b u₂) *
              ∑ w : ZMod p, ep p (t * (u₁ - u₂) * w) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
            rw [Finset.mul_sum]
    rw [hswap]
    have hinner : (∑ u₁ : ZMod p, ∑ u₂ : ZMod p, b u₁ * star (b u₂) *
          ∑ w : ZMod p, ep p (t * (u₁ - u₂) * w)) =
        ∑ u₁ : ZMod p, (p : ℂ) * (b u₁ * star (b u₁)) := by
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      have hif : ∀ u₂ : ZMod p,
          b u₁ * star (b u₂) * (∑ w : ZMod p, ep p (t * (u₁ - u₂) * w)) =
            if u₂ = u₁ then (p : ℂ) * (b u₁ * star (b u₁)) else 0 := by
        intro u₂
        rw [sum_ep_mul_eq]
        by_cases hu : u₂ = u₁
        · subst hu; simp [mul_comm]
        · have hne0 : t * (u₁ - u₂) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm hu))
          simp [hu, hne0]
      simp_rw [hif, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hinner
  rw [hC]
  have hre2 : ∀ u : ZMod p, (b u * star (b u)).re = ‖b u‖ ^ 2 := by
    intro u
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [hre2]

lemma norm_sum_pow_sum_recip_sq {p k : ℕ} [NeZero p] (hp : p.Prime) (_hk : 1 ≤ k)
    {X : ℝ} (_hX : 0 < X) {A : Finset ℕ}
    (_hA : ∀ a ∈ A, a.Prime ∧ a < p ∧ k < a ∧ (a : ℝ) ≤ X)
    (_hXp : 2 * (k : ℝ) * X ^ (2 * k - 1) < p)
    (β : ℕ → ℂ) (hβ : ∀ a ∈ A, ‖β a‖ ≤ 1) (t : ZMod p) (ht : t ≠ 0) :
    let F := fun u : ZMod p =>
      (Fintype.piFinset fun _ : Fin k => A).filter
        (fun f => ∑ i : Fin k, (f i : ZMod p)⁻¹ = u)
    ∑ w : ZMod p, ‖∑ a ∈ A, β a * ep p (t * w * (a : ZMod p)⁻¹)‖ ^ (2 * k) ≤
      (p : ℝ) * ∑ u : ZMod p, ((F u).card : ℝ) ^ 2 := by
  intro F
  have : Fact p.Prime := ⟨hp⟩
  have hNe : NeZero p := ⟨hp.ne_zero⟩
  let b : ZMod p → ℂ := fun u => ∑ f ∈ F u, ∏ i : Fin k, β (f i)
  have hb_norm : ∀ u : ZMod p, ‖b u‖ ≤ ((F u).card : ℝ) := by
    intro u
    calc ‖b u‖
        ≤ ∑ f ∈ F u, ‖∏ i : Fin k, β (f i)‖ := norm_sum_le _ _
      _ = ∑ f ∈ F u, ∏ i : Fin k, ‖β (f i)‖ := by simp only [norm_prod]
      _ ≤ ∑ _f ∈ F u, (1 : ℝ) := by
          refine Finset.sum_le_sum fun f hf => Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
            (fun i _ => hβ _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 i))
      _ = ((F u).card : ℝ) := by simp
  have hpow : ∀ w : ZMod p,
      (∑ a ∈ A, β a * ep p (t * w * (a : ZMod p)⁻¹)) ^ k =
        ∑ u : ZMod p, b u * ep p (t * w * u) := by
    intro w
    rw [Finset.sum_pow']
    have hdisj : (Finset.univ : Finset (ZMod p)).biUnion F =
        Fintype.piFinset fun _ : Fin k => A := by
      ext f
      simp [F, Finset.mem_biUnion, Finset.mem_filter]
    rw [← hdisj, Finset.sum_biUnion]
    · simp only [b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun f hf => ?_
      have hfu := (Finset.mem_filter.mp hf).2
      rw [Finset.prod_mul_distrib]
      congr 1
      have hep_prod : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod p),
          ∏ i ∈ s, ep p (g i) = ep p (∑ i ∈ s, g i) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [ep_zero]
        | @insert i s his ih => rw [Finset.prod_insert his, Finset.sum_insert his, ep_add, ih]
      rw [hep_prod, ← Finset.mul_sum, hfu]
    · intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  have hsum_eq : ∑ w : ZMod p, ‖∑ a ∈ A, β a * ep p (t * w * (a : ZMod p)⁻¹)‖ ^ (2 * k) =
      (p : ℝ) * ∑ u : ZMod p, ‖b u‖ ^ 2 := by
    have h1 : ∀ w : ZMod p,
        ‖∑ a ∈ A, β a * ep p (t * w * (a : ZMod p)⁻¹)‖ ^ (2 * k) =
          ‖∑ u : ZMod p, b u * ep p (t * w * u)‖ ^ 2 := by
      intro w
      rw [← hpow w, ← norm_pow, mul_comm 2 k, pow_mul, norm_pow]
    simp_rw [h1]
    exact sum_ep_orthog hp t ht b
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun u _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb_norm u) 2

/-- **(B1)** Pair-of-prime-intervals bilinear exponential sum bound (Section 8.1). -/
theorem B1_bound (p k s : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (A B : Finset ℕ)
    (hA : ∀ a ∈ A, a.Prime ∧ a < p ∧ k < a ∧ X / 2 < (a : ℝ) ∧ (a : ℝ) ≤ X)
    (hB : ∀ b ∈ B, b.Prime ∧ b < p ∧ s < b ∧ Y / 2 < (b : ℝ) ∧ (b : ℝ) ≤ Y)
    (hXp : 2 * (k : ℝ) * X ^ (2 * k - 1) < p)
    (hYp : 2 * (s : ℝ) * Y ^ (2 * s - 1) < p)
    (t : ZMod p) (ht : t ≠ 0) :
    ‖∑ a ∈ A, ∑ b ∈ B, ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)‖ ≤
      X * Y * ((p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) /
        (X ^ k * Y ^ s)) ^ ((1 : ℝ) / (2 * k * s)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hNe : NeZero p := ⟨hp.ne_zero⟩
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp; positivity
  by_cases hB_empty : B = ∅
  · subst hB_empty; simp; positivity
  have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
  have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_empty
  have hA_card_le : (A.card : ℝ) ≤ X :=
    card_le_of_dyadic hk hX (fun a ha => ⟨(hA a ha).2.2.1, (hA a ha).2.2.2⟩)
  have hB_card_le : (B.card : ℝ) ≤ Y :=
    card_le_of_dyadic hs hY (fun b hb => ⟨(hB b hb).2.2.1, (hB b hb).2.2.2⟩)
  let z : ℕ → ℂ := fun a => ∑ b ∈ B, ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)
  let α : ℕ → ℂ := fun a => if z a = 0 then 0 else (‖z a‖ : ℂ) / z a
  have hα_norm : ∀ a : ℕ, ‖α a‖ ≤ 1 := by
    intro a
    dsimp [α]
    split_ifs with hz
    · norm_num
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  have hα_mul : ∀ a : ℕ, (α a * z a) ^ s = (‖z a‖ : ℂ) ^ s := by
    intro a
    dsimp [α]
    split_ifs with hz
    · rw [hz, mul_zero, zero_pow (by omega), norm_zero, Complex.ofReal_zero,
        zero_pow (by omega)]
    · rw [div_mul_cancel₀ _ hz]
  let F_B := fun w : ZMod p =>
    (Fintype.piFinset fun _ : Fin s => B).filter
      (fun g => ∑ j : Fin s, (g j : ZMod p)⁻¹ = w)
  let F_A := fun u : ZMod p =>
    (Fintype.piFinset fun _ : Fin k => A).filter
      (fun f => ∑ i : Fin k, (f i : ZMod p)⁻¹ = u)
  let f_w : ZMod p → ℝ :=
    fun w => ‖∑ a ∈ A, (α a) ^ s * ep p (t * w * (a : ZMod p)⁻¹)‖
  have hS_step1 :
      ‖∑ a ∈ A, z a‖ ^ s ≤ (A.card : ℝ) ^ (s - 1) * ∑ a ∈ A, ‖z a‖ ^ s := by
    have h1 : ‖∑ a ∈ A, z a‖ ≤ ∑ a ∈ A, ‖z a‖ := norm_sum_le _ _
    have h2 := sum_pow_le_card_mul_sum_pow A (fun a => ‖z a‖) (fun _ _ => norm_nonneg _) s hs
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 s).trans h2
  have hsum_z_pow :
      ∑ a ∈ A, ‖z a‖ ^ s ≤ ∑ w : ZMod p, ((F_B w).card : ℝ) * f_w w := by
    have heq : ((∑ a ∈ A, ‖z a‖ ^ s : ℝ) : ℂ) =
        ∑ w : ZMod p, ((F_B w).card : ℂ) *
          ∑ a ∈ A, (α a) ^ s * ep p (t * w * (a : ZMod p)⁻¹) := by
      push_cast
      have h1 : ∑ a ∈ A, (‖z a‖ : ℂ) ^ s = ∑ a ∈ A, (α a) ^ s * (z a) ^ s := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hα_mul a, mul_pow]
      rw [h1]
      have hz_pow : ∀ a ∈ A, (z a) ^ s =
          ∑ w : ZMod p, ((F_B w).card : ℂ) * ep p (t * w * (a : ZMod p)⁻¹) := by
        intro a _
        dsimp [z]
        rw [Finset.sum_pow']
        have hdisj : (Finset.univ : Finset (ZMod p)).biUnion F_B =
            Fintype.piFinset fun _ : Fin s => B := by
          ext g
          simp [F_B, Finset.mem_biUnion, Finset.mem_filter]
        rw [← hdisj, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun w _ => ?_
          have hterm : ∀ g ∈ F_B w,
              ∏ j : Fin s, ep p (t * ((a : ZMod p) * (g j : ZMod p))⁻¹) =
                ep p (t * w * (a : ZMod p)⁻¹) := by
            intro g hg
            have hgw := (Finset.mem_filter.mp hg).2
            have hep_prod : ∀ (u : Finset (Fin s)) (h : Fin s → ZMod p),
                ∏ j ∈ u, ep p (h j) = ep p (∑ j ∈ u, h j) := by
              intro u h
              induction u using Finset.induction_on with
              | empty => simp [ep_zero]
              | @insert j u hju ih => rw [Finset.prod_insert hju, Finset.sum_insert hju, ep_add, ih]
            rw [hep_prod]
            congr 1
            have hmul : ∑ j : Fin s, t * ((a : ZMod p) * (g j : ZMod p))⁻¹ =
                t * (∑ j : Fin s, (g j : ZMod p)⁻¹) * (a : ZMod p)⁻¹ := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [mul_inv]
              ring
            rw [hmul, hgw]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        · intro w₁ _ w₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro g hg₁ hg₂
          exact hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
      rw [Finset.sum_congr rfl fun a ha => by rw [hz_pow a ha, Finset.mul_sum]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hnorm : ‖((∑ a ∈ A, ‖z a‖ ^ s : ℝ) : ℂ)‖ = ∑ a ∈ A, ‖z a‖ ^ s := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun a _ => by positivity)]
    rw [← hnorm, heq]
    calc ‖∑ w : ZMod p, ((F_B w).card : ℂ) *
            ∑ a ∈ A, (α a) ^ s * ep p (t * w * (a : ZMod p)⁻¹)‖
        ≤ ∑ w : ZMod p, ‖((F_B w).card : ℂ) *
            ∑ a ∈ A, (α a) ^ s * ep p (t * w * (a : ZMod p)⁻¹)‖ := norm_sum_le _ _
      _ = ∑ w : ZMod p, ((F_B w).card : ℝ) * f_w w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [norm_mul, Complex.norm_natCast]
  have hS_step2 : (∑ w : ZMod p, ((F_B w).card : ℝ) * f_w w) ^ k ≤
      ((B.card : ℝ) ^ s) ^ (k - 1) * ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k := by
    let G := Fintype.piFinset fun _ : Fin s => B
    have hG_card : (G.card : ℝ) = (B.card : ℝ) ^ s := by
      simp [G, Fintype.card_piFinset, Finset.prod_const]
    have hdisj : (Finset.univ : Finset (ZMod p)).biUnion F_B = G := by
      ext g; simp [F_B, G, Finset.mem_biUnion, Finset.mem_filter]
    have hrewrite1 : ∑ w : ZMod p, ((F_B w).card : ℝ) * f_w w =
        ∑ g ∈ G, f_w (∑ j : Fin s, (g j : ZMod p)⁻¹) := by
      rw [← hdisj, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ∀ g ∈ F_B w, f_w (∑ j : Fin s, (g j : ZMod p)⁻¹) = f_w w :=
          fun g hg => by rw [(Finset.mem_filter.mp hg).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      · intro w₁ _ w₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro g hg₁ hg₂
        exact hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
    have hrewrite2 : ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k =
        ∑ g ∈ G, (f_w (∑ j : Fin s, (g j : ZMod p)⁻¹)) ^ k := by
      rw [← hdisj, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ∀ g ∈ F_B w, (f_w (∑ j : Fin s, (g j : ZMod p)⁻¹)) ^ k = (f_w w) ^ k :=
          fun g hg => by rw [(Finset.mem_filter.mp hg).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      · intro w₁ _ w₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro g hg₁ hg₂
        exact hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
    rw [hrewrite1, hrewrite2]
    have hj := sum_pow_le_card_mul_sum_pow G
      (fun g => f_w (∑ j : Fin s, (g j : ZMod p)⁻¹)) (fun _ _ => norm_nonneg _) k hk
    rwa [hG_card] at hj
  have hS_step3 : (∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k) ^ 2 ≤
      (∑ w : ZMod p, ((F_B w).card : ℝ) ^ 2) * (∑ w : ZMod p, (f_w w) ^ (2 * k)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
      (fun w => ((F_B w).card : ℝ)) (fun w => (f_w w) ^ k)
    have h2k : ∀ w : ZMod p, ((f_w w) ^ k) ^ 2 = (f_w w) ^ (2 * k) := fun w => by
      rw [← pow_mul, mul_comm k 2]
    simpa only [h2k] using hcs
  have hB_sq := count_recip_sq_le hp hs hY
    (fun b hb => ⟨(hB b hb).1, (hB b hb).2.1, (hB b hb).2.2.1, (hB b hb).2.2.2.2⟩) hYp
  have hA_sq := count_recip_sq_le hp hk hX
    (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1, (hA a ha).2.2.1, (hA a ha).2.2.2.2⟩) hXp
  have hfw_sq := norm_sum_pow_sum_recip_sq hp hk hX
    (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1, (hA a ha).2.2.1, (hA a ha).2.2.2.2⟩)
    hXp (fun a => (α a) ^ s) (fun a _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hα_norm a)) t ht
  have hpow_2ks : ‖∑ a ∈ A, z a‖ ^ (2 * k * s) ≤ (p : ℝ) * (k.factorial : ℝ) *
      (s.factorial : ℝ) * X ^ (2 * k * s - k) * Y ^ (2 * k * s - s) := by
    have h1 : ‖∑ a ∈ A, z a‖ ^ (k * s) ≤
        X ^ (k * (s - 1)) * Y ^ (s * (k - 1)) *
          ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k := by
      calc ‖∑ a ∈ A, z a‖ ^ (k * s)
          = (‖∑ a ∈ A, z a‖ ^ s) ^ k := by rw [← pow_mul, mul_comm s k]
        _ ≤ ((A.card : ℝ) ^ (s - 1) * ∑ a ∈ A, ‖z a‖ ^ s) ^ k :=
            pow_le_pow_left₀ (by positivity) hS_step1 k
        _ = (A.card : ℝ) ^ (k * (s - 1)) * (∑ a ∈ A, ‖z a‖ ^ s) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm (s - 1) k]
        _ ≤ X ^ (k * (s - 1)) * (∑ w : ZMod p, ((F_B w).card : ℝ) * f_w w) ^ k := by
            refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_card_le _)
              (pow_le_pow_left₀ (by positivity) hsum_z_pow k) (by positivity) (by positivity)
        _ ≤ X ^ (k * (s - 1)) * (((B.card : ℝ) ^ s) ^ (k - 1) *
              ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k) :=
            mul_le_mul_of_nonneg_left hS_step2 (by positivity)
        _ ≤ X ^ (k * (s - 1)) * (Y ^ (s * (k - 1)) *
              ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
            rw [← pow_mul]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card_le _
        _ = X ^ (k * (s - 1)) * Y ^ (s * (k - 1)) *
              ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k := by ring
    have h2 : (‖∑ a ∈ A, z a‖ ^ (k * s)) ^ 2 ≤
        (X ^ (k * (s - 1)) * Y ^ (s * (k - 1))) ^ 2 *
          (((s.factorial : ℝ) * Y ^ s) * ((p : ℝ) * ((k.factorial : ℝ) * X ^ k))) := by
      calc (‖∑ a ∈ A, z a‖ ^ (k * s)) ^ 2
          ≤ (X ^ (k * (s - 1)) * Y ^ (s * (k - 1)) *
              ∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (X ^ (k * (s - 1)) * Y ^ (s * (k - 1))) ^ 2 *
              (∑ w : ZMod p, ((F_B w).card : ℝ) * (f_w w) ^ k) ^ 2 := by ring
        _ ≤ (X ^ (k * (s - 1)) * Y ^ (s * (k - 1))) ^ 2 *
              ((∑ w : ZMod p, ((F_B w).card : ℝ) ^ 2) * (∑ w : ZMod p, (f_w w) ^ (2 * k))) :=
            mul_le_mul_of_nonneg_left hS_step3 (by positivity)
        _ ≤ (X ^ (k * (s - 1)) * Y ^ (s * (k - 1))) ^ 2 *
              (((s.factorial : ℝ) * Y ^ s) * ((p : ℝ) * ((k.factorial : ℝ) * X ^ k))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
              (by positivity)
            · exact hB_sq.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card_le _) (Nat.cast_nonneg _))
            · exact hfw_sq.trans (mul_le_mul_of_nonneg_left (hA_sq.trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_card_le _)
                  (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    have hpow_X : X ^ (2 * (k * (s - 1))) * X ^ k = X ^ (2 * k * s - k) := by
      rw [← pow_add]
      congr 1
      have h1 : k ≤ 2 * k * s := by nlinarith
      have h2 : 1 ≤ s := hs
      zify [h1, h2]
      ring
    have hpow_Y : Y ^ (2 * (s * (k - 1))) * Y ^ s = Y ^ (2 * k * s - s) := by
      rw [← pow_add]
      congr 1
      have h1 : s ≤ 2 * k * s := by nlinarith
      have h2 : 1 ≤ k := hk
      zify [h1, h2]
      ring
    calc ‖∑ a ∈ A, z a‖ ^ (2 * k * s)
        = (‖∑ a ∈ A, z a‖ ^ (k * s)) ^ 2 := by
          rw [← pow_mul, mul_comm (k * s) 2, mul_assoc]
      _ ≤ (X ^ (k * (s - 1)) * Y ^ (s * (k - 1))) ^ 2 *
            (((s.factorial : ℝ) * Y ^ s) * ((p : ℝ) * ((k.factorial : ℝ) * X ^ k))) := h2
      _ = (p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) *
            (X ^ (2 * (k * (s - 1))) * X ^ k) * (Y ^ (2 * (s * (k - 1))) * Y ^ s) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = (p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) *
            X ^ (2 * k * s - k) * Y ^ (2 * k * s - s) := by rw [hpow_X, hpow_Y]
  have hdiv_pow : (‖∑ a ∈ A, z a‖ / (X * Y)) ^ (2 * k * s) ≤
      (p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hXY : (X * Y) ^ (2 * k * s) =
        (X ^ k * Y ^ s) * (X ^ (2 * k * s - k) * Y ^ (2 * k * s - s)) := by
      rw [mul_pow]
      have hkx : X ^ k * X ^ (2 * k * s - k) = X ^ (2 * k * s) := by
        rw [← pow_add]; congr 1; have : k ≤ 2 * k * s := by nlinarith
        omega
      have hsy : Y ^ s * Y ^ (2 * k * s - s) = Y ^ (2 * k * s) := by
        rw [← pow_add]; congr 1; have : s ≤ 2 * k * s := by nlinarith
        omega
      calc X ^ (2 * k * s) * Y ^ (2 * k * s)
          = (X ^ k * X ^ (2 * k * s - k)) * (Y ^ s * Y ^ (2 * k * s - s)) := by rw [hkx, hsy]
        _ = (X ^ k * Y ^ s) * (X ^ (2 * k * s - k) * Y ^ (2 * k * s - s)) := by ring
    calc ‖∑ a ∈ A, z a‖ ^ (2 * k * s)
        ≤ (p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) *
            X ^ (2 * k * s - k) * Y ^ (2 * k * s - s) := hpow_2ks
      _ = (p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s) *
            (X * Y) ^ (2 * k * s) := by rw [hXY]; field_simp
  have h2ks_pos : 0 < 2 * k * s := by positivity
  have hroot : ‖∑ a ∈ A, z a‖ / (X * Y) ≤
      ((p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s)) ^
        ((1 : ℝ) / (2 * k * s)) := by
    have hpow_r := Real.rpow_le_rpow (by positivity) hdiv_pow
      (by positivity : (0 : ℝ) ≤ 1 / (2 * k * s))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow_r
    have hexp : ((2 * k * s : ℕ) : ℝ) * ((1 : ℝ) / (2 * k * s)) = 1 := by
      push_cast; field_simp
    rwa [hexp, Real.rpow_one] at hpow_r
  rwa [div_le_iff₀ (by positivity), mul_comm _ (X * Y)] at hroot

lemma log_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  calc Real.log (k.factorial : ℝ)
      ≤ Real.log ((k : ℝ) ^ k) := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) hle
    _ = (k : ℝ) * Real.log k := Real.log_pow k k

lemma exp_pow_le_exp {c : ℝ} (hc : 0 ≤ c) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (c * t) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * t) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc ht) (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  exact (Finset.single_le_sum (fun m _ => by positivity) hmem).trans hsum

/-- **(B2)** Exponential saving on dyadic prime boxes with `L_k ≤ log X ≤ H_k` (Section 8.1). -/
theorem B2_bound (p k s : ℕ) (hp : p.Prime)
    (hℓ : 250 ≤ Real.log (Real.log p))
    (hk_lo : (Real.log p) ^ (0.10 : ℝ) ≤ k)
    (hk_hi : (k : ℝ) ≤ (Real.log p) ^ (0.31 : ℝ))
    (hs_lo : (Real.log p) ^ (0.10 : ℝ) ≤ s)
    (hs_hi : (s : ℝ) ≤ (Real.log p) ^ (0.31 : ℝ))
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (hX_lo : Real.log p / (2 * k - 0.02) ≤ Real.log X)
    (hX_hi : Real.log X ≤ Real.log p / (2 * k - 0.98))
    (hY_lo : Real.log p / (2 * s - 0.02) ≤ Real.log Y)
    (hY_hi : Real.log Y ≤ Real.log p / (2 * s - 0.98))
    (A B : Finset ℕ)
    (hA : ∀ a ∈ A, a.Prime ∧ X / 2 < (a : ℝ) ∧ (a : ℝ) ≤ X)
    (hB : ∀ b ∈ B, b.Prime ∧ Y / 2 < (b : ℝ) ∧ (b : ℝ) ≤ Y)
    (t : ZMod p) (ht : t ≠ 0) :
    ‖∑ a ∈ A, ∑ b ∈ B, ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)‖ ≤
      X * Y * Real.exp (- (Real.log p) ^ (0.07 : ℝ) / 1600) := by
  set x := Real.log p
  set ℓ := Real.log x
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_ge : Real.exp 250 ≤ x := by
    have : x = Real.exp ℓ := (Real.exp_log (by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      exact Real.log_pos hp1)).symm
    rw [this]
    exact Real.exp_le_exp.mpr hℓ
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 250) hx_ge
  have hx_pow_eq : ∀ c : ℝ, x ^ c = Real.exp (c * ℓ) := fun c => by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hx010_ge : (10 ^ 9 : ℝ) ≤ x ^ (0.10 : ℝ) := by
    rw [hx_pow_eq]
    have h25 : (25 : ℝ) ≤ 0.10 * ℓ := by linarith only [hℓ]
    have hexp1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hexp25 : (2.718 : ℝ) ^ 25 ≤ Real.exp 25 := by
      calc (2.718 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) hexp1 25
        _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (10 ^ 9 : ℝ) ≤ (2.718 : ℝ) ^ 25 := by norm_num
    exact hnum.trans (hexp25.trans (Real.exp_le_exp.mpr h25))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans hk_lo)
    exact_mod_cast this
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans hs_lo)
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hx038_ge : 200 * ℓ ≤ x ^ (0.38 : ℝ) := by
    rw [hx_pow_eq]
    have h4 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 0.38) 4 hℓ_pos.le
    have hnum : 200 * ℓ ≤ (0.38 * ℓ) ^ 4 / (Nat.factorial 4 : ℝ) := by
      have hℓ3 : 250 ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by norm_num) hℓ 3
      nlinarith [show (0.38 : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) * 250 ^ 3 ≥ 200 by norm_num]
    exact hnum.trans h4
  have hx069_ge : x ^ (0.69 : ℝ) ≥ 200 * x ^ (0.31 : ℝ) * ℓ := by
    have hadd : x ^ (0.69 : ℝ) = x ^ (0.38 : ℝ) * x ^ (0.31 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hadd]
    calc (200 : ℝ) * x ^ (0.31 : ℝ) * ℓ
        = (200 * ℓ) * x ^ (0.31 : ℝ) := by ring
      _ ≤ x ^ (0.38 : ℝ) * x ^ (0.31 : ℝ) :=
          mul_le_mul_of_nonneg_right hx038_ge (Real.rpow_nonneg hx_pos.le _)
  have hk_margin : x / 2 + x / (200 * k) ≤ k * Real.log X := by
    have h2k : 0 < 2 * (k : ℝ) - 0.02 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    have h1 : x / (2 * (k : ℝ) - 0.02) * k = x / 2 + 0.01 * x / (2 * (k : ℝ) - 0.02) := by
      field_simp; ring
    have h2 : x / (200 * (k : ℝ)) ≤ 0.01 * x / (2 * (k : ℝ) - 0.02) := by
      rw [div_le_div_iff₀ (by positivity) h2k]
      nlinarith
    calc x / 2 + x / (200 * k)
        ≤ x / 2 + 0.01 * x / (2 * (k : ℝ) - 0.02) := by linarith
      _ = k * (x / (2 * (k : ℝ) - 0.02)) := by rw [← h1]; ring
      _ ≤ k * Real.log X := mul_le_mul_of_nonneg_left hX_lo hk_pos.le
  have hs_margin : x / 2 + x / (200 * s) ≤ s * Real.log Y := by
    have h2s : 0 < 2 * (s : ℝ) - 0.02 := by linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs1]
    have h1 : x / (2 * (s : ℝ) - 0.02) * s = x / 2 + 0.01 * x / (2 * (s : ℝ) - 0.02) := by
      field_simp; ring
    have h2 : x / (200 * (s : ℝ)) ≤ 0.01 * x / (2 * (s : ℝ) - 0.02) := by
      rw [div_le_div_iff₀ (by positivity) h2s]
      nlinarith only [hx_pos, hs_pos]
    calc x / 2 + x / (200 * s)
        ≤ x / 2 + 0.01 * x / (2 * (s : ℝ) - 0.02) := by linarith only [h2]
      _ = s * (x / (2 * (s : ℝ) - 0.02)) := by rw [← h1]; ring
      _ ≤ s * Real.log Y := mul_le_mul_of_nonneg_left hY_lo hs_pos.le
  have hX_2k : (2 * k - 1 : ℝ) * Real.log X ≤ x - x / (100 * k) := by
    have h2k : 0 < 2 * (k : ℝ) - 0.98 := by
      linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    have h1 : (2 * (k : ℝ) - 1) * (x / (2 * (k : ℝ) - 0.98)) =
        x - 0.02 * x / (2 * (k : ℝ) - 0.98) := by
      field_simp; ring
    have h2 : x / (100 * (k : ℝ)) ≤ 0.02 * x / (2 * (k : ℝ) - 0.98) := by
      rw [div_le_div_iff₀ (by positivity) h2k]
      nlinarith only [hx_pos, hk_pos]
    calc (2 * (k : ℝ) - 1) * Real.log X
        ≤ (2 * (k : ℝ) - 1) * (x / (2 * (k : ℝ) - 0.98)) :=
          mul_le_mul_of_nonneg_left hX_hi
            (by linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk1])
      _ = x - 0.02 * x / (2 * (k : ℝ) - 0.98) := h1
      _ ≤ x - x / (100 * k) := by linarith only [h2]
  have hY_2s : (2 * s - 1 : ℝ) * Real.log Y ≤ x - x / (100 * s) := by
    have h2s : 0 < 2 * (s : ℝ) - 0.98 := by
      linarith only [show (1 : ℝ) ≤ s by exact_mod_cast hs1]
    have h1 : (2 * (s : ℝ) - 1) * (x / (2 * (s : ℝ) - 0.98)) =
        x - 0.02 * x / (2 * (s : ℝ) - 0.98) := by
      field_simp; ring
    have h2 : x / (100 * (s : ℝ)) ≤ 0.02 * x / (2 * (s : ℝ) - 0.98) := by
      rw [div_le_div_iff₀ (by positivity) h2s]
      nlinarith only [hx_pos, hs_pos]
    calc (2 * (s : ℝ) - 1) * Real.log Y
        ≤ (2 * (s : ℝ) - 1) * (x / (2 * (s : ℝ) - 0.98)) :=
          mul_le_mul_of_nonneg_left hY_hi
            (by linarith only [show (1 : ℝ) ≤ s by exact_mod_cast hs1])
      _ = x - 0.02 * x / (2 * (s : ℝ) - 0.98) := h1
      _ ≤ x - x / (100 * s) := by linarith only [h2]
  have hlog_2k : Real.log (2 * (k : ℝ)) < x / (100 * k) := by
    have h2k_le : 2 * (k : ℝ) ≤ 2 * x ^ (0.31 : ℝ) := by linarith only [hk_hi]
    have hlog_le : Real.log (2 * (k : ℝ)) ≤ Real.log 2 + 0.31 * ℓ := by
      calc Real.log (2 * (k : ℝ))
          ≤ Real.log (2 * x ^ (0.31 : ℝ)) := Real.log_le_log (by positivity) h2k_le
        _ = Real.log 2 + Real.log (x ^ (0.31 : ℝ)) :=
            Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne'
        _ = Real.log 2 + 0.31 * ℓ := by rw [Real.log_rpow hx_pos]
    have h2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hlow : 1 + 0.31 * ℓ < x / (100 * k) := by
      have hxk : x ^ (0.69 : ℝ) / 100 ≤ x / (100 * k) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hmul : x ^ (0.69 : ℝ) * (100 * (k : ℝ)) ≤
            x ^ (0.69 : ℝ) * (100 * x ^ (0.31 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_hi (by norm_num))
            (Real.rpow_nonneg hx_pos.le _)
        have hadd : x ^ (0.69 : ℝ) * (100 * x ^ (0.31 : ℝ)) = 100 * x := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
        linarith only [hmul, hadd]
      have h200 : 1 + 0.31 * ℓ < x ^ (0.69 : ℝ) / 100 := by
        have hx069_2 : 200 * ℓ ≤ x ^ (0.69 : ℝ) := by
          have : (1 : ℝ) ≤ x ^ (0.31 : ℝ) := by
            rw [hx_pow_eq]; exact Real.one_le_exp (by positivity)
          nlinarith only [hx069_ge, this, hℓ_pos]
        linarith only [hx069_2, hℓ]
      linarith only [hxk, h200]
    linarith only [hlog_le, h2_lt, hlow]
  have hlog_2s : Real.log (2 * (s : ℝ)) < x / (100 * s) := by
    have h2s_le : 2 * (s : ℝ) ≤ 2 * x ^ (0.31 : ℝ) := by linarith only [hs_hi]
    have hlog_le : Real.log (2 * (s : ℝ)) ≤ Real.log 2 + 0.31 * ℓ := by
      calc Real.log (2 * (s : ℝ))
          ≤ Real.log (2 * x ^ (0.31 : ℝ)) := Real.log_le_log (by positivity) h2s_le
        _ = Real.log 2 + Real.log (x ^ (0.31 : ℝ)) :=
            Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne'
        _ = Real.log 2 + 0.31 * ℓ := by rw [Real.log_rpow hx_pos]
    have h2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hlow : 1 + 0.31 * ℓ < x / (100 * s) := by
      have hxs : x ^ (0.69 : ℝ) / 100 ≤ x / (100 * s) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hmul : x ^ (0.69 : ℝ) * (100 * (s : ℝ)) ≤
            x ^ (0.69 : ℝ) * (100 * x ^ (0.31 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_hi (by norm_num))
            (Real.rpow_nonneg hx_pos.le _)
        have hadd : x ^ (0.69 : ℝ) * (100 * x ^ (0.31 : ℝ)) = 100 * x := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
        linarith only [hmul, hadd]
      have h200 : 1 + 0.31 * ℓ < x ^ (0.69 : ℝ) / 100 := by
        have hx069_2 : 200 * ℓ ≤ x ^ (0.69 : ℝ) := by
          have : (1 : ℝ) ≤ x ^ (0.31 : ℝ) := by
            rw [hx_pow_eq]; exact Real.one_le_exp (by positivity)
          nlinarith only [hx069_ge, this, hℓ_pos]
        linarith only [hx069_2, hℓ]
      linarith only [hxs, h200]
    linarith only [hlog_le, h2_lt, hlow]
  have hXp : 2 * (k : ℝ) * X ^ (2 * k - 1) < p := by
    rw [← Real.log_lt_log_iff (by positivity) (Nat.cast_pos.mpr hp.pos)]
    rw [Real.log_mul (by positivity) (pow_pos hX _).ne', Real.log_pow]
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    linarith only [hlog_2k, hX_2k]
  have hYp : 2 * (s : ℝ) * Y ^ (2 * s - 1) < p := by
    rw [← Real.log_lt_log_iff (by positivity) (Nat.cast_pos.mpr hp.pos)]
    rw [Real.log_mul (by positivity) (pow_pos hY _).ne', Real.log_pow]
    have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    linarith only [hlog_2s, hY_2s]
  have hX_lt_p : X < p := by
    rw [← Real.log_lt_log_iff hX (Nat.cast_pos.mpr hp.pos)]
    have h2k : 1 < 2 * (k : ℝ) - 0.98 := by
      linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    exact hX_hi.trans_lt (div_lt_self hx_pos h2k)
  have hY_lt_p : Y < p := by
    rw [← Real.log_lt_log_iff hY (Nat.cast_pos.mpr hp.pos)]
    have h2s : 1 < 2 * (s : ℝ) - 0.98 := by
      linarith only [show (1 : ℝ) ≤ s by exact_mod_cast hs1]
    exact hY_hi.trans_lt (div_lt_self hx_pos h2s)
  have hk_lt_X2 : (k : ℝ) < X / 2 := by
    rw [← Real.log_lt_log_iff hk_pos (by positivity)]
    have h1 : Real.log (k : ℝ) ≤ 0.31 * ℓ := by
      calc Real.log (k : ℝ) ≤ Real.log (x ^ (0.31 : ℝ)) := Real.log_le_log hk_pos hk_hi
        _ = 0.31 * ℓ := Real.log_rpow hx_pos (0.31 : ℝ)
    have h2 : Real.log (X / 2) ≥ x / (2 * x ^ (0.31 : ℝ)) - 1 := by
      rw [Real.log_div hX.ne' (by norm_num)]
      have h2k : x / (2 * x ^ (0.31 : ℝ)) ≤ x / (2 * (k : ℝ) - 0.02) := by
        refine div_le_div_of_nonneg_left hx_pos.le
          (by linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk1])
          (by linarith only [hk_hi])
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith only [h2k, hX_lo, hlog2]
    have h3 : x / (2 * x ^ (0.31 : ℝ)) = x ^ (0.69 : ℝ) / 2 := by
      rw [div_eq_iff (by positivity)]
      have : x ^ (0.69 : ℝ) / 2 * (2 * x ^ (0.31 : ℝ)) =
          x ^ (0.69 : ℝ) * x ^ (0.31 : ℝ) := by ring
      rw [this, ← Real.rpow_add hx_pos]; norm_num
    have h4 : 0.31 * ℓ < x ^ (0.69 : ℝ) / 2 - 1 := by
      have hx069_2 : 200 * ℓ ≤ x ^ (0.69 : ℝ) := by
        have : (1 : ℝ) ≤ x ^ (0.31 : ℝ) := by
          rw [hx_pow_eq]; exact Real.one_le_exp (by positivity)
        nlinarith only [hx069_ge, this, hℓ_pos]
      linarith only [hx069_2, hℓ]
    linarith only [h1, h2, h3, h4]
  have hs_lt_Y2 : (s : ℝ) < Y / 2 := by
    rw [← Real.log_lt_log_iff hs_pos (by positivity)]
    have h1 : Real.log (s : ℝ) ≤ 0.31 * ℓ := by
      calc Real.log (s : ℝ) ≤ Real.log (x ^ (0.31 : ℝ)) := Real.log_le_log hs_pos hs_hi
        _ = 0.31 * ℓ := Real.log_rpow hx_pos (0.31 : ℝ)
    have h2 : Real.log (Y / 2) ≥ x / (2 * x ^ (0.31 : ℝ)) - 1 := by
      rw [Real.log_div hY.ne' (by norm_num)]
      have h2s : x / (2 * x ^ (0.31 : ℝ)) ≤ x / (2 * (s : ℝ) - 0.02) := by
        refine div_le_div_of_nonneg_left hx_pos.le
          (by linarith only [show (1 : ℝ) ≤ s by exact_mod_cast hs1])
          (by linarith only [hs_hi])
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith only [h2s, hY_lo, hlog2]
    have h3 : x / (2 * x ^ (0.31 : ℝ)) = x ^ (0.69 : ℝ) / 2 := by
      rw [div_eq_iff (by positivity)]
      have : x ^ (0.69 : ℝ) / 2 * (2 * x ^ (0.31 : ℝ)) =
          x ^ (0.69 : ℝ) * x ^ (0.31 : ℝ) := by ring
      rw [this, ← Real.rpow_add hx_pos]; norm_num
    have h4 : 0.31 * ℓ < x ^ (0.69 : ℝ) / 2 - 1 := by
      have hx069_2 : 200 * ℓ ≤ x ^ (0.69 : ℝ) := by
        have : (1 : ℝ) ≤ x ^ (0.31 : ℝ) := by
          rw [hx_pow_eq]; exact Real.one_le_exp (by positivity)
        nlinarith only [hx069_ge, this, hℓ_pos]
      linarith only [hx069_2, hℓ]
    linarith only [h1, h2, h3, h4]
  have hA' :
      ∀ a ∈ A, a.Prime ∧ a < p ∧ k < a ∧ X / 2 < (a : ℝ) ∧ (a : ℝ) ≤ X := by
    intro a ha
    have ha_p := hA a ha
    refine ⟨ha_p.1, ?_, ?_, ha_p.2.1, ha_p.2.2⟩
    · exact_mod_cast ha_p.2.2.trans_lt hX_lt_p
    · exact_mod_cast hk_lt_X2.trans ha_p.2.1
  have hB' :
      ∀ b ∈ B, b.Prime ∧ b < p ∧ s < b ∧ Y / 2 < (b : ℝ) ∧ (b : ℝ) ≤ Y := by
    intro b hb
    have hb_p := hB b hb
    refine ⟨hb_p.1, ?_, ?_, hb_p.2.1, hb_p.2.2⟩
    · exact_mod_cast hb_p.2.2.trans_lt hY_lt_p
    · exact_mod_cast hs_lt_Y2.trans hb_p.2.1
  have hB1 := B1_bound p k s hp hk1 hs1 X Y hX hY A B hA' hB' hXp hYp t ht
  have hratio_le : ((p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s)) ^
      ((1 : ℝ) / (2 * k * s)) ≤ Real.exp (- x ^ (0.07 : ℝ) / 1600) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hinside_pos :
        0 < (p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s) := by
      positivity
    rw [Real.rpow_def_of_pos hinside_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_in :
        Real.log ((p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s)) ≤
          - x ^ (0.69 : ℝ) / 200 := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos s)).ne',
        Real.log_mul (Nat.cast_pos.mpr hp.pos).ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
        Real.log_mul (pow_pos hX k).ne' (pow_pos hY s).ne', Real.log_pow, Real.log_pow]
      have hx_eq : Real.log (p : ℝ) = x := rfl
      rw [hx_eq]
      have hk_log : (k : ℝ) * Real.log k ≤ x ^ (0.31 : ℝ) * (0.31 * ℓ) := by
        refine mul_le_mul hk_hi ?_ (Real.log_nonneg (by exact_mod_cast hk1))
          (Real.rpow_nonneg hx_pos.le _)
        calc Real.log k ≤ Real.log (x ^ (0.31 : ℝ)) := Real.log_le_log hk_pos hk_hi
          _ = 0.31 * ℓ := Real.log_rpow hx_pos (0.31 : ℝ)
      have hs_log : (s : ℝ) * Real.log s ≤ x ^ (0.31 : ℝ) * (0.31 * ℓ) := by
        refine mul_le_mul hs_hi ?_ (Real.log_nonneg (by exact_mod_cast hs1))
          (Real.rpow_nonneg hx_pos.le _)
        calc Real.log s ≤ Real.log (x ^ (0.31 : ℝ)) := Real.log_le_log hs_pos hs_hi
          _ = 0.31 * ℓ := Real.log_rpow hx_pos (0.31 : ℝ)
      have hfac_k := log_factorial_le k hk1
      have hfac_s := log_factorial_le s hs1
      have hxk_lo : x ^ (0.69 : ℝ) / 200 ≤ x / (200 * k) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hmul : x ^ (0.69 : ℝ) * (200 * (k : ℝ)) ≤
            x ^ (0.69 : ℝ) * (200 * x ^ (0.31 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_hi (by norm_num))
            (Real.rpow_nonneg hx_pos.le _)
        have hadd : x ^ (0.69 : ℝ) * (200 * x ^ (0.31 : ℝ)) = 200 * x := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
        linarith only [hmul, hadd]
      have hxs_lo : x ^ (0.69 : ℝ) / 200 ≤ x / (200 * s) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hmul : x ^ (0.69 : ℝ) * (200 * (s : ℝ)) ≤
            x ^ (0.69 : ℝ) * (200 * x ^ (0.31 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_hi (by norm_num))
            (Real.rpow_nonneg hx_pos.le _)
        have hadd : x ^ (0.69 : ℝ) * (200 * x ^ (0.31 : ℝ)) = 200 * x := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
        linarith only [hmul, hadd]
      have hk_log' : (k : ℝ) * Real.log k ≤ 0.31 * (x ^ (0.69 : ℝ) / 200) := by
        have hre : x ^ (0.31 : ℝ) * (0.31 * ℓ) = 0.31 * (x ^ (0.31 : ℝ) * ℓ) := by ring
        have hre2 : (200 : ℝ) * x ^ (0.31 : ℝ) * ℓ = 200 * (x ^ (0.31 : ℝ) * ℓ) := by ring
        linarith only [hk_log, hx069_ge, hre, hre2]
      have hs_log' : (s : ℝ) * Real.log s ≤ 0.31 * (x ^ (0.69 : ℝ) / 200) := by
        have hre : x ^ (0.31 : ℝ) * (0.31 * ℓ) = 0.31 * (x ^ (0.31 : ℝ) * ℓ) := by ring
        have hre2 : (200 : ℝ) * x ^ (0.31 : ℝ) * ℓ = 200 * (x ^ (0.31 : ℝ) * ℓ) := by ring
        linarith only [hs_log, hx069_ge, hre, hre2]
      have hx069_nn : 0 ≤ x ^ (0.69 : ℝ) := Real.rpow_nonneg hx_pos.le _
      linarith only [hk_margin, hs_margin, hk_log', hs_log', hfac_k, hfac_s, hxk_lo, hxs_lo,
        hx069_nn]
    have hks_le : 2 * (k : ℝ) * (s : ℝ) ≤ 2 * x ^ (0.62 : ℝ) := by
      have hmul := mul_le_mul hk_hi hs_hi hs_pos.le (Real.rpow_nonneg hx_pos.le _)
      have hadd : x ^ (0.31 : ℝ) * x ^ (0.31 : ℝ) = x ^ (0.62 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      linarith only [hmul, hadd]
    have hdiv : Real.log ((p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s)) *
        ((1 : ℝ) / (2 * k * s)) ≤ (- x ^ (0.69 : ℝ) / 200) / (2 * x ^ (0.62 : ℝ)) := by
      rw [mul_one_div]
      calc Real.log ((p : ℝ) * (k.factorial : ℝ) * (s.factorial : ℝ) / (X ^ k * Y ^ s)) /
            (2 * k * s)
          ≤ (- x ^ (0.69 : ℝ) / 200) / (2 * k * s) :=
            div_le_div_of_nonneg_right hlog_in (by positivity)
        _ ≤ (- x ^ (0.69 : ℝ) / 200) / (2 * x ^ (0.62 : ℝ)) := by
            simp only [neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hks_le
    have hpow07 :
        (- x ^ (0.69 : ℝ) / 200) / (2 * x ^ (0.62 : ℝ)) ≤ - x ^ (0.07 : ℝ) / 1600 := by
      have hadd : x ^ (0.69 : ℝ) = x ^ (0.07 : ℝ) * x ^ (0.62 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [hadd]
      have hx062_pos : 0 < x ^ (0.62 : ℝ) := Real.rpow_pos_of_pos hx_pos _
      calc (- (x ^ (0.07 : ℝ) * x ^ (0.62 : ℝ)) / 200) / (2 * x ^ (0.62 : ℝ))
          = - x ^ (0.07 : ℝ) / 400 := by field_simp; ring
        _ ≤ - x ^ (0.07 : ℝ) / 1600 := by
            have : 0 ≤ x ^ (0.07 : ℝ) := Real.rpow_nonneg hx_pos.le _
            linarith
    exact hdiv.trans hpow07
  exact hB1.trans (mul_le_mul_of_nonneg_left hratio_le (by positivity))

/-! ### Section 8.2: Selecting the primes (`(B3)`) -/

noncomputable def psi0 (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d

lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have hlog_sum : Real.log (N.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
        (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne', Finset.sum_Icc_succ_top (by omega),
        ← ih, add_comm]
  rw [hlog_sum]
  have hdiv_sum : ∀ m ∈ Finset.Icc 1 N,
      Real.log (m : ℝ) = ∑ d ∈ Finset.Icc 1 N,
        if d ∣ m then ArithmeticFunction.vonMangoldt d else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum (n := m)]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun d _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨⟨_, _⟩, hd⟩ => ⟨hd, by omega⟩, fun ⟨hd, hm0⟩ => ?_⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdN : d ≤ N := (Nat.le_of_dvd (by omega) hd).trans hmN
    exact ⟨⟨hd1, hdN⟩, hd⟩
  rw [Finset.sum_congr rfl hdiv_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  congr 2
  have hcard_eq : ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
    have hbij : ((Finset.Icc 1 N).filter (d ∣ ·)).card = (Finset.Icc 1 (N / d)).card := by
      symm
      refine Finset.card_bij (fun i _ => d * i) ?_ ?_ ?_
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hiN : i ≤ N / d := (Finset.mem_Icc.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, (Nat.mul_le_mul_left d hiN).trans (Nat.mul_div_le N d)⟩,
          dvd_mul_right d i⟩
      · intro i₁ _ i₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hd1 h
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        rcases hm.2 with ⟨i, rfl⟩
        refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0
          have : i = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hm.1.2)
    rw [hbij]; simp
  rw [hcard_eq]

lemma psi0_two_mul_sub (m : ℕ) :
    psi0 (2 * m) - psi0 m ≤ 2 * (m : ℝ) * Real.log 2 := by
  have hchoose : (Nat.choose (2 * m) m : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ)) =
      ((2 * m).factorial : ℝ) := by
    have h0 : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
      simpa [mul_assoc, show 2 * m - m = m by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    exact_mod_cast h0
  have hlog_choose : Real.log (Nat.choose (2 * m) m : ℝ) =
      Real.log ((2 * m).factorial : ℝ) - 2 * Real.log (m.factorial : ℝ) := by
    have h1 := congrArg Real.log hchoose
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne',
      Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
        (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'] at h1
    linarith
  have hle_pow : Real.log (Nat.choose (2 * m) m : ℝ) ≤ 2 * (m : ℝ) * Real.log 2 := by
    have hle : (Nat.choose (2 * m) m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.choose_le_two_pow (2 * m) m
    calc Real.log (Nat.choose (2 * m) m : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 * m)) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hle
      _ = 2 * (m : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hsub_le : psi0 (2 * m) - psi0 m ≤ Real.log (Nat.choose (2 * m) m : ℝ) := by
    rw [hlog_choose, log_factorial_eq (2 * m), log_factorial_eq m]
    have hsplit : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Ioc m (2 * m) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m (2 * m)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    have hpsi : psi0 (2 * m) - psi0 m =
        ∑ d ∈ Finset.Ioc m (2 * m), ArithmeticFunction.vonMangoldt d := by
      simp only [psi0, hsplit, Finset.sum_union hdisj]; ring
    rw [hpsi, hsplit, Finset.sum_union hdisj, Finset.mul_sum]
    have hlow1 : 0 ≤ ∑ d ∈ Finset.Icc 1 m,
        (ArithmeticFunction.vonMangoldt d * ((2 * m / d : ℕ) : ℝ) -
          2 * (ArithmeticFunction.vonMangoldt d * ((m / d : ℕ) : ℝ))) := by
      refine Finset.sum_nonneg fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdiv : 2 * (m / d) ≤ (2 * m) / d := by
        rw [Nat.le_div_iff_mul_le hd1]
        calc 2 * (m / d) * d = 2 * (m / d * d) := by ring
          _ ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self m d)
      have hdivR : (2 : ℝ) * ((m / d : ℕ) : ℝ) ≤ ((2 * m / d : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have hL : 0 ≤ ArithmeticFunction.vonMangoldt d :=
        ArithmeticFunction.vonMangoldt_nonneg
      nlinarith
    have hlow2 : ∑ d ∈ Finset.Ioc m (2 * m), ArithmeticFunction.vonMangoldt d =
        ∑ d ∈ Finset.Ioc m (2 * m),
          ArithmeticFunction.vonMangoldt d * ((2 * m / d : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Ioc] at hd
      have hq : 2 * m / d = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
          (Nat.div_pos (by omega) (by omega))
      rw [hq]; simp
    rw [hlow2]
    have hsub_eq :
        ∑ d ∈ Finset.Icc 1 m,
          (ArithmeticFunction.vonMangoldt d * ((2 * m / d : ℕ) : ℝ) -
            2 * (ArithmeticFunction.vonMangoldt d * ((m / d : ℕ) : ℝ))) =
        ∑ d ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt d * ((2 * m / d : ℕ) : ℝ) -
          ∑ d ∈ Finset.Icc 1 m, 2 * (ArithmeticFunction.vonMangoldt d * ((m / d : ℕ) : ℝ)) :=
      Finset.sum_sub_distrib _ _
    linarith
  exact hsub_le.trans hle_pow

lemma psi0_le (N : ℕ) : psi0 N ≤ 4 * (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [psi0]
      · have hm_lt : m < 2 * m := by omega
        have h1 := ih m hm_lt
        have h2 := psi0_two_mul_sub m
        have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        push_cast at h1 h2 ⊢
        nlinarith [show (0 : ℝ) ≤ m by positivity]
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [psi0, ArithmeticFunction.vonMangoldt_apply_one]
      · have hm1_lt : m + 1 < 2 * m + 1 := by omega
        have h1 := ih (m + 1) hm1_lt
        have h2 := psi0_two_mul_sub (m + 1)
        have hmono : psi0 (2 * m + 1) ≤ psi0 (2 * (m + 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg)
          intro d hd
          simp only [Finset.mem_Icc] at hd ⊢
          omega
        have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        push_cast at h1 h2 ⊢
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
        nlinarith [show (0 : ℝ) ≤ m + 1 by positivity]

lemma log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog_step : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log k) ≤ 1 := by
      rw [← Real.log_div (by positivity) hk_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) / k)
      have hmul := mul_le_mul_of_nonneg_left hle hk_pos.le
      have hrhs : (k : ℝ) * ((k + 1 : ℝ) / k - 1) = 1 := by field_simp; ring
      linarith
    push_cast at ih ⊢
    linarith

lemma sum_vonMangoldt_div_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d ∧
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d ≤ Real.log N + 6 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfac := log_factorial_eq N
  have hlow_mul : (N : ℝ) * Real.log N - N ≤
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d := by
    calc (N : ℝ) * Real.log N - N
        ≤ Real.log (N.factorial : ℝ) := log_factorial_ge N hN
      _ = ∑ d ∈ Finset.Icc 1 N,
            ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := hfac
      _ ≤ ∑ d ∈ Finset.Icc 1 N,
            ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self N d
      _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
  have hhigh_mul : (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d ≤
      (N : ℝ) * Real.log N + 4 * N := by
    have hdiff : (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d -
        Real.log (N.factorial : ℝ) ≤ 4 * N := by
      rw [hfac, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ∑ d ∈ Finset.Icc 1 N,
            ((N : ℝ) * (ArithmeticFunction.vonMangoldt d / d) -
              ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
            have hlt : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd1
            have hltR : (N : ℝ) < d * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
            have hdiv : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
              rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
              linarith
            have heq : (N : ℝ) * (ArithmeticFunction.vonMangoldt d / d) -
                ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) =
                ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
              ring
            rw [heq]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hdiv
        _ = psi0 N := rfl
        _ ≤ 4 * N := psi0_le N
    linarith [log_factorial_le N hN]
  constructor
  · have : (N : ℝ) * (Real.log N - 1) ≤
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d := by
      linarith
    exact le_of_mul_le_mul_left this hN_pos
  · have : (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d ≤
        (N : ℝ) * (Real.log N + 6) := by
      linarith
    exact le_of_mul_le_mul_left this hN_pos

lemma prime_recip_box_lower {L H k : ℝ} (hL100 : 100 ≤ L) (hHL : L + 3 ≤ H)
    (hH32 : H ≤ 3 * L / 2) (_hk_pos : 0 < k)
    (h11 : 11 / H < 0.01 / k) (h48 : 0.48 / k ≤ (H - L) / H) :
    0.47 / k ≤
      ∑ q ∈ (Finset.Ioc ⌊Real.exp (L + 1)⌋₊ ⌊Real.exp (H - 1)⌋₊).filter Nat.Prime,
        (1 : ℝ) / q := by
  set A := ⌊Real.exp (L + 1)⌋₊
  set C := ⌊Real.exp (H - 1)⌋₊
  have hH_pos : 0 < H := by linarith
  have hexpL_ge : (1 : ℝ) ≤ Real.exp (L + 1) := Real.one_le_exp (by linarith)
  have hexpH_ge : (2 : ℝ) ≤ Real.exp (H - 1) := by
    have h2 : Real.exp 1 ≥ 2 := by linarith [Real.exp_one_gt_d9]
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  have hA1 : 1 ≤ A := Nat.floor_pos.mpr hexpL_ge
  have hC2 : 2 ≤ C := Nat.le_floor hexpH_ge
  have hAC : A ≤ C := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hdiff_all :
      H - L - 10 ≤ ∑ d ∈ Finset.Ioc A C, ArithmeticFunction.vonMangoldt d / d := by
    have hC_b := (sum_vonMangoldt_div_bounds C (by omega)).1
    have hA_b := (sum_vonMangoldt_div_bounds A hA1).2
    have hC_log : H - 2 ≤ Real.log C := by
      have hC_ge : Real.exp (H - 2) ≤ C := by
        have hlt : Real.exp (H - 1) < (C : ℝ) + 1 := Nat.lt_floor_add_one _
        have hhalf : Real.exp (H - 1) / 2 ≥ Real.exp (H - 2) := by
          have : Real.exp (H - 1) = Real.exp (H - 2) * Real.exp 1 := by
            rw [← Real.exp_add]; ring_nf
          rw [this]
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp : 0 ≤ Real.exp (H - 2) := (Real.exp_pos _).le
          nlinarith
        have hC2R : (2 : ℝ) ≤ C := by exact_mod_cast hC2
        linarith
      calc H - 2 = Real.log (Real.exp (H - 2)) := (Real.log_exp _).symm
        _ ≤ Real.log C := Real.log_le_log (Real.exp_pos _) hC_ge
    have hA_log : Real.log A ≤ L + 1 := by
      have hA_le : (A : ℝ) ≤ Real.exp (L + 1) := Nat.floor_le (Real.exp_pos _).le
      calc Real.log A ≤ Real.log (Real.exp (L + 1)) :=
            Real.log_le_log (Nat.cast_pos.mpr hA1) hA_le
        _ = L + 1 := Real.log_exp _
    have hsplit : Finset.Icc 1 C = Finset.Icc 1 A ∪ Finset.Ioc A C := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A C) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    have hsub : ∑ d ∈ Finset.Ioc A C, ArithmeticFunction.vonMangoldt d / d =
        ∑ d ∈ Finset.Icc 1 C, ArithmeticFunction.vonMangoldt d / d -
          ∑ d ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt d / d := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    linarith
  have hpow_le :
      ∑ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / d ≤ 1 := by
    let P_q := (Finset.Icc 2 (Nat.sqrt C)).filter Nat.Prime
    let J_q : ℕ → Finset ℕ := fun q =>
      (Finset.Icc 2 C).filter (fun j => A < q ^ j ∧ q ^ j ≤ C)
    have hsub_sum :
        ∑ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d / d ≤
        ∑ q ∈ P_q, ∑ j ∈ J_q q, ArithmeticFunction.vonMangoldt (q ^ j) / (q ^ j : ℝ) := by
      have hnonneg : ∀ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
          0 ≤ ArithmeticFunction.vonMangoldt d / d := fun d _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
      let f_map : ℕ → ℕ := fun d => d.minFac
      have hcover :
          ∀ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
            ArithmeticFunction.vonMangoldt d ≠ 0 →
              ∃ q ∈ P_q, ∃ j ∈ J_q q, q ^ j = d := by
        intro d hd hnz
        have hd_mem := (Finset.mem_filter.mp hd).1
        have hd_np := (Finset.mem_filter.mp hd).2
        have hpp : IsPrimePow d := by
          by_contra hnot
          exact hnz (by rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hnot])
        rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨q, j, hq, hj, rfl⟩
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have : j = 1 := by omega
          subst this; simp at hd_np; exact hd_np hq
        have hd_oc := Finset.mem_Ioc.mp hd_mem
        have hq2 : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj2
        have hq_sq : q ≤ Nat.sqrt C := Nat.le_sqrt.mpr (by rw [← sq]; exact hq2.trans hd_oc.2)
        have hjC : j ≤ C := by
          have h2j : j < 2 ^ j := Nat.lt_two_pow_self
          have hpow2 : 2 ^ j ≤ q ^ j := Nat.pow_le_pow_left hq.two_le j
          omega
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hq_sq⟩, hq⟩,
          j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hjC⟩, hd_oc⟩, rfl⟩
      have hle_bi :
          ∑ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
            ArithmeticFunction.vonMangoldt d / d ≤
          ∑ d ∈ P_q.biUnion (fun q => (J_q q).image (fun j => q ^ j)),
            ArithmeticFunction.vonMangoldt d / d := by
        have hfilt :
            ∑ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
              ArithmeticFunction.vonMangoldt d / d =
            ∑ d ∈ ((Finset.Ioc A C).filter (fun d => ¬ d.Prime)).filter
                (fun d => ArithmeticFunction.vonMangoldt d ≠ 0),
              ArithmeticFunction.vonMangoldt d / d := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs with h
          · rfl
          · simp [not_not.mp h]
        rw [hfilt]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd1, hnz⟩
        rcases hcover d hd1 hnz with ⟨q, hq, j, hj, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
      have hbi_le : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ) (g : ℕ → ℝ), (∀ x, 0 ≤ g x) →
          ∑ x ∈ s.biUnion f, g x ≤ ∑ y ∈ s, ∑ x ∈ f y, g x := by
        intro s f g hg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert y s hy ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hy]
          have hu := Finset.sum_union_inter (s₁ := f y) (s₂ := s.biUnion f) (f := g)
          have hinter : 0 ≤ ∑ x ∈ f y ∩ s.biUnion f, g x :=
            Finset.sum_nonneg fun x _ => hg x
          linarith
      have himg_le : ∀ (s : Finset ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ), (∀ x, 0 ≤ g x) →
          ∑ x ∈ s.image f, g x ≤ ∑ y ∈ s, g (f y) := by
        intro s f g hg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert y s hy ih =>
          rw [Finset.image_insert, Finset.sum_insert hy]
          by_cases hmem : f y ∈ s.image f
          · rw [Finset.insert_eq_of_mem hmem]
            linarith [hg (f y)]
          · rw [Finset.sum_insert hmem]
            linarith
      refine hle_bi.trans ((hbi_le P_q (fun q => (J_q q).image (fun j => q ^ j))
        (fun d => ArithmeticFunction.vonMangoldt d / d) (fun d =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))).trans ?_)
      refine Finset.sum_le_sum fun q _ => ?_
      simpa only [Nat.cast_pow] using himg_le (J_q q) (fun j => q ^ j)
        (fun d => ArithmeticFunction.vonMangoldt d / d)
        (fun d => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
    have hinner_q : ∀ q ∈ P_q,
        ∑ j ∈ J_q q, ArithmeticFunction.vonMangoldt (q ^ j) / (q ^ j : ℝ) ≤
          Real.log C / Real.exp (L + 1) := by
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
      have hq_log_pos : 0 < Real.log q := Real.log_pos (by linarith)
      have hterm : ∀ j ∈ J_q q,
          ArithmeticFunction.vonMangoldt (q ^ j) / (q ^ j : ℝ) ≤
            Real.log q / Real.exp (L + 1) := by
        intro j hj
        have hj_mem := Finset.mem_filter.mp hj
        have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj_mem.1).1; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hj1,
          ArithmeticFunction.vonMangoldt_apply_prime hqp]
        refine div_le_div_of_nonneg_left hq_log_pos.le (Real.exp_pos _) ?_
        have hA_lt : Real.exp (L + 1) < (q ^ j : ℝ) := by
          have : (A : ℝ) + 1 ≤ (q ^ j : ℝ) := by exact_mod_cast hj_mem.2.1
          exact (Nat.lt_floor_add_one (Real.exp (L + 1))).trans_le this
        exact hA_lt.le
      have hcard_q : ((J_q q).card : ℝ) * Real.log q ≤ Real.log C := by
        by_cases hne : (J_q q).Nonempty
        · obtain ⟨jmax, hjmax_mem, hjmax_le⟩ := Finset.exists_max_image (J_q q) id hne
          have hcard_le : (J_q q).card ≤ jmax := by
            calc (J_q q).card ≤ (Finset.Icc 1 jmax).card := by
                  refine Finset.card_le_card fun j hj => Finset.mem_Icc.mpr ⟨?_, hjmax_le j hj⟩
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega
              _ = jmax := by simp
          have hjmax_pow : (q ^ jmax : ℝ) ≤ C := by
            exact_mod_cast (Finset.mem_filter.mp hjmax_mem).2.2
          have hlog_jmax : (jmax : ℝ) * Real.log q ≤ Real.log C := by
            rw [← Real.log_pow]
            exact Real.log_le_log (by positivity) hjmax_pow
          have hcardR : ((J_q q).card : ℝ) ≤ jmax := by exact_mod_cast hcard_le
          exact (mul_le_mul_of_nonneg_right hcardR hq_log_pos.le).trans hlog_jmax
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
          exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ C))
      calc ∑ j ∈ J_q q, ArithmeticFunction.vonMangoldt (q ^ j) / (q ^ j : ℝ)
          ≤ ∑ _j ∈ J_q q, Real.log q / Real.exp (L + 1) := Finset.sum_le_sum hterm
        _ = ((J_q q).card : ℝ) * Real.log q / Real.exp (L + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ Real.log C / Real.exp (L + 1) :=
            div_le_div_of_nonneg_right hcard_q (Real.exp_pos _).le
    have hPq_card : (P_q.card : ℝ) ≤ Real.exp ((H - 1) / 2) := by
      have h1 : P_q.card ≤ Nat.sqrt C :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (Nat.sqrt C : ℝ) ≤ Real.sqrt C := Real.nat_sqrt_le_real_sqrt
      have h3 : Real.sqrt C ≤ Real.exp ((H - 1) / 2) := by
        rw [Real.sqrt_le_iff]
        refine ⟨(Real.exp_pos _).le, ?_⟩
        rw [sq, ← Real.exp_add]
        have hadd : (H - 1) / 2 + (H - 1) / 2 = H - 1 := by ring
        rw [hadd]
        exact Nat.floor_le (Real.exp_pos _).le
      exact (by exact_mod_cast h1 : (P_q.card : ℝ) ≤ Nat.sqrt C).trans (h2.trans h3)
    have hlogC_le : Real.log C ≤ H := by
      have hC_le : (C : ℝ) ≤ Real.exp (H - 1) := Nat.floor_le (Real.exp_pos _).le
      calc Real.log C ≤ Real.log (Real.exp (H - 1)) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hC_le
        _ = H - 1 := Real.log_exp _
        _ ≤ H := by linarith
    have hexp_bound : Real.exp ((H - 1) / 2) * H / Real.exp (L + 1) ≤ 1 := by
      have hgap : L / 4 ≤ (L + 1) - (H - 1) / 2 := by linarith
      have hexp_div : Real.exp (L + 1) / Real.exp ((H - 1) / 2) ≥ Real.exp (L / 4) := by
        rw [← Real.exp_sub]
        exact Real.exp_le_exp.mpr hgap
      have hpow2 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 4) 2 (by linarith : 0 ≤ L)
      have hL2 : H ≤ (L / 4) ^ 2 / 2 := by
        have : (L / 4) ^ 2 / 2 = L ^ 2 / 32 := by ring
        rw [this]
        nlinarith [show 0 ≤ L - 100 by linarith]
      have hH_le_exp : H ≤ Real.exp (L / 4) := by
        have hpow2' : (4⁻¹ * L) ^ 2 / 2 ≤ Real.exp (4⁻¹ * L) := by
          simpa [Nat.factorial] using hpow2
        have h4 : 4⁻¹ * L = L / 4 := by ring
        rw [h4] at hpow2'
        exact hL2.trans hpow2'
      rw [div_le_one (Real.exp_pos _)]
      calc Real.exp ((H - 1) / 2) * H
          ≤ Real.exp ((H - 1) / 2) * Real.exp (L / 4) :=
            mul_le_mul_of_nonneg_left hH_le_exp (Real.exp_pos _).le
        _ = Real.exp ((H - 1) / 2 + L / 4) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (L + 1) := Real.exp_le_exp.mpr (by linarith)
    calc ∑ d ∈ (Finset.Ioc A C).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d / d
        ≤ ∑ q ∈ P_q, ∑ j ∈ J_q q, ArithmeticFunction.vonMangoldt (q ^ j) / (q ^ j : ℝ) :=
          hsub_sum
      _ ≤ ∑ _q ∈ P_q, (Real.log C / Real.exp (L + 1)) := Finset.sum_le_sum hinner_q
      _ = (P_q.card : ℝ) * Real.log C / Real.exp (L + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.exp ((H - 1) / 2) * H / Real.exp (L + 1) := by
          refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul hPq_card hlogC_le
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ C)))
            (Real.exp_pos _).le
      _ ≤ 1 := hexp_bound
  have hprime_sum_log :
      H - L - 11 ≤ ∑ q ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log q / q := by
    have hsplit_p := Finset.sum_filter_add_sum_filter_not (Finset.Ioc A C) Nat.Prime
      (fun d => ArithmeticFunction.vonMangoldt d / d)
    have hcong : ∑ q ∈ (Finset.Ioc A C).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt q / q =
        ∑ q ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log q / q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
    linarith
  have hprime_le_H :
      ∑ q ∈ (Finset.Ioc A C).filter Nat.Prime, Real.log q / q ≤
        H * ∑ q ∈ (Finset.Ioc A C).filter Nat.Prime, (1 : ℝ) / q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hq_le_C : (q : ℝ) ≤ Real.exp (H - 1) :=
      (by exact_mod_cast hq_mem.2 : (q : ℝ) ≤ C).trans (Nat.floor_le (Real.exp_pos _).le)
    have hlogq : Real.log q ≤ H := by
      calc Real.log q ≤ Real.log (Real.exp (H - 1)) := Real.log_le_log hq_pos hq_le_C
        _ = H - 1 := Real.log_exp _
        _ ≤ H := by linarith
    calc Real.log q / q = Real.log q * ((1 : ℝ) / q) := by ring
      _ ≤ H * ((1 : ℝ) / q) := mul_le_mul_of_nonneg_right hlogq (by positivity)
  have hmul_H : H * (0.47 / k) ≤
      H * ∑ q ∈ (Finset.Ioc A C).filter Nat.Prime, (1 : ℝ) / q := by
    have h48' : 0.48 * (H / k) ≤ H - L := by
      have := mul_le_mul_of_nonneg_right h48 hH_pos.le
      rw [div_mul_cancel₀ _ hH_pos.ne'] at this
      linarith [show 0.48 * (H / k) = 0.48 / k * H by ring]
    have h11' : 11 ≤ 0.01 * (H / k) := by
      have := mul_le_mul_of_nonneg_right h11.le hH_pos.le
      rw [div_mul_cancel₀ _ hH_pos.ne'] at this
      linarith [show 0.01 * (H / k) = 1e-2 / k * H by ring]
    have h47 : H * (0.47 / k) = 0.47 * (H / k) := by ring
    linarith
  exact le_of_mul_le_mul_left hmul_H hH_pos

lemma harmonic_Icc_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (b + 1 : ℝ) - Real.log a ≤ ∑ k ∈ Finset.Icc a b, (1 : ℝ) / k := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    rw [← Real.log_div (by positivity) ha_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (a + 1 : ℝ) / a)
    have hrhs : (a + 1 : ℝ) / a - 1 = 1 / a := by field_simp; ring
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1)]
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hstep : Real.log ((k + 1 : ℕ) + 1 : ℝ) - Real.log (k + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
      rw [← Real.log_div (by positivity) hk_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℝ) + 1) / (k + 1))
      have hrhs : ((k + 1 : ℝ) + 1) / (k + 1) - 1 = 1 / (k + 1 : ℝ) := by field_simp; ring
      push_cast at hle ⊢
      linarith
    push_cast at ih hstep ⊢
    linarith

lemma greedy_select (L : List ℕ) (hL : ∀ q ∈ L, 100 < q) (target : ℝ) (h0 : 0 ≤ target)
    (hsum : target ≤ (L.map (fun q : ℕ => (1 : ℝ) / (q : ℝ))).sum) :
    ∃ sub : List ℕ, sub.Sublist L ∧
      target ≤ (sub.map (fun q : ℕ => (1 : ℝ) / (q : ℝ))).sum ∧
      (sub.map (fun q : ℕ => (1 : ℝ) / (q : ℝ))).sum ≤ target + 0.01 := by
  induction L generalizing target with
  | nil =>
    simp at hsum
    have ht0 : target = 0 := le_antisymm hsum h0
    subst ht0
    exact ⟨[], List.nil_sublist [], by simp, by norm_num⟩
  | cons q rest ih =>
    by_cases hq : target ≤ (1 : ℝ) / (q : ℝ)
    · have hq100 : 100 < q := hL q (by simp)
      have hq_le : (1 : ℝ) / (q : ℝ) ≤ 0.01 := by
        have hqR : (100 : ℝ) ≤ q := by exact_mod_cast hq100.le
        rw [div_le_iff₀ (by positivity)]
        linarith
      refine ⟨[q], List.Sublist.cons_cons q (List.nil_sublist rest), ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hq
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
    · push Not at hq
      have h0' : 0 ≤ target - (1 : ℝ) / (q : ℝ) := by linarith
      have hsum' : target - (1 : ℝ) / (q : ℝ) ≤
          (rest.map (fun r : ℕ => (1 : ℝ) / (r : ℝ))).sum := by
        simp only [List.map_cons, List.sum_cons] at hsum
        linarith
      rcases ih (fun r hr => hL r (by simp [hr])) (target - (1 : ℝ) / (q : ℝ)) h0' hsum' with
        ⟨sub, hsub, hlo, hhi⟩
      refine ⟨q :: sub, List.Sublist.cons_cons q hsub, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; linarith
      · simp only [List.map_cons, List.sum_cons]; linarith

lemma dyadic_box_of_prime {L H : ℝ} {q : ℕ} (hq2 : 2 < q)
    (hq_lo : Real.exp (L + 1) < (q : ℝ)) (hq_hi : (q : ℝ) ≤ Real.exp (H - 1)) :
    let X := (2 : ℝ) ^ ⌈Real.log (q : ℝ) / Real.log 2⌉₊
    X / 2 < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ L ≤ Real.log X ∧ Real.log X ≤ H := by
  intro X
  set m := ⌈Real.log (q : ℝ) / Real.log 2⌉₊
  have hq2R : (2 : ℝ) < q := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < q := by linarith only [hq2R]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : 1 ≤ m :=
    Nat.ceil_pos.mpr (div_pos (Real.log_pos (by linarith only [hq2R])) hlog2_pos)
  have hX_lo : X / 2 < (q : ℝ) := by
    have hm_lt : (m : ℝ) - 1 < Real.log (q : ℝ) / Real.log 2 := by
      have h1 := Nat.ceil_lt_add_one
        (div_pos (Real.log_pos (by linarith only [hq2R])) hlog2_pos).le
      linarith only [h1]
    have hm1 : ((m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (q : ℝ) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
      rw [hcast, ← lt_div_iff₀ hlog2_pos]
      exact hm_lt
    have hX_pos : 0 < X := pow_pos (by norm_num) m
    rw [← Real.log_lt_log_iff (by linarith only [hX_pos]) hq_pos]
    have hX_div : X / 2 = (2 : ℝ) ^ (m - 1) := by
      have hXm : X = (2 : ℝ) ^ m := rfl
      have : X = (2 : ℝ) ^ (m - 1) * 2 := by
        rw [hXm]; conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
      rw [this]; ring
    rw [hX_div, Real.log_pow]
    exact hm1
  have hX_hi : (q : ℝ) ≤ X := by
    have hm_ge : Real.log (q : ℝ) / Real.log 2 ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ hlog2_pos] at hm_ge
    have hX_pos : 0 < X := pow_pos (by norm_num) m
    rw [← Real.log_le_log_iff hq_pos hX_pos, Real.log_pow]
    exact hm_ge
  have hlogX_lo : L ≤ Real.log X := by
    have hlogq_lo : L + 1 < Real.log (q : ℝ) := by
      rw [← Real.log_exp (L + 1)]
      exact Real.log_lt_log (Real.exp_pos _) hq_lo
    have hlogq_X : Real.log (q : ℝ) ≤ Real.log X := Real.log_le_log hq_pos hX_hi
    linarith only [hlogq_lo, hlogq_X]
  have hlogX_hi : Real.log X ≤ H := by
    have hX_pos : 0 < X := pow_pos (by norm_num) m
    have hlogX_div : Real.log X - Real.log 2 < Real.log (q : ℝ) := by
      rw [← Real.log_div hX_pos.ne' (by norm_num)]
      exact Real.log_lt_log (by linarith only [hX_pos]) hX_lo
    have hlogq_hi : Real.log (q : ℝ) ≤ H - 1 := by
      rw [← Real.log_exp (H - 1)]
      exact Real.log_le_log hq_pos hq_hi
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    linarith only [hlogX_div, hlogq_hi, hlog2_lt]
  exact ⟨hX_lo, hX_hi, hlogX_lo, hlogX_hi⟩

/-- **(B3)** Selection of prime set `P` with `4 log ℓ + 2 ≤ ∑_{q ∈ P} 1/q ≤ 4 log ℓ + 2.01`
(Section 8.2). -/
theorem B3_prime_selection (p : ℕ) (hp : p.Prime) (hℓ : 250 ≤ Real.log (Real.log p)) :
    ∃ (P : Finset ℕ) (k_of : ℕ → ℕ),
      (∀ q ∈ P, q.Prime ∧ 100 < q ∧ (q : ℝ) ≤ Real.exp ((Real.log p) ^ (0.90 : ℝ)) ∧
        (Real.log p) ^ (0.10 : ℝ) ≤ (k_of q : ℝ) ∧ (k_of q : ℝ) ≤ (Real.log p) ^ (0.31 : ℝ) ∧
        let X := (2 : ℝ) ^ ⌈Real.log (q : ℝ) / Real.log 2⌉₊
        X / 2 < (q : ℝ) ∧ (q : ℝ) ≤ X ∧
        Real.log p / (2 * (k_of q : ℝ) - 0.02) ≤ Real.log X ∧
        Real.log X ≤ Real.log p / (2 * (k_of q : ℝ) - 0.98)) ∧
      4 * Real.log (Real.log (Real.log p)) + 2 ≤ ∑ q ∈ P, (1 : ℝ) / q ∧
      ∑ q ∈ P, (1 : ℝ) / q ≤ 4 * Real.log (Real.log (Real.log p)) + 2.01 := by
  set x := Real.log p
  set ℓ := Real.log x
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_ge : Real.exp 250 ≤ x := by
    have : x = Real.exp ℓ := (Real.exp_log (Real.log_pos (by exact_mod_cast hp.one_lt))).symm
    rw [this]; exact Real.exp_le_exp.mpr hℓ
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 250) hx_ge
  have hx_pow_eq : ∀ c : ℝ, x ^ c = Real.exp (c * ℓ) := fun c => by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hx010_ge : (10 ^ 9 : ℝ) ≤ x ^ (0.10 : ℝ) := by
    rw [hx_pow_eq]
    have hexp1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hexp25 : (2.718 : ℝ) ^ 25 ≤ Real.exp 25 := by
      calc (2.718 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) hexp1 25
        _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
    exact (by norm_num : (10 ^ 9 : ℝ) ≤ (2.718 : ℝ) ^ 25).trans
      (hexp25.trans (Real.exp_le_exp.mpr (by linarith only [hℓ])))
  have hx038_ge : 200 * ℓ ≤ x ^ (0.38 : ℝ) := by
    rw [hx_pow_eq]
    have h4 := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 0.38) 4 hℓ_pos.le
    have hℓ3 : (250 : ℝ) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by norm_num) hℓ 3
    have hnum : 200 * ℓ ≤ (0.38 * ℓ) ^ 4 / (Nat.factorial 4 : ℝ) := by
      nlinarith [show (0.38 : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) * 250 ^ 3 ≥ 200 by norm_num]
    exact hnum.trans h4
  have hx069_ge : 200 * x ^ (0.31 : ℝ) * ℓ ≤ x ^ (0.69 : ℝ) := by
    have hadd : x ^ (0.69 : ℝ) = x ^ (0.38 : ℝ) * x ^ (0.31 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hadd]
    calc 200 * x ^ (0.31 : ℝ) * ℓ = (200 * ℓ) * x ^ (0.31 : ℝ) := by ring
      _ ≤ x ^ (0.38 : ℝ) * x ^ (0.31 : ℝ) :=
          mul_le_mul_of_nonneg_right hx038_ge (Real.rpow_nonneg hx_pos.le _)
  set k_lo := ⌈x ^ (0.10 : ℝ)⌉₊
  set k_hi := ⌊x ^ (0.31 : ℝ)⌋₊
  have hk_lo_pos : 1 ≤ k_lo := Nat.ceil_pos.mpr (by linarith)
  have hk_lo_le_hi : k_lo ≤ k_hi := by
    have h1 : (k_lo : ℝ) < x ^ (0.10 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : x ^ (0.31 : ℝ) - 1 < k_hi := Nat.sub_one_lt_floor _
    have hgap : x ^ (0.10 : ℝ) + 2 ≤ x ^ (0.31 : ℝ) := by
      have hx021 : (10 ^ 9 : ℝ) ≤ x ^ (0.21 : ℝ) := by
        rw [hx_pow_eq]
        have hexp1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hexp25 : (2.718 : ℝ) ^ 25 ≤ Real.exp 25 := by
          calc (2.718 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) hexp1 25
            _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
        exact (by norm_num : (10 ^ 9 : ℝ) ≤ (2.718 : ℝ) ^ 25).trans
          (hexp25.trans (Real.exp_le_exp.mpr (by linarith only [hℓ])))
      have hmul : x ^ (0.31 : ℝ) = x ^ (0.21 : ℝ) * x ^ (0.10 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [hmul]
      have hx010_pos : 0 ≤ x ^ (0.10 : ℝ) := Real.rpow_nonneg hx_pos.le _
      nlinarith only [hx021, hx010_ge, hx010_pos]
    have hlt : (k_lo : ℝ) < (k_hi : ℝ) + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  let Lk : ℕ → ℝ := fun k => x / (2 * k - 0.02)
  let Hk : ℕ → ℝ := fun k => x / (2 * k - 0.98)
  let box : ℕ → Finset ℕ := fun k =>
    (Finset.Ioc ⌊Real.exp (Lk k + 1)⌋₊ ⌊Real.exp (Hk k - 1)⌋₊).filter Nat.Prime
  have hk_range : ∀ k ∈ Finset.Icc k_lo k_hi,
      x ^ (0.10 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x ^ (0.31 : ℝ) := by
    intro k hk
    have hmem := Finset.mem_Icc.mp hk
    refine ⟨?_, ?_⟩
    · exact (Nat.le_ceil _).trans (by exact_mod_cast hmem.1)
    · have hmem2 : (k : ℝ) ≤ k_hi := by exact_mod_cast hmem.2
      exact hmem2.trans (Nat.floor_le (by positivity))
  have hbox_disj : Set.PairwiseDisjoint (Finset.Icc k_lo k_hi : Set ℕ) box := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hq₁_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1
    have hq₂_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1
    have hlt_ord : ∀ a b : ℕ, a ∈ Finset.Icc k_lo k_hi → b ∈ Finset.Icc k_lo k_hi → a < b →
        Hk b ≤ Lk a := by
      intro a b ha hb hab
      have ha_r := hk_range a ha
      have hb_r := hk_range b hb
      have ha1 : (1 : ℝ) ≤ a := (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans ha_r.1)
      have hb1 : (1 : ℝ) ≤ b := (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans hb_r.1)
      have habR : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      refine div_le_div_of_nonneg_left hx_pos.le (by linarith) (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hHk2 : Hk k₂ ≤ Lk k₁ := hlt_ord k₁ k₂ hk₁ hk₂ hlt
      have h1 : (q : ℝ) ≤ Real.exp (Hk k₂ - 1) := by
        have hq2' : (q : ℝ) ≤ ⌊Real.exp (Hk k₂ - 1)⌋₊ := by exact_mod_cast hq₂_mem.2
        exact hq2'.trans (Nat.floor_le (Real.exp_pos _).le)
      have h2 : Real.exp (Lk k₁ + 1) < (q : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq₁_mem.1)
      have h3 : Real.exp (Lk k₁ + 1) < Real.exp (Hk k₂ - 1) := h2.trans_le h1
      rw [Real.exp_lt_exp] at h3
      linarith
    · have hHk1 : Hk k₁ ≤ Lk k₂ := hlt_ord k₂ k₁ hk₂ hk₁ hgt
      have h1 : (q : ℝ) ≤ Real.exp (Hk k₁ - 1) := by
        have hq1' : (q : ℝ) ≤ ⌊Real.exp (Hk k₁ - 1)⌋₊ := by exact_mod_cast hq₁_mem.2
        exact hq1'.trans (Nat.floor_le (Real.exp_pos _).le)
      have h2 : Real.exp (Lk k₂ + 1) < (q : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq₂_mem.1)
      have h3 : Real.exp (Lk k₂ + 1) < Real.exp (Hk k₁ - 1) := h2.trans_le h1
      rw [Real.exp_lt_exp] at h3
      linarith
  have hbox_mass : ∀ k ∈ Finset.Icc k_lo k_hi,
      0.47 / (k : ℝ) ≤ ∑ q ∈ box k, (1 : ℝ) / q := by
    intro k hk
    have hk_r := hk_range k hk
    have hk1 : (1 : ℝ) ≤ k := (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans hk_r.1)
    have hk_pos : (0 : ℝ) < k := by linarith
    have hL100 : 100 ≤ Lk k := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : 100 * (2 * (k : ℝ) - 0.02) ≤ 200 * x ^ (0.31 : ℝ) := by nlinarith [hk_r.2]
      have h2 : 200 * x ^ (0.31 : ℝ) ≤ x ^ (0.69 : ℝ) := by nlinarith [hx069_ge, hℓ]
      have h3 : x ^ (0.69 : ℝ) ≤ x := by
        conv_rhs => rw [← Real.rpow_one x]
        rw [hx_pow_eq, hx_pow_eq]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hH32 : Hk k ≤ 3 * Lk k / 2 := by
      have h2k1 : 0 < 2 * (k : ℝ) - 0.98 := by linarith
      have h2k2 : 0 < 2 * (k : ℝ) - 0.02 := by linarith
      simp only [Hk, Lk]
      rw [show 3 * (x / (2 * (k : ℝ) - 0.02)) / 2 = (3 * x) / (2 * (2 * k - 0.02)) by
        field_simp [h2k2.ne']]
      rw [div_le_div_iff₀ h2k1 (by positivity)]
      have : (2 : ℝ) * (k : ℝ) - 0.02 ≤ 3 / 2 * (2 * (k : ℝ) - 0.98) := by linarith
      nlinarith
    have hHL_diff : Hk k - Lk k = 0.96 * x / ((2 * k - 0.98) * (2 * k - 0.02)) := by
      have h2k1 : 0 < 2 * (k : ℝ) - 0.98 := by linarith
      have h2k2 : 0 < 2 * (k : ℝ) - 0.02 := by linarith
      simp only [Hk, Lk]; field_simp [h2k1.ne', h2k2.ne']; ring
    have hHL : Lk k + 3 ≤ Hk k := by
      have h2k1 : 0 < 2 * (k : ℝ) - 0.98 := by linarith
      have h2k2 : 0 < 2 * (k : ℝ) - 0.02 := by linarith
      have hden : (2 * (k : ℝ) - 0.98) * (2 * (k : ℝ) - 0.02) ≤ 4 * x ^ (0.62 : ℝ) := by
        have h1 : 2 * (k : ℝ) - 0.98 ≤ 2 * x ^ (0.31 : ℝ) := by linarith [hk_r.2]
        have h2 : 2 * (k : ℝ) - 0.02 ≤ 2 * x ^ (0.31 : ℝ) := by linarith [hk_r.2]
        have h3 := mul_le_mul h1 h2 h2k2.le (by positivity)
        have hadd : x ^ (0.31 : ℝ) * x ^ (0.31 : ℝ) = x ^ (0.62 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        linarith [h3, hadd]
      have hlow : 3 ≤ 0.96 * x / (4 * x ^ (0.62 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : x ^ (0.38 : ℝ) * x ^ (0.62 : ℝ) = x := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have h38 : 12.5 ≤ x ^ (0.38 : ℝ) := by linarith [hx038_ge, hℓ]
        nlinarith [hmul, Real.rpow_pos_of_pos hx_pos (0.62 : ℝ)]
      have hdiv_le : 0.96 * x / (4 * x ^ (0.62 : ℝ)) ≤ Hk k - Lk k := by
        rw [hHL_diff]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos h2k1 h2k2) hden
      linarith
    have h48 : 0.48 / k ≤ (Hk k - Lk k) / Hk k := by
      have h2k1 : 0 < 2 * (k : ℝ) - 0.98 := by linarith
      have h2k2 : 0 < 2 * (k : ℝ) - 0.02 := by linarith
      have hEq : (Hk k - Lk k) / Hk k = 0.96 / (2 * k - 0.02) := by
        simp only [Hk, Lk]; field_simp [hx_pos.ne', h2k1.ne', h2k2.ne']; ring
      rw [hEq, div_le_div_iff₀ hk_pos h2k2]
      linarith
    have h11 : 11 / Hk k < 0.01 / k := by
      have hEq : 11 / Hk k = 11 * (2 * k - 0.98) / x := by
        simp only [Hk]; field_simp
      rw [hEq, div_lt_div_iff₀ hx_pos hk_pos]
      have h1 : 11 * (2 * (k : ℝ) - 0.98) * k ≤ 22 * x ^ (0.62 : ℝ) := by
        have hk2 : (k : ℝ) * k ≤ x ^ (0.31 : ℝ) * x ^ (0.31 : ℝ) :=
          mul_le_mul hk_r.2 hk_r.2 hk_pos.le (by positivity)
        have hadd : x ^ (0.31 : ℝ) * x ^ (0.31 : ℝ) = x ^ (0.62 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith
      have h2 : 22 * x ^ (0.62 : ℝ) < 0.01 * x := by
        have hmul : x ^ (0.38 : ℝ) * x ^ (0.62 : ℝ) = x := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have h38 : 2200 < x ^ (0.38 : ℝ) := by linarith [hx038_ge, hℓ]
        nlinarith [hmul, Real.rpow_pos_of_pos hx_pos (0.62 : ℝ)]
      linarith
    exact prime_recip_box_lower hL100 hHL hH32 hk_pos h11 h48
  set U := (Finset.Icc k_lo k_hi).biUnion box
  have hU_mass : 4 * Real.log ℓ + 2 ≤ ∑ q ∈ U, (1 : ℝ) / q := by
    have hsum_eq : ∑ q ∈ U, (1 : ℝ) / q =
        ∑ k ∈ Finset.Icc k_lo k_hi, ∑ q ∈ box k, (1 : ℝ) / q :=
      Finset.sum_biUnion hbox_disj
    have hharm : 0.21 * ℓ - Real.log 2 ≤ ∑ k ∈ Finset.Icc k_lo k_hi, (1 : ℝ) / k := by
      have h1 := harmonic_Icc_lower hk_lo_pos hk_lo_le_hi
      have hhi_log : 0.31 * ℓ ≤ Real.log ((k_hi : ℝ) + 1) := by
        have hlt : x ^ (0.31 : ℝ) < (k_hi : ℝ) + 1 := Nat.lt_floor_add_one _
        calc 0.31 * ℓ = Real.log (x ^ (0.31 : ℝ)) := (Real.log_rpow hx_pos (0.31 : ℝ)).symm
          _ ≤ Real.log ((k_hi : ℝ) + 1) := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hlt.le
      have hlo_log : Real.log (k_lo : ℝ) ≤ 0.10 * ℓ + Real.log 2 := by
        have hlt : (k_lo : ℝ) ≤ 2 * x ^ (0.10 : ℝ) := by
          have : (k_lo : ℝ) < x ^ (0.10 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith [show (1 : ℝ) ≤ x ^ (0.10 : ℝ) by linarith]
        calc Real.log (k_lo : ℝ) ≤ Real.log (2 * x ^ (0.10 : ℝ)) :=
              Real.log_le_log (Nat.cast_pos.mpr hk_lo_pos) hlt
          _ = Real.log 2 + Real.log (x ^ (0.10 : ℝ)) :=
              Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne'
          _ = 0.10 * ℓ + Real.log 2 := by rw [Real.log_rpow hx_pos (0.10 : ℝ)]; ring
      linarith
    have htotal : 0.47 * (0.21 * ℓ - Real.log 2) ≤ ∑ q ∈ U, (1 : ℝ) / q := by
      rw [hsum_eq]
      calc 0.47 * (0.21 * ℓ - Real.log 2)
          ≤ 0.47 * ∑ k ∈ Finset.Icc k_lo k_hi, (1 : ℝ) / k := by linarith
        _ = ∑ k ∈ Finset.Icc k_lo k_hi, (0.47 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ Finset.Icc k_lo k_hi, ∑ q ∈ box k, (1 : ℝ) / q :=
            Finset.sum_le_sum hbox_mass
    have hlogℓ : 4 * Real.log ℓ + 2 ≤ 0.47 * (0.21 * ℓ - Real.log 2) := by
      have hlog250 : Real.log 250 ≤ 8 * Real.log 2 := by
        have hle : (250 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        calc Real.log 250 ≤ Real.log ((2 : ℝ) ^ 8) := Real.log_le_log (by norm_num) hle
          _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hlog_step : Real.log ℓ ≤ Real.log 250 + (ℓ / 250 - 1) := by
        have hdiv : Real.log ℓ - Real.log 250 = Real.log (ℓ / 250) :=
          (Real.log_div hℓ_pos.ne' (by norm_num)).symm
        have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < ℓ / 250)
        linarith
      have hlog2 : Real.log 2 < 0.69315 := Real.log_two_lt_d9.trans (by norm_num)
      linarith
    exact hlogℓ.trans htotal
  have hU_gt100 : ∀ q ∈ U, 100 < q := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨k, hk, hqk⟩
    have hq_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hqk).1
    have hk_r := hk_range k hk
    have hk1 : (1 : ℝ) ≤ k := (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans hk_r.1)
    have hL100 : 100 ≤ Lk k := by
      rw [le_div_iff₀ (by linarith only [hk1])]
      have h1 : 100 * (2 * (k : ℝ) - 0.02) ≤ 200 * x ^ (0.31 : ℝ) := by linarith only [hk_r.2]
      have h2 : 200 * x ^ (0.31 : ℝ) ≤ x ^ (0.69 : ℝ) := by
        have : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
        nlinarith only [hx069_ge, this, Real.rpow_nonneg hx_pos.le (0.31 : ℝ)]
      have h3 : x ^ (0.69 : ℝ) ≤ x := by
        conv_rhs => rw [← Real.rpow_one x]
        rw [hx_pow_eq, hx_pow_eq]
        exact Real.exp_le_exp.mpr (by linarith only [hℓ_pos])
      linarith only [h1, h2, h3]
    have h100_exp : (100 : ℝ) < Real.exp (Lk k + 1) := by
      have hexp1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hexp10 : (2.718 : ℝ) ^ 10 ≤ Real.exp 10 := by
        calc (2.718 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp1 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have hnum : (100 : ℝ) < (2.718 : ℝ) ^ 10 := by norm_num
      exact hnum.trans_le (hexp10.trans (Real.exp_le_exp.mpr (by linarith only [hL100])))
    have hq_gt : (100 : ℝ) < q :=
      h100_exp.trans ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq_mem.1))
    exact_mod_cast hq_gt
  have htarget_pos : 0 ≤ 4 * Real.log ℓ + 2 := by
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    linarith
  have hlist_sum : 4 * Real.log ℓ + 2 ≤
      (U.toList.map (fun q : ℕ => (1 : ℝ) / (q : ℝ))).sum := by
    rw [← List.sum_toFinset _ U.nodup_toList]
    simpa using hU_mass
  rcases greedy_select U.toList (fun q hq => hU_gt100 q (Finset.mem_toList.mp hq))
      (4 * Real.log ℓ + 2) htarget_pos hlist_sum with
    ⟨sub, hsub_sl, hsub_lo, hsub_hi⟩
  have hsub_nodup : sub.Nodup := hsub_sl.nodup U.nodup_toList
  let P := sub.toFinset
  have hP_sum : ∑ q ∈ P, (1 : ℝ) / q =
      (sub.map (fun q : ℕ => (1 : ℝ) / (q : ℝ))).sum := by
    rw [List.sum_toFinset _ hsub_nodup]
  have hP_sub : P ⊆ U := by
    intro q hq
    exact Finset.mem_toList.mp (hsub_sl.subset (List.mem_toFinset.mp hq))
  let k_of : ℕ → ℕ := fun q =>
    if h : ∃ k ∈ Finset.Icc k_lo k_hi, q ∈ box k then Classical.choose h else k_lo
  refine ⟨P, k_of, ?_, hP_sum ▸ hsub_lo, hP_sum ▸ (hsub_hi.trans_eq (by ring))⟩
  intro q hq
  have hqU : q ∈ U := hP_sub hq
  have hex : ∃ k ∈ Finset.Icc k_lo k_hi, q ∈ box k := Finset.mem_biUnion.mp hqU
  have hk_mem : k_of q ∈ Finset.Icc k_lo k_hi := by
    dsimp only [k_of]; rw [dite_eq_left hex]
    exact (Classical.choose_spec hex).1
  have hq_box : q ∈ box (k_of q) := by
    dsimp only [k_of]; rw [dite_eq_left hex]
    exact (Classical.choose_spec hex).2
  have hq_p : q.Prime := (Finset.mem_filter.mp hq_box).2
  have hq_oc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_box).1
  have hk_r := hk_range (k_of q) hk_mem
  have hq_gt100 : 100 < q := hU_gt100 q hqU
  have hq_exp_lo : Real.exp (Lk (k_of q) + 1) < (q : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq_oc.1)
  have hq_exp_hi : (q : ℝ) ≤ Real.exp (Hk (k_of q) - 1) := by
    have hq_oc2 : (q : ℝ) ≤ ⌊Real.exp (Hk (k_of q) - 1)⌋₊ := by exact_mod_cast hq_oc.2
    exact hq_oc2.trans (Nat.floor_le (Real.exp_pos _).le)
  have hq_x090 : (q : ℝ) ≤ Real.exp (x ^ (0.90 : ℝ)) := by
    refine hq_exp_hi.trans (Real.exp_le_exp.mpr ?_)
    have hH_le : Hk (k_of q) ≤ x ^ (0.90 : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k_of q :=
        (by norm_num : (1 : ℝ) ≤ 10 ^ 9).trans (hx010_ge.trans hk_r.1)
      have hden : x ^ (0.10 : ℝ) ≤ 2 * (k_of q : ℝ) - 0.98 := by linarith [hk_r.1]
      have hdiv : x / (2 * (k_of q : ℝ) - 0.98) ≤ x / x ^ (0.10 : ℝ) :=
        div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hx_pos _) hden
      have hadd : x / x ^ (0.10 : ℝ) = x ^ (0.90 : ℝ) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos]
        norm_num
      exact hdiv.trans_eq hadd
    linarith
  have hdy := dyadic_box_of_prime (by omega : 2 < q) hq_exp_lo hq_exp_hi
  exact ⟨hq_p, hq_gt100, hq_x090, hk_r.1, hk_r.2, hdy.1, hdy.2.1, hdy.2.2.1, hdy.2.2.2⟩

/-! ### Section 8.3: Reciprocal exponential sum with a real endpoint (`(B4)`) -/

lemma alternating_choose_sum (t r : ℕ) (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (t.choose k : ℝ) =
      (-1 : ℝ) ^ r * ((t - 1).choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : t.choose (r + 1) = (t - 1).choose r + (t - 1).choose (r + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht]
      rw [Nat.choose_succ_succ]
    rw [hch]
    push_cast
    ring

lemma prod_dvd_iff_subset_primes (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (D : Finset ℕ) (hDP : D ⊆ P) (n : ℕ) :
    (∏ q ∈ D, q) ∣ n ↔ ∀ q ∈ D, q ∣ n := by
  constructor
  · intro h q hq
    exact (Finset.dvd_prod_of_mem _ hq).trans h
  · intro h
    induction D using Finset.induction_on with
    | empty => simp
    | @insert q D hq ih =>
      rw [Finset.prod_insert hq]
      have hqp : q.Prime := hP q (hDP (Finset.mem_insert_self q D))
      have hcop : Nat.Coprime q (∏ r ∈ D, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hrp : r.Prime := hP r (hDP (Finset.mem_insert_of_mem hr))
        have hne : q ≠ r := fun heq => hq (heq ▸ hr)
        exact (hqp.coprime_iff_not_dvd).mpr fun hdvd =>
          hne ((hrp.dvd_iff_eq hqp.ne_one).mp hdvd).symm
      exact hcop.mul_dvd_of_dvd_of_dvd (h q (Finset.mem_insert_self q D))
        (ih (Finset.Subset.trans (Finset.subset_insert q D) hDP)
          (fun r hr => h r (Finset.mem_insert_of_mem hr)))

lemma sum_powersetCard_dvd_eq_choose (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (n k : ℕ) :
    ∑ D ∈ P.powersetCard k, (if (∏ q ∈ D, q) ∣ n then (1 : ℝ) else 0) =
      ((P.filter (fun q => q ∣ n)).card.choose k : ℝ) := by
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  congr 1
  refine congrArg Finset.card ?_
  ext D
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hDP, hcard⟩, hdvd⟩
    refine ⟨fun q hq => Finset.mem_filter.mpr ⟨hDP hq, ?_⟩, hcard⟩
    exact (prod_dvd_iff_subset_primes P hP D hDP n).mp hdvd q hq
  · rintro ⟨hsub, hcard⟩
    have hDP : D ⊆ P := fun q hq => (Finset.mem_filter.mp (hsub hq)).1
    refine ⟨⟨hDP, hcard⟩, ?_⟩
    exact (prod_dvd_iff_subset_primes P hP D hDP n).mpr
      fun q hq => (Finset.mem_filter.mp (hsub hq)).2

lemma sum_powersetCard_prod_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ q ∈ P, 0 ≤ f q) (k : ℕ) :
    (k.factorial : ℝ) * ∑ D ∈ P.powersetCard k, ∏ q ∈ D, f q ≤ (∑ q ∈ P, f q) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ D ∈ P.powersetCard (k + 1), ∏ q ∈ D, f q ≤
        (∑ q ∈ P, f q) * ∑ D' ∈ P.powersetCard k, ∏ r ∈ D', f r := by
      have hleft : ((k + 1 : ℕ) : ℝ) * ∑ D ∈ P.powersetCard (k + 1), ∏ q ∈ D, f q =
          ∑ D ∈ P.powersetCard (k + 1), ∑ q ∈ D, f q * ∏ r ∈ D.erase q, f r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D hD => ?_
        have hcard := (Finset.mem_powersetCard.mp hD).2
        have hterm : ∀ q ∈ D, f q * ∏ r ∈ D.erase q, f r = ∏ r ∈ D, f r :=
          fun q hq => Finset.mul_prod_erase D f hq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      have hpair :
          ∑ D ∈ P.powersetCard (k + 1), ∑ q ∈ D, f q * ∏ r ∈ D.erase q, f r =
          ∑ D' ∈ P.powersetCard k, ∑ q ∈ P \ D', f q * ∏ r ∈ D', f r := by
        have h1 := Finset.sum_sigma' (P.powersetCard (k + 1)) (fun D => D)
          (fun D q => f q * ∏ r ∈ D.erase q, f r)
        have h2 := Finset.sum_sigma' (P.powersetCard k) (fun D' => P \ D')
          (fun D' q => f q * ∏ r ∈ D', f r)
        rw [h1, h2]
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨D, q⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          refine ⟨⟨Finset.Subset.trans (Finset.erase_subset q D) hp.1.1, ?_⟩,
            hp.1.1 hp.2, Finset.notMem_erase q D⟩
          rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
        · rintro ⟨D₁, q₁⟩ hp₁ ⟨D₂, q₂⟩ hp₂ h
          simp only [Finset.mem_sigma] at hp₁ hp₂
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨hD, hq⟩
          have hq' : q₁ = q₂ := eq_of_heq hq
          subst hq'
          have h1 : insert q₁ (D₁.erase q₁) = D₁ := Finset.insert_erase hp₁.2
          have h2 : insert q₁ (D₂.erase q₁) = D₂ := Finset.insert_erase hp₂.2
          have hD' : D₁ = D₂ := by
            ext x
            have := congrArg (fun S => x ∈ insert q₁ S) hD
            simpa [h1, h2] using this
          subst hD'
          rfl
        · rintro ⟨D', q⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
          refine ⟨⟨insert q D', q⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            exact ⟨⟨Finset.insert_subset hp.2.1 hp.1.1,
              by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩,
              Finset.mem_insert_self q D'⟩
          · ext <;> simp [Finset.erase_insert hp.2.2]
        · intro ⟨D, q⟩ _
          rfl
      calc ((k + 1 : ℕ) : ℝ) * ∑ D ∈ P.powersetCard (k + 1), ∏ q ∈ D, f q
          = ∑ D' ∈ P.powersetCard k, ∑ q ∈ P \ D', f q * ∏ r ∈ D', f r :=
            hleft.trans hpair
        _ ≤ ∑ D' ∈ P.powersetCard k, ∑ q ∈ P, f q * ∏ r ∈ D', f r := by
            refine Finset.sum_le_sum fun D' hD' => ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
            intro q hq _
            have hD'P := (Finset.mem_powersetCard.mp hD').1
            exact mul_nonneg (hf q hq) (Finset.prod_nonneg fun r hr => hf r (hD'P hr))
        _ = (∑ q ∈ P, f q) * ∑ D' ∈ P.powersetCard k, ∏ r ∈ D', f r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun D' _ => ?_
            rw [← Finset.sum_mul, mul_comm]
    calc ((k + 1).factorial : ℝ) * ∑ D ∈ P.powersetCard (k + 1), ∏ q ∈ D, f q
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) *
            ∑ D ∈ P.powersetCard (k + 1), ∏ q ∈ D, f q) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (k.factorial : ℝ) * ((∑ q ∈ P, f q) * ∑ D' ∈ P.powersetCard k, ∏ r ∈ D', f r) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ q ∈ P, f q) * ((k.factorial : ℝ) * ∑ D' ∈ P.powersetCard k, ∏ r ∈ D', f r) := by
          ring
      _ ≤ (∑ q ∈ P, f q) * (∑ q ∈ P, f q) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ q ∈ P, f q) ^ (k + 1) := (pow_succ' _ _).symm

lemma sum_choose_le_one_add_pow (N r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (N.choose k : ℝ) ≤ (1 + (N : ℝ)) ^ r := by
  have h1 : ∀ k ∈ Finset.range (r + 1), (N.choose k : ℝ) ≤ (r.choose k : ℝ) * (N : ℝ) ^ k := by
    intro k hk
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hr1 : (1 : ℝ) ≤ r.choose k := by exact_mod_cast Nat.choose_pos hk_le
    have hNk : (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by
      have hmul : k.factorial * N.choose k ≤ N ^ k := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow N k
      have hmulR : (k.factorial : ℝ) * (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast hmul
      have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      nlinarith [show (0 : ℝ) ≤ N.choose k by positivity]
    calc (N.choose k : ℝ) ≤ (N : ℝ) ^ k := hNk
      _ ≤ (r.choose k : ℝ) * (N : ℝ) ^ k := by
          simpa using mul_le_mul_of_nonneg_right hr1 (by positivity)
  calc ∑ k ∈ Finset.range (r + 1), (N.choose k : ℝ)
      ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (N : ℝ) ^ k := Finset.sum_le_sum h1
    _ = ((N : ℝ) + 1) ^ r := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (1 + (N : ℝ)) ^ r := by ring

lemma bonferroni_avoid_card (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (Y : ℝ) (hY : 0 ≤ Y)
    (m : ℕ) (hm : 8 * (∑ q ∈ P, (1 : ℝ) / q) ≤ 2 * m) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => ∀ q ∈ P, ¬ q ∣ n)).card : ℝ) ≤
      Y * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) + Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
        (1 + (P.card : ℝ)) ^ (2 * m) := by
  set r := 2 * m
  set lam := ∑ q ∈ P, (1 : ℝ) / q
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun q _ => by positivity
  let S_avoid := (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => ∀ q ∈ P, ¬ q ∣ n)
  let f : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k *
      ∑ D ∈ P.powersetCard k, if (∏ q ∈ D, q) ∣ n then (1 : ℝ) else 0
  have hf_ge : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      (if ∀ q ∈ P, ¬ q ∣ n then (1 : ℝ) else 0) ≤ f n := by
    intro n _
    have hsum_f : f n = ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ k * ((P.filter (fun q => q ∣ n)).card.choose k : ℝ) := by
      simp only [f]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_powersetCard_dvd_eq_choose P hP n k]
    rw [hsum_f]
    by_cases hnav : ∀ q ∈ P, ¬ q ∣ n
    · have hcard0 : (P.filter (fun q => q ∣ n)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact hnav
      rw [ite_eq_left hnav, hcard0]
      simp [Finset.sum_range_succ']
    · rw [ite_eq_right hnav]
      push Not at hnav
      have hcard1 : 1 ≤ (P.filter (fun q => q ∣ n)).card :=
        Finset.card_pos.mpr ⟨hnav.choose, Finset.mem_filter.mpr hnav.choose_spec⟩
      rw [alternating_choose_sum _ r hcard1]
      have hneg1 : (-1 : ℝ) ^ r = 1 := by simp [r, pow_mul]
      rw [hneg1, one_mul]
      positivity
  have hcard_le_sum : (S_avoid.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n := by
    calc (S_avoid.card : ℝ)
        = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, if ∀ q ∈ P, ¬ q ∣ n then (1 : ℝ) else 0 := by
          simp [S_avoid, Finset.sum_boole]
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n := Finset.sum_le_sum hf_ge
  have hsum_swap : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k *
        ∑ D ∈ P.powersetCard k, ((⌊Y⌋₊ / (∏ q ∈ D, q) : ℕ) : ℝ) := by
    simp only [f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [Finset.sum_boole]
    congr 1
    have hD_pos : 1 ≤ ∏ q ∈ D, q :=
      Finset.one_le_prod fun q hq => (hP q ((Finset.mem_powersetCard.mp hD).1 hq)).pos
    have hbij : ((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => (∏ q ∈ D, q) ∣ n)).card =
        (Finset.Icc 1 (⌊Y⌋₊ / ∏ q ∈ D, q)).card := by
      symm
      refine Finset.card_bij (fun i _ => (∏ q ∈ D, q) * i) ?_ ?_ ?_
      · intro i hi
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hi2 := (Finset.mem_Icc.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left _ hi2).trans (Nat.mul_div_le _ _)⟩,
          dvd_mul_right _ _⟩
      · intro i₁ _ i₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hD_pos h
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨i, rfl⟩
        refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; have : i = 0 := by omega
          subst this; simp at hn
        · exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hn.1.2)
    rw [hbij]; simp
  let main := ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k *
    ∑ D ∈ P.powersetCard k, Y / (∏ q ∈ D, q : ℝ)
  have herr : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n - main ≤ (1 + (P.card : ℝ)) ^ r := by
    rw [hsum_swap]
    simp only [main, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range (r + 1),
          ((-1 : ℝ) ^ k * ∑ D ∈ P.powersetCard k, ((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) -
            (-1 : ℝ) ^ k * ∑ D ∈ P.powersetCard k, Y / (∏ q ∈ D, q : ℝ))
        = ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k *
            ∑ D ∈ P.powersetCard k,
              (((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) - Y / (∏ q ∈ D, q : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ Finset.range (r + 1), ‖(-1 : ℝ) ^ k *
            ∑ D ∈ P.powersetCard k, (((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) - Y / (∏ q ∈ D, q : ℝ))‖ :=
          Finset.sum_le_sum fun k _ => le_abs_self _
      _ ≤ ∑ k ∈ Finset.range (r + 1), (P.card.choose k : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc |∑ D ∈ P.powersetCard k,
                  (((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) - Y / (∏ q ∈ D, q : ℝ))|
              ≤ ∑ D ∈ P.powersetCard k,
                  |((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) - Y / (∏ q ∈ D, q : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _D ∈ P.powersetCard k, (1 : ℝ) := by
                refine Finset.sum_le_sum fun D hD => ?_
                have hD1 : 1 ≤ ∏ q ∈ D, q :=
                  Finset.one_le_prod fun q hq =>
                    (hP q ((Finset.mem_powersetCard.mp hD).1 hq)).one_le
                have hD_pos : (0 : ℝ) < (∏ q ∈ D, q : ℕ) := by exact_mod_cast hD1
                have h1 : ((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) ≤ Y / ((∏ q ∈ D, q : ℕ) : ℝ) := by
                  rw [le_div_iff₀ hD_pos]
                  have hdm : ((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) * ((∏ q ∈ D, q : ℕ) : ℝ) ≤ ⌊Y⌋₊ := by
                    exact_mod_cast Nat.div_mul_le_self ⌊Y⌋₊ (∏ q ∈ D, q)
                  exact hdm.trans (Nat.floor_le hY)
                have h2 : Y / ((∏ q ∈ D, q : ℕ) : ℝ) <
                    ((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) + 1 := by
                  rw [div_lt_iff₀ hD_pos]
                  have hlt1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
                  have hlt2 : ⌊Y⌋₊ + 1 ≤ (⌊Y⌋₊ / ∏ q ∈ D, q + 1) * ∏ q ∈ D, q := by
                    rw [mul_comm]
                    exact Nat.lt_mul_div_succ ⌊Y⌋₊ hD1
                  have hlt2R : (⌊Y⌋₊ : ℝ) + 1 ≤
                      (((⌊Y⌋₊ / ∏ q ∈ D, q : ℕ) : ℝ) + 1) * ((∏ q ∈ D, q : ℕ) : ℝ) := by
                    exact_mod_cast hlt2
                  linarith
                rw [abs_le]
                push_cast at h1 h2 ⊢
                constructor <;> linarith
            _ = (P.card.choose k : ℝ) := by simp
      _ ≤ (1 + (P.card : ℝ)) ^ r := sum_choose_le_one_add_pow P.card r
  have hprod_id : ∏ q ∈ P, (1 - (1 : ℝ) / q) =
      ∑ k ∈ Finset.range (P.card + 1), (-1 : ℝ) ^ k *
        ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) := by
    have h1 := Finset.prod_add (fun q : ℕ => -(1 : ℝ) / q) (fun _ : ℕ => (1 : ℝ)) P
    have h2 : ∏ q ∈ P, (1 - (1 : ℝ) / q) = ∏ q ∈ P, (-(1 : ℝ) / q + (1 : ℝ)) := by
      refine Finset.prod_congr rfl fun q _ => by ring
    have hsplit_ps : P.powerset =
        (Finset.range (P.card + 1)).biUnion (fun k => P.powersetCard k) := by
      ext D
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun hD => ⟨D.card, Nat.lt_succ_of_le (Finset.card_le_card hD), hD, rfl⟩,
        fun ⟨_, _, hD, _⟩ => hD⟩
    have hdisj_ps : Set.PairwiseDisjoint ↑(Finset.range (P.card + 1))
        (fun k => P.powersetCard k) := by
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    rw [h2, h1]
    simp only [Finset.prod_const_one, mul_one]
    rw [hsplit_ps, Finset.sum_biUnion hdisj_ps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hcard := (Finset.mem_powersetCard.mp hD).2
    have hneg : ∏ q ∈ D, -(1 : ℝ) / q = (-1 : ℝ) ^ D.card * ((1 : ℝ) / ∏ q ∈ D, q) := by
      have : ∀ q ∈ D, -(1 : ℝ) / q = (-1 : ℝ) * ((1 : ℝ) / q) := fun q _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    rw [hneg, hcard, Nat.cast_prod]
  have hmain_eq : main = Y * (∏ q ∈ P, (1 - (1 : ℝ) / q) -
      ∑ k ∈ Finset.Icc (r + 1) P.card, (-1 : ℝ) ^ k *
        ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ)) := by
    simp only [main]
    have hY_out : ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k *
          ∑ D ∈ P.powersetCard k, Y / (∏ q ∈ D, q : ℝ) =
        Y * ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k *
          ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hY_out, hprod_id]
    congr 1
    by_cases hrP : r + 1 ≤ P.card + 1
    · have hsplit : Finset.range (P.card + 1) =
          Finset.range (r + 1) ∪ Finset.Icc (r + 1) P.card := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) P.card) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj]; ring
    · have h1 : Finset.Icc (r + 1) P.card = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : ∀ k ∈ Finset.range (r + 1), P.card < k →
          ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) = 0 := by
        intro k _ hk
        rw [Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty]
      rw [h1, Finset.sum_empty, sub_zero]
      have hsplit : Finset.range (r + 1) =
          Finset.range (P.card + 1) ∪ Finset.Icc (P.card + 1) r := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (P.card + 1)) (Finset.Icc (P.card + 1) r) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.Icc (P.card + 1) r, (-1 : ℝ) ^ k *
          ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [h2 k (Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
          (Finset.mem_Icc.mp hk).1, mul_zero]
      linarith
  have hprod_le : ∏ q ∈ P, (1 - (1 : ℝ) / q) ≤ Real.exp (-lam) := by
    calc ∏ q ∈ P, (1 - (1 : ℝ) / q)
        ≤ ∏ q ∈ P, Real.exp (-(1 : ℝ) / q) := by
          refine Finset.prod_le_prod₀ ?_ fun q hq => ?_
          · intro q hq
            have hqp := hP q hq
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · simpa [sub_eq_add_neg, neg_div, add_comm] using Real.add_one_le_exp (-(1 : ℝ) / q)
      _ = Real.exp (∑ q ∈ P, -(1 : ℝ) / q) := (Real.exp_sum P _).symm
      _ = Real.exp (-lam) := by
          congr 1; simp only [lam, neg_div, Finset.sum_neg_distrib]
  have hrem_le : -∑ k ∈ Finset.Icc (r + 1) P.card, (-1 : ℝ) ^ k *
        ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) ≤ Real.exp (-2 * lam) := by
    have hr_def : (r : ℝ) = 2 * m := by exact_mod_cast rfl
    have hterm_le : ∀ k : ℕ, r + 1 ≤ k →
        ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) ≤
          (1 / 8 : ℝ) ^ (k - (r + 1)) * (lam ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      intro k hk
      have hpk := sum_powersetCard_prod_le P (fun q => (1 : ℝ) / q) (fun _ _ => by positivity) k
      have hdiv : ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) ≤
          lam ^ k / (k.factorial : ℝ) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        have heq : ∑ D ∈ P.powersetCard k, ∏ q ∈ D, (1 : ℝ) / q =
            ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) := by
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        rwa [← heq]
      refine hdiv.trans ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [add_tsub_cancel_left]
      clear hk hdiv hpk
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : lam ^ (r + 1 + (j + 1)) / ((r + 1 + (j + 1)).factorial : ℝ) ≤
            (1 / 8 : ℝ) * (lam ^ (r + 1 + j) / ((r + 1 + j).factorial : ℝ)) := by
          rw [show r + 1 + (j + 1) = (r + 1 + j) + 1 by omega, pow_succ, Nat.factorial_succ,
            Nat.cast_mul]
          have hr1 : (8 : ℝ) * lam ≤ (r + 1 + j + 1 : ℕ) := by
            have : (r : ℝ) ≤ (r + 1 + j + 1 : ℕ) := by exact_mod_cast (by omega : r ≤ r + 1 + j + 1)
            linarith
          have h1 : lam / ((r + 1 + j + 1 : ℕ) : ℝ) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc (lam ^ (r + 1 + j) * lam) / (((r + 1 + j + 1 : ℕ) : ℝ) *
                  ((r + 1 + j).factorial : ℝ))
              = (lam / ((r + 1 + j + 1 : ℕ) : ℝ)) *
                  (lam ^ (r + 1 + j) / ((r + 1 + j).factorial : ℝ)) := by ring
            _ ≤ (1 / 8 : ℝ) * (lam ^ (r + 1 + j) / ((r + 1 + j).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
        calc lam ^ (r + 1 + (j + 1)) / ((r + 1 + (j + 1)).factorial : ℝ)
            ≤ (1 / 8 : ℝ) * (lam ^ (r + 1 + j) / ((r + 1 + j).factorial : ℝ)) := hstep
          _ ≤ (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ j * (lam ^ (r + 1) / ((r + 1).factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 8 : ℝ) ^ (j + 1) * (lam ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
              rw [pow_succ']; ring
    have hlam_r1 : lam ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ Real.exp (-2 * lam) / 2 := by
      have hexp_r1 : ((r + 1 : ℕ) : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
          (Real.exp 1) ^ (r + 1) := by
        have h := exp_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1) (r + 1)
          (by positivity : (0 : ℝ) ≤ r + 1)
        rw [one_mul] at h
        have hexp_mul : Real.exp ((r + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (r + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        push_cast at hexp_mul ⊢
        exact h.trans_eq hexp_mul
      have hlam_ratio : lam / ((r + 1 : ℕ) : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
        linarith
      have hpow_le : (lam / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) * (Real.exp 1) ^ (r + 1) ≤
          (Real.exp (-1)) ^ (r + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (r + 1)
        have he1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
        have he_neg1 : Real.exp (-1 : ℝ) ≥ 1 / 2.72 := by
          rw [Real.exp_neg, ge_iff_le, one_div]
          exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr he1
        calc (lam / ((r + 1 : ℕ) : ℝ)) * Real.exp 1
            ≤ (1 / 8 : ℝ) * 2.72 := mul_le_mul hlam_ratio he1 (Real.exp_pos 1).le (by norm_num)
          _ ≤ 1 / 2.72 := by norm_num
          _ ≤ Real.exp (-1 : ℝ) := he_neg1
      have h1 : lam ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ (Real.exp (-1)) ^ (r + 1) := by
        calc lam ^ (r + 1) / ((r + 1).factorial : ℝ)
            = (lam / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) *
                (((r + 1 : ℕ) : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
              rw [div_pow]; field_simp
          _ ≤ (lam / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) * (Real.exp 1) ^ (r + 1) :=
              mul_le_mul_of_nonneg_left hexp_r1 (by positivity)
          _ ≤ (Real.exp (-1)) ^ (r + 1) := hpow_le
      have h2 : (Real.exp (-1 : ℝ)) ^ (r + 1) ≤ Real.exp (-2 * lam) / 2 := by
        rw [← Real.exp_nat_mul]
        have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr
            (by linarith only [Real.exp_one_gt_d9])
        have hsplit : Real.exp (((r + 1 : ℕ) : ℝ) * -1) =
            Real.exp (- (r : ℝ)) * Real.exp (-1 : ℝ) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hsplit]
        have hrexp : Real.exp (- (r : ℝ)) ≤ Real.exp (-2 * lam) :=
          Real.exp_le_exp.mpr (by linarith only [hm, hlam_nn, hr_def])
        nlinarith [Real.exp_pos (- (r : ℝ)), Real.exp_pos (-1 : ℝ)]
      exact h1.trans h2
    calc -∑ k ∈ Finset.Icc (r + 1) P.card, (-1 : ℝ) ^ k *
            ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ)
        ≤ |∑ k ∈ Finset.Icc (r + 1) P.card, (-1 : ℝ) ^ k *
            ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ)| := neg_le_abs _
      _ ≤ ∑ k ∈ Finset.Icc (r + 1) P.card,
            ∑ D ∈ P.powersetCard k, (1 : ℝ) / (∏ q ∈ D, q : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Finset.sum_nonneg fun D _ => by positivity)]
      _ ≤ ∑ k ∈ Finset.Icc (r + 1) P.card,
            (1 / 8 : ℝ) ^ (k - (r + 1)) * (lam ^ (r + 1) / ((r + 1).factorial : ℝ)) :=
          Finset.sum_le_sum fun k hk => hterm_le k (Finset.mem_Icc.mp hk).1
      _ ≤ (8 / 7 : ℝ) * (lam ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hshift : ∑ k ∈ Finset.Icc (r + 1) P.card, (1 / 8 : ℝ) ^ (k - (r + 1)) ≤
              ∑ j ∈ Finset.range (P.card + 1), (1 / 8 : ℝ) ^ j := by
            calc ∑ k ∈ Finset.Icc (r + 1) P.card, (1 / 8 : ℝ) ^ (k - (r + 1))
                = ∑ j ∈ (Finset.Icc (r + 1) P.card).image (fun k => k - (r + 1)),
                    (1 / 8 : ℝ) ^ j := by
                  symm
                  refine Finset.sum_image fun a ha b hb hab => ?_
                  have ha1 := (Finset.mem_Icc.mp ha).1
                  have hb1 := (Finset.mem_Icc.mp hb).1
                  omega
              _ ≤ ∑ j ∈ Finset.range (P.card + 1), (1 / 8 : ℝ) ^ j := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro j hj
                  rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
                  have hk2 := (Finset.mem_Icc.mp hk).2
                  exact Finset.mem_range.mpr (by omega)
          have hgeom : ∑ j ∈ Finset.range (P.card + 1), (1 / 8 : ℝ) ^ j ≤ 8 / 7 := by
            have h1 := geom_sum_mul_neg (1 / 8 : ℝ) (P.card + 1)
            have hpow_nn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (P.card + 1) := by positivity
            linarith
          exact hshift.trans hgeom
      _ ≤ (8 / 7 : ℝ) * (Real.exp (-2 * lam) / 2) :=
          mul_le_mul_of_nonneg_left hlam_r1 (by norm_num)
      _ ≤ Real.exp (-2 * lam) := by linarith [Real.exp_pos (-2 * lam)]
  have hmain_le : main ≤ Y * (Real.exp (-lam) + Real.exp (-2 * lam)) := by
    rw [hmain_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  linarith

lemma bonferroni_lt_two_card (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (hm : 8 * (∑ q ∈ P, (1 : ℝ) / q) ≤ 2 * m) :
    (((Finset.Icc 1 ⌊T⌋₊).filter
        (fun n => ¬ ∃ a ∈ P, ∃ b ∈ P, a * b ∣ n)).card : ℝ) ≤
      (1 + ∑ q ∈ P, (1 : ℝ) / q) * T *
          (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) + Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
        (1 + (P.card : ℝ)) ^ (2 * m + 1) := by
  set S_bad := (Finset.Icc 1 ⌊T⌋₊).filter (fun n => ¬ ∃ a ∈ P, ∃ b ∈ P, a * b ∣ n)
  set S0 := (Finset.Icc 1 ⌊T⌋₊).filter (fun n => ∀ q ∈ P, ¬ q ∣ n)
  let S1 : ℕ → Finset ℕ := fun a =>
    (Finset.Icc 1 ⌊T / a⌋₊).filter (fun m => ∀ q ∈ P, ¬ q ∣ m)
  have hcover : S_bad ⊆ S0 ∪ P.biUnion (fun a => (S1 a).image (fun m => a * m)) := by
    intro n hn
    simp only [S_bad, Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases h0 : ∀ q ∈ P, ¬ q ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h0⟩)
    · push Not at h0
      rcases h0 with ⟨a, haP, ha_dvd⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haP, ?_⟩)
      rcases ha_dvd with ⟨m, rfl⟩
      refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (fun hm0 => by subst hm0; simp at hn)
      · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (hP a haP).pos
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ ha_pos]
        have h1 : ((a * m : ℕ) : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hn.1.2
        push_cast at h1
        rw [mul_comm] at h1
        exact h1.trans (Nat.floor_le hT)
      · intro q hq hdvd
        exact hn.2 ⟨a, haP, q, hq, mul_dvd_mul_left a hdvd⟩
  have hcard_le : (S_bad.card : ℝ) ≤ (S0.card : ℝ) + ∑ a ∈ P, ((S1 a).card : ℝ) := by
    have h1 : S_bad.card ≤ S0.card + ∑ a ∈ P, (S1 a).card := by
      refine (Finset.card_le_card hcover).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add_left ?_ _
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => Finset.card_image_le)
    exact_mod_cast h1
  have hS0 := bonferroni_avoid_card P hP T hT m hm
  have hS1 : ∀ a ∈ P, ((S1 a).card : ℝ) ≤
      (T / a) * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) + Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
        (1 + (P.card : ℝ)) ^ (2 * m) := by
    intro a ha
    exact bonferroni_avoid_card P hP (T / a) (by positivity) m hm
  have hsum1 : ∑ a ∈ P, ((S1 a).card : ℝ) ≤
      (∑ q ∈ P, (1 : ℝ) / q) * T *
          (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) + Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
        (P.card : ℝ) * (1 + (P.card : ℝ)) ^ (2 * m) := by
    calc ∑ a ∈ P, ((S1 a).card : ℝ)
        ≤ ∑ a ∈ P, ((T / a) * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) +
              Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) + (1 + (P.card : ℝ)) ^ (2 * m)) :=
          Finset.sum_le_sum hS1
      _ = (∑ a ∈ P, T / a) * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) +
            Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
            (P.card : ℝ) * (1 + (P.card : ℝ)) ^ (2 * m) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ q ∈ P, (1 : ℝ) / q) * T * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) +
            Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
            (P.card : ℝ) * (1 + (P.card : ℝ)) ^ (2 * m) := by
          congr 2; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
  calc (S_bad.card : ℝ) ≤ (S0.card : ℝ) + ∑ a ∈ P, ((S1 a).card : ℝ) := hcard_le
    _ ≤ (T * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) + Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
          (1 + (P.card : ℝ)) ^ (2 * m)) +
        ((∑ q ∈ P, (1 : ℝ) / q) * T * (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) +
          Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
          (P.card : ℝ) * (1 + (P.card : ℝ)) ^ (2 * m)) := add_le_add hS0 hsum1
    _ = (1 + ∑ q ∈ P, (1 : ℝ) / q) * T *
          (Real.exp (-∑ q ∈ P, (1 : ℝ) / q) + Real.exp (-2 * ∑ q ∈ P, (1 : ℝ) / q)) +
        (1 + (P.card : ℝ)) ^ (2 * m + 1) := by
        rw [pow_succ]; ring

lemma sin_ge_two_mul_div_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    2 / Real.pi * θ ≤ Real.sin θ := by
  by_contra hlt
  push Not at hlt
  have hθ0 : 0 < θ := lt_of_le_of_ne h0 (fun h => by subst h; simp at hlt)
  have hθpi : θ < Real.pi / 2 := by
    refine lt_of_le_of_ne hpi fun h => ?_
    rw [h, Real.sin_pi_div_two] at hlt
    have h1 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    linarith
  let f : ℝ → ℝ := fun t => Real.sin t - 2 / Real.pi * t
  have hderiv : ∀ t, HasDerivAt f (Real.cos t - 2 / Real.pi) t := fun t =>
    (Real.hasDerivAt_sin t).sub (by simpa using (hasDerivAt_id t).const_mul (2 / Real.pi))
  have hmvt1 : ∃ c₁ ∈ Set.Ioo 0 θ, Real.cos c₁ - 2 / Real.pi = (f θ - f 0) / (θ - 0) :=
    exists_hasDerivAt_eq_slope f _ hθ0
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
  have hmvt2 : ∃ c₂ ∈ Set.Ioo θ (Real.pi / 2),
      Real.cos c₂ - 2 / Real.pi = (f (Real.pi / 2) - f θ) / (Real.pi / 2 - θ) :=
    exists_hasDerivAt_eq_slope f _ hθpi
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
  rcases hmvt1 with ⟨c₁, hc₁, hslope1⟩
  rcases hmvt2 with ⟨c₂, hc₂, hslope2⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f (Real.pi / 2) = 0 := by
    simp only [f, Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
    ring
  have hfθ : f θ < 0 := by linarith
  have hc1_lt : Real.cos c₁ < 2 / Real.pi := by
    have : (f θ - f 0) / (θ - 0) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hθ0)
    linarith
  have hc2_gt : 2 / Real.pi < Real.cos c₂ := by
    have : 0 < (f (Real.pi / 2) - f θ) / (Real.pi / 2 - θ) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hcos : Real.cos c₂ ≤ Real.cos c₁ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hc₁.1.le (by linarith [hc₂.2, Real.pi_pos])
      (hc₁.2.trans hc₂.1).le
  linarith

lemma norm_one_sub_ep_ge {M k : ℕ} (hM : 1 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M) :
    4 * ((min k (M - k) : ℝ) / M) ≤ ‖1 - ep M (k : ZMod M)‖ := by
  have : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hval : ((k : ZMod M)).val = k := ZMod.val_cast_of_lt hkM
  have hnorm_sq : ‖1 - ep M (k : ZMod M)‖ ^ 2 =
      4 * Real.sin (Real.pi * (k : ℝ) / M) ^ 2 := by
    have hep : ep M (k : ZMod M) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) / M) := by
      simp [ep, hval]
    rw [hep]
    set θ := 2 * Real.pi * (k : ℝ) / M
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) / M) =
        Complex.exp (θ * Complex.I) := by
      congr 1; simp [θ]; ring
    rw [hexp_eq, Complex.exp_mul_I]
    have hsq : ‖1 - (Complex.cos θ + Complex.sin θ * Complex.I)‖ ^ 2 =
        (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, sub_eq_add_neg, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      ring
    rw [hsq]
    have htrig : (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 =
        4 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 := Real.cos_two_mul (θ / 2)
      have h4 := Real.sin_two_mul (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h2 h4
      have hs2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by linarith
      rw [h2, h4]
      calc (1 - (2 * Real.cos (θ / 2) ^ 2 - 1)) ^ 2 +
            (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2))) ^ 2
          = 4 * (1 - Real.cos (θ / 2) ^ 2) ^ 2 +
              4 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 := by ring
        _ = 4 * Real.sin (θ / 2) ^ 4 +
              4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by rw [hs2]; ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by ring
    rw [htrig]
    have hθ2 : θ / 2 = Real.pi * (k : ℝ) / M := by dsimp [θ]; ring
    rw [hθ2]
  have hnorm_eq : ‖1 - ep M (k : ZMod M)‖ = 2 * |Real.sin (Real.pi * (k : ℝ) / M)| := by
    have h1 : ‖1 - ep M (k : ZMod M)‖ ^ 2 = (2 * |Real.sin (Real.pi * (k : ℝ) / M)|) ^ 2 := by
      rw [hnorm_sq, mul_pow, sq_abs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1
  rw [hnorm_eq]
  have hsin_ge : 2 * ((min (k : ℝ) ((M : ℝ) - k)) / M) ≤ |Real.sin (Real.pi * (k : ℝ) / M)| := by
    by_cases hle : 2 * k ≤ M
    · have h2k : (2 : ℝ) * k ≤ M := by exact_mod_cast hle
      rw [min_eq_left (by linarith)]
      have h0 : 0 ≤ Real.pi * (k : ℝ) / M := by positivity
      have hpi : Real.pi * (k : ℝ) / M ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        nlinarith [Real.pi_pos]
      have h1 := sin_ge_two_mul_div_pi h0 hpi
      have h2 : 2 / Real.pi * (Real.pi * (k : ℝ) / M) = 2 * ((k : ℝ) / M) := by
        field_simp [Real.pi_ne_zero]
      rw [h2] at h1
      exact h1.trans (le_abs_self _)
    · have h2k : (M : ℝ) < 2 * k := by exact_mod_cast (by omega : M < 2 * k)
      have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - k := Nat.cast_sub hkM.le
      rw [min_eq_right (by linarith), ← hcast]
      have hsin_sym : Real.sin (Real.pi * (k : ℝ) / M) =
          Real.sin (Real.pi * ((M - k : ℕ) : ℝ) / M) := by
        have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - k := by
          rw [Nat.cast_sub hkM.le]
        rw [hcast]
        have hpi_sub : Real.pi * ((M : ℝ) - k) / M = Real.pi - Real.pi * (k : ℝ) / M := by
          field_simp [hM_pos.ne']
        rw [hpi_sub, Real.sin_pi_sub]
      rw [hsin_sym]
      have h0 : 0 ≤ Real.pi * ((M - k : ℕ) : ℝ) / M := by positivity
      have hpi : Real.pi * ((M - k : ℕ) : ℝ) / M ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have : 2 * ((M - k : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * (M - k) ≤ M)
        nlinarith [Real.pi_pos]
      have h1 := sin_ge_two_mul_div_pi h0 hpi
      have h2 : 2 / Real.pi * (Real.pi * ((M - k : ℕ) : ℝ) / M) =
          2 * (((M - k : ℕ) : ℝ) / M) := by
        field_simp [Real.pi_ne_zero]
      rw [h2] at h1
      exact h1.trans (le_abs_self _)
  linarith

lemma cmp_fourier_expansion {M : ℕ} [NeZero M] (u w : ℕ) (hu : u < M) (hw : w < M) :
    (if u ≤ w then (1 : ℂ) else 0) =
      ∑ k : ZMod M, ((1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))) *
        ep M (k * (u : ZMod M)) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h1 : (∑ k : ZMod M, ((1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))) *
        ep M (k * (u : ZMod M))) =
      (1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ∑ k : ZMod M,
        ep M (((u : ZMod M) - (j : ZMod M)) * k) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (1 / (M : ℂ)) * ep M (-k * (j : ZMod M)) * ep M (k * (u : ZMod M)) =
        (1 / (M : ℂ)) * ep M (((u : ZMod M) - (j : ZMod M)) * k) := by
      rw [mul_assoc, ← ep_add]
      congr 2; ring
    exact hmul
  rw [h1]
  have h2 : ∑ j ∈ Finset.Icc 0 w, ∑ k : ZMod M, ep M (((u : ZMod M) - (j : ZMod M)) * k) =
      ∑ j ∈ Finset.Icc 0 w, if u = j then (M : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sum_ep_mul_eq]
    have hjM : j < M := (Finset.mem_Icc.mp hj).2.trans_lt hw
    have heq : ((u : ZMod M) - (j : ZMod M) = 0) ↔ u = j := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hjM]
    simp [heq]
  rw [h2]
  by_cases huw : u ≤ w
  · rw [ite_eq_left huw, Finset.sum_ite_eq]
    simp [huw, hM_ne]
  · rw [ite_eq_right huw, Finset.sum_ite_eq]
    simp [huw]

lemma harmonic_Icc_upper (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log (max N 1 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hmax1 : max (N : ℝ) 1 = N := max_eq_left (by exact_mod_cast hN1)
      have hmax2 : max ((N + 1 : ℕ) : ℝ) 1 = N + 1 := by
        have hle : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
        rw [max_eq_left hle]; push_cast; rfl
      rw [hmax1] at ih
      rw [hmax2]
      have hstep : (1 : ℝ) / (N + 1 : ℝ) ≤ Real.log (N + 1 : ℝ) - Real.log N := by
        rw [← Real.log_div (by positivity) hN_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N / (N + 1 : ℝ))
        have hneg : -Real.log ((N : ℝ) / (N + 1 : ℝ)) = Real.log ((N + 1 : ℝ) / N) := by
          rw [Real.log_div hN_pos.ne' (by positivity), Real.log_div (by positivity) hN_pos.ne']
          ring
        have hrhs : 1 - (N : ℝ) / (N + 1 : ℝ) = 1 / (N + 1 : ℝ) := by field_simp; ring
        linarith
      push_cast at hstep ⊢
      linarith

lemma cmp_fourier_norm_sum {M : ℕ} [NeZero M] (w : ℕ) (hw : w < M) :
    ∑ k : ZMod M, ‖(1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖ ≤
      2 + Real.log M := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let c : ZMod M → ℂ := fun k =>
    (1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))
  have hc0 : ‖c 0‖ ≤ 1 := by
    simp only [c, neg_zero, zero_mul, ep_zero, Finset.sum_const, Nat.card_Icc,
      tsub_zero, nsmul_eq_mul, mul_one, one_div]
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, inv_mul_le_iff₀ hM_pos]
    have hw1 : (w + 1 : ℝ) ≤ M := by exact_mod_cast hw
    push_cast
    linarith
  have hck : ∀ k : ZMod M, k ≠ 0 →
      ‖c k‖ ≤ 1 / (2 * (min k.val (M - k.val) : ℝ)) := by
    intro k hk
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk ((ZMod.val_eq_zero k).mp h0))
    have hk_lt : k.val < M := ZMod.val_lt k
    have hep_pow : ∀ j : ℕ, ep M (-k * (j : ZMod M)) = ep M (-k) ^ j := by
      intro j
      induction j with
      | zero => simp [ep_zero]
      | succ j ih =>
        rw [Nat.cast_succ, mul_add, mul_one, ep_add, ih, pow_succ]
    have hgeom : (1 - ep M (-k)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M)) =
        1 - ep M (-k) ^ (w + 1) := by
      have hrange : Finset.Icc 0 w = Finset.range (w + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hrange]
      have hcongr : ∑ j ∈ Finset.range (w + 1), ep M (-k * (j : ZMod M)) =
          ∑ j ∈ Finset.range (w + 1), ep M (-k) ^ j :=
        Finset.sum_congr rfl fun j _ => hep_pow j
      rw [hcongr]
      have hmul := geom_sum_mul_neg (ep M (-k)) (w + 1)
      have heq : (1 - ep M (-k)) * ∑ j ∈ Finset.range (w + 1), ep M (-k) ^ j =
          (∑ j ∈ Finset.range (w + 1), ep M (-k) ^ j) * (1 - ep M (-k)) := by ring
      rw [heq, hmul]
    have hnorm_sub_eq : ‖1 - ep M (-k)‖ = ‖1 - ep M (k.val : ZMod M)‖ := by
      rw [ZMod.natCast_zmod_val]
      have hstar : 1 - ep M (-k) = star (1 - ep M k) := by
        simp [ep_neg]
      rw [hstar, norm_star]
    have hnorm_lb : 4 * ((min k.val (M - k.val) : ℝ) / M) ≤ ‖1 - ep M (-k)‖ := by
      rw [hnorm_sub_eq]
      exact norm_one_sub_ep_ge hM hk_pos hk_lt
    have hmin_pos : (0 : ℝ) < min (k.val : ℝ) ((M : ℝ) - k.val) :=
      lt_min (by exact_mod_cast hk_pos) (sub_pos.mpr (by exact_mod_cast hk_lt))
    have hnorm_den_pos : 0 < ‖1 - ep M (-k)‖ :=
      lt_of_lt_of_le (mul_pos (by norm_num) (div_pos hmin_pos hM_pos)) hnorm_lb
    have hnorm_num : ‖1 - ep M (-k) ^ (w + 1)‖ ≤ 2 := by
      calc ‖1 - ep M (-k) ^ (w + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖ep M (-k) ^ (w + 1)‖ := norm_sub_le _ _
        _ = 1 + ‖ep M (-k)‖ ^ (w + 1) := by simp
        _ = 2 := by rw [ep_norm, one_pow]; norm_num
    have hsum_le : ‖∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖ ≤
        2 / ‖1 - ep M (-k)‖ := by
      rw [le_div_iff₀ hnorm_den_pos, mul_comm, ← norm_mul, hgeom]
      exact hnorm_num
    calc ‖c k‖
        = (1 / M) * ‖∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖ := by
          simp only [c, one_div, norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (1 / M) * (2 / ‖1 - ep M (-k)‖) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / M) * (2 / (4 * ((min k.val (M - k.val) : ℝ) / M))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num)
            (mul_pos (by norm_num) (div_pos hmin_pos hM_pos)) hnorm_lb
      _ = 1 / (2 * (min k.val (M - k.val) : ℝ)) := by
          field_simp [hM_pos.ne', hmin_pos.ne']; ring
  have hsum_nz : ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0), ‖c k‖ ≤
      1 + Real.log M := by
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0), ‖c k‖ ≤
        ∑ d ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (min d (M - d) : ℝ)) := by
      calc ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0), ‖c k‖
          ≤ ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0),
              (1 : ℝ) / (2 * (min k.val (M - k.val) : ℝ)) :=
            Finset.sum_le_sum fun k hk => hck k (Finset.mem_filter.mp hk).2
        _ = ∑ d ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (min d (M - d) : ℝ)) := by
            refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
            · intro k hk
              exact Finset.mem_Ico.mpr
                ⟨Nat.pos_of_ne_zero (fun h0 => (Finset.mem_filter.mp hk).2
                  ((ZMod.val_eq_zero k).mp h0)), ZMod.val_lt k⟩
            · intro k₁ _ k₂ _ h
              exact ZMod.val_injective M h
            · intro d hd
              have hd_mem := Finset.mem_Ico.mp hd
              refine ⟨(d : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                ZMod.val_cast_of_lt hd_mem.2⟩
              intro h0
              have := congrArg ZMod.val h0
              rw [ZMod.val_cast_of_lt hd_mem.2, ZMod.val_zero] at this
              omega
            · intro k _
              rfl
    have hsplit : Finset.Ico 1 M = Finset.Icc 1 (M / 2) ∪ Finset.Ioc (M / 2) (M - 1) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M / 2)) (Finset.Ioc (M / 2) (M - 1)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    have hpart1 : ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) =
        ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd2 := (Finset.mem_Icc.mp hd).2
      have h2d : (2 : ℝ) * d ≤ M := by exact_mod_cast (by omega : 2 * d ≤ M)
      rw [min_eq_left (by linarith)]
    have hpart2 : ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) ≤
        ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) := by
      have hcongr : ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) =
          ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * ((M - d : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_mem := Finset.mem_Ioc.mp hd
        have h2d : (M : ℝ) < 2 * d := by exact_mod_cast (by omega : M < 2 * d)
        rw [min_eq_right (by linarith), Nat.cast_sub (by omega : d ≤ M)]
      rw [hcongr]
      calc ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * ((M - d : ℕ) : ℝ))
          = ∑ r ∈ (Finset.Ioc (M / 2) (M - 1)).image (fun d => M - d),
              (1 : ℝ) / (2 * (r : ℝ)) := by
            symm
            refine Finset.sum_image fun a ha b hb hab => ?_
            have ha2 := (Finset.mem_Ioc.mp ha).2
            have hb2 := (Finset.mem_Ioc.mp hb).2
            omega
        _ ≤ ∑ r ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * (r : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
            have hd_mem := Finset.mem_Ioc.mp hd
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_half : ∑ d ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (min d (M - d) : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / d := by
      rw [hsplit, Finset.sum_union hdisj, hpart1]
      calc ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) +
            ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * (min d (M - d) : ℝ))
          ≤ 2 * ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) := by linarith
        _ = ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
    have hharm := harmonic_Icc_upper (M / 2)
    have hlog_le : Real.log (max ((M / 2 : ℕ) : ℝ) 1 : ℝ) ≤ Real.log M := by
      refine Real.log_le_log (by positivity) ?_
      rw [max_le_iff]
      refine ⟨?_, by exact_mod_cast hM⟩
      exact_mod_cast Nat.div_le_self M 2
    exact h1.trans (hsum_half.trans (hharm.trans (by linarith)))
  have hsplit_univ : ∑ k : ZMod M, ‖c k‖ =
      ‖c 0‖ + ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0), ‖c k‖ := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => ‖c k‖) (Finset.mem_univ (0 : ZMod M))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [Finset.mem_erase, Finset.mem_filter]
  rw [show (∑ k : ZMod M, ‖(1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖) =
      ∑ k : ZMod M, ‖c k‖ from rfl, hsplit_univ]
  linarith

lemma bilinear_level_set_real_left {A B : Finset ℕ} (f : ℕ → ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ A' ⊆ A, ∀ B' ⊆ B, ‖∑ a ∈ A', ∑ b ∈ B', f a b‖ ≤ C)
    (g : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hg : ∀ a ∈ A, 0 ≤ g a ∧ g a ≤ c) :
    ‖∑ a ∈ A, ∑ b ∈ B, (g a : ℂ) * f a b‖ ≤ c * C := by
  set S := (A.image g).filter (fun t => 0 < t)
  suffices h : ∀ (n : ℕ) (g : ℕ → ℝ) (c : ℝ),
      ((A.image g).filter (fun t => 0 < t)).card ≤ n →
      0 ≤ c → (∀ a ∈ A, 0 ≤ g a ∧ g a ≤ c) →
      ‖∑ a ∈ A, ∑ b ∈ B, (g a : ℂ) * f a b‖ ≤ c * C from
    h S.card g c le_rfl hc hg
  intro n
  induction n with
  | zero =>
    intro g c hcard hc hg
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    have hg0 : ∀ a ∈ A, g a = 0 := by
      intro a ha
      refine le_antisymm (not_lt.mp ?_) (hg a ha).1
      exact hcard (Finset.mem_image_of_mem g ha)
    have hsum0 : ∑ a ∈ A, ∑ b ∈ B, (g a : ℂ) * f a b = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [hg0 a ha, Complex.ofReal_zero]
      simp
    rw [hsum0, norm_zero]
    exact mul_nonneg hc hC
  | succ n ih =>
    intro g c hcard hc hg
    by_cases hne : ((A.image g).filter (fun t => 0 < t)).Nonempty
    · set T := (A.image g).filter (fun t => 0 < t)
      set t := T.min' hne
      have ht_mem : t ∈ T := Finset.min'_mem T hne
      have ht_pos : 0 < t := (Finset.mem_filter.mp ht_mem).2
      have ht_le_c : t ≤ c := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht_mem).1 with ⟨a, ha, hga⟩
        rw [← hga]
        exact (hg a ha).2
      have ht_min : ∀ a ∈ A, 0 < g a → t ≤ g a := fun a ha hga =>
        Finset.min'_le T (g a) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g ha, hga⟩)
      let A' := A.filter (fun a => t ≤ g a)
      let g' : ℕ → ℝ := fun a => if t ≤ g a then g a - t else 0
      have hsplit : ∑ a ∈ A, ∑ b ∈ B, (g a : ℂ) * f a b =
          (t : ℂ) * (∑ a ∈ A', ∑ b ∈ B, f a b) +
            ∑ a ∈ A, ∑ b ∈ B, (g' a : ℂ) * f a b := by
        rw [Finset.mul_sum]
        have hA' : ∑ a ∈ A', (t : ℂ) * ∑ b ∈ B, f a b =
            ∑ a ∈ A, if t ≤ g a then (t : ℂ) * ∑ b ∈ B, f a b else 0 :=
          Finset.sum_filter _ _
        rw [hA', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        by_cases hta : t ≤ g a
        · simp only [g', ite_eq_left hta, Complex.ofReal_sub]
          ring
        · have hga0 : g a = 0 := by
            by_contra hnz
            exact hta (ht_min a ha (lt_of_le_of_ne (hg a ha).1 (Ne.symm hnz)))
          simp only [g', hga0, ite_eq_right (not_le_of_gt ht_pos)]; simp
      have hg' : ∀ a ∈ A, 0 ≤ g' a ∧ g' a ≤ c - t := by
        intro a ha
        by_cases hta : t ≤ g a
        · simp only [g', ite_eq_left hta]
          exact ⟨by linarith, by linarith [(hg a ha).2]⟩
        · simp only [g', ite_eq_right hta]
          exact ⟨le_rfl, by linarith⟩
      have hcard' : ((A.image g').filter (fun x => 0 < x)).card ≤ n := by
        have hinj : (A.image g').filter (fun x => 0 < x) ⊆
            (T.erase t).image (fun x => x - t) := by
          intro x hx
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨a, ha, rfl⟩
          have hxpos : 0 < g' a := (Finset.mem_filter.mp hx).2
          have hta : t ≤ g a := by
            by_contra hnot
            simp [g', hnot] at hxpos
          have hgt : t < g a := by
            simp only [g', ite_eq_left hta] at hxpos; linarith
          refine Finset.mem_image.mpr ⟨g a, Finset.mem_erase.mpr ⟨ne_of_gt hgt, ?_⟩, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g ha, ht_pos.trans hgt⟩
          · simp [g', hta]
        have hle1 := (Finset.card_le_card hinj).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem ht_mem] at hle1
        omega
      have ih_g' := ih g' (c - t) hcard' (by linarith) hg'
      have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
      have hnormA' : ‖(t : ℂ) * (∑ a ∈ A', ∑ b ∈ B, f a b)‖ ≤ t * C := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_mul_of_nonneg_left (hsub A' hA'_sub B Finset.Subset.rfl) ht_pos.le
      rw [hsplit]
      calc ‖(t : ℂ) * (∑ a ∈ A', ∑ b ∈ B, f a b) +
              ∑ a ∈ A, ∑ b ∈ B, (g' a : ℂ) * f a b‖
          ≤ ‖(t : ℂ) * (∑ a ∈ A', ∑ b ∈ B, f a b)‖ +
              ‖∑ a ∈ A, ∑ b ∈ B, (g' a : ℂ) * f a b‖ := norm_add_le _ _
        _ ≤ t * C + (c - t) * C := add_le_add hnormA' ih_g'
        _ = c * C := by ring
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have hg0 : ∀ a ∈ A, g a = 0 := by
        intro a ha
        refine le_antisymm (not_lt.mp ?_) (hg a ha).1
        exact hne (Finset.mem_image_of_mem g ha)
      have hsum0 : ∑ a ∈ A, ∑ b ∈ B, (g a : ℂ) * f a b = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [hg0 a ha, Complex.ofReal_zero]; simp
      rw [hsum0, norm_zero]
      exact mul_nonneg hc hC

lemma bilinear_level_set_bound {A B : Finset ℕ} (f : ℕ → ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ A' ⊆ A, ∀ B' ⊆ B, ‖∑ a ∈ A', ∑ b ∈ B', f a b‖ ≤ C)
    (α β : ℕ → ℂ) (hα : ∀ a ∈ A, ‖α a‖ ≤ 1) (hβ : ∀ b ∈ B, ‖β b‖ ≤ 1) :
    ‖∑ a ∈ A, ∑ b ∈ B, α a * β b * f a b‖ ≤ 16 * C := by
  have hleft_c : ∀ (β' : ℕ → ℂ), (∀ B' ⊆ B, ∀ A' ⊆ A,
      ‖∑ a ∈ A', ∑ b ∈ B', β' b * f a b‖ ≤ 4 * C) →
      ‖∑ a ∈ A, ∑ b ∈ B, α a * β' b * f a b‖ ≤ 16 * C := by
    intro β' hβ'_sub
    have h4 : ∀ A' ⊆ A, ‖∑ a ∈ A', ∑ b ∈ B, β' b * f a b‖ ≤ 4 * C :=
      fun A' hA' => hβ'_sub B Finset.Subset.rfl A' hA'
    let α₁ : ℕ → ℝ := fun a => max ((α a).re) 0
    let α₂ : ℕ → ℝ := fun a => max (-(α a).re) 0
    let α₃ : ℕ → ℝ := fun a => max ((α a).im) 0
    let α₄ : ℕ → ℝ := fun a => max (-(α a).im) 0
    have hdec : ∀ a, α a = ((α₁ a : ℂ) - (α₂ a : ℂ)) +
        Complex.I * ((α₃ a : ℂ) - (α₄ a : ℂ)) := by
      intro a
      apply Complex.ext <;> simp [α₁, α₂, α₃, α₄, max_zero_sub_max_neg_zero_eq_self]
    have hle1 : ∀ a ∈ A, (0 ≤ α₁ a ∧ α₁ a ≤ 1) ∧ (0 ≤ α₂ a ∧ α₂ a ≤ 1) ∧
        (0 ≤ α₃ a ∧ α₃ a ≤ 1) ∧ (0 ≤ α₄ a ∧ α₄ a ≤ 1) := by
      intro a ha
      have hre : |(α a).re| ≤ 1 := (Complex.abs_re_le_norm (α a)).trans (hα a ha)
      have him : |(α a).im| ≤ 1 := (Complex.abs_im_le_norm (α a)).trans (hα a ha)
      rw [abs_le] at hre him
      refine ⟨⟨le_max_right _ _, max_le hre.2 (by norm_num)⟩,
        ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩,
        ⟨le_max_right _ _, max_le him.2 (by norm_num)⟩,
        ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩⟩
    have hsum_dec : ∑ a ∈ A, ∑ b ∈ B, α a * β' b * f a b =
        (∑ a ∈ A, ∑ b ∈ B, (α₁ a : ℂ) * (β' b * f a b)) -
        (∑ a ∈ A, ∑ b ∈ B, (α₂ a : ℂ) * (β' b * f a b)) +
        Complex.I * ((∑ a ∈ A, ∑ b ∈ B, (α₃ a : ℂ) * (β' b * f a b)) -
          (∑ a ∈ A, ∑ b ∈ B, (α₄ a : ℂ) * (β' b * f a b))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hdec a]; ring
    have hb1 := bilinear_level_set_real_left (fun a b => β' b * f a b) (by linarith)
      (fun A' hA' B' _ => hβ'_sub B' (by assumption) A' hA') α₁ 1 (by norm_num)
      (fun a ha => (hle1 a ha).1)
    have hb2 := bilinear_level_set_real_left (fun a b => β' b * f a b) (by linarith)
      (fun A' hA' B' _ => hβ'_sub B' (by assumption) A' hA') α₂ 1 (by norm_num)
      (fun a ha => (hle1 a ha).2.1)
    have hb3 := bilinear_level_set_real_left (fun a b => β' b * f a b) (by linarith)
      (fun A' hA' B' _ => hβ'_sub B' (by assumption) A' hA') α₃ 1 (by norm_num)
      (fun a ha => (hle1 a ha).2.2.1)
    have hb4 := bilinear_level_set_real_left (fun a b => β' b * f a b) (by linarith)
      (fun A' hA' B' _ => hβ'_sub B' (by assumption) A' hA') α₄ 1 (by norm_num)
      (fun a ha => (hle1 a ha).2.2.2)
    rw [hsum_dec]
    calc ‖(∑ a ∈ A, ∑ b ∈ B, (α₁ a : ℂ) * (β' b * f a b) -
            ∑ a ∈ A, ∑ b ∈ B, (α₂ a : ℂ) * (β' b * f a b)) +
            Complex.I * (∑ a ∈ A, ∑ b ∈ B, (α₃ a : ℂ) * (β' b * f a b) -
              ∑ a ∈ A, ∑ b ∈ B, (α₄ a : ℂ) * (β' b * f a b))‖
        ≤ ‖∑ a ∈ A, ∑ b ∈ B, (α₁ a : ℂ) * (β' b * f a b) -
            ∑ a ∈ A, ∑ b ∈ B, (α₂ a : ℂ) * (β' b * f a b)‖ +
            ‖Complex.I * (∑ a ∈ A, ∑ b ∈ B, (α₃ a : ℂ) * (β' b * f a b) -
              ∑ a ∈ A, ∑ b ∈ B, (α₄ a : ℂ) * (β' b * f a b))‖ := norm_add_le _ _
      _ ≤ (‖∑ a ∈ A, ∑ b ∈ B, (α₁ a : ℂ) * (β' b * f a b)‖ +
            ‖∑ a ∈ A, ∑ b ∈ B, (α₂ a : ℂ) * (β' b * f a b)‖) +
            (‖∑ a ∈ A, ∑ b ∈ B, (α₃ a : ℂ) * (β' b * f a b)‖ +
            ‖∑ a ∈ A, ∑ b ∈ B, (α₄ a : ℂ) * (β' b * f a b)‖) := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (1 * (4 * C) + 1 * (4 * C)) + (1 * (4 * C) + 1 * (4 * C)) := by linarith
      _ = 16 * C := by ring
  refine hleft_c β fun B' hB' A' hA' => ?_
  let β₁ : ℕ → ℝ := fun b => max ((β b).re) 0
  let β₂ : ℕ → ℝ := fun b => max (-(β b).re) 0
  let β₃ : ℕ → ℝ := fun b => max ((β b).im) 0
  let β₄ : ℕ → ℝ := fun b => max (-(β b).im) 0
  have hdec : ∀ b, β b = ((β₁ b : ℂ) - (β₂ b : ℂ)) +
      Complex.I * ((β₃ b : ℂ) - (β₄ b : ℂ)) := by
    intro b; apply Complex.ext <;> simp [β₁, β₂, β₃, β₄, max_zero_sub_max_neg_zero_eq_self]
  have hle1 : ∀ b ∈ B', (0 ≤ β₁ b ∧ β₁ b ≤ 1) ∧ (0 ≤ β₂ b ∧ β₂ b ≤ 1) ∧
      (0 ≤ β₃ b ∧ β₃ b ≤ 1) ∧ (0 ≤ β₄ b ∧ β₄ b ≤ 1) := by
    intro b hb
    have hre : |(β b).re| ≤ 1 := (Complex.abs_re_le_norm (β b)).trans (hβ b (hB' hb))
    have him : |(β b).im| ≤ 1 := (Complex.abs_im_le_norm (β b)).trans (hβ b (hB' hb))
    rw [abs_le] at hre him
    refine ⟨⟨le_max_right _ _, max_le hre.2 (by norm_num)⟩,
      ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩,
      ⟨le_max_right _ _, max_le him.2 (by norm_num)⟩,
      ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩⟩
  have hswap : ∑ a ∈ A', ∑ b ∈ B', β b * f a b =
      (∑ b ∈ B', ∑ a ∈ A', (β₁ b : ℂ) * f a b) -
      (∑ b ∈ B', ∑ a ∈ A', (β₂ b : ℂ) * f a b) +
      Complex.I * ((∑ b ∈ B', ∑ a ∈ A', (β₃ b : ℂ) * f a b) -
        (∑ b ∈ B', ∑ a ∈ A', (β₄ b : ℂ) * f a b)) := by
    rw [Finset.sum_comm, mul_sub, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hdec b]; ring
  have hsub' : ∀ B'' ⊆ B', ∀ A'' ⊆ A', ‖∑ b ∈ B'', ∑ a ∈ A'', f a b‖ ≤ C := by
    intro B'' hB'' A'' hA''
    rw [Finset.sum_comm]
    exact hsub A'' (hA''.trans hA') B'' (hB''.trans hB')
  have hb1 := bilinear_level_set_real_left (fun b a => f a b) hC hsub' β₁ 1 (by norm_num)
    (fun b hb => (hle1 b hb).1)
  have hb2 := bilinear_level_set_real_left (fun b a => f a b) hC hsub' β₂ 1 (by norm_num)
    (fun b hb => (hle1 b hb).2.1)
  have hb3 := bilinear_level_set_real_left (fun b a => f a b) hC hsub' β₃ 1 (by norm_num)
    (fun b hb => (hle1 b hb).2.2.1)
  have hb4 := bilinear_level_set_real_left (fun b a => f a b) hC hsub' β₄ 1 (by norm_num)
    (fun b hb => (hle1 b hb).2.2.2)
  rw [hswap]
  calc ‖(∑ b ∈ B', ∑ a ∈ A', (β₁ b : ℂ) * f a b -
          ∑ b ∈ B', ∑ a ∈ A', (β₂ b : ℂ) * f a b) +
          Complex.I * (∑ b ∈ B', ∑ a ∈ A', (β₃ b : ℂ) * f a b -
            ∑ b ∈ B', ∑ a ∈ A', (β₄ b : ℂ) * f a b)‖
      ≤ ‖∑ b ∈ B', ∑ a ∈ A', (β₁ b : ℂ) * f a b -
          ∑ b ∈ B', ∑ a ∈ A', (β₂ b : ℂ) * f a b‖ +
          ‖Complex.I * (∑ b ∈ B', ∑ a ∈ A', (β₃ b : ℂ) * f a b -
            ∑ b ∈ B', ∑ a ∈ A', (β₄ b : ℂ) * f a b)‖ := norm_add_le _ _
    _ ≤ (‖∑ b ∈ B', ∑ a ∈ A', (β₁ b : ℂ) * f a b‖ +
          ‖∑ b ∈ B', ∑ a ∈ A', (β₂ b : ℂ) * f a b‖) +
          (‖∑ b ∈ B', ∑ a ∈ A', (β₃ b : ℂ) * f a b‖ +
          ‖∑ b ∈ B', ∑ a ∈ A', (β₄ b : ℂ) * f a b‖) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (1 * C + 1 * C) + (1 * C + 1 * C) := by linarith
    _ = 4 * C := by ring

lemma ep_natCast {M : ℕ} [NeZero M] (m : ℕ) :
    ep M (m : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) / M) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : ((m : ZMod M)).val = m % M := ZMod.val_natCast M m
  have hdiv : ((m % M : ℕ) : ℝ) = (m : ℝ) - ((m / M : ℕ) : ℝ) * M := by
    have h := Nat.div_add_mod m M
    have hR : ((M * (m / M) + m % M : ℕ) : ℝ) = m := by exact_mod_cast h
    push_cast at hR
    linarith
  simp only [ep, hval]
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (((m % M : ℕ) : ℝ) : ℂ) / M =
      2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) / M +
        (-((m / M : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    have hC : (((m % M : ℕ) : ℝ) : ℂ) = ((m : ℝ) : ℂ) - ((m / M : ℕ) : ℂ) * M := by
      exact_mod_cast hdiv
    rw [hC]
    field_simp [hM_ne]
    ring
  rw [hsplit, Complex.exp_add]
  have hexp1 : Complex.exp ((-((m / M : ℕ) : ℂ)) * (2 * Real.pi * Complex.I)) = 1 := by
    have hnat : Complex.exp (((m / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [neg_mul, Complex.exp_neg, hnat, inv_one]
  rw [hexp1, mul_one]

lemma ep_mul_nat_val {p : ℕ} [NeZero p] (v : ℕ) (a : ZMod p) :
    ep p ((v : ZMod p) * a) =
      Complex.exp (2 * Real.pi * Complex.I * (v : ℝ) * (a.val : ℝ) / p) := by
  have heq : (v : ZMod p) * a = ((v * a.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [heq, ep_natCast]
  congr 1
  push_cast
  ring

noncomputable def maxP (P : Finset ℕ) (n : ℕ) : ℕ :=
  (P.filter (· ∣ n)).sup id

lemma maxP_le (P : Finset ℕ) (n : ℕ) {q : ℕ} (hq : q ∈ P) (hdvd : q ∣ n) :
    q ≤ maxP P n :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hq, hdvd⟩)

lemma maxP_mem_dvd {P : Finset ℕ} {n : ℕ} (hex : ∃ q ∈ P, q ∣ n) :
    maxP P n ∈ P ∧ maxP P n ∣ n := by
  have hne : (P.filter (· ∣ n)).Nonempty := by
    rcases hex with ⟨q, hq, hdvd⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hdvd⟩⟩
  have hmem := Finset.exists_mem_eq_sup (P.filter (· ∣ n)) hne id
  rcases hmem with ⟨q, hq, heq⟩
  have hqf := Finset.mem_filter.mp hq
  unfold maxP
  rw [heq]
  exact ⟨hqf.1, hqf.2⟩

lemma maxP_mul_prime_eq {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {a b m : ℕ}
    (ha : a ∈ P) (hb : b ∈ P) (hba : b ≤ a) (hmb : maxP P m ≤ b) :
    maxP P (a * b * m) = a := by
  refine le_antisymm ?_ (maxP_le P (a * b * m) ha ⟨b * m, by ring⟩)
  refine Finset.sup_le fun q hq => ?_
  have hqf := Finset.mem_filter.mp hq
  have hqp := hP q hqf.1
  rcases hqp.dvd_mul.mp hqf.2 with hqab | hqm
  · rcases hqp.dvd_mul.mp hqab with hqa | hqb
    · exact le_of_eq ((hP a ha).dvd_iff_eq hqp.ne_one |>.mp hqa).symm
    · exact ((hP b hb).dvd_iff_eq hqp.ne_one |>.mp hqb).symm.le.trans hba
  · exact (maxP_le P m hqf.1 hqm).trans (hmb.trans hba)

lemma maxP_mul_prime_eq' {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {b m : ℕ}
    (hb : b ∈ P) (hmb : maxP P m ≤ b) :
    maxP P (b * m) = b := by
  refine le_antisymm ?_ (maxP_le P (b * m) hb ⟨m, by ring⟩)
  refine Finset.sup_le fun q hq => ?_
  have hqf := Finset.mem_filter.mp hq
  have hqp := hP q hqf.1
  rcases hqp.dvd_mul.mp hqf.2 with hqb | hqm
  · exact le_of_eq ((hP b hb).dvd_iff_eq hqp.ne_one |>.mp hqb).symm
  · exact (maxP_le P m hqf.1 hqm).trans hmb


end SmallNum

end Arxiv.«2501.03234».SmallNum
