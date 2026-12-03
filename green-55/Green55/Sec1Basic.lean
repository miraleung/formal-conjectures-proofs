/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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

public import Green55.Defs

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/- ### Section 1: Finite Averages, Box Norms, Sampling, and Step Functions -/

section BasicAverages

lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rwa [one_mul])

/-- Normalized average of a complex-valued function on a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ∑ x : α, f x

/-- Normalized average of a real-valued function on a finite type. -/
noncomputable def ravg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x

lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [RCLike.star_def] using Complex.mul_conj' z

lemma ravg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ravg f := by
  unfold ravg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)

lemma ravg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    ravg f ≤ ravg g := by
  unfold ravg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma ravg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    ravg (fun _ : α => c) = c := by
  unfold ravg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma ravg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    ravg (fun x => f x + g x) = ravg f + ravg g := by
  simp [ravg, Finset.sum_add_distrib, mul_add]

lemma ravg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    ravg (fun x => f x - g x) = ravg f - ravg g := by
  simp [ravg, Finset.sum_sub_distrib, mul_sub]

lemma ravg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    ravg (fun x => c * f x) = c * ravg f := by
  simp only [ravg, ← Finset.mul_sum]; ring

lemma ravg_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    ravg (fun x => f x * c) = ravg f * c := by
  simp only [ravg, ← Finset.sum_mul]; ring

lemma avg_add {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, mul_add]

lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, mul_sub]

lemma avg_const_mul {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum]; ring

lemma avg_mul_const {α : Type*} [Fintype α] (f : α → ℂ) (c : ℂ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]; ring

lemma avg_star {α : Type*} [Fintype α] (f : α → ℂ) :
    avg (fun x => star (f x)) = star (avg f) := by
  simp [avg]

lemma avg_re {α : Type*} [Fintype α] (f : α → ℂ) :
    (avg f).re = ravg (fun x => (f x).re) := by
  simp [avg, ravg, Complex.re_sum]

lemma norm_avg_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖avg f‖ ≤ ravg (fun x => ‖f x‖) := by
  unfold avg ravg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  ring

lemma ravg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    ravg f = ravg (fun a => ravg (fun b => f (a, b))) := by
  unfold ravg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  ring

lemma avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma ravg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ravg (fun a => ravg (fun b => f a b)) = ravg (fun b => ravg (fun a => f a b)) := by
  unfold ravg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℂ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

lemma ravg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    ravg (fun a => f (e a)) = ravg f := by
  unfold ravg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

lemma avg_add_right {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℂ) :
    avg (fun x => f (x + a)) = avg f :=
  avg_equiv (Equiv.addRight a) f

lemma ravg_add_right {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    ravg (fun x => f (x + a)) = ravg f :=
  ravg_equiv (Equiv.addRight a) f

lemma exists_of_ravg_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ravg f ≤ c) : ∃ x : α, f x ≤ c := by
  by_contra hall
  push Not at hall
  have hlt : c < ravg f := by
    rw [← ravg_const (α := α) c]
    unfold ravg
    apply mul_lt_mul_of_pos_left
    · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hall x)
    · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

lemma exists_of_ravg_ge {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : c ≤ ravg f) : ∃ x : α, c ≤ f x := by
  have h' : ravg (fun x => -f x) ≤ -c := by
    have : ravg (fun x => -f x) = -ravg f := by
      simp [ravg, Finset.sum_neg_distrib]
    linarith
  obtain ⟨x, hx⟩ := exists_of_ravg_le h'
  exact ⟨x, by linarith⟩

lemma exists_of_ravg_lt {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ravg f < c) : ∃ x : α, f x < c := by
  by_contra hall
  push Not at hall
  have hle : c ≤ ravg f := by
    rw [← ravg_const (α := α) c]
    exact ravg_mono hall
  linarith

lemma ravg_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℝ) :
    (ravg (fun x => f x * g x)) ^ 2 ≤ ravg (fun x => (f x) ^ 2) * ravg (fun x => (g x) ^ 2) := by
  unfold ravg
  rw [mul_pow, show ((Fintype.card α : ℝ)⁻¹ * ∑ x, f x ^ 2) *
      ((Fintype.card α : ℝ)⁻¹ * ∑ x, g x ^ 2) =
      ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((∑ x, f x ^ 2) * (∑ x, g x ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)

lemma ravg_sq_le_ravg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (ravg f) ^ 2 ≤ ravg (fun x => (f x) ^ 2) := by
  have h := ravg_cauchy_schwarz f (fun _ => (1 : ℝ))
  simp [ravg_const] at h
  exact h

lemma avg_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℂ) :
    ‖avg (fun x => f x * g x)‖ ^ 2 ≤
      ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) := by
  calc ‖avg (fun x => f x * g x)‖ ^ 2
      ≤ (ravg (fun x => ‖f x * g x‖)) ^ 2 := by
        gcongr; exact norm_avg_le _
    _ = (ravg (fun x => ‖f x‖ * ‖g x‖)) ^ 2 := by
        simp_rw [norm_mul]
    _ ≤ ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) :=
        ravg_cauchy_schwarz _ _

lemma norm_avg_sq_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖avg f‖ ^ 2 ≤ ravg (fun x => ‖f x‖ ^ 2) := by
  have h := avg_cauchy_schwarz f (fun _ => (1 : ℂ))
  simp [ravg_const] at h
  exact h

lemma ravg_indicator_le_div {α : Type*} [Fintype α] {f : α → ℝ} {t : ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) :
    ravg (fun x => if t ≤ f x then (1 : ℝ) else 0) ≤ ravg f / t := by
  rw [le_div_iff₀ ht, ← ravg_mul_const]
  apply ravg_mono
  intro x
  split_ifs with hx
  · linarith
  · linarith [hf x]

/-- General rectangular box norm fourth power on a product `A × B` of finite types. -/
noncomputable def boxNorm4' {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) : ℝ :=
  (avg (fun w : A × A × B × B =>
    g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) *
    star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2))).re

lemma boxNorm4_eq_boxNorm4' {G : Type*} [Fintype G] (g : G × G → ℂ) :
    boxNorm4 g = boxNorm4' g := by
  unfold boxNorm4 boxNorm4' avg
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.sum_prod_type]
  rw [Complex.mul_re]
  have hcast : ((Fintype.card G * (Fintype.card G * (Fintype.card G * Fintype.card G)) : ℕ) : ℂ)⁻¹ =
      (((Fintype.card G : ℝ) ^ 4)⁻¹ : ℝ) := by
    push_cast; ring_nf
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div]

lemma boxNorm4'_eq_ravg_sq {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    boxNorm4' g = ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) := by
  unfold boxNorm4'
  have hsum : avg (fun w : A × A × B × B =>
      g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) *
      star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)) =
      avg (fun p : B × B =>
        (avg (fun a : A => g (a, p.1) * star (g (a, p.2)))) *
        star (avg (fun a : A => g (a, p.1) * star (g (a, p.2))))) := by
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      star_mul', star_inv₀, star_natCast, star_sum, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₁
      rw [Finset.sum_comm]
      arg 2; ext a₁
      rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b₁; arg 2; ext b₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    ring
  rw [hsum, avg_re]
  congr 1; ext p
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

lemma boxNorm4'_nonneg {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    0 ≤ boxNorm4' g := by
  rw [boxNorm4'_eq_ravg_sq]
  exact ravg_nonneg fun _ => sq_nonneg _

lemma boxNorm4'_le_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {g : A × B → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) : boxNorm4' g ≤ 1 := by
  rw [boxNorm4'_eq_ravg_sq]
  rw [← ravg_const (α := B × B) (1 : ℝ)]
  apply ravg_mono
  intro p
  have h1 : ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ≤ 1 := by
    calc ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖
        ≤ ravg (fun a : A => ‖g (a, p.1) * star (g (a, p.2))‖) := norm_avg_le _
      _ ≤ ravg (fun _ : A => (1 : ℝ)) := by
          apply ravg_mono; intro a
          rw [norm_mul, norm_star]
          exact mul_le_one_of_le_one (hg _) (norm_nonneg _) (hg _)
      _ = 1 := ravg_const 1
  nlinarith [norm_nonneg (avg (fun a : A => g (a, p.1) * star (g (a, p.2))))]

lemma rect_cs_factor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f₁ : X × Z → ℂ) (f₂ : Y × Z → ℂ) :
    (ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2)) ^ 2 ≤
      boxNorm4' f₁ * boxNorm4' f₂ := by
  have heq : ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2) =
      (avg (fun q : Z × Z =>
        (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
        star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re := by
    have hre_lhs : ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2) =
        (avg (fun p : X × Y =>
          (avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))) *
          star (avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))))).re := by
      rw [avg_re]
      congr 1; ext p
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hre_lhs]
    congr 1
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      star_mul', star_inv₀, star_natCast, star_sum, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
      arg 2; ext z₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext z₁
      rw [Finset.sum_comm]
      arg 2; ext z₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z₁; arg 2; ext z₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [heq]
  calc ((avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re) ^ 2
      ≤ ‖avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))‖ ^ 2 := by
        have := Complex.abs_re_le_norm (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2))))))
        nlinarith [abs_nonneg (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re,
          sq_abs (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re]
    _ ≤ ravg (fun q : Z × Z => ‖avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))‖ ^ 2) *
        ravg (fun q : Z × Z => ‖star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2))))‖ ^ 2) :=
        avg_cauchy_schwarz _ _
    _ = boxNorm4' f₁ * boxNorm4' f₂ := by
        simp_rw [norm_star, ← boxNorm4'_eq_ravg_sq]

/-- Lemma 2.1 (Rectangular Cauchy–Schwarz, mixed four-function form). -/
lemma rect_cauchy_schwarz {A₀ A₁ B₀ B₁ : Type*}
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]
    (g₀₀ : A₀ × B₀ → ℂ) (g₀₁ : A₀ × B₁ → ℂ) (g₁₀ : A₁ × B₀ → ℂ) (g₁₁ : A₁ × B₁ → ℂ) :
    ‖avg (fun w : A₀ × A₁ × B₀ × B₁ =>
      g₀₀ (w.1, w.2.2.1) * star (g₀₁ (w.1, w.2.2.2)) *
      star (g₁₀ (w.2.1, w.2.2.1)) * g₁₁ (w.2.1, w.2.2.2))‖ ^ 4 ≤
      boxNorm4' g₀₀ * boxNorm4' g₀₁ * boxNorm4' g₁₀ * boxNorm4' g₁₁ := by
  have h1 : avg (fun w : A₀ × A₁ × B₀ × B₁ =>
      g₀₀ (w.1, w.2.2.1) * star (g₀₁ (w.1, w.2.2.2)) *
      star (g₁₀ (w.2.1, w.2.2.1)) * g₁₁ (w.2.1, w.2.2.2)) =
      avg (fun a : A₀ × A₁ =>
        (avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))) *
        (avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))) := by
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext a₀; arg 2; ext a₁; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ =>
      Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₀ _ => ?_
    ring
  rw [h1]
  have hcs1 := avg_cauchy_schwarz
    (fun a : A₀ × A₁ => avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))))
    (fun a : A₀ × A₁ => avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))
  have hR0 := rect_cs_factor g₀₀ g₁₀
  have hR1 : (ravg (fun a : A₀ × A₁ =>
      ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 ≤
      boxNorm4' g₀₁ * boxNorm4' g₁₁ := by
    have heq2 : ∀ a : A₀ × A₁,
        ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ =
        ‖avg (fun b₁ : B₁ => g₀₁ (a.1, b₁) * star (g₁₁ (a.2, b₁)))‖ := by
      intro a
      rw [← norm_star, ← avg_star]
      congr 2; ext b₁; simp [mul_comm]
    simp_rw [heq2]
    exact rect_cs_factor g₀₁ g₁₁
  have hsq : (‖avg (fun a : A₀ × A₁ =>
      avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
      avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 2) ^ 2 ≤
      (ravg (fun a : A₀ × A₁ => ‖avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))‖ ^ 2) *
       ravg (fun a : A₀ × A₁ => ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 := by
    gcongr
  calc ‖avg (fun a : A₀ × A₁ =>
          avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
          avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 4
      = (‖avg (fun a : A₀ × A₁ =>
          avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
          avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 2) ^ 2 := by ring
    _ ≤ (ravg (fun a : A₀ × A₁ => ‖avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))‖ ^ 2)) ^ 2 *
        (ravg (fun a : A₀ × A₁ => ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 := by
        rw [← mul_pow]; exact hsq
    _ ≤ (boxNorm4' g₀₀ * boxNorm4' g₁₀) * (boxNorm4' g₀₁ * boxNorm4' g₁₁) :=
        mul_le_mul hR0 hR1 (sq_nonneg _) (mul_nonneg (boxNorm4'_nonneg _) (boxNorm4'_nonneg _))
    _ = boxNorm4' g₀₀ * boxNorm4' g₀₁ * boxNorm4' g₁₀ * boxNorm4' g₁₁ := by ring

/-- Lemma 2.1 (second part): correlation with a rank-1 product is bounded by the box norm. -/
lemma norm_avg_mul_prod_pow_four_le_boxNorm4' {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (g : A × B → ℂ) {u : A → ℂ} {v : B → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 4 ≤ boxNorm4' g := by
  rw [avg_prod]
  have h1 : ‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 2 ≤
      ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) := by
    have heq : ∀ a : A, avg (fun b : B => g (a, b) * u a * v b) =
        u a * avg (fun b : B => g (a, b) * v b) := by
      intro a; rw [← avg_const_mul]; congr 1; ext b; ring
    simp_rw [heq]
    have hu_sq : ravg (fun a : A => ‖u a‖ ^ 2) ≤ 1 := by
      rw [← ravg_const (α := A) (1 : ℝ)]
      exact ravg_mono fun a => by nlinarith [hu a, norm_nonneg (u a)]
    calc ‖avg (fun a : A => u a * avg (fun b : B => g (a, b) * v b))‖ ^ 2
        ≤ ravg (fun a : A => ‖u a‖ ^ 2) *
          ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) :=
          avg_cauchy_schwarz _ _
      _ ≤ 1 * ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hu_sq (ravg_nonneg fun _ => sq_nonneg _)
      _ = ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) := one_mul _
  have h2 : (ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2)) ^ 2 ≤ boxNorm4' g := by
    have heq : ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) =
        (avg (fun p : B × B => (v p.1 * star (v p.2)) *
          avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re := by
      have hre_lhs : ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) =
          (avg (fun a : A => (avg (fun b : B => g (a, b) * v b)) *
            star (avg (fun b : B => g (a, b) * v b)))).re := by
        rw [avg_re]; congr 1; ext a; rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [hre_lhs]; congr 1
      unfold avg
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
        star_mul', star_inv₀, star_natCast, star_sum,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [heq, boxNorm4'_eq_ravg_sq]
    have hv_sq : ravg (fun p : B × B => ‖v p.1 * star (v p.2)‖ ^ 2) ≤ 1 := by
      rw [← ravg_const (α := B × B) (1 : ℝ)]
      apply ravg_mono; intro p
      rw [norm_mul, norm_star]
      have hm := mul_le_one_of_le_one (hv p.1) (norm_nonneg _) (hv p.2)
      have h0 : 0 ≤ ‖v p.1‖ * ‖v p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    calc ((avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re) ^ 2
        ≤ ‖avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))‖ ^ 2 := by
          have := Complex.abs_re_le_norm (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2)))))
          nlinarith [sq_abs (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re,
            abs_nonneg (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re]
      _ ≤ ravg (fun p : B × B => ‖v p.1 * star (v p.2)‖ ^ 2) *
          ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          avg_cauchy_schwarz _ _
      _ ≤ 1 * ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hv_sq (ravg_nonneg fun _ => sq_nonneg _)
      _ = ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          one_mul _
  calc ‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 4
      = (‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 2) ^ 2 := by ring
    _ ≤ (ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2)) ^ 2 := by gcongr
    _ ≤ boxNorm4' g := h2

/-- Rectangle product $\square g(a_0, a_1, b_0, b_1)$. -/
noncomputable def rectProd {G : Type*} (g : G × G → ℂ) (w : G × G × G × G) : ℂ :=
  g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) * star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)

/-- Simultaneous shift average $I_G F(w) = \mathbb{E}_h F(w + (h,h,h,h))$. -/
noncomputable def avgShift4 {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G × G × G × G → ℂ) (w : G × G × G × G) : ℂ :=
  avg (fun h : G => F (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))

/-- Directional cube average $\beta(g) = \mathbb{E}_h \|\Delta_{(h,h)} g\|_\square^4$. -/
noncomputable def cubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (g : G × G → ℂ) : ℝ :=
  ravg (fun h : G => boxNorm4 (multiplicativeDerivative (h, h) g))

/-- Rectangle identity (3): $\beta(g) = \mathbb{E}_w |I_G (\square g)(w)|^2$. -/
lemma cubeAvg_eq_ravg_avgShift4_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G × G → ℂ) :
    cubeAvg g = ravg (fun w : G × G × G × G => ‖avgShift4 (rectProd g) w‖ ^ 2) := by
  unfold cubeAvg
  simp_rw [boxNorm4_eq_boxNorm4', boxNorm4']
  have h1 : avg (fun h : G => avg (fun w : G × G × G × G =>
      rectProd (multiplicativeDerivative (h, h) g) w)) =
      avg (fun w : G × G × G × G =>
        rectProd g w * star (avgShift4 (rectProd g) w)) := by
    rw [avg_comm]
    congr 1; ext w
    unfold avgShift4
    rw [← avg_star, ← avg_const_mul]
    congr 1; ext h
    simp only [rectProd, multiplicativeDerivative, Prod.mk_add_mk, star_mul', star_star]
    ring
  have h2 : avg (fun w : G × G × G × G => rectProd g w * star (avgShift4 (rectProd g) w)) =
      avg (fun w : G × G × G × G =>
        avgShift4 (rectProd g) w * star (avgShift4 (rectProd g) w)) := by
    have hinv : ∀ k : G, avg (fun w : G × G × G × G =>
        rectProd g w * star (avgShift4 (rectProd g) w)) =
        avg (fun w : G × G × G × G =>
          rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
          star (avgShift4 (rectProd g) w)) := by
      intro k
      let e : (G × G × G × G) ≃ (G × G × G × G) :=
        { toFun := fun w => (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k)
          invFun := fun w => (w.1 - k, w.2.1 - k, w.2.2.1 - k, w.2.2.2 - k)
          left_inv := fun w => by ext <;> simp
          right_inv := fun w => by ext <;> simp }
      rw [← avg_equiv e]
      congr 1; ext w
      congr 2
      unfold avgShift4
      have hsh : avg (fun h : G => rectProd g (w.1 + k + h, w.2.1 + k + h, w.2.2.1 + k + h, w.2.2.2 + k + h)) =
          avg (fun h : G => rectProd g (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) := by
        rw [← avg_add_right k (fun h => rectProd g (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))]
        congr 1; ext h; congr 1
        exact Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))
      exact hsh
    have hne : Nonempty G := ⟨0⟩
    calc avg (fun w : G × G × G × G => rectProd g w * star (avgShift4 (rectProd g) w))
        = avg (fun k : G => avg (fun w : G × G × G × G =>
            rectProd g w * star (avgShift4 (rectProd g) w))) := (avg_const _).symm
      _ = avg (fun k : G => avg (fun w : G × G × G × G =>
            rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
            star (avgShift4 (rectProd g) w))) := by congr 1; ext k; exact hinv k
      _ = avg (fun w : G × G × G × G =>
            avg (fun k : G => rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
            star (avgShift4 (rectProd g) w))) := avg_comm _
      _ = avg (fun w : G × G × G × G =>
            avgShift4 (rectProd g) w * star (avgShift4 (rectProd g) w)) := by
          congr 1; ext w; rw [avg_mul_const]; rfl
  have hlhs : ravg (fun h : G =>
      (avg (fun w : G × G × G × G =>
        multiplicativeDerivative (h, h) g (w.1, w.2.2.1) *
        star (multiplicativeDerivative (h, h) g (w.1, w.2.2.2)) *
        star (multiplicativeDerivative (h, h) g (w.2.1, w.2.2.1)) *
        multiplicativeDerivative (h, h) g (w.2.1, w.2.2.2))).re) =
      (avg (fun h : G =>
        avg (fun w : G × G × G × G => rectProd (multiplicativeDerivative (h, h) g) w))).re := by
    rw [avg_re]; rfl
  rw [hlhs, h1, h2, avg_re]
  congr 1; ext w
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

/-- Lemma 2.2 (Sampling a Hilbert-space average) for finite-dimensional vector fields. -/
lemma hilbert_sample {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    (X : Ω → ι → ℂ) (hX : ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1)
    {q : ℕ} (hq : 0 < q) :
    ∃ s : Fin q → Ω,
      ravg (fun i : ι =>
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹ := by
  let Y : Ω → ι → ℂ := fun ω i => X ω i - avg (fun ω' => X ω' i)
  have hY0 : ∀ i : ι, avg (fun ω => Y ω i) = 0 := by
    intro i; simp [Y, avg_sub, avg_const]
  have hYnorm : ravg (fun ω => ravg (fun i => ‖Y ω i‖ ^ 2)) ≤ 1 := by
    have h1 : ∀ i : ι, ravg (fun ω => ‖Y ω i‖ ^ 2) =
        ravg (fun ω => ‖X ω i‖ ^ 2) - ‖avg (fun ω => X ω i)‖ ^ 2 := by
      intro i
      have hre : ∀ ω : Ω, ‖Y ω i‖ ^ 2 =
          ‖X ω i‖ ^ 2 - 2 * (X ω i * star (avg (fun ω' => X ω' i))).re +
          ‖avg (fun ω' => X ω' i)‖ ^ 2 := by
        intro ω
        have hsub : ‖X ω i - avg (fun ω' => X ω' i)‖ ^ 2 =
            (X ω i - avg (fun ω' => X ω' i)).re ^ 2 +
            (X ω i - avg (fun ω' => X ω' i)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hx : ‖X ω i‖ ^ 2 = (X ω i).re ^ 2 + (X ω i).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have ha : ‖avg (fun ω' => X ω' i)‖ ^ 2 =
            (avg (fun ω' => X ω' i)).re ^ 2 + (avg (fun ω' => X ω' i)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hmul : (X ω i * star (avg (fun ω' => X ω' i))).re =
            (X ω i).re * (avg (fun ω' => X ω' i)).re +
            (X ω i).im * (avg (fun ω' => X ω' i)).im := by
          simp [Complex.mul_re]
        dsimp only [Y]
        rw [hsub, hx, ha, hmul, Complex.sub_re, Complex.sub_im]
        ring
      simp_rw [hre, ravg_add, ravg_sub, ravg_const_mul, ravg_const, ← avg_re, avg_mul_const]
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
      ring
    rw [ravg_comm]
    calc ravg (fun i => ravg (fun ω => ‖Y ω i‖ ^ 2))
        = ravg (fun i => ravg (fun ω => ‖X ω i‖ ^ 2) - ‖avg (fun ω => X ω i)‖ ^ 2) := by
          congr 1; ext i; exact h1 i
      _ ≤ ravg (fun i => ravg (fun ω => ‖X ω i‖ ^ 2)) :=
          ravg_mono fun i => by linarith [sq_nonneg ‖avg (fun ω => X ω i)‖]
      _ = ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) := ravg_comm _
      _ ≤ 1 := hX
  have havg_sample : ravg (fun s : Fin q → Ω =>
      ravg (fun i : ι => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2)) =
      (q : ℝ)⁻¹ * ravg (fun ω => ravg (fun i => ‖Y ω i‖ ^ 2)) := by
    rw [ravg_comm]
    have hpt : ∀ i : ι,
        ravg (fun s : Fin q → Ω => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2) =
        (q : ℝ)⁻¹ * ravg (fun ω => ‖Y ω i‖ ^ 2) := by
      intro i
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hexp : ∀ s : Fin q → Ω,
          ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2 =
          ((q : ℝ)⁻¹ ^ 2) * (∑ j₁ : Fin q, ∑ j₂ : Fin q, Y (s j₁) i * star (Y (s j₂) i)).re := by
        intro s
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
        congr 1
        have hsq : ‖∑ j : Fin q, Y (s j) i‖ ^ 2 =
            ((∑ j : Fin q, Y (s j) i) * star (∑ j : Fin q, Y (s j) i)).re := by
          rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
        rw [hsq, star_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j₁ _ => ?_; rw [Finset.mul_sum]
      simp_rw [hexp, ravg_const_mul, ← avg_re]
      have hsum_avg : avg (fun s : Fin q → Ω => ∑ j₁ : Fin q, ∑ j₂ : Fin q, Y (s j₁) i * star (Y (s j₂) i)) =
          ∑ j₁ : Fin q, ∑ j₂ : Fin q, avg (fun s : Fin q → Ω => Y (s j₁) i * star (Y (s j₂) i)) := by
        simp [avg, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      rw [hsum_avg]
      have hterm : ∀ j₁ j₂ : Fin q,
          avg (fun s : Fin q → Ω => Y (s j₁) i * star (Y (s j₂) i)) =
          if j₁ = j₂ then (ravg (fun ω => ‖Y ω i‖ ^ 2) : ℂ) else 0 := by
        intro j₁ j₂
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [↓reduceIte]
          let e : (Fin q → Ω) ≃ Ω × ({j : Fin q // j ≠ j₁} → Ω) :=
            { toFun := fun s => (s j₁, fun j => s j.1)
              invFun := fun p j => if h : j = j₁ then p.1 else p.2 ⟨j, h⟩
              left_inv := fun s => by ext j; dsimp; split_ifs with h <;> simp [h]
              right_inv := fun p => by
                rcases p with ⟨a, f⟩
                apply Prod.ext
                · simp
                · ext ⟨j, hj⟩; simp [hj] }
          rw [← avg_equiv e.symm]
          have hsimp : ∀ p : Ω × ({j : Fin q // j ≠ j₁} → Ω),
              Y (e.symm p j₁) i * star (Y (e.symm p j₁) i) = ((‖Y p.1 i‖ ^ 2 : ℝ) : ℂ) := by
            intro p
            have hp : e.symm p j₁ = p.1 := by simp [e]
            rw [hp, mul_star_self_eq_norm_sq]
          simp_rw [hsimp]
          rw [avg_prod]
          simp_rw [avg_const]
          simp [avg, ravg]
        · simp only [hj, ↓reduceIte]
          let e : (Fin q → Ω) ≃ Ω × Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω) :=
            { toFun := fun s => (s j₁, s j₂, fun j => s j.1)
              invFun := fun p j =>
                if h1 : j = j₁ then p.1
                else if h2 : j = j₂ then p.2.1
                else p.2.2 ⟨j, h1, h2⟩
              left_inv := fun s => by ext j; dsimp; split_ifs <;> simp_all
              right_inv := fun p => by
                rcases p with ⟨a, b, f⟩
                apply Prod.ext
                · simp
                · apply Prod.ext
                  · simp [Ne.symm hj]
                  · ext ⟨j, h1, h2⟩; simp [h1, h2] }
          rw [← avg_equiv e.symm]
          have hsimp : ∀ p : Ω × Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω),
              Y (e.symm p j₁) i * star (Y (e.symm p j₂) i) = Y p.1 i * star (Y p.2.1 i) := by
            intro p; simp [e, Ne.symm hj]
          simp_rw [hsimp]
          rw [avg_prod]
          have hinner : ∀ a : Ω, avg (fun b : Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω) =>
              Y a i * star (Y b.1 i)) = 0 := by
            intro a
            rw [avg_prod]
            simp_rw [avg_const]
            rw [avg_const_mul, avg_star, hY0 i, star_zero, mul_zero]
          simp_rw [hinner]
          exact avg_const 0
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    simp_rw [hpt]
    rw [ravg_const_mul, ravg_comm]
  have hle : ravg (fun s : Fin q → Ω =>
      ravg (fun i : ι => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2)) ≤ (q : ℝ)⁻¹ := by
    rw [havg_sample]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hYnorm
  obtain ⟨s, hs⟩ := exists_of_ravg_le hle
  refine ⟨s, ?_⟩
  have heq : ∀ i : ι,
      (q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i =
      (q : ℂ)⁻¹ * ∑ j : Fin q, X (s j) i - avg (fun ω => X ω i) := by
    intro i
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    congr 1; field_simp
  simp_rw [heq] at hs
  exact hs

/-- An `L`-step function on `G × G` is constant on a product of two partitions of size at most `L`. -/
def IsStep {G α : Type*} (L : ℕ) (h : G × G → α) : Prop :=
  ∃ (p q : G → Fin L) (tbl : Fin L → Fin L → α), ∀ a b, h (a, b) = tbl (p a) (q b)

lemma isStep_mono {G α : Type*} [Nonempty G] {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {h : G × G → α}
    (hs : IsStep L₁ h) : IsStep L₂ h := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  have hpos : 0 < L₁ := Fin.pos (p (Classical.arbitrary G))
  let zero : Fin L₁ := ⟨0, hpos⟩
  refine ⟨fun a => Fin.castLE hL (p a), fun b => Fin.castLE hL (q b),
    fun i j => tbl (if hi : i.1 < L₁ then ⟨i.1, hi⟩ else zero)
                   (if hj : j.1 < L₁ then ⟨j.1, hj⟩ else zero), ?_⟩
  intro a b
  simp [htbl a b]

lemma isStep_translate {G α : Type*} [AddCommGroup G] {L : ℕ} {h : G × G → α}
    (hs : IsStep L h) (t : G) :
    IsStep L (fun z => h (z.1 + t, z.2 + t)) := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  exact ⟨fun a => p (a + t), fun b => q (b + t), tbl, fun a b => htbl (a + t) (b + t)⟩

lemma isStep_map {G α β : Type*} {L : ℕ} {h : G × G → α}
    (hs : IsStep L h) (φ : α → β) : IsStep L (fun z => φ (h z)) := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  exact ⟨p, q, fun i j => φ (tbl i j), fun a b => by dsimp only; rw [htbl a b]⟩

lemma isStep_pair {G α β : Type*} {L₁ L₂ : ℕ} {h₁ : G × G → α} {h₂ : G × G → β}
    (hs₁ : IsStep L₁ h₁) (hs₂ : IsStep L₂ h₂) :
    IsStep (L₁ * L₂) (fun z => (h₁ z, h₂ z)) := by
  rcases hs₁ with ⟨p₁, q₁, tbl₁, htbl₁⟩
  rcases hs₂ with ⟨p₂, q₂, tbl₂, htbl₂⟩
  let e : Fin L₁ × Fin L₂ ≃ Fin (L₁ * L₂) := finProdFinEquiv
  refine ⟨fun a => e (p₁ a, p₂ a), fun b => e (q₁ b, q₂ b),
    fun i j => (tbl₁ (e.symm i).1 (e.symm j).1, tbl₂ (e.symm i).2 (e.symm j).2), ?_⟩
  intro a b
  simp [htbl₁ a b, htbl₂ a b]

/-- Rounding a complex number in the closed unit disk to a finite grid of `(2M+1)^2` points
with error at most `4 / M`. -/
noncomputable def roundDisk (M : ℕ) (z : ℂ) : ℂ :=
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)

lemma norm_roundDisk_le_one (M : ℕ) (z : ℂ) : ‖roundDisk M z‖ ≤ 1 := by
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  change ‖if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)‖ ≤ 1
  split_ifs with hw
  · exact hw
  · have hpos : (0 : ℝ) < ‖w‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

lemma norm_sub_roundDisk_le {M : ℕ} (hM : 0 < M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  have hcoord : ∀ x : ℝ, |x| ≤ 1 → |x - (clamp x : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
    intro x hx
    have hx1 : -1 ≤ x := neg_le_of_abs_le hx
    have hx2 : x ≤ 1 := le_of_abs_le hx
    have hfl : (⌊x * (M : ℝ)⌋ : ℝ) ≤ x * (M : ℝ) := Int.floor_le _
    have hfl2 : x * (M : ℝ) - 1 < (⌊x * (M : ℝ)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (x * (M : ℝ))]
    have hlb : -(M : ℤ) ≤ ⌊x * (M : ℝ)⌋ := by
      rw [Int.le_floor]; push_cast; nlinarith
    have hub : ⌊x * (M : ℝ)⌋ ≤ (M : ℤ) := by
      have : (⌊x * (M : ℝ)⌋ : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hcl : clamp x = ⌊x * (M : ℝ)⌋ := by
      simp [clamp, min_eq_right hub, max_eq_right hlb]
    rw [hcl, abs_le]
    have h1 : (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) ≤ x := (div_le_iff₀ hMR).mpr hfl
    have h2 : x - 1 / (M : ℝ) ≤ (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) := by
      have : (x * (M : ℝ) - 1) / (M : ℝ) ≤ (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hfl2.le hMR.le
      have hrew : (x * (M : ℝ) - 1) / (M : ℝ) = x - 1 / (M : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hMR.ne']
      linarith
    constructor <;> linarith
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  have hzw : ‖z - w‖ ≤ 2 / (M : ℝ) := by
    have h1 : ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    have hr := hcoord z.re hre
    have hi := hcoord z.im him
    have hre_eq : (z - w).re = z.re - (clamp z.re : ℝ) / (M : ℝ) := rfl
    have him_eq : (z - w).im = z.im - (clamp z.im : ℝ) / (M : ℝ) := rfl
    rw [hre_eq, him_eq] at h1
    have h2m : 1 / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
    linarith
  have h2le4 : 2 / (M : ℝ) ≤ 4 / (M : ℝ) := by
    have : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    have : 4 / (M : ℝ) = 4 * (1 / (M : ℝ)) := by ring
    linarith
  change ‖z - (if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ))‖ ≤ 4 / (M : ℝ)
  split_ifs with hw
  · linarith
  · have hwpos : (0 : ℝ) < ‖w‖ := by linarith
    have hww : ‖w - w / (‖w‖ : ℂ)‖ ≤ ‖w‖ - 1 := by
      have heq : w - w / (‖w‖ : ℂ) = (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) * w := by
        have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
        push_cast; field_simp
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    have hw_le : ‖w‖ - 1 ≤ ‖z - w‖ := by
      have : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    have h4m : 2 * (2 / (M : ℝ)) = 4 / (M : ℝ) := by ring
    calc ‖z - w / (‖w‖ : ℂ)‖
        = ‖(z - w) + (w - w / (‖w‖ : ℂ))‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - w / (‖w‖ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ + (‖w‖ - 1) := by linarith
      _ ≤ 2 * ‖z - w‖ := by linarith
      _ ≤ 4 / (M : ℝ) := by linarith

noncomputable def roundDiskIdx (M : ℕ) (z : ℂ) : Fin ((2 * M + 1) * (2 * M + 1)) :=
  let clampNat : ℝ → Fin (2 * M + 1) := fun x =>
    let k : ℤ := max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ)
    ⟨k.toNat, by
      have h1 : -(M : ℤ) ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) := le_max_left _ _
      have h2 : min (M : ℤ) ⌊x * (M : ℝ)⌋ ≤ (M : ℤ) := min_le_left _ _
      have h3 : max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) ≤ (M : ℤ) :=
        max_le (by omega) h2
      have hk0 : 0 ≤ k := by dsimp only [k]; omega
      have hk1 : k ≤ 2 * (M : ℤ) := by dsimp only [k]; omega
      omega⟩
  finProdFinEquiv (clampNat z.re, clampNat z.im)

/-- Lemma 2.3 (Approximating product averages by step functions). -/
lemma approx_prod_avg {G Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω] [Nonempty Ω]
    (u v : Ω → G → ℂ) (hu : ∀ ω a, ‖u ω a‖ ≤ 1) (hv : ∀ ω b, ‖v ω b‖ ≤ 1)
    {e : ℝ} (he : 0 < e) :
    let q := Nat.ceil (4 / e ^ 2)
    let M := Nat.ceil (32 / e)
    let L := ((2 * M + 1) * (2 * M + 1)) ^ q
    ∃ he_fn : G × G → ℂ, (∀ z, ‖he_fn z‖ ≤ 1) ∧ IsStep L he_fn ∧
      ravg (fun z : G × G => ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2) ≤ e ^ 2 := by
  intro q M L
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hqR : 4 / e ^ 2 ≤ (q : ℝ) := Nat.le_ceil _
  have hMR : 32 / e ≤ (M : ℝ) := Nat.le_ceil _
  have hX : ravg (fun ω : Ω => ravg (fun z : G × G => ‖u ω z.1 * v ω z.2‖ ^ 2)) ≤ 1 := by
    rw [← ravg_const (α := Ω) (1 : ℝ)]
    apply ravg_mono; intro ω
    rw [← ravg_const (α := G × G) (1 : ℝ)]
    apply ravg_mono; intro z
    rw [norm_mul]
    have h1 := mul_le_one_of_le_one (hu ω z.1) (norm_nonneg _) (hv ω z.2)
    have h0 : 0 ≤ ‖u ω z.1‖ * ‖v ω z.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  obtain ⟨s, hs⟩ := hilbert_sample (fun ω (z : G × G) => u ω z.1 * v ω z.2) hX hq_pos
  let he_fn : G × G → ℂ := fun z =>
    (q : ℂ)⁻¹ * ∑ j : Fin q, roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)
  refine ⟨he_fn, ?_, ?_, ?_⟩
  · intro z
    have hqC : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    calc ‖he_fn z‖
        = (q : ℝ)⁻¹ * ‖∑ j : Fin q, roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
          simp [he_fn, norm_inv]
      _ ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ‖roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (1 : ℝ) := by
          gcongr with j
          rw [norm_mul]
          exact mul_le_one_of_le_one (norm_roundDisk_le_one M _) (norm_nonneg _) (norm_roundDisk_le_one M _)
      _ = 1 := by simp [hqC.ne']
  · let B := (2 * M + 1) * (2 * M + 1)
    let eFin : (Fin q → Fin B) ≃ Fin L :=
      (Fintype.equivFinOfCardEq (by simp [L, B]))
    let p : G → Fin L := fun a => eFin (fun j => roundDiskIdx M (u (s j) a))
    let qf : G → Fin L := fun b => eFin (fun j => roundDiskIdx M (v (s j) b))
    let decode : Fin B → ℂ := fun idx =>
      let pair := finProdFinEquiv.symm idx
      let re_i : ℤ := (pair.1.1 : ℤ) - (M : ℤ)
      let im_i : ℤ := (pair.2.1 : ℤ) - (M : ℤ)
      let w : ℂ := ⟨(re_i : ℝ) / (M : ℝ), (im_i : ℝ) / (M : ℝ)⟩
      if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)
    have hdec : ∀ z : ℂ, decode (roundDiskIdx M z) = roundDisk M z := by
      intro z
      simp only [decode, roundDiskIdx, Equiv.symm_apply_apply, roundDisk]
      have hre_k : ((max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ) =
          max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) := by
        have h0 : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) + (M : ℤ) := by omega
        omega
      have him_k : ((max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ) =
          max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) := by
        have h0 : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) + (M : ℤ) := by omega
        omega
      simp only [hre_k, him_k]
    refine ⟨p, qf, fun i j => (q : ℂ)⁻¹ * ∑ k : Fin q, decode (eFin.symm i k) * decode (eFin.symm j k), ?_⟩
    intro a b
    simp only [he_fn, p, qf, Equiv.symm_apply_apply, hdec]
  · have hq_inv : (q : ℝ)⁻¹ ≤ e ^ 2 / 4 := by
      rw [inv_le_comm₀ (Nat.cast_pos.mpr hq_pos) (by positivity)]
      have hinv : (e ^ 2 / 4)⁻¹ = 4 / e ^ 2 := by field_simp
      linarith
    have hround_err : ∀ z : G × G,
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ ≤ e / 4 := by
      intro z
      have hqR' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hsub : (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z =
          (q : ℂ)⁻¹ * ∑ j : Fin q,
            (u (s j) z.1 * v (s j) z.2 - roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)) := by
        simp [he_fn, Finset.sum_sub_distrib, mul_sub]
      rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
      calc (q : ℝ)⁻¹ * ‖∑ j : Fin q, (u (s j) z.1 * v (s j) z.2 -
              roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2))‖
          ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ‖u (s j) z.1 * v (s j) z.2 -
              roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (e / 4) := by
            gcongr with j
            have htel : u (s j) z.1 * v (s j) z.2 -
                roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2) =
                (u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2 +
                roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2)) := by ring
            rw [htel]
            have h4M : 4 / (M : ℝ) ≤ e / 8 := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (by positivity)]
              have : 32 ≤ (M : ℝ) * e := (div_le_iff₀ he).mp hMR
              linarith
            calc ‖(u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2 +
                    roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2))‖
                ≤ ‖u (s j) z.1 - roundDisk M (u (s j) z.1)‖ * ‖v (s j) z.2‖ +
                  ‖roundDisk M (u (s j) z.1)‖ * ‖v (s j) z.2 - roundDisk M (v (s j) z.2)‖ := by
                  simpa [norm_mul] using norm_add_le
                    ((u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2)
                    (roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2)))
              _ ≤ (4 / (M : ℝ)) * 1 + 1 * (4 / (M : ℝ)) := by
                  gcongr
                  · exact norm_sub_roundDisk_le hM_pos (hu _ _)
                  · exact hv _ _
                  · exact norm_roundDisk_le_one M _
                  · exact norm_sub_roundDisk_le hM_pos (hv _ _)
              _ ≤ e / 4 := by linarith
        _ = e / 4 := by simp [hqR'.ne']
    have hpt : ∀ z : G × G,
        ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2 ≤
        2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
             avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2 +
        2 * (e / 4) ^ 2 := by
      intro z
      have htri : ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ≤
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
            avg (fun ω => u ω z.1 * v ω z.2)‖ +
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ := by
        calc ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖
            = ‖(avg (fun ω => u ω z.1 * v ω z.2) -
                (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2)) +
               ((q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z)‖ := by ring_nf
          _ ≤ ‖avg (fun ω => u ω z.1 * v ω z.2) -
                (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2)‖ +
              ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      have h1 := hround_err z
      nlinarith [sq_nonneg (‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
          avg (fun ω => u ω z.1 * v ω z.2)‖ - e / 4),
        norm_nonneg (avg (fun ω => u ω z.1 * v ω z.2) - he_fn z),
        norm_nonneg ((q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
          avg (fun ω => u ω z.1 * v ω z.2))]
    calc ravg (fun z : G × G => ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2)
        ≤ ravg (fun z : G × G =>
            2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
                 avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2 +
            2 * (e / 4) ^ 2) := ravg_mono hpt
      _ = 2 * ravg (fun z : G × G =>
            ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
             avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2) + 2 * (e / 4) ^ 2 := by
          rw [ravg_add, ravg_const_mul, ravg_const]
      _ ≤ 2 * (q : ℝ)⁻¹ + 2 * (e / 4) ^ 2 := by linarith
      _ ≤ 2 * (e ^ 2 / 4) + 2 * (e / 4) ^ 2 := by linarith
      _ ≤ e ^ 2 := by nlinarith

end BasicAverages

end Green55
