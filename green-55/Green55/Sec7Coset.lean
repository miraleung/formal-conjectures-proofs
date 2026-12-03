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

public import Green55.Sec6Scalarize

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

section ScalarCosetApproximation

section ParsevalCoset

attribute [local instance 10] Classical.propDecidable

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

noncomputable local instance instFintypeDualSubmodule {H : Submodule (ZMod p) (Fin n → ZMod p)} :
    Fintype (Module.Dual (ZMod p) H) :=
  @Fintype.ofFinite _ (Finite.of_injective DFunLike.coe DFunLike.coe_injective)

lemma stdAddChar_sum {q : ℕ} [NeZero q] {α : Type*} (s : Finset α) (f : α → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma dual_character_sum_eq_zero {H : Submodule (ZMod p) (Fin n → ZMod p)}
    {w : H} (hw : w ≠ 0) :
    ∑ ξ : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξ w) = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hex : ∃ ξ0 : Module.Dual (ZMod p) H, ξ0 w ≠ 0 := by
    let B := Module.Basis.ofVectorSpace (ZMod p) H
    by_contra hall
    push Not at hall
    apply hw
    apply B.repr.injective
    ext i
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hall (B.coord i)
  obtain ⟨ξ0, hξ0⟩ := hex
  have hne1 : ZMod.stdAddChar (ξ0 w) ≠ 1 := fun h1 =>
    hξ0 (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (ξ0 w)).mp h1)
  have hshift : ZMod.stdAddChar (ξ0 w) * ∑ ξ : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξ w) =
      ∑ ξ : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξ w) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft ξ0) _ _ fun ξ => ?_
    simp [AddChar.map_add_eq_mul]
  have : (ZMod.stdAddChar (ξ0 w) - 1) * ∑ ξ : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξ w) = 0
    := by
    linear_combination hshift
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)

lemma group_character_sum_eq_zero {H : Submodule (ZMod p) (Fin n → ZMod p)}
    {ξ : Module.Dual (ZMod p) H} (hξ : ξ ≠ 0) :
    ∑ x : H, ZMod.stdAddChar (ξ x) = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hex : ∃ x0 : H, ξ x0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ (LinearMap.ext hall)
  obtain ⟨x0, hx0⟩ := hex
  have hne1 : ZMod.stdAddChar (ξ x0) ≠ 1 := fun h1 =>
    hx0 (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (ξ x0)).mp h1)
  have hshift : ZMod.stdAddChar (ξ x0) * ∑ x : H, ZMod.stdAddChar (ξ x) =
      ∑ x : H, ZMod.stdAddChar (ξ x) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x0) _ _ fun x => ?_
    simp [map_add, AddChar.map_add_eq_mul]
  have : (ZMod.stdAddChar (ξ x0) - 1) * ∑ x : H, ZMod.stdAddChar (ξ x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)

lemma card_dual_eq_card (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    Fintype.card (Module.Dual (ZMod p) H) = Fintype.card H := by
  have h1 : Fintype.card (Module.Dual (ZMod p) H) =
      Fintype.card (ZMod p) ^ Module.finrank (ZMod p) (Module.Dual (ZMod p) H) :=
    Module.card_eq_pow_finrank (K := ZMod p) (V := Module.Dual (ZMod p) H)
  have h2 : Fintype.card H = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) H :=
    Module.card_eq_pow_finrank (K := ZMod p) (V := H)
  rw [h1, h2, Subspace.dual_finrank_eq]

noncomputable def labelCharEnergy {H : Submodule (ZMod p) (Fin n → ZMod p)} {K : ℕ}
    (Q : H → Fin K) (ξ : Module.Dual (ZMod p) H) : ℝ :=
  ∑ c : Fin K,
    let S := Finset.univ.filter (fun x : H => Q x = c)
    if S.card = 0 then 0
    else ‖∑ x ∈ S, ZMod.stdAddChar (ξ x)‖ ^ 2 / ((Fintype.card H : ℝ) * (S.card : ℝ))

lemma sum_labelCharEnergy_le {H : Submodule (ZMod p) (Fin n → ZMod p)} {K : ℕ}
    (Q : H → Fin K) :
    ∑ ξ : Module.Dual (ZMod p) H, labelCharEnergy Q ξ ≤ (K : ℝ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold labelCharEnergy
  rw [Finset.sum_comm]
  calc ∑ c : Fin K, ∑ ξ : Module.Dual (ZMod p) H,
          (if (Finset.univ.filter (fun x : H => Q x = c)).card = 0 then 0
           else ‖∑ x ∈ Finset.univ.filter (fun x : H => Q x = c), ZMod.stdAddChar (ξ x)‖ ^ 2 /
             ((Fintype.card H : ℝ) * ((Finset.univ.filter (fun x : H => Q x = c)).card : ℝ)))
      ≤ ∑ _c : Fin K, (1 : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        set S := Finset.univ.filter (fun x : H => Q x = c)
        by_cases hS : S.card = 0
        · simp [hS]
        · simp only [ite_eq_right hS, ← Finset.sum_div]
          have hsum_sq : ∑ ξ : Module.Dual (ZMod p) H, ‖∑ x ∈ S, ZMod.stdAddChar (ξ x)‖ ^ 2 =
              (Fintype.card H : ℝ) * (S.card : ℝ) := by
            have hC : ((∑ ξ : Module.Dual (ZMod p) H, ‖∑ x ∈ S,
              ZMod.stdAddChar (ξ x)‖ ^ 2 : ℝ) : ℂ) =
                ((Fintype.card H : ℝ) * (S.card : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              have hterm : ∀ ξ : Module.Dual (ZMod p) H,
                  ((‖∑ x ∈ S, ZMod.stdAddChar (ξ x)‖ ^ 2 : ℝ) : ℂ) =
                  ∑ x ∈ S, ∑ y ∈ S, ZMod.stdAddChar (ξ (x - y)) := by
                intro ξ
                rw [← mul_star_self_eq_norm_sq, star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [star_stdAddChar, ← AddChar.map_add_eq_mul, map_sub, sub_eq_add_neg]
              simp_rw [hterm]
              rw [Finset.sum_comm]
              have hswap : ∑ x ∈ S, ∑ ξ : Module.Dual (ZMod p) H, ∑ y ∈ S,
                ZMod.stdAddChar (ξ (x - y)) =
                  ∑ x ∈ S, ∑ y ∈ S, ∑ ξ : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξ (x - y)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              rw [hswap]
              have hinner : ∀ x ∈ S, ∑ y ∈ S, ∑ ξ : Module.Dual (ZMod p) H,
                ZMod.stdAddChar (ξ (x - y)) =
                  (Fintype.card H : ℂ) := by
                intro x hx
                rw [Finset.sum_eq_single x]
                · simp [card_dual_eq_card]
                · intro y _ hyx
                  exact dual_character_sum_eq_zero (sub_ne_zero.mpr (Ne.symm hyx))
                · intro hnx; exact absurd hx hnx
              rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
              push_cast; rfl
            exact Complex.ofReal_inj.mp (by rw [Complex.ofReal_mul]; exact hC)
          have hden : (0 : ℝ) < (Fintype.card H : ℝ) * (S.card : ℝ) :=
            mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))
          rw [hsum_sq, div_self hden.ne']
    _ = (K : ℝ) := by simp

lemma fourier_coeff_le_labelCharEnergy {H : Submodule (ZMod p) (Fin n → ZMod p)} {K : ℕ}
    (Q : H → Fin K) (g : H → ℂ) (hg : ∀ x y : H, Q x = Q y → g x = g y)
    (ξ : Module.Dual (ZMod p) H) :
    ‖((1 / (Fintype.card H : ℝ) : ℝ) : ℂ) * ∑ x : H, g x * star (ZMod.stdAddChar (ξ x))‖ ^ 2 ≤
      labelCharEnergy Q ξ * ((1 / (Fintype.card H : ℝ)) * ∑ x : H, ‖g x‖ ^ 2) := by
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Group by classes `c : Fin K`.
  have hsplit_sum : ∑ x : H, g x * star (ZMod.stdAddChar (ξ x)) =
      ∑ c : Fin K, ∑ x ∈ Finset.univ.filter (fun x : H => Q x =
        c), g x * star (ZMod.stdAddChar (ξ x)) := by
    have := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := Q)
      (fun _ _ => Finset.mem_univ _) (f := fun x => g x * star (ZMod.stdAddChar (ξ x)))).symm
    exact this
  have hsplit_norm : ∑ x : H, ‖g x‖ ^ 2 =
      ∑ c : Fin K, ∑ x ∈ Finset.univ.filter (fun x : H => Q x = c), ‖g x‖ ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := Q)
      (fun _ _ => Finset.mem_univ _) (f := fun x => ‖g x‖ ^ 2)).symm
  -- Pick representative value `val c` on each nonempty class.
  let val : Fin K → ℂ := fun c =>
    if h : (Finset.univ.filter (fun x : H => Q x = c)).Nonempty then g h.choose else 0
  have hclass_val : ∀ (c : Fin K) (x : H), x ∈ Finset.univ.filter (fun x : H => Q x = c) → g x =
    val c := by
    intro c x hx
    have hne : (Finset.univ.filter (fun x : H => Q x = c)).Nonempty := ⟨x, hx⟩
    simp only [val, dite_eq_left hne]
    have hx' := (Finset.mem_filter.mp hx).2
    have hc' := (Finset.mem_filter.mp hne.choose_spec).2
    exact hg x hne.choose (hx'.trans hc'.symm)
  have hsum_eq : ∑ x : H, g x * star (ZMod.stdAddChar (ξ x)) =
      ∑ c : Fin K, val c * star (∑ x ∈ Finset.univ.filter (fun x : H => Q x =
        c), ZMod.stdAddChar (ξ x)) := by
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => by rw [hclass_val c x hx]
  have hnorm_eq : ∑ x : H, ‖g x‖ ^ 2 =
      ∑ c : Fin K, ((Finset.univ.filter (fun x : H => Q x = c)).card : ℝ) * ‖val c‖ ^ 2 := by
    rw [hsplit_norm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∑ x ∈ Finset.univ.filter (fun x : H => Q x = c), ‖g x‖ ^ 2 =
        ∑ _x ∈ Finset.univ.filter (fun x : H => Q x = c), ‖val c‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hclass_val c x hx]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  let a : Fin K → ℝ := fun c =>
    let S := Finset.univ.filter (fun x : H => Q x = c)
    if S.card = 0 then 0 else ‖∑ x ∈ S, ZMod.stdAddChar (ξ x)‖ / Real.sqrt (S.card : ℝ)
  let b : Fin K → ℝ := fun c =>
    let S := Finset.univ.filter (fun x : H => Q x = c)
    Real.sqrt (S.card : ℝ) * ‖val c‖
  have hle_ab : ‖∑ x : H, g x * star (ZMod.stdAddChar (ξ x))‖ ≤ ∑ c : Fin K, a c * b c := by
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    set S := Finset.univ.filter (fun x : H => Q x = c)
    by_cases hS : S.card = 0
    · have hemp : S = ∅ := Finset.card_eq_zero.mp hS
      simp [a, b, S, hemp]
    · have hSpos : (0 : ℝ) < Real.sqrt (S.card : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))
      simp only [a, b, S, ite_eq_right hS, norm_mul, norm_star]
      have hrew : ‖∑ x ∈ S, ZMod.stdAddChar (ξ x)‖ / Real.sqrt (S.card : ℝ) *
          (Real.sqrt (S.card : ℝ) * ‖val c‖) = ‖val c‖ * ‖∑ x ∈ S, ZMod.stdAddChar (ξ x)‖ := by
        field_simp [hSpos.ne']
      rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha_sq : ∑ c : Fin K, a c ^ 2 = (Fintype.card H : ℝ) * labelCharEnergy Q ξ := by
    unfold labelCharEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    set S := Finset.univ.filter (fun x : H => Q x = c)
    by_cases hS : S.card = 0
    · simp [a, S, hS]
    · simp only [a, S, ite_eq_right hS, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [hHpos.ne']
  have hb_sq : ∑ c : Fin K, b c ^ 2 = ∑ x : H, ‖g x‖ ^ 2 := by
    rw [hnorm_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsum_sq : ‖∑ x : H, g x * star (ZMod.stdAddChar (ξ x))‖ ^ 2 ≤
      ((Fintype.card H : ℝ) * labelCharEnergy Q ξ) * (∑ x : H, ‖g x‖ ^ 2) := by
    have hnn : 0 ≤ ∑ c : Fin K, a c * b c :=
      Finset.sum_nonneg fun c _ => by
        dsimp only [a, b]
        split_ifs
        · simp
        · positivity
    have hsq :=
      sq_le_sq' (by linarith [norm_nonneg (∑ x : H, g x * star (ZMod.stdAddChar (ξ x)))]) hle_ab
    exact hsq.trans (by rw [← ha_sq, ← hb_sq]; exact hcs)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  have hfac : (1 / (Fintype.card H : ℝ)) ^ 2 *
      (((Fintype.card H : ℝ) * labelCharEnergy Q ξ) * ∑ x : H, ‖g x‖ ^ 2) =
      labelCharEnergy Q ξ * ((1 / (Fintype.card H : ℝ)) * ∑ x : H, ‖g x‖ ^ 2) := by
    field_simp [hHpos.ne']
  calc (1 / (Fintype.card H : ℝ)) ^ 2 * ‖∑ x : H, g x * star (ZMod.stdAddChar (ξ x))‖ ^ 2
      ≤ (1 / (Fintype.card H : ℝ)) ^ 2 *
          (((Fintype.card H : ℝ) * labelCharEnergy Q ξ) * ∑ x : H, ‖g x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    _ = _ := hfac

noncomputable def prodChar {H : Submodule (ZMod p) (Fin n → ZMod p)} {k : ℕ}
    (ξ : Fin k → Module.Dual (ZMod p) H) (x : Fin k → H) : ℂ :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ∏ i : Fin k, ZMod.stdAddChar (ξ i (x i))

lemma prodChar_add {H : Submodule (ZMod p) (Fin n → ZMod p)} {k : ℕ}
    (ξ : Fin k → Module.Dual (ZMod p) H) (x y : Fin k → H) :
    prodChar ξ (fun i => x i + y i) = prodChar ξ x * prodChar ξ y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [prodChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => by simp [map_add, AddChar.map_add_eq_mul]

lemma prodChar_orth {H : Submodule (ZMod p) (Fin n → ZMod p)} {k : ℕ}
    (ξ η : Fin k → Module.Dual (ZMod p) H) :
    ∑ x : Fin k → H, prodChar ξ x * star (prodChar η x) =
      if ξ = η then ((Fintype.card H : ℝ) : ℂ) ^ k else 0 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hprod : ∑ x : Fin k → H, prodChar ξ x * star (prodChar η x) =
      ∏ i : Fin k, ∑ u : H, ZMod.stdAddChar ((ξ i - η i) u) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [prodChar, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul, LinearMap.sub_apply, sub_eq_add_neg]
  rw [hprod]
  by_cases h : ξ = η
  · subst h; rw [ite_eq_left rfl]
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin k, ξ i - η i ≠ 0 := by
      by_contra hall; push Not at hall
      exact h (funext fun i => sub_eq_zero.mp (hall i))
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (group_character_sum_eq_zero hi0)

noncomputable def prodFourier {H : Submodule (ZMod p) (Fin n → ZMod p)} {k : ℕ}
    (F : (Fin k → H) → ℂ) (ξ : Fin k → Module.Dual (ZMod p) H) : ℂ :=
  ((1 / ((Fintype.card H : ℝ) ^ k) : ℝ) : ℂ) * ∑ x : Fin k → H, F x * star (prodChar ξ x)

lemma prodFourier_inv {H : Submodule (ZMod p) (Fin n → ZMod p)} {k : ℕ}
    (F : (Fin k → H) → ℂ) (x : Fin k → H) :
    F x = ∑ ξ : Fin k → Module.Dual (ZMod p) H, prodFourier F ξ * prodChar ξ x := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Hcard : ℝ := (Fintype.card H : ℝ)
  have hHcard_pos : 0 < Hcard := Nat.cast_pos.mpr Fintype.card_pos
  simp only [prodFourier, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin k → H,
      ∑ ξ : Fin k →
        Module.Dual (ZMod p) H,
          ((1 / Hcard ^ k : ℝ) : ℂ) * (F y * star (prodChar ξ y)) * prodChar ξ x =
      if y = x then F x else 0 := by
    intro y
    have hfact : ∑ ξ : Fin k → Module.Dual (ZMod p) H,
          ((1 / Hcard ^ k : ℝ) : ℂ) * (F y * star (prodChar ξ y)) * prodChar ξ x =
        ((1 / Hcard ^ k : ℝ) : ℂ) * F y *
          ∏ i : Fin k, ∑ ξi : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξi (x i - y i)) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hch : star (prodChar ξ y) * prodChar ξ x = ∏ i : Fin k, ZMod.stdAddChar (ξ i (x i - y i))
        := by
        simp only [prodChar, star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [star_stdAddChar, ← AddChar.map_add_eq_mul, map_sub, add_comm, sub_eq_add_neg]
      calc ((1 / Hcard ^ k : ℝ) : ℂ) * (F y * star (prodChar ξ y)) * prodChar ξ x
          = ((1 / Hcard ^ k : ℝ) : ℂ) * F y * (star (prodChar ξ y) * prodChar ξ x) := by ring
        _ = _ := by rw [hch]
    rw [hfact]
    by_cases hyx : y = x
    · subst hyx; rw [ite_eq_left rfl]
      have : ∀ i : Fin k, ∑ ξi : Module.Dual (ZMod p) H, ZMod.stdAddChar (ξi (y i - y i)) =
        (Hcard : ℂ) :=
        fun i => by simp [Hcard, card_dual_eq_card]
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hne : (Hcard : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hHcard_pos.ne')
      push_cast; field_simp [hne]
    · rw [ite_eq_right hyx]
      have hex : ∃ i : Fin k, x i - y i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hyx (funext fun i => (sub_eq_zero.mp (hall i)).symm)
      obtain ⟨i0, hi0⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) (dual_character_sum_eq_zero hi0), mul_zero]
  rw [Finset.sum_congr rfl (fun y _ => hinner y), Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]

lemma prodFourier_parseval {H : Submodule (ZMod p) (Fin n → ZMod p)} {k : ℕ}
    (c : (Fin k → Module.Dual (ZMod p) H) → ℂ) :
    (1 / ((Fintype.card H : ℝ) ^ k)) *
      ∑ x : Fin k → H, ‖∑ ξ : Fin k → Module.Dual (ZMod p) H, c ξ * prodChar ξ x‖ ^ 2 =
    ∑ ξ : Fin k → Module.Dual (ZMod p) H, ‖c ξ‖ ^ 2 := by
  let Hcard : ℝ := (Fintype.card H : ℝ)
  have hHcard_pos : 0 < Hcard := Nat.cast_pos.mpr Fintype.card_pos
  have hC : (((1 / Hcard ^ k) * ∑ x : Fin k → H, ‖∑ ξ, c ξ * prodChar ξ x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ξ, ‖c ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
    have hL : ∑ x : Fin k → H, ((‖∑ ξ, c ξ * prodChar ξ x‖ ^ 2 : ℝ) : ℂ) =
        ∑ ξ, ((‖c ξ‖ ^ 2 : ℝ) : ℂ) * (Hcard : ℂ) ^ k := by
      have hexp : ∀ x : Fin k → H, ((‖∑ ξ, c ξ * prodChar ξ x‖ ^ 2 : ℝ) : ℂ) =
          ∑ ξ, ∑ η, c ξ * star (c η) * (prodChar ξ x * star (prodChar η x)) := by
        intro x
        rw [← mul_star_self_eq_norm_sq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => by rw [star_mul']; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ η, ∑ x : Fin k → H, c ξ * star (c η) * (prodChar ξ x * star (prodChar η x)) =
          if ξ = η then ((‖c ξ‖ ^ 2 : ℝ) : ℂ) * (Hcard : ℂ) ^ k else 0 := by
        intro η
        rw [← Finset.mul_sum, prodChar_orth ξ η]
        by_cases h : ξ = η
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_star_self_eq_norm_sq]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      rw [Finset.sum_congr rfl (fun η _ => hinner η), Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ ξ)]
    rw [hL, ← Finset.sum_mul]
    have hne : (Hcard : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hHcard_pos.ne')
    push_cast; field_simp [hne]
  exact Complex.ofReal_inj.mp hC

lemma parseval_coset_diff_fourier {H H' : Submodule (ZMod p) (Fin n → ZMod p)}
    (hH' : H' ≤ H) {k : ℕ} (F : (Fin k → H) → ℂ) (x : Fin k → H) :
    let IH : (Fin k → H) → ℂ := fun y =>
      ((1 / (Fintype.card H : ℝ) : ℝ) : ℂ) * ∑ h : H, F (fun i => y i + h)
    let avgH' : (Fin k → H) → ℂ := fun y =>
      ((1 / ((Fintype.card H' : ℝ) ^ k) : ℝ) : ℂ) *
        ∑ h : Fin k → H', IH (fun i => y i + ⟨(h i).1, hH' (h i).2⟩)
    IH x - avgH' x =
      ∑ ξ : Fin k → Module.Dual (ZMod p) H,
        (if (∑ i : Fin k, ξ i = 0) ∧ ¬ (∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH' u.2⟩ = 0)
         then prodFourier F ξ else 0) * prodChar ξ x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro IH avgH'
  let Hcard : ℝ := (Fintype.card H : ℝ)
  let H'card : ℝ := (Fintype.card H' : ℝ)
  have hHcard_pos : 0 < Hcard := Nat.cast_pos.mpr Fintype.card_pos
  have hH'card_pos : 0 < H'card := Nat.cast_pos.mpr Fintype.card_pos
  have hIH : ∀ y : Fin k → H,
      IH y = ∑ ξ : Fin k → Module.Dual (ZMod p) H,
        (if ∑ i : Fin k, ξ i = 0 then prodFourier F ξ else 0) * prodChar ξ y := by
    intro y
    dsimp only [IH]
    have h1 : ∑ h : H, F (fun i => y i + h) =
        ∑ ξ : Fin k → Module.Dual (ZMod p) H,
          prodFourier F ξ * prodChar ξ y * ∑ h : H, ZMod.stdAddChar ((∑ i : Fin k, ξ i) h) := by
      simp_rw [prodFourier_inv F]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [prodChar_add ξ y (fun _ => h)]
      have hdiag : prodChar ξ (fun _ => h) = ZMod.stdAddChar ((∑ i : Fin k, ξ i) h) := by
        simp only [prodChar, LinearMap.sum_apply, stdAddChar_sum]
      rw [hdiag]; ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hz : ∑ i : Fin k, ξ i = 0
    · rw [ite_eq_left hz, hz]
      have hsumH : ∑ h : H, ZMod.stdAddChar ((0 : Module.Dual (ZMod p) H) h) = (Hcard : ℂ) := by
        simp [Hcard]
      rw [hsumH]
      have hne : (Hcard : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHcard_pos.ne'
      change ((1 / Hcard : ℝ) : ℂ) * (prodFourier F ξ * prodChar ξ y * (Hcard : ℂ)) =
        prodFourier F ξ * prodChar ξ y
      push_cast; field_simp [hne]
    · rw [ite_eq_right hz, zero_mul, group_character_sum_eq_zero hz, mul_zero, mul_zero]
  have havg : avgH' x =
      ∑ ξ : Fin k → Module.Dual (ZMod p) H,
        (if (∑ i : Fin k, ξ i = 0) ∧ (∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH' u.2⟩ = 0)
         then prodFourier F ξ else 0) * prodChar ξ x := by
    dsimp only [avgH']
    have h1 : ∑ h : Fin k → H', IH (fun i => x i + ⟨(h i).1, hH' (h i).2⟩) =
        ∑ ξ : Fin k → Module.Dual (ZMod p) H,
          (if ∑ i : Fin k, ξ i = 0 then prodFourier F ξ else 0) * prodChar ξ x *
          ∏ i : Fin k, ∑ u : H', ZMod.stdAddChar (ξ i ⟨u.1, hH' u.2⟩) := by
      simp_rw [hIH]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [prodChar_add ξ x (fun i => ⟨(h i).1, hH' (h i).2⟩)]
      simp only [prodChar]; ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hz : ∑ i : Fin k, ξ i = 0
    · by_cases ha : ∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH' u.2⟩ = 0
      · rw [ite_eq_left hz, ite_eq_left ⟨hz, ha⟩]
        have hprod : ∏ i : Fin k, ∑ u : H', ZMod.stdAddChar (ξ i ⟨u.1, hH' u.2⟩) = (H'card : ℂ) ^ k
          := by
          have : ∀ i : Fin k, ∑ u : H', ZMod.stdAddChar (ξ i ⟨u.1, hH' u.2⟩) = (H'card : ℂ) :=
            fun i => by simp [ha i, H'card]
          simp [this]
        rw [hprod]
        have hne : (H'card : ℂ) ^ k ≠ 0 :=
          pow_ne_zero k (Complex.ofReal_ne_zero.mpr hH'card_pos.ne')
        change ((1 / H'card ^ k : ℝ) : ℂ) * (prodFourier F ξ * prodChar ξ x * (H'card : ℂ) ^ k) =
          prodFourier F ξ * prodChar ξ x
        push_cast; field_simp [hne]
      · rw [ite_eq_left hz, ite_eq_right (fun h => ha h.2), zero_mul]
        push Not at ha
        obtain ⟨i0, u0, hu0⟩ := ha
        let ξ' : Module.Dual (ZMod p) H' := (ξ i0).comp (Submodule.inclusion hH')
        have hξ'ne : ξ' ≠ 0 := fun h0 => hu0 (congr_fun (congr_arg DFunLike.coe h0) u0)
        have hzero : ∑ u : H', ZMod.stdAddChar (ξ i0 ⟨u.1, hH' u.2⟩) = 0 := by
          have h1 : ∑ u : H', ZMod.stdAddChar (ξ i0 ⟨u.1, hH' u.2⟩) =
              ∑ u : H', ZMod.stdAddChar (ξ' u) := Finset.sum_congr rfl fun _ _ => rfl
          rw [h1]
          exact group_character_sum_eq_zero hξ'ne
        rw [Finset.prod_eq_zero (Finset.mem_univ i0) hzero, mul_zero, mul_zero]
    · simp [hz]
  rw [hIH x, havg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hz : ∑ i : Fin k, ξ i = 0
  · by_cases ha : ∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH' u.2⟩ = 0
    · rw [ite_eq_left hz, ite_eq_left ⟨hz, ha⟩, ite_eq_right (fun h => h.2 ha)]; simp
    · rw [ite_eq_left hz, ite_eq_right (fun h => ha h.2), ite_eq_left ⟨hz, ha⟩]; simp
  · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.1), ite_eq_right (fun h => hz h.1)]; simp

lemma parseval_coset_slot_bound {H : Submodule (ZMod p) (Fin n → ZMod p)} {k K : ℕ}
    (hk : 1 ≤ k) (P : Fin k → H → Fin K) {ε : ℝ} (hε : 0 < ε)
    (F : (Fin k → H) → ℂ) (hF_bd : ∀ x, ‖F x‖ ≤ 1)
    (hF_meas : ∀ x y : Fin k → H, (∀ i, P i (x i) = P i (y i)) → F x = F y)
    (i : Fin k) :
    ∑ ξ : Fin k → Module.Dual (ZMod p) H,
      (if (∑ j : Fin k, ξ j = 0) ∧ labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ)
       then ‖prodFourier F ξ‖ ^ 2 else 0) ≤ ε ^ 2 / (k : ℝ) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Hcard : ℝ := (Fintype.card H : ℝ)
  have hHcard_pos : 0 < Hcard := Nat.cast_pos.mpr Fintype.card_pos
  let ι := {j : Fin k // j ≠ i}
  let extFreq : (ι → Module.Dual (ZMod p) H) → (Fin k → Module.Dual (ZMod p) H) := fun η j =>
    if h : j = i then - ∑ u : ι, η u else η ⟨j, h⟩
  have hext_sumZero : ∀ η, ∑ j : Fin k, extFreq η j = 0 := by
    intro η
    dsimp only [extFreq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dite_eq_left rfl]
    have hrest : ∑ j ∈ Finset.univ.erase i, (if h : j = i then -∑ u : ι, η u else η ⟨j, h⟩) =
        ∑ u : ι, η u := by
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
    rw [hrest, neg_add_cancel]
  have hsum_reindex : ∑ ξ : Fin k → Module.Dual (ZMod p) H,
        (if (∑ j : Fin k, ξ j = 0) ∧ labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ)
         then ‖prodFourier F ξ‖ ^ 2 else 0) =
      ∑ η : ι → Module.Dual (ZMod p) H,
        if labelCharEnergy (P i) (extFreq η i) ≤ ε ^ 2 / (k : ℝ)
        then ‖prodFourier F (extFreq η)‖ ^ 2 else 0 := by
    have hrew : ∀ ξ : Fin k → Module.Dual (ZMod p) H,
        (if (∑ j : Fin k, ξ j = 0) ∧ labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ)
         then ‖prodFourier F ξ‖ ^ 2 else 0) =
        (if ∑ j : Fin k, ξ j = 0 then
          (if labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ) then ‖prodFourier F ξ‖ ^ 2 else 0)
         else 0) := fun ξ => by by_cases h1 : ∑ j : Fin k, ξ j = 0 <;> simp [h1]
    simp_rw [hrew]
    rw [← Finset.sum_filter (p := fun ξ : Fin k → Module.Dual (ZMod p) H => ∑ j : Fin k, ξ j = 0)]
    refine Finset.sum_bij (fun ξ _ => fun u : ι => ξ u.1)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ξ1 hξ1 ξ2 hξ2 hEq
      have h1 : ∑ j : Fin k, ξ1 j = 0 := (Finset.mem_filter.mp hξ1).2
      have h2 : ∑ j : Fin k, ξ2 j = 0 := (Finset.mem_filter.mp hξ2).2
      funext j
      by_cases hj : j = i
      · subst hj
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1 h2
        have hrest : ∑ l ∈ Finset.univ.erase j, ξ1 l = ∑ l ∈ Finset.univ.erase j, ξ2 l :=
          Finset.sum_congr rfl fun l hl => congr_fun hEq ⟨l, (Finset.mem_erase.mp hl).1⟩
        rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, hrest]
      · exact congr_fun hEq ⟨j, hj⟩
    · intro η _
      refine ⟨extFreq η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_sumZero η⟩, ?_⟩
      funext u; simp [extFreq, u.2]
    · intro ξ hξ
      have h1 : ∑ j : Fin k, ξ j = 0 := (Finset.mem_filter.mp hξ).2
      have hEq : extFreq (fun u : ι => ξ u.1) = ξ := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [extFreq, dite_eq_left rfl]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
          have hrest : ∑ u : ι, ξ u.1 = ∑ l ∈ Finset.univ.erase j, ξ l := by
            refine Finset.sum_bij (fun u _ => u.1)
              (fun u _ => Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun l hl => ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hrest]; exact (eq_neg_of_add_eq_zero_left h1).symm
        · simp [extFreq, hj]
      rw [hEq]
  let g_of : (ι → Module.Dual (ZMod p) H) → H → ℂ := fun η xi =>
    ((1 / (Hcard ^ (k - 1)) : ℝ) : ℂ) *
      ∑ y : ι → H, F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
        star (∏ u : ι, ZMod.stdAddChar (η u (y u)))
  have hg_meas : ∀ η (a b : H), P i a = P i b → g_of η a = g_of η b := by
    intro η a b hab
    dsimp only [g_of]; congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; apply hF_meas
    intro j; by_cases hj : j = i
    · subst hj; simpa using hab
    · simp [hj]
  have hfhat_eq : ∀ η, prodFourier F (extFreq η) =
      ((1 / Hcard : ℝ) : ℂ) * ∑ xi : H, g_of η xi * star (ZMod.stdAddChar (extFreq η i xi)) := by
    intro η
    dsimp only [prodFourier, g_of]
    have hpow : Hcard ^ k = Hcard * Hcard ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    let eDom : (Fin k → H) ≃ H × (ι → H) :=
      { toFun := fun x => (x i, fun u => x u.1)
        invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
        left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun q => Prod.ext (by simp) (funext fun u => by simp [u.2]) }
    rw [Fintype.sum_equiv eDom _ (fun q => F (eDom.symm q) *
      star (prodChar (extFreq η) (eDom.symm q)))
      (fun x => by simp)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xi _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hχ_split : prodChar (extFreq η) (eDom.symm (xi, y)) =
        ZMod.stdAddChar (extFreq η i xi) * ∏ u : ι, ZMod.stdAddChar (η u (y u)) := by
      dsimp only [prodChar, eDom]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [extFreq, (Finset.mem_erase.mp hj).1])
    rw [hχ_split, star_mul', hpow]
    have heDom_symm : eDom.symm (xi, y) = (fun j => if h : j = i then xi else y ⟨j, h⟩) := rfl
    rw [heDom_symm]
    push_cast; ring
  have hparseval_y : ∀ xi : H,
      ∑ η : ι → Module.Dual (ZMod p) H, ‖g_of η xi‖ ^ 2 =
        (1 / (Hcard ^ (k - 1))) * ∑ y : ι → H, ‖F (fun j => if h : j = i then xi else y ⟨j, h⟩)‖ ^ 2
          := by
    intro xi
    have hι_card : Fintype.card ι = k - 1 := by
      have := Fintype.card_subtype_compl (fun j : Fin k => j = i)
      simp [ι] at this ⊢
    have hC : ((∑ η : ι → Module.Dual (ZMod p) H, ‖g_of η xi‖ ^ 2 : ℝ) : ℂ) =
        (((1 / Hcard ^ (k - 1)) * ∑ y : ι → H, ‖F (fun j => if h : j =
          i then xi else y ⟨j, h⟩)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      have hterm : ∀ η : ι → Module.Dual (ZMod p) H, ((‖g_of η xi‖ ^ 2 : ℝ) : ℂ) =
          ((1 / Hcard ^ (k - 1) : ℝ) : ℂ) ^ 2 *
            ∑ y : ι → H, ∑ z : ι → H,
              F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
              star (F (fun j => if h : j = i then xi else z ⟨j, h⟩)) *
              ∏ u : ι, ZMod.stdAddChar (η u (z u - y u)) := by
        intro η
        rw [← mul_star_self_eq_norm_sq]
        dsimp only [g_of]
        rw [star_mul', star_sum]
        have hconj : star (((1 / Hcard ^ (k - 1) : ℝ) : ℂ)) = ((1 / Hcard ^ (k - 1) : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        rw [hconj]
        have h1 : ((1 / Hcard ^ (k - 1) : ℝ) : ℂ) *
            (∑ y : ι → H, F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
              star (∏ u : ι, ZMod.stdAddChar (η u (y u)))) *
            (((1 / Hcard ^ (k - 1) : ℝ) : ℂ) *
              ∑ z : ι → H, star (F (fun j => if h : j = i then xi else z ⟨j, h⟩) *
                star (∏ u : ι, ZMod.stdAddChar (η u (z u))))) =
            ((1 / Hcard ^ (k - 1) : ℝ) : ℂ) ^ 2 *
            ((∑ y : ι → H, F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
              star (∏ u : ι, ZMod.stdAddChar (η u (y u)))) *
            (∑ z : ι → H, star (F (fun j => if h : j = i then xi else z ⟨j, h⟩)) *
              ∏ u : ι, ZMod.stdAddChar (η u (z u)))) := by
          simp only [star_mul', star_star]; ring
        rw [h1]; congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hpr : star (∏ u : ι, ZMod.stdAddChar (η u (y u))) *
            (∏ u : ι, ZMod.stdAddChar (η u (z u))) =
            ∏ u : ι, ZMod.stdAddChar (η u (z u - y u)) := by
          rw [star_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u _ => by
            rw [star_stdAddChar, ← AddChar.map_add_eq_mul, map_sub, add_comm, sub_eq_add_neg]
        calc F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
              star (∏ u : ι, ZMod.stdAddChar (η u (y u))) *
              (star (F (fun j => if h : j = i then xi else z ⟨j, h⟩)) *
                ∏ u : ι, ZMod.stdAddChar (η u (z u)))
            = F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
              star (F (fun j => if h : j = i then xi else z ⟨j, h⟩)) *
              (star (∏ u : ι, ZMod.stdAddChar (η u (y u))) *
                ∏ u : ι, ZMod.stdAddChar (η u (z u))) := by ring
          _ = _ := by rw [hpr]
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : ∀ y : ι → H,
          ∑ η : ι → Module.Dual (ZMod p) H, ∑ z : ι → H,
            F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
            star (F (fun j => if h : j = i then xi else z ⟨j, h⟩)) *
            ∏ u : ι, ZMod.stdAddChar (η u (z u - y u)) =
          ((‖F (fun j => if h : j = i then xi else y ⟨j, h⟩)‖ ^ 2 : ℝ) : ℂ) * (Hcard : ℂ) ^ (k - 1)
            := by
        intro y
        rw [Finset.sum_comm]
        have hinner : ∀ z : ι → H,
            ∑ η : ι → Module.Dual (ZMod p) H,
              F (fun j => if h : j = i then xi else y ⟨j, h⟩) *
              star (F (fun j => if h : j = i then xi else z ⟨j, h⟩)) *
              ∏ u : ι, ZMod.stdAddChar (η u (z u - y u)) =
            if z = y then ((‖F (fun j => if h : j = i then xi else y ⟨j, h⟩)‖ ^ 2 : ℝ) : ℂ) *
              (Hcard : ℂ) ^ (k - 1) else 0 := by
          intro z
          rw [← Finset.mul_sum]
          have hprod : ∑ η : ι →
            Module.Dual (ZMod p) H, ∏ u : ι, ZMod.stdAddChar (η u (z u - y u)) =
              ∏ u : ι, ∑ ηu : Module.Dual (ZMod p) H, ZMod.stdAddChar (ηu (z u - y u)) :=
            (Fintype.prod_sum (fun (u : ι) (ηu : Module.Dual (ZMod p) H) =>
              ZMod.stdAddChar (ηu (z u - y u)))).symm
          rw [hprod]
          by_cases hzy : z = y
          · subst hzy; rw [ite_eq_left rfl]
            have h1 : ∀ u : ι, ∑ ηu : Module.Dual (ZMod p) H, ZMod.stdAddChar (ηu (z u - z u)) =
              (Hcard : ℂ) :=
              fun u => by simp [Hcard, card_dual_eq_card]
            simp only [h1, Finset.prod_const, Finset.card_univ, hι_card, mul_star_self_eq_norm_sq]
          · rw [ite_eq_right hzy]
            have hex : ∃ u : ι, z u - y u ≠ 0 := by
              by_contra hall; push Not at hall
              exact hzy (funext fun u => sub_eq_zero.mp (hall u))
            obtain ⟨u0, hu0⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ u0) (dual_character_sum_eq_zero hu0), mul_zero]
        rw [Finset.sum_congr rfl (fun z _ => hinner z), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ y)]
      rw [Finset.sum_congr rfl (fun y _ => hswap y), ← Finset.sum_mul]
      have hne : (Hcard : ℂ) ^ (k - 1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hHcard_pos.ne')
      push_cast; field_simp [hne]
    exact Complex.ofReal_inj.mp hC
  rw [hsum_reindex]
  calc ∑ η : ι → Module.Dual (ZMod p) H,
        (if labelCharEnergy (P i) (extFreq η i) ≤
          ε ^ 2 / (k : ℝ) then ‖prodFourier F (extFreq η)‖ ^ 2 else 0)
      ≤ ∑ η : ι → Module.Dual (ZMod p) H,
          (ε ^ 2 / (k : ℝ)) * ((1 / Hcard) * ∑ xi : H, ‖g_of η xi‖ ^ 2) := by
        refine Finset.sum_le_sum fun η _ => ?_
        by_cases hle : labelCharEnergy (P i) (extFreq η i) ≤ ε ^ 2 / (k : ℝ)
        · rw [ite_eq_left hle, hfhat_eq η]
          exact (fourier_coeff_le_labelCharEnergy (P i) (g_of η) (hg_meas η) (extFreq η i)).trans
            (mul_le_mul_of_nonneg_right hle (by positivity))
        · rw [ite_eq_right hle]; positivity
    _ = (ε ^ 2 / (k : ℝ)) * ((1 / Hcard) * ∑ xi : H, ∑ η : ι →
      Module.Dual (ZMod p) H, ‖g_of η xi‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (ε ^ 2 / (k : ℝ)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp_rw [hparseval_y]
        have hbd : ∀ xi : H, (1 / Hcard ^ (k - 1)) *
            ∑ y : ι → H, ‖F (fun j => if h : j = i then xi else y ⟨j, h⟩)‖ ^ 2 ≤ 1 := by
          intro xi
          have hι_card : Fintype.card ι = k - 1 := by
            have := Fintype.card_subtype_compl (fun j : Fin k => j = i)
            simp [ι] at this ⊢
          calc (1 / Hcard ^ (k - 1)) * ∑ y : ι → H, ‖F (fun j => if h : j =
            i then xi else y ⟨j, h⟩)‖ ^ 2
              ≤ (1 / Hcard ^ (k - 1)) * ∑ _y : ι → H, (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
                have := hF_bd (fun j => if h : j = i then xi else y ⟨j, h⟩)
                nlinarith [norm_nonneg (F (fun j => if h : j = i then xi else y ⟨j, h⟩))]
            _ = (1 / Hcard ^ (k - 1)) * (Hcard ^ (k - 1)) := by
                simp [Hcard, hι_card]
            _ = 1 := by field_simp [hHcard_pos.ne']
        calc (1 / Hcard) * ∑ xi : H, (1 / Hcard ^ (k - 1)) *
                ∑ y : ι → H, ‖F (fun j => if h : j = i then xi else y ⟨j, h⟩)‖ ^ 2
            ≤ (1 / Hcard) * ∑ _xi : H, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xi _ => hbd xi) (by positivity)
          _ = 1 := by simp [Hcard]
    _ = ε ^ 2 / (k : ℝ) := mul_one _

/-- Simplified pure-Parseval Lemma 6.2: for `k` coordinate `K`-partitions on `H`,
there is a subspace `H' ≤ H` with `|H| ≤ |H'| * p ^ (k² * K / ε²)` such that
averaging `I_H F` independently on each coordinate over `H'` changes it by `≤ ε` in `L²`. -/
lemma parseval_coset_approx {H : Submodule (ZMod p) (Fin n → ZMod p)} {k K : ℕ}
    (hk : 1 ≤ k) (P : Fin k → H → Fin K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H' : Submodule (ZMod p) (Fin n → ZMod p)) (hH' : H' ≤ H),
      Fintype.card H ≤ Fintype.card H' * p ^ (k * Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2)) ∧
      ∀ (F : (Fin k → H) → ℂ),
        (∀ x, ‖F x‖ ≤ 1) →
        (∀ x y : Fin k → H, (∀ i, P i (x i) = P i (y i)) → F x = F y) →
        let IH : (Fin k → H) → ℂ := fun x =>
          ((1 / (Fintype.card H : ℝ) : ℝ) : ℂ) * ∑ h : H, F (fun i => x i + h)
        let avgH' : (Fin k → H) → ℂ := fun x =>
          ((1 / ((Fintype.card H' : ℝ) ^ k) : ℝ) : ℂ) *
            ∑ h : Fin k → H', IH (fun i => x i + ⟨(h i).1, hH' (h i).2⟩)
        (1 / ((Fintype.card H : ℝ) ^ k)) * ∑ x : Fin k → H, ‖IH x - avgH' x‖ ^ 2 ≤ ε ^ 2 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S_i : Fin k → Finset (Module.Dual (ZMod p) H) := fun i =>
    Finset.univ.filter (fun ξ => ε ^ 2 / (k : ℝ) < labelCharEnergy (P i) ξ)
  let S_V : Finset (Module.Dual (ZMod p) H) := Finset.univ.biUnion S_i
  have hSi_card : ∀ i : Fin k, (S_i i).card ≤ Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2) := by
    intro i
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmarkov : ((S_i i).card : ℝ) * (ε ^ 2 / (k : ℝ)) ≤ (K : ℝ) := by
      calc ((S_i i).card : ℝ) * (ε ^ 2 / (k : ℝ))
          = ∑ _ξ ∈ S_i i, (ε ^ 2 / (k : ℝ)) := by simp
        _ ≤ ∑ ξ ∈ S_i i, labelCharEnergy (P i) ξ :=
            Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.mp hξ).2.le
        _ ≤ ∑ ξ : Module.Dual (ZMod p) H, labelCharEnergy (P i) ξ :=
            Finset.sum_le_univ_sum_of_nonneg fun ξ => Finset.sum_nonneg fun c _ => by
              dsimp only; split_ifs
              · exact le_rfl
              · positivity
        _ ≤ (K : ℝ) := sum_labelCharEnergy_le (P i)
    have hleR : ((S_i i).card : ℝ) ≤ (k : ℝ) * (K : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have : ((S_i i).card : ℝ) * (ε ^ 2 / (k : ℝ)) * (k : ℝ) ≤ (K : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hmarkov hk_pos.le
      have hsimp : ((S_i i).card : ℝ) * (ε ^ 2 / (k : ℝ)) * (k : ℝ) = ((S_i i).card : ℝ) * ε ^ 2
        := by
        field_simp [hk_pos.ne']
      linarith
    exact Nat.le_floor hleR
  have hSV_card : S_V.card ≤ k * Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2) := by
    calc S_V.card ≤ ∑ i : Fin k, (S_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2) :=
          Finset.sum_le_sum fun i _ => hSi_card i
      _ = k * Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2) := by simp
  let ev : H →ₗ[ZMod p] (S_V → ZMod p) :=
    { toFun := fun x ξ => ξ.1 x
      map_add' := fun x y => by ext ξ; simp
      map_smul' := fun c x => by ext ξ; simp }
  let H' : Submodule (ZMod p) (Fin n → ZMod p) := (LinearMap.ker ev).map H.subtype
  have hH'_le : H' ≤ H := Submodule.map_subtype_le H _
  have hcard_bound : Fintype.card H ≤
    Fintype.card H' * p ^ (k * Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2)) := by
    have hfr_ker : Module.finrank (ZMod p) (LinearMap.ker ev) = Module.finrank (ZMod p) H' :=
      (Submodule.equivMapOfInjective H.subtype H.injective_subtype (LinearMap.ker ev)).finrank_eq
    have hfr_rn := LinearMap.finrank_range_add_finrank_ker ev
    have hfr_rng : Module.finrank (ZMod p) (LinearMap.range ev) ≤ S_V.card := by
      calc Module.finrank (ZMod p) (LinearMap.range ev)
          ≤ Module.finrank (ZMod p) (S_V → ZMod p) := Submodule.finrank_le _
        _ = S_V.card := by simp
    have hfr_H : Module.finrank (ZMod p) H ≤
        Module.finrank (ZMod p) H' + k * Nat.floor ((k : ℝ) * (K : ℝ) / ε ^ 2) := by omega
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := H),
      Module.card_eq_pow_finrank (K := ZMod p) (V := H'), ZMod.card p, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr_H
  refine ⟨H', hH'_le, hcard_bound, ?_⟩
  intro F hF_bd hF_meas IH avgH'
  have hdiff : ∀ x : Fin k → H,
      IH x - avgH' x =
        ∑ ξ : Fin k → Module.Dual (ZMod p) H,
          (if (∑ i : Fin k, ξ i = 0) ∧ ¬ (∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH'_le u.2⟩ = 0)
           then prodFourier F ξ else 0) * prodChar ξ x :=
    fun x => parseval_coset_diff_fourier hH'_le F x
  simp_rw [hdiff]
  rw [prodFourier_parseval]
  calc ∑ ξ : Fin k → Module.Dual (ZMod p) H,
        ‖if (∑ i : Fin k, ξ i = 0) ∧ ¬ (∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH'_le u.2⟩ = 0)
         then prodFourier F ξ else 0‖ ^ 2
      ≤ ∑ i : Fin k, ∑ ξ : Fin k → Module.Dual (ZMod p) H,
          if (∑ j : Fin k, ξ j = 0) ∧ labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ)
          then ‖prodFourier F ξ‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun ξ _ => ?_
        by_cases h : (∑ i : Fin k, ξ i = 0) ∧ ¬ (∀ (i : Fin k) (u : H'), ξ i ⟨u.1, hH'_le u.2⟩ = 0)
        · rw [ite_eq_left h]
          have hnot := h.2; push Not at hnot
          obtain ⟨i0, u0, hu0⟩ := hnot
          have hle_e : labelCharEnergy (P i0) (ξ i0) ≤ ε ^ 2 / (k : ℝ) := by
            by_contra hgt; push Not at hgt
            have hSV_mem : ξ i0 ∈ S_V := Finset.mem_biUnion.mpr
              ⟨i0, Finset.mem_univ i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
            obtain ⟨w, hw_ker, hw_eq⟩ := u0.2
            have hval := congr_fun (LinearMap.mem_ker.mp hw_ker) ⟨ξ i0, hSV_mem⟩
            have hw_sub : (⟨u0.1, hH'_le u0.2⟩ : H) = w := Subtype.ext hw_eq.symm
            rw [hw_sub] at hu0
            exact hu0 hval
          calc ‖prodFourier F ξ‖ ^ 2
              = (if (∑ j : Fin k, ξ j = 0) ∧ labelCharEnergy (P i0) (ξ i0) ≤ ε ^ 2 / (k : ℝ)
                 then ‖prodFourier F ξ‖ ^ 2 else 0) := by rw [ite_eq_left ⟨h.1, hle_e⟩]
            _ ≤ ∑ i : Fin k, (if (∑ j : Fin k, ξ j =
              0) ∧ labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ)
                 then ‖prodFourier F ξ‖ ^ 2 else 0) :=
                Finset.single_le_sum
                  (f := fun i : Fin k => if (∑ j : Fin k, ξ j =
                    0) ∧ labelCharEnergy (P i) (ξ i) ≤ ε ^ 2 / (k : ℝ)
                    then ‖prodFourier F ξ‖ ^ 2 else 0)
                  (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
        · rw [ite_eq_right h, norm_zero, zero_pow (by norm_num)]
          exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    _ ≤ ∑ _i : Fin k, (ε ^ 2 / (k : ℝ)) :=
        Finset.sum_le_sum fun i _ => parseval_coset_slot_bound hk P hε F hF_bd hF_meas i
    _ = ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_pos]

end ParsevalCoset

structure TestTerm (p n : ℕ) [Fact p.Prime] where
  a : (Fin n → ZMod p) → ℂ
  b : (Fin n → ZMod p) → ℂ
  c : (Fin n → ZMod p) → ℂ
  B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p
  ha : ∀ x, ‖a x‖ ≤ 1
  hb : ∀ y, ‖b y‖ ≤ 1
  hc : ∀ d, ‖c d‖ ≤ 1

noncomputable def TestTerm.eval {p n : ℕ} [Fact p.Prime]
    (T : TestTerm p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℂ :=
  T.a z.1 * T.b z.2 * T.c (z.1 - z.2) * ZMod.stdAddChar (T.B z.1 z.2)

lemma norm_stdAddChar' {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

def TestTerm.mul {p n : ℕ} [Fact p.Prime] (T1 T2 : TestTerm p n) : TestTerm p n where
  a := fun x => T1.a x * T2.a x
  b := fun y => T1.b y * T2.b y
  c := fun d => T1.c d * T2.c d
  B := T1.B + T2.B
  ha := fun x => by
    rw [norm_mul];
      exact (mul_le_mul (T1.ha x) (T2.ha x) (norm_nonneg _) zero_le_one).trans (by norm_num)
  hb := fun y => by
    rw [norm_mul];
      exact (mul_le_mul (T1.hb y) (T2.hb y) (norm_nonneg _) zero_le_one).trans (by norm_num)
  hc := fun d => by
    rw [norm_mul];
      exact (mul_le_mul (T1.hc d) (T2.hc d) (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma TestTerm.eval_mul {p n : ℕ} [Fact p.Prime] (T1 T2 : TestTerm p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (T1.mul T2).eval z = T1.eval z * T2.eval z := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [TestTerm.eval, TestTerm.mul, LinearMap.add_apply, AddChar.map_add_eq_mul]
  ring

def TestTerm.mulDiag {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (w : (Fin n → ZMod p) → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1) : TestTerm p n where
  a := T.a
  b := T.b
  c := fun d => w d * T.c d
  B := T.B
  ha := T.ha
  hb := T.hb
  hc := fun d => by
    rw [norm_mul];
      exact (mul_le_mul (hw d) (T.hc d) (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma TestTerm.eval_mulDiag {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (w : (Fin n → ZMod p) → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (T.mulDiag w hw).eval z = w (z.1 - z.2) * T.eval z := by
  simp only [TestTerm.eval, TestTerm.mulDiag]; ring

noncomputable def TestTerm.translate {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (h : Fin n → ZMod p) : TestTerm p n where
  a := fun x => T.a (x + h) * ZMod.stdAddChar (T.B x h)
  b := fun y => T.b (y + h) * ZMod.stdAddChar (T.B h y)
  c := fun d => T.c d * ZMod.stdAddChar (T.B h h)
  B := T.B
  ha := fun x => by rw [norm_mul, norm_stdAddChar', mul_one]; exact T.ha (x + h)
  hb := fun y => by rw [norm_mul, norm_stdAddChar', mul_one]; exact T.hb (y + h)
  hc := fun d => by rw [norm_mul, norm_stdAddChar', mul_one]; exact T.hc d

lemma TestTerm.eval_translate {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (h : Fin n → ZMod p) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (T.translate h).eval z = T.eval (z + (h, h)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [TestTerm.eval, TestTerm.translate, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub, map_add, LinearMap.add_apply, AddChar.map_add_eq_mul]
  ring

noncomputable def TestTerm.restrictSet {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (A B : (Fin n → ZMod p) → Prop) : TestTerm p n where
  a := fun x => @ite ℂ (A x) (Classical.propDecidable _) (T.a x) 0
  b := fun y => @ite ℂ (B y) (Classical.propDecidable _) (T.b y) 0
  c := T.c
  B := T.B
  ha := fun x => by by_cases h : A x <;> simp [h, T.ha x]
  hb := fun y => by by_cases h : B y <;> simp [h, T.hb y]
  hc := T.hc

lemma TestTerm.eval_restrictSet {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (A B : (Fin n → ZMod p) → Prop) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (T.restrictSet A B).eval z =
      @ite ℂ (A z.1 ∧ B z.2) (Classical.propDecidable _) (T.eval z) 0 := by
  classical
  simp only [TestTerm.eval, TestTerm.restrictSet]
  by_cases hA : A z.1 <;> by_cases hB : B z.2 <;> simp [hA, hB]

abbrev TestExpansion (p n : ℕ) [Fact p.Prime] := List (ℂ × TestTerm p n)

noncomputable def TestExpansion.eval {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℂ :=
  (E.map fun t => t.1 * t.2.eval z).sum

noncomputable def TestExpansion.cost {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) : ℝ :=
  (E.map fun t => ‖t.1‖).sum

lemma TestExpansion.cost_nonneg {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n) :
    0 ≤ E.cost := by
  induction E with
  | nil => simp [TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.cost, List.map_cons, List.sum_cons] at ih ⊢
    linarith [norm_nonneg hd.1]

lemma TestExpansion.eval_append {p n : ℕ} [Fact p.Prime]
    (E1 E2 : TestExpansion p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (E1 ++ E2).eval z = E1.eval z + E2.eval z := by
  simp [TestExpansion.eval]

lemma TestExpansion.cost_append {p n : ℕ} [Fact p.Prime]
    (E1 E2 : TestExpansion p n) :
    (E1 ++ E2).cost = E1.cost + E2.cost := by
  simp [TestExpansion.cost]

def TestExpansion.smul {p n : ℕ} [Fact p.Prime] (c : ℂ) (E : TestExpansion p n) :
    TestExpansion p n :=
  E.map fun t => (c * t.1, t.2)

lemma TestExpansion.eval_smul {p n : ℕ} [Fact p.Prime] (c : ℂ) (E : TestExpansion p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (E.smul c).eval z = c * E.eval z := by
  induction E with
  | nil => simp [TestExpansion.smul, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.smul, TestExpansion.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma TestExpansion.cost_smul {p n : ℕ} [Fact p.Prime] (c : ℂ) (E : TestExpansion p n) :
    (E.smul c).cost = ‖c‖ * E.cost := by
  induction E with
  | nil => simp [TestExpansion.smul, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.smul, TestExpansion.cost, List.map_cons, List.sum_cons,
      norm_mul] at ih ⊢
    rw [ih]; ring

def TestExpansion.mul {p n : ℕ} [Fact p.Prime] (E1 E2 : TestExpansion p n) :
    TestExpansion p n :=
  E1.flatMap fun t1 => E2.map fun t2 => (t1.1 * t2.1, t1.2.mul t2.2)

lemma TestExpansion.eval_mul {p n : ℕ} [Fact p.Prime] (E1 E2 : TestExpansion p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (E1.mul E2).eval z = E1.eval z * E2.eval z := by
  have hrow : ∀ (t1 : ℂ × TestTerm p n) (L : TestExpansion p n),
      ((L.map fun t2 => (t1.1 * t2.1, t1.2.mul t2.2)).map fun t => t.1 * t.2.eval z).sum =
        t1.1 * t1.2.eval z * L.eval z := by
    intro t1 L
    induction L with
    | nil => simp [TestExpansion.eval]
    | cons h2 t2 ih2 =>
      simp only [TestExpansion.eval, List.map_cons, List.sum_cons, TestTerm.eval_mul] at ih2 ⊢
      rw [ih2]; ring
  induction E1 with
  | nil => simp [TestExpansion.mul, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.mul, TestExpansion.eval, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [hrow hd E2, ih]; dsimp only [TestExpansion.eval]; ring

lemma TestExpansion.cost_mul {p n : ℕ} [Fact p.Prime] (E1 E2 : TestExpansion p n) :
    (E1.mul E2).cost = E1.cost * E2.cost := by
  have hrow : ∀ (t1 : ℂ × TestTerm p n) (L : TestExpansion p n),
      ((L.map fun t2 => (t1.1 * t2.1, t1.2.mul t2.2)).map fun t => ‖t.1‖).sum =
        ‖t1.1‖ * L.cost := by
    intro t1 L
    induction L with
    | nil => simp [TestExpansion.cost]
    | cons h2 t2 ih2 =>
      simp only [TestExpansion.cost, List.map_cons, List.sum_cons, norm_mul] at ih2 ⊢
      rw [ih2]; ring
  induction E1 with
  | nil => simp [TestExpansion.mul, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.mul, TestExpansion.cost, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [hrow hd E2, ih]; dsimp only [TestExpansion.cost]; ring

def TestExpansion.mulDiag {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (w : (Fin n → ZMod p) → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1) : TestExpansion p n :=
  E.map fun t => (t.1, t.2.mulDiag w hw)

lemma TestExpansion.eval_mulDiag {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (w : (Fin n → ZMod p) → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (E.mulDiag w hw).eval z = w (z.1 - z.2) * E.eval z := by
  induction E with
  | nil => simp [TestExpansion.mulDiag, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.mulDiag, TestExpansion.eval, List.map_cons, List.sum_cons,
      TestTerm.eval_mulDiag] at ih ⊢
    rw [ih]; ring

lemma TestExpansion.cost_mulDiag {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (w : (Fin n → ZMod p) → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1) :
    (E.mulDiag w hw).cost = E.cost := by
  induction E with
  | nil => simp [TestExpansion.mulDiag, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.mulDiag, TestExpansion.cost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

noncomputable def TestExpansion.translate {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (h : Fin n → ZMod p) : TestExpansion p n :=
  E.map fun t => (t.1, t.2.translate h)

lemma TestExpansion.eval_translate {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (h : Fin n → ZMod p) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (E.translate h).eval z = E.eval (z + (h, h)) := by
  induction E with
  | nil => simp [TestExpansion.translate, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.translate, TestExpansion.eval, List.map_cons, List.sum_cons,
      TestTerm.eval_translate] at ih ⊢
    rw [ih]

lemma TestExpansion.cost_translate {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (h : Fin n → ZMod p) :
    (E.translate h).cost = E.cost := by
  induction E with
  | nil => simp [TestExpansion.translate, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.translate, TestExpansion.cost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- Any 1-bounded `K`-step function has a `TestExpansion` of cost at most `K`. -/
lemma TestExpansion.of_isStep {p n K : ℕ} [Fact p.Prime]
    {h : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ}
    (hh : ∀ z, ‖h z‖ ≤ 1) (hstep : IsStep K h) :
    ∃ E : TestExpansion p n, (∀ z, E.eval z = h z) ∧ E.cost ≤ (K : ℝ) := by
  classical
  obtain ⟨P, Q, T, hT⟩ := hstep
  let term : Fin K → TestTerm p n := fun k =>
    { a := fun x => if P x = k then (1 : ℂ) else 0
      b := fun y => if hmem : ∃ x0, P x0 = k then T k (Q y) else 0
      c := fun _ => 1
      B := 0
      ha := fun x => by split_ifs <;> simp
      hb := fun y => by
        split_ifs with hmem
        · obtain ⟨x0, hx0⟩ := hmem
          have heq : T k (Q y) = h (x0, y) := by rw [← hx0, hT x0 y]
          rw [heq]; exact hh (x0, y)
        · simp
      hc := fun _ => by simp }
  let E : TestExpansion p n := (List.finRange K).map fun k => (1, term k)
  refine ⟨E, ?_, ?_⟩
  · intro ⟨x, y⟩
    have heval : E.eval (x, y) = ∑ k : Fin K, (term k).eval (x, y) := by
      simp only [E, TestExpansion.eval, List.map_map, Function.comp_def, one_mul]
      rw [← Fin.sum_univ_def]
    rw [heval]
    rw [Finset.sum_eq_single (P x)
      (fun k _ hne => by
        simp only [TestTerm.eval, term, ite_eq_right (Ne.symm hne), zero_mul])
      (by simp)]
    have hmem : ∃ x0, P x0 = P x := ⟨x, rfl⟩
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    simp only [TestTerm.eval, term, ↓reduceIte, hmem, dite_eq_left, LinearMap.zero_apply,
      AddChar.map_zero_eq_one, mul_one, one_mul, hT x y]
  · have hcost : E.cost = (K : ℝ) := by
      simp [E, TestExpansion.cost, List.map_map, Function.comp_def]
    linarith

/-- Triangle inequality for extracting a single `TestTerm` from a correlating `TestExpansion`. -/
lemma TestExpansion.exists_corr_term {p n : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (E : TestExpansion p n) {c : ℝ} (hc : 0 < c)
    (hcorr : c ≤ ‖avg (fun z => f z * star (E.eval z))‖) :
    0 < E.cost ∧
    ∃ T : TestTerm p n, c / E.cost ≤ ‖avg (fun z => f z * star (T.eval z))‖ := by
  have hsum_le : ∀ (L : TestExpansion p n),
      ‖avg (fun z => f z * star (TestExpansion.eval L z))‖ ≤
        (L.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum := by
    intro L
    induction L with
    | nil => simp [TestExpansion.eval, avg]
    | cons hd tl ih =>
      have hsplit : avg (fun z => f z * star (TestExpansion.eval (hd :: tl) z)) =
          star hd.1 * avg (fun z => f z * star (hd.2.eval z)) +
            avg (fun z => f z * star (TestExpansion.eval tl z)) := by
        simp only [avg, TestExpansion.eval, List.map_cons, List.sum_cons, star_add, star_mul',
          mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]
      calc ‖star hd.1 * avg (fun z => f z * star (hd.2.eval z)) +
              avg (fun z => f z * star (TestExpansion.eval tl z))‖
          ≤ ‖star hd.1 * avg (fun z => f z * star (hd.2.eval z))‖ +
              ‖avg (fun z => f z * star (TestExpansion.eval tl z))‖ := norm_add_le _ _
        _ = ‖hd.1‖ * ‖avg (fun z => f z * star (hd.2.eval z))‖ +
              ‖avg (fun z => f z * star (TestExpansion.eval tl z))‖ := by rw [norm_mul, norm_star]
        _ ≤ _ := by simp only [List.map_cons, List.sum_cons]; linarith
  have hM := hcorr.trans (hsum_le E)
  have hcost_pos : 0 < E.cost := by
    by_contra hle; push Not at hle
    have h0 : E.cost = 0 := le_antisymm hle E.cost_nonneg
    have hzero : ∀ (L : TestExpansion p n), TestExpansion.cost L = 0 →
        (L.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum = 0 := by
      intro L hL0
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [TestExpansion.cost, List.map_cons, List.sum_cons] at hL0 ⊢
        have htl_nn : 0 ≤ TestExpansion.cost tl := TestExpansion.cost_nonneg tl
        have hhd0 : ‖hd.1‖ = 0
          := by dsimp only [TestExpansion.cost] at htl_nn; linarith [norm_nonneg hd.1]
        have htl0 : TestExpansion.cost tl = 0
          := by dsimp only [TestExpansion.cost]; linarith [norm_nonneg hd.1]
        rw [hhd0, zero_mul, zero_add, ih htl0]
    have hRHS0 := hzero E h0
    linarith
  refine ⟨hcost_pos, ?_⟩
  by_contra hnone; push Not at hnone
  have hlt : (E.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum <
      E.cost * (c / E.cost) := by
    have hstrict : ∀ (L : TestExpansion p n), 0 < TestExpansion.cost L →
        (∀ t ∈ L, ‖avg (fun z => f z * star (t.2.eval z))‖ < c / E.cost) →
        (L.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum <
          TestExpansion.cost L * (c / E.cost) := by
      intro L hLpos hLlt
      induction L with
      | nil => simp [TestExpansion.cost] at hLpos
      | cons hd tl ih =>
        simp only [TestExpansion.cost, List.map_cons, List.sum_cons] at hLpos ⊢
        have hhd_lt := hLlt hd List.mem_cons_self
        have htl_lt : ∀ t ∈ tl, ‖avg (fun z => f z * star (t.2.eval z))‖ < c / E.cost :=
          fun t ht => hLlt t (List.mem_cons_of_mem _ ht)
        by_cases hhd0 : ‖hd.1‖ = 0
        · have htl_pos : 0 < TestExpansion.cost tl := by
            dsimp only [TestExpansion.cost]; linarith
          have := ih htl_pos htl_lt
          rw [hhd0, zero_mul, zero_add, zero_add]
          exact this
        · have hhd_pos : 0 < ‖hd.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hhd0)
          have h1 : ‖hd.1‖ * ‖avg (fun z => f z * star (hd.2.eval z))‖ < ‖hd.1‖ * (c / E.cost) :=
            mul_lt_mul_of_pos_left hhd_lt hhd_pos
          have h2 : (tl.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum ≤
              TestExpansion.cost tl * (c / E.cost) := by
            have hle_all : ∀ (M : TestExpansion p n),
                (∀ t ∈ M, ‖avg (fun z => f z * star (t.2.eval z))‖ < c / E.cost) →
                (M.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum ≤
                  TestExpansion.cost M * (c / E.cost) := by
              intro M hM
              induction M with
              | nil => simp [TestExpansion.cost]
              | cons a b ihb =>
                simp only [TestExpansion.cost, List.map_cons, List.sum_cons]
                have ha := mul_le_mul_of_nonneg_left
                  (le_of_lt (hM a List.mem_cons_self)) (norm_nonneg a.1)
                have hb := ihb (fun t ht => hM t (List.mem_cons_of_mem _ ht))
                dsimp only [TestExpansion.cost] at ha hb
                linarith
            exact hle_all tl htl_lt
          dsimp only [TestExpansion.cost] at h1 h2
          linarith
    exact hstrict E hcost_pos fun t _ => hnone t.2
  rw [mul_div_cancel₀ _ hcost_pos.ne'] at hlt
  linarith


/- Section 7.3: TestExpansion extensions, phase helpers, Markov, and `boxNorm4'_le_coset_avg` -/

section Sec7Helpers

attribute [local instance 10] Classical.propDecidable

noncomputable def TestExpansion.restrictSet {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) (A B : (Fin n → ZMod p) → Prop) : TestExpansion p n :=
  E.map fun t => (t.1, t.2.restrictSet A B)

lemma TestExpansion.eval_restrictSet {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) (A B : (Fin n → ZMod p) → Prop)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (E.restrictSet A B).eval z =
      @ite ℂ (A z.1 ∧ B z.2) (Classical.propDecidable _) (E.eval z) 0 := by
  classical
  induction E with
  | nil => simp [TestExpansion.restrictSet, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.restrictSet, TestExpansion.eval, List.map_cons, List.sum_cons,
      TestTerm.eval_restrictSet] at ih ⊢
    by_cases h : A z.1 ∧ B z.2
    · simp only [ite_eq_left h] at ih ⊢; rw [ih]
    · simp only [ite_eq_right h] at ih ⊢; rw [ih]; ring

lemma TestExpansion.cost_restrictSet {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) (A B : (Fin n → ZMod p) → Prop) :
    (E.restrictSet A B).cost = E.cost := by
  induction E with
  | nil => simp [TestExpansion.restrictSet, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.restrictSet, TestExpansion.cost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

lemma TestExpansion.eval_flatten {p n : ℕ} [Fact p.Prime]
    (L : List (TestExpansion p n)) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    TestExpansion.eval L.flatten z = (L.map fun E => E.eval z).sum := by
  induction L with
  | nil => simp [TestExpansion.eval]
  | cons hd tl ih =>
    simp only [List.flatten_cons, TestExpansion.eval_append, List.map_cons, List.sum_cons, ih]

lemma TestExpansion.cost_flatten {p n : ℕ} [Fact p.Prime]
    (L : List (TestExpansion p n)) :
    TestExpansion.cost L.flatten = (L.map TestExpansion.cost).sum := by
  induction L with
  | nil => simp [TestExpansion.cost]
  | cons hd tl ih =>
    simp only [List.flatten_cons, TestExpansion.cost_append, List.map_cons, List.sum_cons, ih]

lemma TestExpansion.of_finset_sum {p n : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → TestExpansion p n) :
    ∃ E : TestExpansion p n,
      (∀ z, E.eval z = ∑ i ∈ s, (f i).eval z) ∧
      E.cost = ∑ i ∈ s, (f i).cost := by
  refine ⟨(s.toList.map f).flatten, ?_, ?_⟩
  · intro z
    rw [TestExpansion.eval_flatten (p := p) (n := n), List.map_map]
    change (s.toList.map fun i => (f i).eval z).sum = (s.val.map fun i => (f i).eval z).sum
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  · rw [TestExpansion.cost_flatten (p := p) (n := n), List.map_map]
    change (s.toList.map fun i => (f i).cost).sum = (s.val.map fun i => (f i).cost).sum
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

lemma am_gm_four {a b c d r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : r ^ 4 ≤ a * b * c * d) :
    r ≤ (a + b + c + d) / 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show 4 * (a * b) * (4 * (c * d)) = 16 * (a * b * c * d) by ring,
      show (a + b) ^ 2 * (c + d) ^ 2 = ((a + b) * (c + d)) ^ 2 by ring]
  have h4 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) - (c + d))]
  have h5 : ((a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2 / 4) ^ 2 := by
    have hnn : 0 ≤ (a + b) * (c + d) := by positivity
    nlinarith
  have h6 : r ^ 4 ≤ ((a + b + c + d) / 4) ^ 4 := by
    have hpow : ((a + b + c + d) ^ 2 / 4) ^ 2 / 16 = ((a + b + c + d) / 4) ^ 4 := by ring
    linarith
  have hsum_nn : 0 ≤ (a + b + c + d) / 4 := by linarith
  by_contra hlt
  push Not at hlt
  have h1' : ((a + b + c + d) / 4) ^ 2 < r ^ 2 := by nlinarith
  have h2' : ((a + b + c + d) / 4) ^ 4 < r ^ 4 := by nlinarith [sq_nonneg r]
  linarith

noncomputable def normalizePhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)

lemma norm_normalizePhase (z : ℂ) : ‖normalizePhase z‖ = 1 := by
  unfold normalizePhase
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

lemma norm_sub_normalizePhase_le {w z : ℂ} (hw : ‖w‖ = 1) :
    ‖w - normalizePhase z‖ ≤ 2 * ‖w - z‖ := by
  unfold normalizePhase
  split_ifs with hz
  · subst hz
    have h1 : ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le w 1
    rw [hw, norm_one] at h1
    rw [sub_zero, hw]; linarith
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hzn : ‖z - z / ((‖z‖ : ℝ) : ℂ)‖ = |‖z‖ - 1| := by
      have hfac : z - z / ((‖z‖ : ℝ) : ℂ) = (((‖z‖ - 1 : ℝ) : ℂ) / ((‖z‖ : ℝ) : ℂ)) * z := by
        have hnzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
        push_cast; field_simp [hnzC]
      rw [hfac, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z), Real.norm_eq_abs, div_mul_cancel₀ _ hnz]
    have htri : ‖w - z / ((‖z‖ : ℝ) : ℂ)‖ ≤ ‖w - z‖ + ‖z - z / ((‖z‖ : ℝ) : ℂ)‖ := by
      calc ‖w - z / ((‖z‖ : ℝ) : ℂ)‖
          = ‖(w - z) + (z - z / ((‖z‖ : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - z / ((‖z‖ : ℝ) : ℂ)‖ := norm_add_le _ _
    have habs : |‖z‖ - 1| ≤ ‖w - z‖ := by
      rw [← hw, abs_sub_comm]
      exact abs_norm_sub_norm_le w z
    linarith

lemma norm_normalizePhase_sub_le {z w : ℂ} {u : ℝ} (hu : 0 < u) (hz : u ≤ ‖z‖) :
    ‖normalizePhase z - normalizePhase w‖ ≤ (2 / u) * ‖z - w‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnz : 0 < ‖z‖ := by linarith
  by_cases hw : w = 0
  · subst hw
    have h1 : ‖normalizePhase z - normalizePhase 0‖ ≤ 2 := by
      calc ‖normalizePhase z - normalizePhase 0‖
          ≤ ‖normalizePhase z‖ + ‖normalizePhase 0‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_normalizePhase, norm_normalizePhase]; norm_num
    rw [sub_zero]
    have h2 : 2 ≤ (2 / u) * ‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hu]; linarith
    linarith
  · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : normalizePhase z - normalizePhase w =
        (z - w) / ((‖z‖ : ℝ) : ℂ) +
        (w / ((‖w‖ : ℝ) : ℂ)) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / ((‖z‖ : ℝ) : ℂ)) := by
      simp only [normalizePhase, ite_eq_right hz0, ite_eq_right hw]
      have hnzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz.ne'
      have hnwC : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw.ne'
      push_cast; field_simp [hnzC, hnwC]; ring
    rw [h1]
    have htri := norm_add_le ((z - w) / ((‖z‖ : ℝ) : ℂ))
      ((w / ((‖w‖ : ℝ) : ℂ)) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / ((‖z‖ : ℝ) : ℂ)))
    have ha : ‖(z - w) / ((‖z‖ : ℝ) : ℂ)‖ = ‖z - w‖ / ‖z‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnz.le]
    have hb : ‖(w / ((‖w‖ : ℝ) : ℂ)) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / ((‖z‖ : ℝ) : ℂ))‖ =
        |‖w‖ - ‖z‖| / ‖z‖ := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hnw.le, Real.norm_of_nonneg hnz.le, Real.norm_eq_abs,
        div_self hnw.ne', one_mul]
    have habs : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    have hdiv : 2 * ‖z - w‖ / ‖z‖ ≤ (2 / u) * ‖z - w‖ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hnz hu]
      nlinarith [norm_nonneg (z - w)]
    have hsum : ‖z - w‖ / ‖z‖ + |‖w‖ - ‖z‖| / ‖z‖ ≤ 2 * ‖z - w‖ / ‖z‖ := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hnz.le
    linarith

/-- `L²` triangle inequality for `ravg`: `√(ravg (f + g)²) ≤ √(ravg f²) + √(ravg g²)`. -/
lemma sqrt_ravg_add_le {α : Type*} [Fintype α] (f g : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Real.sqrt (ravg (fun x => (f x + g x) ^ 2)) ≤
      Real.sqrt (ravg (fun x => (f x) ^ 2)) + Real.sqrt (ravg (fun x => (g x) ^ 2)) := by
  have h1 : ravg (fun x => (f x + g x) ^ 2) =
      ravg (fun x => (f x) ^ 2) + 2 * ravg (fun x => f x * g x) + ravg (fun x => (g x) ^ 2) := by
    have : (fun x => (f x + g x) ^ 2) = fun x => (f x) ^ 2 + (2 * (f x * g x) + (g x) ^ 2) := by
      ext x; ring
    rw [this, ravg_add, ravg_add, ravg_const_mul]; ring
  have hcs := ravg_cauchy_schwarz f g
  have hfg_nn : 0 ≤ ravg (fun x => f x * g x) := ravg_nonneg fun x => mul_nonneg (hf x) (hg x)
  have hsqf_nn : 0 ≤ ravg (fun x => (f x) ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  have hsqg_nn : 0 ≤ ravg (fun x => (g x) ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  have hfg_le : ravg (fun x => f x * g x) ≤
      Real.sqrt (ravg (fun x => (f x) ^ 2)) * Real.sqrt (ravg (fun x => (g x) ^ 2)) := by
    rw [← Real.sqrt_mul hsqf_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq_le : ravg (fun x => (f x + g x) ^ 2) ≤
      (Real.sqrt (ravg (fun x => (f x) ^ 2)) + Real.sqrt (ravg (fun x => (g x) ^ 2))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hsqf_nn, Real.sq_sqrt hsqg_nn, h1]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

lemma sqrt_ravg_norm_add_le {α : Type*} [Fintype α] (f g : α → ℂ) :
    Real.sqrt (ravg (fun x => ‖f x + g x‖ ^ 2)) ≤
      Real.sqrt (ravg (fun x => ‖f x‖ ^ 2)) + Real.sqrt (ravg (fun x => ‖g x‖ ^ 2)) := by
  have hle : ravg (fun x => ‖f x + g x‖ ^ 2) ≤ ravg (fun x => (‖f x‖ + ‖g x‖) ^ 2) := by
    refine ravg_mono fun x => ?_
    have htri := norm_add_le (f x) (g x)
    nlinarith [norm_nonneg (f x + g x), norm_nonneg (f x), norm_nonneg (g x)]
  exact (Real.sqrt_le_sqrt hle).trans
    (sqrt_ravg_add_le (fun x => ‖f x‖) (fun x => ‖g x‖) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _))

lemma sqrt_ravg_norm_sub_le {α : Type*} [Fintype α] (f g h : α → ℂ) :
    Real.sqrt (ravg (fun x => ‖f x - h x‖ ^ 2)) ≤
      Real.sqrt (ravg (fun x => ‖f x - g x‖ ^ 2)) + Real.sqrt (ravg (fun x => ‖g x - h x‖ ^ 2))
        := by
  have heq : (fun x => ‖f x - h x‖ ^ 2) = fun x => ‖(f x - g x) + (g x - h x)‖ ^ 2 := by
    ext x; congr 2; ring
  rw [heq]
  exact sqrt_ravg_norm_add_le (fun x => f x - g x) (fun x => g x - h x)

/-- Simultaneous Markov selection: given `P` with `E[1_P w0] ≥ A > θ > 0` (`0 ≤ w0 ≤ 1`),
`E[1_P f1] ≤ B1`, `E[1_P f2] ≤ B2`, there is `ω` with `P ω`, `θ ≤ w0 ω`,
`f1 ω ≤ 3 * B1 / (A - θ)`, and `f2 ω ≤ 3 * B2 / (A - θ)`. -/
lemma exists_good_markov3 {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) (w0 f1 f2 : Ω → ℝ)
    (_hw0_nn : ∀ ω, 0 ≤ w0 ω) (hw0_le : ∀ ω, w0 ω ≤ 1)
    (hf1_nn : ∀ ω, 0 ≤ f1 ω) (hf2_nn : ∀ ω, 0 ≤ f2 ω)
    {A θ B1 B2 : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < A) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hA : A ≤ ravg (fun ω => if P ω then w0 ω else 0))
    (h1 : ravg (fun ω => if P ω then f1 ω else 0) ≤ B1)
    (h2 : ravg (fun ω => if P ω then f2 ω else 0) ≤ B2) :
    ∃ ω : Ω, P ω ∧ θ ≤ w0 ω ∧
      f1 ω ≤ 3 * B1 / (A - θ) ∧ f2 ω ≤ 3 * B2 / (A - θ) := by
  have hΔ : 0 < A - θ := by linarith
  let S : Ω → Prop := fun ω => P ω ∧ θ ≤ w0 ω
  have hS_mass : A - θ ≤ ravg (fun ω => if S ω then (1 : ℝ) else 0) := by
    have hpt : ∀ ω, (if P ω then w0 ω else 0) ≤ (if S ω then (1 : ℝ) else 0) + θ := by
      intro ω
      by_cases hP : P ω
      · by_cases hw : θ ≤ w0 ω
        · have hS : S ω := ⟨hP, hw⟩
          simp only [ite_eq_left hP, ite_eq_left hS]; linarith [hw0_le ω]
        · have hS : ¬ S ω := fun h => hw h.2
          simp only [ite_eq_left hP, ite_eq_right hS]; linarith
      · have hS : ¬ S ω := fun h => hP h.1
        simp only [ite_eq_right hP, ite_eq_right hS]; linarith
    have havg := (ravg_mono hpt).trans_eq (by rw [ravg_add, ravg_const])
    linarith
  let c1 : ℝ := (A - θ) / (3 * B1)
  let c2 : ℝ := (A - θ) / (3 * B2)
  have hc1 : 0 < c1 := div_pos hΔ (by positivity)
  have hc2 : 0 < c2 := div_pos hΔ (by positivity)
  have hscore : 0 < ravg (fun ω =>
      (if S ω then (1 : ℝ) else 0) - c1 * (if P ω then f1 ω else 0) -
        c2 * (if P ω then f2 ω else 0)) := by
    rw [ravg_sub, ravg_sub, ravg_const_mul, ravg_const_mul]
    have hm1 : c1 * ravg (fun ω => if P ω then f1 ω else 0) ≤ (A - θ) / 3 := by
      calc c1 * ravg (fun ω => if P ω then f1 ω else 0)
          ≤ c1 * B1 := mul_le_mul_of_nonneg_left h1 hc1.le
        _ = (A - θ) / 3 := by dsimp only [c1]; field_simp [hB1.ne']
    have hm2 : c2 * ravg (fun ω => if P ω then f2 ω else 0) ≤ (A - θ) / 3 := by
      calc c2 * ravg (fun ω => if P ω then f2 ω else 0)
          ≤ c2 * B2 := mul_le_mul_of_nonneg_left h2 hc2.le
        _ = (A - θ) / 3 := by dsimp only [c2]; field_simp [hB2.ne']
    linarith
  have hneg : ravg (fun ω => -((if S ω then (1 : ℝ) else 0) -
      c1 * (if P ω then f1 ω else 0) - c2 * (if P ω then f2 ω else 0))) < 0 := by
    have : ravg (fun ω => -((if S ω then (1 : ℝ) else 0) -
        c1 * (if P ω then f1 ω else 0) - c2 * (if P ω then f2 ω else 0))) =
        -ravg (fun ω => (if S ω then (1 : ℝ) else 0) -
          c1 * (if P ω then f1 ω else 0) - c2 * (if P ω then f2 ω else 0)) := by
      simp only [ravg, Finset.sum_neg_distrib, mul_neg]
    linarith
  obtain ⟨ω, hω⟩ := exists_of_ravg_lt hneg
  have hpos : 0 < (if S ω then (1 : ℝ) else 0) - c1 * (if P ω then f1 ω else 0) -
      c2 * (if P ω then f2 ω else 0) := by linarith
  have hSω : S ω := by
    by_contra hns
    simp only [ite_eq_right hns] at hpos
    have h1nn : 0 ≤ c1 * (if P ω then f1 ω else 0) :=
      mul_nonneg hc1.le (by split_ifs <;> [exact hf1_nn ω; exact le_rfl])
    have h2nn : 0 ≤ c2 * (if P ω then f2 ω else 0) :=
      mul_nonneg hc2.le (by split_ifs <;> [exact hf2_nn ω; exact le_rfl])
    linarith
  simp only [ite_eq_left hSω, ite_eq_left hSω.1] at hpos
  have hf1_le : f1 ω ≤ 3 * B1 / (A - θ) := by
    have hlt : c1 * f1 ω < 1 := by nlinarith [hf2_nn ω]
    rw [le_div_iff₀ hΔ]
    have : c1 * f1 ω * (3 * B1) < 1 * (3 * B1) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have hsimp : c1 * f1 ω * (3 * B1) = f1 ω * (A - θ) := by
      dsimp only [c1]; field_simp [hB1.ne']
    linarith
  have hf2_le : f2 ω ≤ 3 * B2 / (A - θ) := by
    have hlt : c2 * f2 ω < 1 := by nlinarith [hf1_nn ω]
    rw [le_div_iff₀ hΔ]
    have : c2 * f2 ω * (3 * B2) < 1 * (3 * B2) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have hsimp : c2 * f2 ω * (3 * B2) = f2 ω * (A - θ) := by
      dsimp only [c2]; field_simp [hB2.ne']
    linarith
  exact ⟨ω, hSω.1, hSω.2, hf1_le, hf2_le⟩

/-- Averaging over a subspace coset shift preserves `ravg`. -/
lemma ravg_coset_shift {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype ↥H] (f : G → ℝ) :
    ravg (fun x : G => ravg (fun h : ↥H => f (x + h.1))) = ravg f := by
  rw [ravg_comm]
  have hpt : ∀ h : ↥H, ravg (fun x : G => f (x + h.1)) = ravg f :=
    fun h => ravg_add_right h.1 f
  simp_rw [hpt]
  have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
  exact ravg_const _

/-- Paper Sec 6.5: the box norm fourth power on `H × H` is bounded by its average over
products of `H'`-cosets inside `H × H`. -/
lemma boxNorm4'_le_coset_avg {p n : ℕ} [Fact p.Prime]
    {H H' : Submodule (ZMod p) (Fin n → ZMod p)} (hH' : H' ≤ H)
    (F : ↥H × ↥H → ℂ) :
    boxNorm4' F ≤
      ravg (fun c : ↥H × ↥H =>
        boxNorm4' (fun z : ↥H' × ↥H' =>
          F (c.1 + ⟨z.1.1, hH' z.1.2⟩, c.2 + ⟨z.2.1, hH' z.2.2⟩))) := by
  have : Nonempty ↥H' := ⟨⟨0, H'.zero_mem⟩⟩
  let incl : ↥H' → ↥H := fun u => ⟨u.1, hH' u.2⟩
  -- Rewrite `boxNorm4' F` by shifting all four variables by `(u0, u1, v0, v1) ∈ H'^4`.
  have hshift : ∀ u : ↥H' × ↥H' × ↥H' × ↥H',
      avg (fun c : ↥H × ↥H × ↥H × ↥H =>
        F (c.1, c.2.2.1) * star (F (c.1, c.2.2.2)) *
        star (F (c.2.1, c.2.2.1)) * F (c.2.1, c.2.2.2)) =
      avg (fun c : ↥H × ↥H × ↥H × ↥H =>
        F (c.1 + incl u.1, c.2.2.1 + incl u.2.2.1) *
        star (F (c.1 + incl u.1, c.2.2.2 + incl u.2.2.2)) *
        star (F (c.2.1 + incl u.2.1, c.2.2.1 + incl u.2.2.1)) *
        F (c.2.1 + incl u.2.1, c.2.2.2 + incl u.2.2.2)) := by
    intro u
    let e : (↥H × ↥H × ↥H × ↥H) ≃ (↥H × ↥H × ↥H × ↥H) :=
      Equiv.prodCongr (Equiv.addRight (incl u.1))
        (Equiv.prodCongr (Equiv.addRight (incl u.2.1))
          (Equiv.prodCongr (Equiv.addRight (incl u.2.2.1)) (Equiv.addRight (incl u.2.2.2))))
    exact (avg_equiv e _).symm
  have havg_eq : boxNorm4' F =
      ravg (fun c : ↥H × ↥H × ↥H × ↥H =>
        (avg (fun u : ↥H' × ↥H' × ↥H' × ↥H' =>
          F (c.1 + incl u.1, c.2.2.1 + incl u.2.2.1) *
          star (F (c.1 + incl u.1, c.2.2.2 + incl u.2.2.2)) *
          star (F (c.2.1 + incl u.2.1, c.2.2.1 + incl u.2.2.1)) *
          F (c.2.1 + incl u.2.1, c.2.2.2 + incl u.2.2.2))).re) := by
    unfold boxNorm4'
    rw [← avg_re, avg_comm]
    congr 1
    calc avg (fun c : ↥H × ↥H × ↥H × ↥H =>
            F (c.1, c.2.2.1) * star (F (c.1, c.2.2.2)) *
            star (F (c.2.1, c.2.2.1)) * F (c.2.1, c.2.2.2))
        = avg (fun _u : ↥H' × ↥H' × ↥H' × ↥H' =>
            avg (fun c : ↥H × ↥H × ↥H × ↥H =>
              F (c.1, c.2.2.1) * star (F (c.1, c.2.2.2)) *
              star (F (c.2.1, c.2.2.1)) * F (c.2.1, c.2.2.2))) := (avg_const _).symm
      _ = _ := avg_congr hshift
  rw [havg_eq]
  let bn : ↥H → ↥H → ℝ := fun a b =>
    boxNorm4' (fun z : ↥H' × ↥H' => F (a + incl z.1, b + incl z.2))
  have hpt : ∀ c : ↥H × ↥H × ↥H × ↥H,
      (avg (fun u : ↥H' × ↥H' × ↥H' × ↥H' =>
        F (c.1 + incl u.1, c.2.2.1 + incl u.2.2.1) *
        star (F (c.1 + incl u.1, c.2.2.2 + incl u.2.2.2)) *
        star (F (c.2.1 + incl u.2.1, c.2.2.1 + incl u.2.2.1)) *
        F (c.2.1 + incl u.2.1, c.2.2.2 + incl u.2.2.2))).re ≤
      (bn c.1 c.2.2.1 + bn c.1 c.2.2.2 + bn c.2.1 c.2.2.1 + bn c.2.1 c.2.2.2) / 4 := by
    intro c
    have hcs := rect_cauchy_schwarz
      (fun z : ↥H' × ↥H' => F (c.1 + incl z.1, c.2.2.1 + incl z.2))
      (fun z : ↥H' × ↥H' => F (c.1 + incl z.1, c.2.2.2 + incl z.2))
      (fun z : ↥H' × ↥H' => F (c.2.1 + incl z.1, c.2.2.1 + incl z.2))
      (fun z : ↥H' × ↥H' => F (c.2.1 + incl z.1, c.2.2.2 + incl z.2))
    have hre_le := Complex.re_le_norm (avg (fun u : ↥H' × ↥H' × ↥H' × ↥H' =>
      F (c.1 + incl u.1, c.2.2.1 + incl u.2.2.1) *
      star (F (c.1 + incl u.1, c.2.2.2 + incl u.2.2.2)) *
      star (F (c.2.1 + incl u.2.1, c.2.2.1 + incl u.2.2.1)) *
      F (c.2.1 + incl u.2.1, c.2.2.2 + incl u.2.2.2)))
    exact hre_le.trans (am_gm_four (boxNorm4'_nonneg _) (boxNorm4'_nonneg _)
      (boxNorm4'_nonneg _) (boxNorm4'_nonneg _) hcs)
  have h1 := ravg_mono hpt
  have h2 : ravg (fun c : ↥H × ↥H × ↥H × ↥H =>
      (bn c.1 c.2.2.1 + bn c.1 c.2.2.2 + bn c.2.1 c.2.2.1 + bn c.2.1 c.2.2.2) / 4) =
      ravg (fun c : ↥H × ↥H => bn c.1 c.2) := by
    have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
    have h00 : ravg (fun c : ↥H × ↥H × ↥H × ↥H => bn c.1 c.2.2.1) =
        ravg (fun c : ↥H × ↥H => bn c.1 c.2) := by
      rw [ravg_prod, ravg_prod]
      refine ravg_congr fun a0 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; simp_rw [ravg_const]
    have h01 : ravg (fun c : ↥H × ↥H × ↥H × ↥H => bn c.1 c.2.2.2) =
        ravg (fun c : ↥H × ↥H => bn c.1 c.2) := by
      rw [ravg_prod, ravg_prod]
      refine ravg_congr fun a0 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; rw [ravg_const]
    have h10 : ravg (fun c : ↥H × ↥H × ↥H × ↥H => bn c.2.1 c.2.2.1) =
        ravg (fun c : ↥H × ↥H => bn c.1 c.2) := by
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod, ravg_prod]
      refine ravg_congr fun a1 => ?_
      rw [ravg_prod]; dsimp only; simp_rw [ravg_const]
    have h11 : ravg (fun c : ↥H × ↥H × ↥H × ↥H => bn c.2.1 c.2.2.2) =
        ravg (fun c : ↥H × ↥H => bn c.1 c.2) := by
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod, ravg_prod]
      refine ravg_congr fun a1 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const]
    simp_rw [div_eq_mul_inv, ravg_mul_const, ravg_add, h00, h01, h10, h11]
    ring
  exact h1.trans_eq h2

/-- Shifting all `k` coordinates by `u : Fin k → ↥H'` preserves the sum over `Fin k → ↥H'`. -/
lemma sum_shift_inv {p n k : ℕ} [Fact p.Prime]
    {H H' : Submodule (ZMod p) (Fin n → ZMod p)} (hH' : H' ≤ H)
    (g : (Fin k → ↥H) → ℂ) (x : Fin k → ↥H) (u : Fin k → ↥H') :
    ∑ v : Fin k → ↥H', g (fun i => x i + ⟨(u i).1, hH' (u i).2⟩ + ⟨(v i).1, hH' (v i).2⟩) =
    ∑ v : Fin k → ↥H', g (fun i => x i + ⟨(v i).1, hH' (v i).2⟩) := by
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v => ?_
  congr 1; funext i; exact Subtype.ext (by simp [add_assoc])

end Sec7Helpers


/- Section 6.3: Choosing four cosets -/

section Sec63ChooseFourCosets

attribute [local instance 10] Classical.propDecidable

lemma norm_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℂ)
    (ha₁ : ‖a₁‖ ≤ 1) (hb₂ : ‖b₂‖ ≤ 1) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
  have h : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [h]
  calc ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖
      ≤ ‖a₁ * (b₁ - b₂)‖ + ‖(a₁ - a₂) * b₂‖ := norm_add_le _ _
    _ = ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * 1 := by
        gcongr
    _ = ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by ring

lemma norm_rectProd_sub_le {G : Type*} {f g : G × G → ℂ}
    (hf : ∀ z, ‖f z‖ ≤ 1) (hg : ∀ z, ‖g z‖ ≤ 1) (w : G × G × G × G) :
    ‖rectProd f w - rectProd g w‖ ≤
      ‖f (w.1, w.2.2.1) - g (w.1, w.2.2.1)‖ +
      ‖f (w.1, w.2.2.2) - g (w.1, w.2.2.2)‖ +
      ‖f (w.2.1, w.2.2.1) - g (w.2.1, w.2.2.1)‖ +
      ‖f (w.2.1, w.2.2.2) - g (w.2.1, w.2.2.2)‖ := by
  unfold rectProd
  have h12 : ‖f (w.1, w.2.2.1) * star (f (w.1, w.2.2.2))‖ ≤ 1 := by
    rw [norm_mul, norm_star]; exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
  have h34 : ‖star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)‖ ≤ 1 := by
    rw [norm_mul, norm_star]; exact mul_le_one_of_le_one (hg _) (norm_nonneg _) (hg _)
  have hre : f (w.1, w.2.2.1) * star (f (w.1, w.2.2.2)) * star (f (w.2.1, w.2.2.1)) *
        f (w.2.1, w.2.2.2) -
      g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) * star (g (w.2.1, w.2.2.1)) *
        g (w.2.1, w.2.2.2) =
      (f (w.1, w.2.2.1) * star (f (w.1, w.2.2.2))) *
        (star (f (w.2.1, w.2.2.1)) * f (w.2.1, w.2.2.2)) -
      (g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2))) *
        (star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)) := by ring
  rw [hre]
  have hA := norm_mul_sub_mul_le (f (w.1, w.2.2.1) * star (f (w.1, w.2.2.2)))
    (star (f (w.2.1, w.2.2.1)) * f (w.2.1, w.2.2.2))
    (g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)))
    (star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)) h12 h34
  have hB := norm_mul_sub_mul_le (f (w.1, w.2.2.1)) (star (f (w.1, w.2.2.2)))
    (g (w.1, w.2.2.1)) (star (g (w.1, w.2.2.2)))
    (hf (w.1, w.2.2.1)) (by rw [norm_star]; exact hg (w.1, w.2.2.2))
  have hC := norm_mul_sub_mul_le (star (f (w.2.1, w.2.2.1))) (f (w.2.1, w.2.2.2))
    (star (g (w.2.1, w.2.2.1))) (g (w.2.1, w.2.2.2))
    (by rw [norm_star]; exact hf (w.2.1, w.2.2.1)) (hg (w.2.1, w.2.2.2))
  have hs1 : ‖star (f (w.1, w.2.2.2)) - star (g (w.1, w.2.2.2))‖ =
      ‖f (w.1, w.2.2.2) - g (w.1, w.2.2.2)‖ := by rw [← star_sub, norm_star]
  have hs2 : ‖star (f (w.2.1, w.2.2.1)) - star (g (w.2.1, w.2.2.1))‖ =
      ‖f (w.2.1, w.2.2.1) - g (w.2.1, w.2.2.1)‖ := by rw [← star_sub, norm_star]
  linarith

lemma norm_rectProd_le_one {G : Type*} {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (w : G × G × G × G) : ‖rectProd f w‖ ≤ 1 := by
  unfold rectProd
  simp only [norm_mul, norm_star]
  have h1 := mul_le_one_of_le_one (hf (w.1, w.2.2.1)) (norm_nonneg _) (hf (w.1, w.2.2.2))
  have h2 := mul_le_one_of_le_one h1 (norm_nonneg _) (hf (w.2.1, w.2.2.1))
  exact mul_le_one_of_le_one h2 (norm_nonneg _) (hf (w.2.1, w.2.2.2))

/-- Sample-average step approximation `A'` to `A(w) = Ξ(w) * star (Ω(w))` (Paper eq. 65). -/
lemma sec63_sample_approx {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {Ke : ℕ} {e : ℝ} (he : 0 < e)
    (ϕ c ce : G × G → ℂ) (gh : G → G × G → ℂ)
    (hϕ : ∀ z, ‖ϕ z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1)
    (hce_bd : ∀ z, ‖ce z‖ ≤ 1) (hce_step : IsStep Ke ce)
    (hce_err : ravg (fun z => ‖c z - ce z‖ ^ 2) ≤ e ^ 2)
    (hgh_bd : ∀ h z, ‖gh h z‖ ≤ 1) (hgh_step : ∀ h, IsStep Ke (gh h))
    (hgh_err : ravg (fun h => ravg (fun z =>
      ‖ϕ z * star (ϕ (z + (h, h))) - gh h z‖ ^ 2)) ≤ e ^ 2) :
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := Ke ^ (2 * Q)
    let A : G × G × G × G → ℂ := fun w =>
      rectProd ϕ w * star (avgShift4 (rectProd (fun z => c z * ϕ z)) w)
    ∃ (A' : G × G × G × G → ℂ) (Pa Pb : G → Fin S),
      (∀ w, ‖A' w‖ ≤ 1) ∧
      (∀ w₁ w₂ : G × G × G × G,
        Pa w₁.1 = Pa w₂.1 → Pa w₁.2.1 = Pa w₂.2.1 →
        Pb w₁.2.2.1 = Pb w₂.2.2.1 → Pb w₁.2.2.2 = Pb w₂.2.2.2 →
        A' w₁ = A' w₂) ∧
      ravg (fun w => ‖A w - A' w‖ ^ 2) ≤ (9 * e) ^ 2 := by
  intro Q S A
  have hQ_pos : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  let ρ : G → G × G → ℂ := fun h z => ϕ z * star (ϕ (z + (h, h)))
  have hρ_bd : ∀ h z, ‖ρ h z‖ ≤ 1 := fun h z => by
    simp only [ρ, norm_mul, norm_star, hϕ]; norm_num
  -- Exact identity: `A w = avg_h (rectProd (fun z => ρ h z * star (c (z + (h, h)))) w)`.
  have hA_eq : ∀ w : G × G × G × G,
      A w = avg (fun h : G => rectProd (fun z => ρ h z * star (c (z + (h, h)))) w) := by
    intro w
    dsimp only [A, avgShift4]
    rw [← avg_star, ← avg_const_mul]
    refine avg_congr fun h => ?_
    simp only [rectProd, ρ, Prod.mk_add_mk, star_mul', star_star]
    ring
  let A_mid : G × G × G × G → ℂ := fun w =>
    avg (fun h : G => rectProd (fun z => gh h z * star (ce (z + (h, h)))) w)
  -- Bound `√(ravg ‖A - A_mid‖²) ≤ 8 * e`.
  have hmid_err : Real.sqrt (ravg (fun w => ‖A w - A_mid w‖ ^ 2)) ≤ 8 * e := by
    let δ : G → G × G → ℝ := fun h z =>
      ‖ρ h z - gh h z‖ + ‖c (z + (h, h)) - ce (z + (h, h))‖
    have hδ_nn : ∀ h z, 0 ≤ δ h z := fun h z => by positivity
    have hpt_w : ∀ w : G × G × G × G,
        ‖A w - A_mid w‖ ^ 2 ≤
          ravg (fun h : G =>
            (δ h (w.1, w.2.2.1) + δ h (w.1, w.2.2.2) +
              δ h (w.2.1, w.2.2.1) + δ h (w.2.1, w.2.2.2)) ^ 2) := by
      intro w
      rw [hA_eq w]
      dsimp only [A_mid]
      rw [← avg_sub]
      refine (norm_avg_sq_le _).trans (ravg_mono fun h => ?_)
      have h1 : ∀ z, ‖ρ h z * star (c (z + (h, h)))‖ ≤ 1 := fun z => by
        rw [norm_mul, norm_star]; exact mul_le_one_of_le_one (hρ_bd h z) (norm_nonneg _) (hc _)
      have h2 : ∀ z, ‖gh h z * star (ce (z + (h, h)))‖ ≤ 1 := fun z => by
        rw [norm_mul, norm_star]; exact mul_le_one_of_le_one (hgh_bd h z) (norm_nonneg _) (hce_bd _)
      have hrect := norm_rectProd_sub_le h1 h2 w
      have hfac : ∀ z, ‖ρ h z * star (c (z + (h, h))) - gh h z * star (ce (z + (h, h)))‖ ≤
          δ h z := fun z => by
        have hmul := norm_mul_sub_mul_le (ρ h z) (star (c (z + (h, h)))) (gh h z)
          (star (ce (z + (h, h)))) (hρ_bd h z) (by rw [norm_star]; exact hce_bd (z + (h, h)))
        have hs : ‖star (c (z + (h, h))) - star (ce (z + (h, h)))‖ =
            ‖c (z + (h, h)) - ce (z + (h, h))‖ := by rw [← star_sub, norm_star]
        dsimp only [δ]; linarith only [hmul, hs]
      have hsum : ‖rectProd (fun z => ρ h z * star (c (z + (h, h)))) w -
          rectProd (fun z => gh h z * star (ce (z + (h, h)))) w‖ ≤
          δ h (w.1, w.2.2.1) + δ h (w.1, w.2.2.2) +
          δ h (w.2.1, w.2.2.1) + δ h (w.2.1, w.2.2.2) := by
        linarith [hfac (w.1, w.2.2.1), hfac (w.1, w.2.2.2),
          hfac (w.2.1, w.2.2.1), hfac (w.2.1, w.2.2.2)]
      nlinarith [norm_nonneg (rectProd (fun z => ρ h z * star (c (z + (h, h)))) w -
        rectProd (fun z => gh h z * star (ce (z + (h, h)))) w),
        hδ_nn h (w.1, w.2.2.1), hδ_nn h (w.1, w.2.2.2),
        hδ_nn h (w.2.1, w.2.2.1), hδ_nn h (w.2.1, w.2.2.2)]
    have hδ_l2 : Real.sqrt (ravg (fun p : G × (G × G) => (δ p.1 p.2) ^ 2)) ≤ 2 * e := by
      have htri := sqrt_ravg_add_le
        (fun p : G × (G × G) => ‖ρ p.1 p.2 - gh p.1 p.2‖)
        (fun p : G × (G × G) => ‖c (p.2 + (p.1, p.1)) - ce (p.2 + (p.1, p.1))‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have h1 : Real.sqrt (ravg (fun p : G × (G × G) => ‖ρ p.1 p.2 - gh p.1 p.2‖ ^ 2)) ≤ e := by
        rw [ravg_prod]; exact Real.sqrt_le_iff.mpr ⟨he.le, hgh_err⟩
      have h2 : Real.sqrt (ravg (fun p : G × (G × G) =>
          ‖c (p.2 + (p.1, p.1)) - ce (p.2 + (p.1, p.1))‖ ^ 2)) ≤ e := by
        rw [ravg_prod]
        have hsh : ∀ h : G, ravg (fun z : G × G =>
            ‖c (z + (h, h)) - ce (z + (h, h))‖ ^ 2) = ravg (fun z => ‖c z - ce z‖ ^ 2) :=
          fun h => ravg_add_right (h, h) (fun z => ‖c z - ce z‖ ^ 2)
        simp_rw [hsh, ravg_const]
        exact Real.sqrt_le_iff.mpr ⟨he.le, hce_err⟩
      exact htri.trans (by linarith)
    have hcorner : ∀ (sel : G × G × G × G → G × G),
        ravg (fun p : G × (G × G × G × G) => (δ p.1 (sel p.2)) ^ 2) =
          ravg (fun p : G × (G × G) => (δ p.1 p.2) ^ 2) →
        Real.sqrt (ravg (fun p : G × (G × G × G × G) => (δ p.1 (sel p.2)) ^ 2)) ≤ 2 * e :=
      fun sel hEq => by rw [hEq]; exact hδ_l2
    have hm00 : ravg (fun p : G × (G × G × G × G) => (δ p.1 (p.2.1, p.2.2.2.1)) ^ 2) =
        ravg (fun p : G × (G × G) => (δ p.1 p.2) ^ 2) := by
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun h => ?_
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun a0 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; simp_rw [ravg_const]
    have hm01 : ravg (fun p : G × (G × G × G × G) => (δ p.1 (p.2.1, p.2.2.2.2)) ^ 2) =
        ravg (fun p : G × (G × G) => (δ p.1 p.2) ^ 2) := by
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun h => ?_
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun a0 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; rw [ravg_const]
    have hm10 : ravg (fun p : G × (G × G × G × G) => (δ p.1 (p.2.2.1, p.2.2.2.1)) ^ 2) =
        ravg (fun p : G × (G × G) => (δ p.1 p.2) ^ 2) := by
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun h => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod, ravg_prod]
      refine ravg_congr fun a1 => ?_
      rw [ravg_prod]; dsimp only; simp_rw [ravg_const]
    have hm11 : ravg (fun p : G × (G × G × G × G) => (δ p.1 (p.2.2.1, p.2.2.2.2)) ^ 2) =
        ravg (fun p : G × (G × G) => (δ p.1 p.2) ^ 2) := by
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun h => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod, ravg_prod]
      refine ravg_congr fun a1 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const]
    have hle_avg : ravg (fun w => ‖A w - A_mid w‖ ^ 2) ≤
        ravg (fun p : G × (G × G × G × G) =>
          ((δ p.1 (p.2.1, p.2.2.2.1) + δ p.1 (p.2.1, p.2.2.2.2)) +
           (δ p.1 (p.2.2.1, p.2.2.2.1) + δ p.1 (p.2.2.1, p.2.2.2.2))) ^ 2) := by
      conv_rhs => rw [ravg_prod, ravg_comm]
      exact (ravg_mono hpt_w).trans_eq (ravg_congr fun w => ravg_congr fun h => by ring)
    have htri1 := sqrt_ravg_add_le
      (fun p : G × (G × G × G × G) => δ p.1 (p.2.1, p.2.2.2.1) + δ p.1 (p.2.1, p.2.2.2.2))
      (fun p : G × (G × G × G × G) => δ p.1 (p.2.2.1, p.2.2.2.1) + δ p.1 (p.2.2.1, p.2.2.2.2))
      (fun p => by positivity) (fun p => by positivity)
    have htri2 := sqrt_ravg_add_le
      (fun p : G × (G × G × G × G) => δ p.1 (p.2.1, p.2.2.2.1))
      (fun p : G × (G × G × G × G) => δ p.1 (p.2.1, p.2.2.2.2))
      (fun p => hδ_nn _ _) (fun p => hδ_nn _ _)
    have htri3 := sqrt_ravg_add_le
      (fun p : G × (G × G × G × G) => δ p.1 (p.2.2.1, p.2.2.2.1))
      (fun p : G × (G × G × G × G) => δ p.1 (p.2.2.1, p.2.2.2.2))
      (fun p => hδ_nn _ _) (fun p => hδ_nn _ _)
    have h0 := Real.sqrt_le_sqrt hle_avg
    have hc00 := hcorner (fun w => (w.1, w.2.2.1)) hm00
    have hc01 := hcorner (fun w => (w.1, w.2.2.2)) hm01
    have hc10 := hcorner (fun w => (w.2.1, w.2.2.1)) hm10
    have hc11 := hcorner (fun w => (w.2.1, w.2.2.2)) hm11
    exact h0.trans (htri1.trans ((add_le_add htri2 htri3).trans
      ((add_le_add (add_le_add hc00 hc01) (add_le_add hc10 hc11)).trans_eq (by ring))))
  -- Sample `Q` shifts via `hilbert_sample`.
  let X : G → (G × G × G × G) → ℂ := fun h w =>
    rectProd (fun z => gh h z * star (ce (z + (h, h)))) w
  have hX_bd : ∀ h w, ‖X h w‖ ≤ 1 := fun h w =>
    norm_rectProd_le_one (fun z => by
      rw [norm_mul, norm_star]; exact mul_le_one_of_le_one (hgh_bd h z) (norm_nonneg _) (hce_bd _)) w
  have hX_norm : ravg (fun h => ravg (fun w => ‖X h w‖ ^ 2)) ≤ 1 := by
    rw [← ravg_const (α := G) (1 : ℝ)]
    refine ravg_mono fun h => ?_
    rw [← ravg_const (α := G × G × G × G) (1 : ℝ)]
    exact ravg_mono fun w => by nlinarith [hX_bd h w, norm_nonneg (X h w)]
  obtain ⟨s, hs⟩ := hilbert_sample X hX_norm hQ_pos
  let A' : G × G × G × G → ℂ := fun w => (Q : ℂ)⁻¹ * ∑ j : Fin Q, X (s j) w
  have hA'_bd : ∀ w, ‖A' w‖ ≤ 1 := fun w => by
    dsimp only [A']
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j : Fin Q, X (s j) w‖ ≤ (Q : ℝ) := by
      calc ‖∑ j : Fin Q, X (s j) w‖
          ≤ ∑ j : Fin Q, ‖X (s j) w‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin Q, (1 : ℝ) := Finset.sum_le_sum fun j _ => hX_bd (s j) w
        _ = (Q : ℝ) := by simp
    have hQposR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    calc (Q : ℝ)⁻¹ * ‖∑ j : Fin Q, X (s j) w‖
        ≤ (Q : ℝ)⁻¹ * (Q : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hQposR.ne'
  have hs_err : Real.sqrt (ravg (fun w => ‖A_mid w - A' w‖ ^ 2)) ≤ e := by
    have hsym : ravg (fun w => ‖A_mid w - A' w‖ ^ 2) = ravg (fun w => ‖A' w - A_mid w‖ ^ 2) :=
      ravg_congr fun w => by rw [norm_sub_rev]
    rw [hsym]
    have hQe : (Q : ℝ)⁻¹ ≤ e ^ 2 := by
      have hceil : e⁻¹ ^ 2 ≤ (Q : ℝ) := Nat.le_ceil _
      rw [inv_le_comm₀ (Nat.cast_pos.mpr hQ_pos) (sq_pos_of_pos he)]
      simpa [inv_pow] using hceil
    exact Real.sqrt_le_iff.mpr ⟨he.le, hs.trans hQe⟩
  have htot_err : ravg (fun w => ‖A w - A' w‖ ^ 2) ≤ (9 * e) ^ 2 := by
    have htri := sqrt_ravg_norm_sub_le A A_mid A'
    have hle : Real.sqrt (ravg (fun w => ‖A w - A' w‖ ^ 2)) ≤ 9 * e := by linarith
    have hnn : 0 ≤ ravg (fun w => ‖A w - A' w‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun w => ‖A w - A' w‖ ^ 2))]) hle
  -- Build partitions `Pa, Pb : G → Fin S` from `hce_step` and `hgh_step`.
  obtain ⟨p_ce, q_ce, t_ce, ht_ce⟩ := hce_step
  have hgh_ex : ∀ j : Fin Q, ∃ (pg qg : G → Fin Ke) (tg : Fin Ke → Fin Ke → ℂ),
      ∀ a b, gh (s j) (a, b) = tg (pg a) (qg b) := fun j => hgh_step (s j)
  choose pg qg tg htg using hgh_ex
  have hcard : Fintype.card (Fin Q → Fin Ke × Fin Ke) = S := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, S]
    rw [← sq, ← pow_mul, mul_comm]
  let enc : (Fin Q → Fin Ke × Fin Ke) ≃ Fin S := Fintype.equivFinOfCardEq hcard
  let Pa : G → Fin S := fun a => enc (fun j => (pg j a, p_ce (a + s j)))
  let Pb : G → Fin S := fun b => enc (fun j => (qg j b, q_ce (b + s j)))
  refine ⟨A', Pa, Pb, hA'_bd, ?_, htot_err⟩
  intro w₁ w₂ ha0 ha1 hb0 hb1
  have hPa : ∀ {a₁ a₂ : G}, Pa a₁ = Pa a₂ → ∀ j : Fin Q,
      pg j a₁ = pg j a₂ ∧ p_ce (a₁ + s j) = p_ce (a₂ + s j) := by
    intro a₁ a₂ hEq j
    have := congr_fun (enc.injective hEq) j
    exact ⟨congr_arg Prod.fst this, congr_arg Prod.snd this⟩
  have hPb : ∀ {b₁ b₂ : G}, Pb b₁ = Pb b₂ → ∀ j : Fin Q,
      qg j b₁ = qg j b₂ ∧ q_ce (b₁ + s j) = q_ce (b₂ + s j) := by
    intro b₁ b₂ hEq j
    have := congr_fun (enc.injective hEq) j
    exact ⟨congr_arg Prod.fst this, congr_arg Prod.snd this⟩
  have hcell : ∀ (j : Fin Q) {a₁ a₂ b₁ b₂ : G}, Pa a₁ = Pa a₂ → Pb b₁ = Pb b₂ →
      gh (s j) (a₁, b₁) * star (ce ((a₁, b₁) + (s j, s j))) =
      gh (s j) (a₂, b₂) * star (ce ((a₂, b₂) + (s j, s j))) := by
    intro j a₁ a₂ b₁ b₂ ha hb
    have h1 := hPa ha j
    have h2 := hPb hb j
    simp only [Prod.mk_add_mk, htg j, ht_ce, h1.1, h1.2, h2.1, h2.2]
  dsimp only [A', X]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rectProd; dsimp only
  rw [hcell j ha0 hb0, hcell j ha0 hb1, hcell j ha1 hb0, hcell j ha1 hb1]

end Sec63ChooseFourCosets


/- Section 6.3 (cont.): `choose_four_cosets` (Paper eqs. 64–71) -/

section Sec63Main

attribute [local instance 10] Classical.propDecidable

lemma choose_four_cosets_shift_err {p n : ℕ} [Fact p.Prime]
    {α t e : ℝ} (hα : 0 < α)
    (hnum2 : (2 + 32 / α) ^ 2 *
      (12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2)) ≤ t ^ 2)
    (ϕ c : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (hϕ : ∀ z, ‖ϕ z‖ = 1)
    (H : Submodule (ZMod p) (Fin n → ZMod p))
    (x0 x1 y0 y1 : Fin n → ZMod p)
    (A' : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hA_norm_shift : ∀ (h : Fin n → ZMod p)
      (w : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)),
      ‖rectProd ϕ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) *
        star (avgShift4 (rectProd (fun z => c z * ϕ z))
          (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))‖ =
      ‖rectProd ϕ w * star (avgShift4 (rectProd (fun z => c z * ϕ z)) w)‖)
    (hE0_le : ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      let z := (x0 + w.1.1, x1 + w.2.1.1, y0 + w.2.2.1.1, y1 + w.2.2.2.1)
      let Az := rectProd ϕ z * star (avgShift4 (rectProd (fun z => c z * ϕ z)) z)
      (if ‖Az‖ < (α / 8) / 2 then (1 : ℝ) else 0) + ‖Az - A' z‖ ^ 2) ≤
      12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2)) :
    let G := Fin n → ZMod p
    let A : G × G × G × G → ℂ := fun w =>
      rectProd ϕ w * star (avgShift4 (rectProd (fun z => c z * ϕ z)) w)
    let zR : ↥H × ↥H × ↥H × ↥H → G × G × G × G := fun w =>
      (x0 + w.1.1, x1 + w.2.1.1, y0 + w.2.2.1.1, y1 + w.2.2.2.1)
    let ψ : ↥H × ↥H × ↥H × ↥H → ℂ := fun w => normalizePhase (A (zR w))
    ∀ h : ↥H,
      ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
        let ρ := fun (a b : G) => ϕ (a, b) * star (ϕ (a + h.1, b + h.1))
        ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
          ρ (x0 + w.1.1) (y0 + w.2.2.1.1) * star (ρ (x0 + w.1.1) (y1 + w.2.2.2.1)) *
          star (ρ (x1 + w.2.1.1) (y0 + w.2.2.1.1)) * ρ (x1 + w.2.1.1) (y1 + w.2.2.2.1)‖ ^ 2) ≤
        t ^ 2 := by
  intro G A zR ψ h
  let u : ℝ := α / 8
  have hu_pos : 0 < u := by positivity
  have hpt : ∀ w : ↥H × ↥H × ↥H × ↥H,
      let ρ := fun (a b : G) => ϕ (a, b) * star (ϕ (a + h.1, b + h.1))
      ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
        ρ (x0 + w.1.1) (y0 + w.2.2.1.1) * star (ρ (x0 + w.1.1) (y1 + w.2.2.2.1)) *
        star (ρ (x1 + w.2.1.1) (y0 + w.2.2.1.1)) * ρ (x1 + w.2.1.1) (y1 + w.2.2.2.1)‖ ^ 2 ≤
      (2 + 32 / α) ^ 2 *
        ((if ‖A (zR w)‖ < u / 2 then (1 : ℝ) else 0) + ‖A (zR w) - A' (zR w)‖ ^ 2) := by
    intro w
    dsimp only
    by_cases hs : ‖A (zR w)‖ < u / 2
    · rw [ite_eq_left hs]
      have hρ_n : ∀ a b, ‖ϕ (a, b) * star (ϕ (a + h.1, b + h.1))‖ = 1 := fun a b => by
        rw [norm_mul, norm_star, hϕ, hϕ, mul_one]
      have h2 : ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
          (ϕ (x0 + w.1.1, y0 + w.2.2.1.1) * star (ϕ (x0 + w.1.1 + h.1, y0 + w.2.2.1.1 + h.1))) *
          star (ϕ (x0 + w.1.1, y1 + w.2.2.2.1) * star (ϕ (x0 + w.1.1 + h.1,
            y1 + w.2.2.2.1 + h.1))) *
          star (ϕ (x1 + w.2.1.1, y0 + w.2.2.1.1) * star (ϕ (x1 + w.2.1.1 + h.1,
            y0 + w.2.2.1.1 + h.1))) *
          (ϕ (x1 + w.2.1.1, y1 + w.2.2.2.1) * star (ϕ (x1 + w.2.1.1 + h.1,
            y1 + w.2.2.2.1 + h.1)))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, norm_star, norm_normalizePhase, hρ_n, ψ]; norm_num
      have hc_ge : 4 ≤ (2 + 32 / α) ^ 2 := by
        have : 0 ≤ 32 / α := by positivity
        nlinarith only [this]
      nlinarith only [h2, hc_ge,
        norm_nonneg (ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
        (ϕ (x0 + w.1.1, y0 + w.2.2.1.1) * star (ϕ (x0 + w.1.1 + h.1, y0 + w.2.2.1.1 + h.1))) *
        star (ϕ (x0 + w.1.1, y1 + w.2.2.2.1) * star (ϕ (x0 + w.1.1 + h.1, y1 + w.2.2.2.1 + h.1))) *
        star (ϕ (x1 + w.2.1.1, y0 + w.2.2.1.1) * star (ϕ (x1 + w.2.1.1 + h.1,
          y0 + w.2.2.1.1 + h.1))) *
        (ϕ (x1 + w.2.1.1, y1 + w.2.2.2.1) * star (ϕ (x1 + w.2.1.1 + h.1, y1 + w.2.2.2.1 + h.1)))),
        sq_nonneg ‖A (zR w) - A' (zR w)‖]
    · push Not at hs
      have hne : A (zR w) ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hs, hu_pos])
      have hzRh : zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) =
          ((zR w).1 + h.1, (zR w).2.1 + h.1, (zR w).2.2.1 + h.1, (zR w).2.2.2 + h.1) := by
        simp only [zR, Submodule.coe_add, add_assoc]
      have hnorm_eq : ‖A (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))‖ = ‖A (zR w)‖ := by
        rw [hzRh]; exact hA_norm_shift h.1 (zR w)
      have hne2 : A (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith only [hs, hu_pos, hnorm_eq])
      have hΩ_eq : avgShift4 (rectProd (fun z => c z * ϕ z))
          (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) =
          avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w) := by
        rw [hzRh]; unfold avgShift4
        rw [← avg_add_right h.1 (fun k => rectProd (fun z => c z * ϕ z)
          ((zR w).1 + k, (zR w).2.1 + k, (zR w).2.2.1 + k, (zR w).2.2.2 + k))]
        refine avg_congr fun k => ?_; congr 1
        exact Prod.ext (by dsimp only; rw [add_assoc, add_comm h.1 k])
          (Prod.ext (by dsimp only; rw [add_assoc, add_comm h.1 k])
            (Prod.ext (by dsimp only; rw [add_assoc, add_comm h.1 k])
              (by dsimp only; rw [add_assoc, add_comm h.1 k])))
      have hΩ_norm : ‖avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w)‖ = ‖A (zR w)‖ := by
        have h1 : ‖rectProd ϕ (zR w)‖ = 1 := by
          simp only [rectProd, norm_mul, norm_star, hϕ]; norm_num
        simp only [A, norm_mul, norm_star, h1, one_mul]
      have hΔ_exact : ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) =
          (ϕ (x0 + w.1.1, y0 + w.2.2.1.1) * star (ϕ (x0 + w.1.1 + h.1, y0 + w.2.2.1.1 + h.1))) *
          star (ϕ (x0 + w.1.1, y1 + w.2.2.2.1) * star (ϕ (x0 + w.1.1 + h.1,
            y1 + w.2.2.2.1 + h.1))) *
          star (ϕ (x1 + w.2.1.1, y0 + w.2.2.1.1) * star (ϕ (x1 + w.2.1.1 + h.1,
            y0 + w.2.2.1.1 + h.1))) *
          (ϕ (x1 + w.2.1.1, y1 + w.2.2.2.1) * star (ϕ (x1 + w.2.1.1 + h.1, y1 + w.2.2.2.1 + h.1)))
            := by
        simp only [ψ, normalizePhase, ite_eq_right hne, ite_eq_right hne2, hnorm_eq, star_div₀,
          Complex.star_def, Complex.conj_ofReal]
        have hA_mul : A (zR w) * (starRingEnd ℂ) (A (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h,
          w.2.2.2 + h))) =
            ((‖A (zR w)‖ ^ 2 : ℝ) : ℂ) *
              (rectProd ϕ (zR w) * star (rectProd ϕ (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h,
                w.2.2.2 + h)))) := by
          change (rectProd ϕ (zR w) * star (avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w))) *
            star (rectProd ϕ (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) *
              star (avgShift4 (rectProd (fun z => c z * ϕ z))
                (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)))) = _
          rw [hΩ_eq, star_mul', star_star]
          have hsq : avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w) *
              star (avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w)) =
              ((‖A (zR w)‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq, hΩ_norm]
          calc rectProd ϕ (zR w) * star (avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w)) *
                (star (rectProd ϕ (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))) *
                  avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w))
              = (avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w) *
                  star (avgShift4 (rectProd (fun z => c z * ϕ z)) (zR w))) *
                (rectProd ϕ (zR w) *
                  star (rectProd ϕ (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)))) := by ring
            _ = _ := by rw [hsq]
        have hnz : ((‖A (zR w)‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
        rw [div_mul_div_comm, hA_mul]
        have hdiv : ((‖A (zR w)‖ ^ 2 : ℝ) : ℂ) *
            (rectProd ϕ (zR w) * star (rectProd ϕ (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h,
              w.2.2.2 + h)))) /
            (((‖A (zR w)‖ : ℝ) : ℂ) * ((‖A (zR w)‖ : ℝ) : ℂ)) =
            rectProd ϕ (zR w) * star (rectProd ϕ (zR (w.1 + h, w.2.1 + h, w.2.2.1 + h,
              w.2.2.2 + h))) := by
          push_cast; field_simp [hnz]
        rw [hdiv, hzRh]
        simp only [rectProd, zR, ← Complex.star_def, star_mul', star_star]
        ring
      rw [hΔ_exact, sub_self, norm_zero, zero_pow (by norm_num)]
      have : 0 ≤ (if ‖A (zR w)‖ < u / 2 then (1 : ℝ) else 0) + ‖A (zR w) - A' (zR w)‖ ^ 2 := by
        split_ifs <;> positivity
      exact mul_nonneg (sq_nonneg _) this
  calc ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
        let ρ := fun (a b : G) => ϕ (a, b) * star (ϕ (a + h.1, b + h.1))
        ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
          ρ (x0 + w.1.1) (y0 + w.2.2.1.1) * star (ρ (x0 + w.1.1) (y1 + w.2.2.2.1)) *
          star (ρ (x1 + w.2.1.1) (y0 + w.2.2.1.1)) * ρ (x1 + w.2.1.1) (y1 + w.2.2.2.1)‖ ^ 2)
      ≤ (2 + 32 / α) ^ 2 * ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          (if ‖A (zR w)‖ < u / 2 then (1 : ℝ) else 0) + ‖A (zR w) - A' (zR w)‖ ^ 2) := by
        rw [← ravg_const_mul]; exact ravg_mono hpt
    _ ≤ (2 + 32 / α) ^ 2 * (12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2)) :=
        mul_le_mul_of_nonneg_left hE0_le (sq_nonneg _)
    _ ≤ t ^ 2 := hnum2

lemma choose_four_cosets {p n Ke : ℕ} [Fact p.Prime]
    {α t e : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (_ht : 0 < t) (he : 0 < e) (he1 : e ≤ 1)
    (hnum1 : (38 * e / (α / 8) ^ 2) ^ 2 ≤ α / 8)
    (hnum2 : (2 + 32 / α) ^ 2 * (12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2)) ≤ t ^ 2)
    (ϕ c ce : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (m' : (Fin n → ZMod p) → ℂ) (gh : (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hϕ : ∀ z, ‖ϕ z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1) (hm' : ∀ d, ‖m' d‖ ≤ 1)
    (hcube : α ≤ cubeAvg (fun z => c z * m' (z.1 - z.2) * ϕ z))
    (hce_bd : ∀ z, ‖ce z‖ ≤ 1) (hce_step : IsStep Ke ce)
    (hce_err : ravg (fun z => ‖c z - ce z‖ ^ 2) ≤ e ^ 2)
    (hgh_bd : ∀ h z, ‖gh h z‖ ≤ 1) (hgh_step : ∀ h, IsStep Ke (gh h))
    (hgh_err : ravg (fun h => ravg (fun z =>
      ‖ϕ z * star (ϕ (z + (h, h))) - gh h z‖ ^ 2)) ≤ e ^ 2) :
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := Ke ^ (2 * Q)
    ∃ (H : Submodule (ZMod p) (Fin n → ZMod p))
      (x0 x1 y0 y1 : Fin n → ZMod p)
      (Pa0 Pa1 Pb0 Pb1 : ↥H → Fin S)
      (ψ ψ' : ↥H × ↥H × ↥H × ↥H → ℂ),
      Fintype.card (Fin n → ZMod p) ≤ Fintype.card ↥H * p ^ (4 * Nat.floor (4 * (S : ℝ) / e ^ 2)) ∧
      (∀ w, ‖ψ w‖ = 1) ∧
      (∀ w, ‖ψ' w‖ = 1) ∧
      (∀ w₁ w₂ : ↥H × ↥H × ↥H × ↥H,
        Pa0 w₁.1 = Pa0 w₂.1 → Pa1 w₁.2.1 = Pa1 w₂.2.1 →
        Pb0 w₁.2.2.1 = Pb0 w₂.2.2.1 → Pb1 w₁.2.2.2 = Pb1 w₂.2.2.2 →
        ψ' w₁ = ψ' w₂) ∧
      α / 2 ≤ ravg (fun z : ↥H × ↥H => ‖m' ((x0 + z.1.1) - (y0 + z.2.1))‖ ^ 2) ∧
      ravg (fun z : ↥H × ↥H =>
        ravg (fun h : Fin n → ZMod p =>
          ‖gh h (x0 + z.1.1 - h, y0 + z.2.1 - h) -
            ϕ (x0 + z.1.1 - h, y0 + z.2.1 - h) * star (ϕ (x0 + z.1.1, y0 + z.2.1))‖ ^ 2)) ≤
        24 * e / α ∧
      ravg (fun w : ↥H × ↥H × ↥H × ↥H => ‖ψ w - ψ' w‖ ^ 2) ≤ t ^ 2 ∧
      (∀ h : ↥H,
        ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          let ρ := fun (a b : Fin n → ZMod p) => ϕ (a, b) * star (ϕ (a + h.1, b + h.1))
          ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
            ρ (x0 + w.1.1) (y0 + w.2.2.1.1) * star (ρ (x0 + w.1.1) (y1 + w.2.2.2.1)) *
            star (ρ (x1 + w.2.1.1) (y0 + w.2.2.1.1)) * ρ (x1 + w.2.1.1) (y1 + w.2.2.2.1)‖ ^ 2) ≤
          t ^ 2) := by
  intro Q S
  let G := Fin n → ZMod p
  let A : G × G × G × G → ℂ := fun w =>
    rectProd ϕ w * star (avgShift4 (rectProd (fun z => c z * ϕ z)) w)
  have hA_bd : ∀ w, ‖A w‖ ≤ 1 := fun w => by
    dsimp only [A]
    rw [norm_mul, norm_star]
    have h1 : ‖rectProd ϕ w‖ = 1 := by
      simp only [rectProd, norm_mul, norm_star, hϕ]; norm_num
    have h2 : ‖avgShift4 (rectProd (fun z => c z * ϕ z)) w‖ ≤ 1 := by
      unfold avgShift4
      refine (norm_avg_le _).trans ?_
      rw [← ravg_const (α := G) (1 : ℝ)]
      refine ravg_mono fun h => norm_rectProd_le_one (fun z => by
        rw [norm_mul, hϕ z, mul_one]; exact hc z) _
    rw [h1, one_mul]; exact h2
  have hA_norm_shift : ∀ (h : G) (w : G × G × G × G),
      ‖A (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)‖ = ‖A w‖ := by
    intro h w
    have h1 : ∀ u : G × G × G × G, ‖rectProd ϕ u‖ = 1 := fun u => by
      simp only [rectProd, norm_mul, norm_star, hϕ]; norm_num
    have hΩ : avgShift4 (rectProd (fun z => c z * ϕ z))
        (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) =
        avgShift4 (rectProd (fun z => c z * ϕ z)) w := by
      unfold avgShift4
      rw [← avg_add_right h (fun k => rectProd (fun z => c z * ϕ z)
        (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k))]
      refine avg_congr fun k => ?_; congr 1
      exact Prod.ext (by dsimp only; rw [add_assoc, add_comm h k])
        (Prod.ext (by dsimp only; rw [add_assoc, add_comm h k])
          (Prod.ext (by dsimp only; rw [add_assoc, add_comm h k])
            (by dsimp only; rw [add_assoc, add_comm h k])))
    simp only [A, norm_mul, norm_star, h1, one_mul, hΩ]
  -- Sample approximation `A'` from `sec63_sample_approx`.
  obtain ⟨A', PaG, PbG, hA'_bd, hA'_meas, hAA'_err⟩ :=
    sec63_sample_approx he ϕ c ce gh hϕ hc hce_bd hce_step hce_err hgh_bd hgh_step hgh_err
  -- Apply `parseval_coset_approx` on `H0 = ⊤` with `k = 4`, `K = S`, accuracy `e`.
  let H0 : Submodule (ZMod p) G := ⊤
  let toTuple : (Fin 4 → ↥H0) → G × G × G × G := fun x =>
    ((x 0).1, (x 1).1, (x 2).1, (x 3).1)
  let fromTuple : G × G × G × G → (Fin 4 → ↥H0) := fun w i =>
    match i with
    | ⟨0, _⟩ => ⟨w.1, trivial⟩
    | ⟨1, _⟩ => ⟨w.2.1, trivial⟩
    | ⟨2, _⟩ => ⟨w.2.2.1, trivial⟩
    | ⟨3, _⟩ => ⟨w.2.2.2, trivial⟩
  let e4 : (G × G × G × G) ≃ (Fin 4 → ↥H0) :=
    { toFun := fromTuple
      invFun := toTuple
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun x => by
        funext i; fin_cases i <;> exact Subtype.ext rfl }
  let P4 : Fin 4 → ↥H0 → Fin S := fun i x =>
    match i with
    | ⟨0, _⟩ => PaG x.1
    | ⟨1, _⟩ => PaG x.1
    | ⟨2, _⟩ => PbG x.1
    | ⟨3, _⟩ => PbG x.1
  obtain ⟨H, hH_le, hH_card_top, hparseval⟩ :=
    parseval_coset_approx (H := H0) (k := 4) (K := S) (by omega) P4 he
  have hH_card : Fintype.card G ≤ Fintype.card ↥H * p ^ (4 * Nat.floor (4 * (S : ℝ) / e ^ 2)) := by
    have htop : Fintype.card ↥H0 = Fintype.card G :=
      Fintype.card_congr (Submodule.topEquiv (R := ZMod p) (M := G)).toEquiv
    rwa [htop] at hH_card_top
  let F : (Fin 4 → ↥H0) → ℂ := fun x => ((‖A' (toTuple x)‖ ^ 2 : ℝ) : ℂ)
  have hF_bd : ∀ x, ‖F x‖ ≤ 1 := fun x => by
    simp only [F, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hA'_bd (toTuple x), norm_nonneg (A' (toTuple x))]
  have hF_meas : ∀ x y : Fin 4 → ↥H0, (∀ i, P4 i (x i) = P4 i (y i)) → F x = F y := by
    intro x y hxy
    simp only [F]
    congr 3
    exact hA'_meas (toTuple x) (toTuple y) (hxy 0) (hxy 1) (hxy 2) (hxy 3)
  have hP_err := hparseval F hF_bd hF_meas
  dsimp only at hP_err
  let IH : (Fin 4 → ↥H0) → ℂ := fun x =>
    ((1 / (Fintype.card ↥H0 : ℝ) : ℝ) : ℂ) * ∑ h : ↥H0, F (fun i => x i + h)
  let avgH : (Fin 4 → ↥H0) → ℂ := fun x =>
    ((1 / ((Fintype.card ↥H : ℝ) ^ 4) : ℝ) : ℂ) *
      ∑ h : Fin 4 → ↥H, IH (fun i => x i + ⟨(h i).1, hH_le (h i).2⟩)
  let L : G × G × G × G → ℝ := fun w => (avgH (fromTuple w)).re
  have hL_inv : ∀ (w : G × G × G × G) (h : ↥H × ↥H × ↥H × ↥H),
      L (w.1 + h.1.1, w.2.1 + h.2.1.1, w.2.2.1 + h.2.2.1.1, w.2.2.2 + h.2.2.2.1) = L w := by
    intro w h
    dsimp only [L, avgH]
    congr 2
    let hvec : Fin 4 → ↥H := fun i =>
      match i with
      | ⟨0, _⟩ => h.1
      | ⟨1, _⟩ => h.2.1
      | ⟨2, _⟩ => h.2.2.1
      | ⟨3, _⟩ => h.2.2.2
    have hft : fromTuple (w.1 + h.1.1, w.2.1 + h.2.1.1, w.2.2.1 + h.2.2.1.1, w.2.2.2 + h.2.2.2.1) =
        fun i => fromTuple w i + ⟨(hvec i).1, hH_le (hvec i).2⟩ := by
      funext i; rcases i with ⟨_ | _ | _ | _ | i, hi⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    rw [hft]
    exact sum_shift_inv hH_le IH (fromTuple w) hvec
  -- Bound `ravg_w (L w - ‖A w‖²)² ≤ (19 * e)²`.
  have hLA_err : ravg (fun w : G × G × G × G => (L w - ‖A w‖ ^ 2) ^ 2) ≤ (19 * e) ^ 2 := by
    have hL_IH : Real.sqrt (ravg (fun w : G × G × G × G =>
        (L w - (IH (fromTuple w)).re) ^ 2)) ≤ e := by
      have h1 : ravg (fun w : G × G × G × G => (L w - (IH (fromTuple w)).re) ^ 2) ≤
          ravg (fun x : Fin 4 → ↥H0 => ‖IH x - avgH x‖ ^ 2) := by
        rw [← ravg_equiv e4.symm]
        refine ravg_mono fun x => ?_
        have hx : fromTuple (e4.symm x) = x := e4.apply_symm_apply x
        dsimp only [L]; rw [hx]
        have hre : |(avgH x).re - (IH x).re| ≤ ‖IH x - avgH x‖ := by
          rw [← Complex.sub_re, ← norm_sub_rev]
          exact Complex.abs_re_le_norm (avgH x - IH x)
        nlinarith [sq_abs ((avgH x).re - (IH x).re), abs_nonneg ((avgH x).re - (IH x).re)]
      have h2 : ravg (fun x : Fin 4 → ↥H0 => ‖IH x - avgH x‖ ^ 2) =
          (1 / (Fintype.card ↥H0 : ℝ) ^ 4) * ∑ x : Fin 4 → ↥H0, ‖IH x - avgH x‖ ^ 2 := by
        unfold ravg; simp [Fintype.card_fin, one_div]
      exact Real.sqrt_le_iff.mpr ⟨he.le, h1.trans (h2.symm ▸ hP_err)⟩
    have hIH_A : Real.sqrt (ravg (fun w : G × G × G × G =>
        ((IH (fromTuple w)).re - ‖A w‖ ^ 2) ^ 2)) ≤ 18 * e := by
      have hpt : ∀ w : G × G × G × G,
          ((IH (fromTuple w)).re - ‖A w‖ ^ 2) ^ 2 ≤
            ravg (fun h : G => (2 * ‖A (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) -
              A' (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)‖) ^ 2) := by
        intro w
        have hIH_re : (IH (fromTuple w)).re =
            ravg (fun h : G => ‖A' (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)‖ ^ 2) := by
          dsimp only [IH, F, toTuple]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.re_sum]
          simp only [Complex.ofReal_re]
          let eTop : ↥H0 ≃ G := (Submodule.topEquiv (R := ZMod p) (M := G)).toEquiv
          conv_rhs => rw [← ravg_equiv eTop]
          unfold ravg; rw [one_div]; congr 1
        rw [hIH_re]
        have hA_c : ‖A w‖ ^ 2 = ravg (fun h : G =>
            ‖A (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)‖ ^ 2) := by
          simp_rw [hA_norm_shift, ravg_const]
        rw [hA_c, ← ravg_sub]
        refine (ravg_sq_le_ravg_sq _).trans (ravg_mono fun h => ?_)
        set u := (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)
        have hdiff : |‖A' u‖ ^ 2 - ‖A u‖ ^ 2| ≤ 2 * ‖A u - A' u‖ := by
          have hfac : ‖A' u‖ ^ 2 - ‖A u‖ ^ 2 = (‖A' u‖ - ‖A u‖) * (‖A' u‖ + ‖A u‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have habs : |‖A' u‖ - ‖A u‖| ≤ ‖A u - A' u‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le (A u) (A' u)
          calc |‖A' u‖ - ‖A u‖| * (‖A' u‖ + ‖A u‖)
              ≤ ‖A u - A' u‖ * 2 :=
                mul_le_mul habs (by linarith only [hA'_bd u, hA_bd u])
                  (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            _ = 2 * ‖A u - A' u‖ := mul_comm _ _
        have hsq : |‖A' u‖ ^ 2 - ‖A u‖ ^ 2| ^ 2 ≤ (2 * ‖A u - A' u‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rwa [sq_abs] at hsq
      have havg_le : ravg (fun w : G × G × G × G => ((IH (fromTuple w)).re - ‖A w‖ ^ 2) ^ 2) ≤
          (18 * e) ^ 2 := by
        refine (ravg_mono hpt).trans ?_
        rw [ravg_comm]
        have hsh : ∀ h : G, ravg (fun w : G × G × G × G =>
            (2 * ‖A (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h) -
              A' (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)‖) ^ 2) =
            4 * ravg (fun w : G × G × G × G => ‖A w - A' w‖ ^ 2) := by
          intro h
          let eSh : (G × G × G × G) ≃ (G × G × G × G) :=
            Equiv.prodCongr (Equiv.addRight h)
              (Equiv.prodCongr (Equiv.addRight h)
                (Equiv.prodCongr (Equiv.addRight h) (Equiv.addRight h)))
          rw [← ravg_const_mul, ← ravg_equiv eSh (fun w => 4 * ‖A w - A' w‖ ^ 2)]
          exact ravg_congr fun ⟨a, b, c, d⟩ => by
            simp only [eSh, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight]; ring
        simp_rw [hsh, ravg_const]
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, havg_le⟩
    have htri := sqrt_ravg_add_le
      (fun w : G × G × G × G => |L w - (IH (fromTuple w)).re|)
      (fun w : G × G × G × G => |(IH (fromTuple w)).re - ‖A w‖ ^ 2|)
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    have hle1 : ravg (fun w : G × G × G × G => (L w - ‖A w‖ ^ 2) ^ 2) ≤
        ravg (fun w : G × G × G × G =>
          (|L w - (IH (fromTuple w)).re| + |(IH (fromTuple w)).re - ‖A w‖ ^ 2|) ^ 2) := by
      refine ravg_mono fun w => ?_
      have h1 : |L w - ‖A w‖ ^ 2| ≤
          |L w - (IH (fromTuple w)).re| + |(IH (fromTuple w)).re - ‖A w‖ ^ 2| :=
        abs_sub_le (L w) (IH (fromTuple w)).re (‖A w‖ ^ 2)
      nlinarith [sq_abs (L w - ‖A w‖ ^ 2), abs_nonneg (L w - ‖A w‖ ^ 2)]
    simp_rw [sq_abs] at htri
    have hsqrt : Real.sqrt (ravg (fun w : G × G × G × G => (L w - ‖A w‖ ^ 2) ^ 2)) ≤ 19 * e :=
      (Real.sqrt_le_sqrt hle1).trans (htri.trans (by linarith))
    have hnn : 0 ≤ ravg (fun w : G × G × G × G => (L w - ‖A w‖ ^ 2) ^ 2) :=
      ravg_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun w : G × G × G × G =>
      (L w - ‖A w‖ ^ 2) ^ 2))]) hsqrt
  -- Relate `hcube` to `ravg_w (w0 * ‖A w‖²)`.
  let u : ℝ := α / 8
  have hu_pos : 0 < u := by positivity
  let U : G × G × G × G → Prop := fun w => u ^ 2 / 2 ≤ L w
  have hU_inv : ∀ (w : G × G × G × G) (h : ↥H × ↥H × ↥H × ↥H),
      U (w.1 + h.1.1, w.2.1 + h.2.1.1, w.2.2.1 + h.2.2.1.1, w.2.2.2 + h.2.2.2.1) ↔ U w :=
    fun w h => by simp only [U, hL_inv]
  have hcube_A : α ≤ ravg (fun w : G × G × G × G => ‖m' (w.1 - w.2.2.1)‖ ^ 2 * ‖A w‖ ^ 2) := by
    rw [cubeAvg_eq_ravg_avgShift4_sq] at hcube
    refine hcube.trans (ravg_mono fun w => ?_)
    have hfac : avgShift4 (rectProd (fun z => c z * m' (z.1 - z.2) * ϕ z)) w =
        rectProd (fun z => m' (z.1 - z.2)) w * avgShift4 (rectProd (fun z => c z * ϕ z)) w := by
      unfold avgShift4
      rw [← avg_const_mul]
      refine avg_congr fun h => ?_
      simp only [rectProd, add_sub_add_right_eq_sub, star_mul']
      ring
    rw [hfac, norm_mul, mul_pow]
    have hΩA : ‖avgShift4 (rectProd (fun z => c z * ϕ z)) w‖ = ‖A w‖ := by
      have h1 : ‖rectProd ϕ w‖ = 1 := by
        simp only [rectProd, norm_mul, norm_star, hϕ]; norm_num
      simp only [A, norm_mul, norm_star, h1, one_mul]
    rw [hΩA]
    have hm_rect : ‖rectProd (fun z => m' (z.1 - z.2)) w‖ ^ 2 ≤ ‖m' (w.1 - w.2.2.1)‖ ^ 2 := by
      simp only [rectProd, norm_mul, norm_star]
      have h1 : ‖m' (w.1 - w.2.2.2)‖ ≤ 1 := hm' _
      have h2 : ‖m' (w.2.1 - w.2.2.1)‖ ≤ 1 := hm' _
      have h3 : ‖m' (w.2.1 - w.2.2.2)‖ ≤ 1 := hm' _
      have hprod : ‖m' (w.1 - w.2.2.1)‖ * ‖m' (w.1 - w.2.2.2)‖ * ‖m' (w.2.1 - w.2.2.1)‖ *
          ‖m' (w.2.1 - w.2.2.2)‖ ≤ ‖m' (w.1 - w.2.2.1)‖ := by
        have ha : ‖m' (w.1 - w.2.2.2)‖ * ‖m' (w.2.1 - w.2.2.1)‖ * ‖m' (w.2.1 - w.2.2.2)‖ ≤ 1 :=
          mul_le_one_of_le_one (mul_le_one_of_le_one h1 (norm_nonneg _) h2) (norm_nonneg _) h3
        calc ‖m' (w.1 - w.2.2.1)‖ * ‖m' (w.1 - w.2.2.2)‖ * ‖m' (w.2.1 - w.2.2.1)‖ *
              ‖m' (w.2.1 - w.2.2.2)‖
            = ‖m' (w.1 - w.2.2.1)‖ *
              (‖m' (w.1 - w.2.2.2)‖ * ‖m' (w.2.1 - w.2.2.1)‖ * ‖m' (w.2.1 - w.2.2.2)‖) := by ring
          _ ≤ ‖m' (w.1 - w.2.2.1)‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
          _ = ‖m' (w.1 - w.2.2.1)‖ := mul_one _
      exact pow_le_pow_left₀ (by positivity) hprod 2
    exact mul_le_mul_of_nonneg_right hm_rect (sq_nonneg _)
  -- Paper eq. (66): `ravg (if U w then ‖m'(w.1 - w.2.2.1)‖² else 0) ≥ 3 * α / 4`.
  have hU_w0 : 3 * α / 4 ≤ ravg (fun w : G × G × G × G =>
      if U w then ‖m' (w.1 - w.2.2.1)‖ ^ 2 else 0) := by
    have hbad : ravg (fun w : G × G × G × G =>
        if u ≤ ‖A w‖ ∧ ¬ U w then (1 : ℝ) else 0) ≤ (38 * e / u ^ 2) ^ 2 := by
      have hsub : ∀ w : G × G × G × G,
          (if u ≤ ‖A w‖ ∧ ¬ U w then (1 : ℝ) else 0) ≤
            (if (u ^ 2 / 2) ^ 2 ≤ (L w - ‖A w‖ ^ 2) ^ 2 then (1 : ℝ) else 0) := by
        intro w
        by_cases h : u ≤ ‖A w‖ ∧ ¬ U w
        · rw [ite_eq_left h]
          have h1 : L w < u ^ 2 / 2 := not_le.mp h.2
          have h2 : u ^ 2 ≤ ‖A w‖ ^ 2 := by nlinarith only [h.1, hu_pos]
          have h3 : (u ^ 2 / 2) ^ 2 ≤ (L w - ‖A w‖ ^ 2) ^ 2 := by nlinarith only [h1, h2]
          rw [ite_eq_left h3]
        · rw [ite_eq_right h]; split_ifs <;> linarith only []
      refine (ravg_mono hsub).trans ?_
      have hmk := ravg_indicator_le_div (f := fun w : G × G × G × G => (L w - ‖A w‖ ^ 2) ^ 2)
        (t := (u ^ 2 / 2) ^ 2) (fun _ => sq_nonneg _) (by positivity)
      refine hmk.trans ?_
      have hdiv : (19 * e) ^ 2 / (u ^ 2 / 2) ^ 2 = (38 * e / u ^ 2) ^ 2 := by
        field_simp [hu_pos.ne']; ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hLA_err (by positivity)
    have hpt : ∀ w : G × G × G × G,
        ‖m' (w.1 - w.2.2.1)‖ ^ 2 * ‖A w‖ ^ 2 ≤
          (if U w then ‖m' (w.1 - w.2.2.1)‖ ^ 2 else 0) +
          (if u ≤ ‖A w‖ ∧ ¬ U w then (1 : ℝ) else 0) + u ^ 2 := by
      intro w
      have hm_le : ‖m' (w.1 - w.2.2.1)‖ ^ 2 ≤ 1 := by
        nlinarith only [hm' (w.1 - w.2.2.1), norm_nonneg (m' (w.1 - w.2.2.1))]
      have hA_le : ‖A w‖ ^ 2 ≤ 1 := by nlinarith only [hA_bd w, norm_nonneg (A w)]
      by_cases hU : U w
      · rw [ite_eq_left hU, ite_eq_right (fun h => h.2 hU), add_zero]
        nlinarith only [hA_le, sq_nonneg ‖m' (w.1 - w.2.2.1)‖, sq_nonneg u]
      · rw [ite_eq_right hU, zero_add]
        by_cases hu : u ≤ ‖A w‖
        · rw [ite_eq_left ⟨hu, hU⟩]
          nlinarith only [hm_le, hA_le, sq_nonneg ‖m' (w.1 - w.2.2.1)‖, sq_nonneg u]
        · rw [ite_eq_right (fun h => hu h.1), zero_add]
          have hlt : ‖A w‖ ^ 2 ≤ u ^ 2 := by nlinarith only [hu, norm_nonneg (A w)]
          nlinarith only [hm_le, hlt, sq_nonneg ‖m' (w.1 - w.2.2.1)‖]
    have hsum := hcube_A.trans ((ravg_mono hpt).trans_eq (by rw [ravg_add, ravg_add, ravg_const]))
    have hbad_le : ravg (fun w : G × G × G × G =>
        if u ≤ ‖A w‖ ∧ ¬ U w then (1 : ℝ) else 0) ≤ α / 8 := hbad.trans hnum1
    have hu2 : u ^ 2 ≤ α / 64 := by dsimp only [u]; nlinarith only [hα, hα1]
    linarith only [hsum, hbad_le, hu2, hα]
  -- Paper eq. (67): `ravg (if U w ∧ ‖A w‖ < u / 2 then 1 else 0) ≤ (76 * e / u²)²`.
  have hU_small : ravg (fun w : G × G × G × G =>
      if U w then (if ‖A w‖ < u / 2 then (1 : ℝ) else 0) else 0) ≤ (76 * e / u ^ 2) ^ 2 := by
    have hsub : ∀ w : G × G × G × G,
        (if U w then (if ‖A w‖ < u / 2 then (1 : ℝ) else 0) else 0) ≤
          (if (u ^ 2 / 4) ^ 2 ≤ (L w - ‖A w‖ ^ 2) ^ 2 then (1 : ℝ) else 0) := by
      intro w
      by_cases hU : U w
      · by_cases hs : ‖A w‖ < u / 2
        · rw [ite_eq_left hU, ite_eq_left hs]
          have h1 : ‖A w‖ ^ 2 ≤ u ^ 2 / 4 := by nlinarith only [hs, norm_nonneg (A w)]
          have h2 : (u ^ 2 / 4) ^ 2 ≤ (L w - ‖A w‖ ^ 2) ^ 2 := by
            dsimp only [U] at hU; nlinarith only [hU, h1]
          rw [ite_eq_left h2]
        · rw [ite_eq_left hU, ite_eq_right hs]; split_ifs <;> linarith only []
      · rw [ite_eq_right hU]; split_ifs <;> linarith only []
    refine (ravg_mono hsub).trans ?_
    have hmk := ravg_indicator_le_div (f := fun w : G × G × G × G => (L w - ‖A w‖ ^ 2) ^ 2)
      (t := (u ^ 2 / 4) ^ 2) (fun _ => sq_nonneg _) (by positivity)
    refine hmk.trans ?_
    have hdiv : (19 * e) ^ 2 / (u ^ 2 / 4) ^ 2 = (76 * e / u ^ 2) ^ 2 := by
      field_simp [hu_pos.ne']; ring
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hLA_err (by positivity)
  -- Apply `exists_good_markov3` over `x : G⁴` to select `(x0, x1, y0, y1)`.
  let Z : G × G → ℝ := fun z' =>
    ravg (fun h : G => ‖gh h (z'.1 - h, z'.2 - h) -
      ϕ (z'.1 - h, z'.2 - h) * star (ϕ z')‖ ^ 2)
  have hZ_avg : ravg Z ≤ 2 * e := by
    have h1 : ravg Z = ravg (fun h : G =>
        ravg (fun z : G × G => ‖ϕ z * star (ϕ (z + (h, h))) - gh h z‖ ^ 2)) := by
      dsimp only [Z]; rw [ravg_comm]
      refine ravg_congr fun h => ?_
      let eSh : (G × G) ≃ (G × G) :=
        Equiv.prodCongr (Equiv.addRight h) (Equiv.addRight h)
      rw [← ravg_equiv eSh]
      refine ravg_congr fun ⟨a, b⟩ => ?_
      simp only [eSh, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight,
        add_sub_cancel_right]
      rw [norm_sub_rev]; rfl
    rw [h1]
    nlinarith only [hgh_err, he, he1]
  let w0_c : G × G × G × G → ℝ := fun x =>
    ravg (fun w : ↥H × ↥H × ↥H × ↥H => ‖m' ((x.1 + w.1.1) - (x.2.2.1 + w.2.2.1.1))‖ ^ 2)
  let f1_c : G × G × G × G → ℝ := fun x =>
    ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      let z := (x.1 + w.1.1, x.2.1 + w.2.1.1, x.2.2.1 + w.2.2.1.1, x.2.2.2 + w.2.2.2.1)
      (if ‖A z‖ < u / 2 then (1 : ℝ) else 0) + ‖A z - A' z‖ ^ 2)
  let f2_c : G × G × G × G → ℝ := fun x =>
    ravg (fun z : ↥H × ↥H => Z (x.1 + z.1.1, x.2.2.1 + z.2.1))
  have hshift4 : ∀ (g : G × G × G × G → ℝ),
      ravg (fun x : G × G × G × G =>
        ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          g (x.1 + w.1.1, x.2.1 + w.2.1.1, x.2.2.1 + w.2.2.1.1, x.2.2.2 + w.2.2.2.1))) =
      ravg g := by
    intro g
    rw [ravg_comm]
    have hpt : ∀ w : ↥H × ↥H × ↥H × ↥H,
        ravg (fun x : G × G × G × G =>
          g (x.1 + w.1.1, x.2.1 + w.2.1.1, x.2.2.1 + w.2.2.1.1, x.2.2.2 + w.2.2.2.1)) = ravg g := by
      intro w
      let eSh : (G × G × G × G) ≃ (G × G × G × G) :=
        Equiv.prodCongr (Equiv.addRight w.1.1)
          (Equiv.prodCongr (Equiv.addRight w.2.1.1)
            (Equiv.prodCongr (Equiv.addRight w.2.2.1.1) (Equiv.addRight w.2.2.2.1)))
      exact ravg_equiv eSh g
    simp_rw [hpt]
    have : Nonempty (↥H × ↥H × ↥H × ↥H) := ⟨(⟨0, H.zero_mem⟩, ⟨0, H.zero_mem⟩,
      ⟨0, H.zero_mem⟩, ⟨0, H.zero_mem⟩)⟩
    exact ravg_const _
  have hw0_avg : 3 * α / 4 ≤ ravg (fun x : G × G × G × G => if U x then w0_c x else 0) := by
    have heq : ravg (fun x : G × G × G × G => if U x then w0_c x else 0) =
        ravg (fun w : G × G × G × G => if U w then ‖m' (w.1 - w.2.2.1)‖ ^ 2 else 0) := by
      rw [← hshift4 (fun w => if U w then ‖m' (w.1 - w.2.2.1)‖ ^ 2 else 0)]
      refine ravg_congr fun x => ?_
      by_cases hU : U x
      · rw [ite_eq_left hU]; refine ravg_congr fun w => by rw [ite_eq_left ((hU_inv x w).mpr hU)]
      · rw [ite_eq_right hU]; symm
        exact (ravg_congr fun w => ite_eq_right (fun h => hU ((hU_inv x w).mp h))).trans ravg_zero
    rw [heq]; exact hU_w0
  have hf1_avg : ravg (fun x : G × G × G × G => if U x then f1_c x else 0) ≤
      (76 * e / u ^ 2) ^ 2 + 81 * e ^ 2 := by
    have heq : ravg (fun x : G × G × G × G => if U x then f1_c x else 0) =
        ravg (fun w : G × G × G × G =>
          if U w then (if ‖A w‖ < u / 2 then (1 : ℝ) else 0) + ‖A w - A' w‖ ^ 2 else 0) := by
      rw [← hshift4 (fun w =>
        if U w then (if ‖A w‖ < u / 2 then (1 : ℝ) else 0) + ‖A w - A' w‖ ^ 2 else 0)]
      refine ravg_congr fun x => ?_
      by_cases hU : U x
      · rw [ite_eq_left hU]; refine ravg_congr fun w => by rw [ite_eq_left ((hU_inv x w).mpr hU)]
      · rw [ite_eq_right hU]; symm
        exact (ravg_congr fun w => ite_eq_right (fun h => hU ((hU_inv x w).mp h))).trans ravg_zero
    rw [heq]
    have hsplit : ravg (fun w : G × G × G × G =>
        if U w then (if ‖A w‖ < u / 2 then (1 : ℝ) else 0) + ‖A w - A' w‖ ^ 2 else 0) =
        ravg (fun w : G × G × G × G => if U w then (if ‖A w‖ < u / 2 then (1 : ℝ) else 0) else 0) +
        ravg (fun w : G × G × G × G => if U w then ‖A w - A' w‖ ^ 2 else 0) := by
      rw [← ravg_add]; refine ravg_congr fun w => by split_ifs <;> ring
    rw [hsplit]
    have h2 : ravg (fun w : G × G × G × G => if U w then ‖A w - A' w‖ ^ 2 else 0) ≤ 81 * e ^ 2 :=
      (ravg_mono fun w => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]).trans
        (by nlinarith only [hAA'_err])
    linarith only [hU_small, h2]
  have hf2_avg : ravg (fun x : G × G × G × G => if U x then f2_c x else 0) ≤ 2 * e := by
    have hle : ravg (fun x : G × G × G × G => if U x then f2_c x else 0) ≤ ravg f2_c :=
      ravg_mono fun x => by
        split_ifs
        · exact le_rfl
        · exact ravg_nonneg fun _ => ravg_nonneg fun _ => sq_nonneg _
    refine hle.trans ?_
    have heq : ravg f2_c = ravg Z := by
      dsimp only [f2_c]
      rw [ravg_comm]
      have hpt : ∀ z : ↥H × ↥H, ravg (fun x : G × G × G × G => Z (x.1 + z.1.1, x.2.2.1 + z.2.1)) =
          ravg Z := by
        intro z
        rw [ravg_prod, ravg_prod]; dsimp only
        refine (ravg_equiv (Equiv.addRight z.1.1)
          (fun a => ravg (fun b : G × G × G => Z (a, b.2.1 + z.2.1)))).trans ?_
        refine ravg_congr fun a0 => ?_
        rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; simp_rw [ravg_const]
        exact ravg_equiv (Equiv.addRight z.2.1) (fun b0 => Z (a0, b0))
      simp_rw [hpt]
      have : Nonempty (↥H × ↥H) := ⟨(⟨0, H.zero_mem⟩, ⟨0, H.zero_mem⟩)⟩
      exact ravg_const _
    rw [heq]; exact hZ_avg
  obtain ⟨⟨x0, x1, y0, y1⟩, _, hw0_ge, hf1_le, hf2_le⟩ :=
    exists_good_markov3 U w0_c f1_c f2_c
      (fun x => ravg_nonneg fun _ => sq_nonneg _)
      (fun x => by
        rw [← ravg_const (α := ↥H × ↥H × ↥H × ↥H) (1 : ℝ)]
        exact ravg_mono fun w => by
          nlinarith only [hm' ((x.1 + w.1.1) - (x.2.2.1 + w.2.2.1.1)),
            norm_nonneg (m' ((x.1 + w.1.1) - (x.2.2.1 + w.2.2.1.1)))])
      (fun x => ravg_nonneg fun _ => by dsimp only; split_ifs <;> positivity)
      (fun x => ravg_nonneg fun _ => ravg_nonneg fun _ => sq_nonneg _)
      (by positivity : 0 ≤ α / 2) (by linarith : α / 2 < 3 * α / 4)
      (by positivity) (by positivity) hw0_avg hf1_avg hf2_avg
  -- Define `ψ, ψ'` on `H⁴`.
  let zR : ↥H × ↥H × ↥H × ↥H → G × G × G × G := fun w =>
    (x0 + w.1.1, x1 + w.2.1.1, y0 + w.2.2.1.1, y1 + w.2.2.2.1)
  let ψ : ↥H × ↥H × ↥H × ↥H → ℂ := fun w => normalizePhase (A (zR w))
  let ψ' : ↥H × ↥H × ↥H × ↥H → ℂ := fun w => normalizePhase (A' (zR w))
  have hE0_le : f1_c (x0, x1, y0, y1) ≤ 12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2) := by
    have hsimp : 3 * ((76 * e / u ^ 2) ^ 2 + 81 * e ^ 2) / (3 * α / 4 - α / 2) =
        12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2) := by
      dsimp only [u]; field_simp [hα.ne']; ring
    linarith
  have hZ_le : f2_c (x0, x1, y0, y1) ≤ 24 * e / α := by
    have hsimp : 3 * (2 * e) / (3 * α / 4 - α / 2) = 24 * e / α := by
      field_simp [hα.ne']; ring
    linarith
  have hw0_2 : α / 2 ≤ ravg (fun z : ↥H × ↥H => ‖m' ((x0 + z.1.1) - (y0 + z.2.1))‖ ^ 2) := by
    have heq : w0_c (x0, x1, y0, y1) =
        ravg (fun z : ↥H × ↥H => ‖m' ((x0 + z.1.1) - (y0 + z.2.1))‖ ^ 2) := by
      dsimp only [w0_c]
      have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
      rw [ravg_prod, ravg_prod]; refine ravg_congr fun a0 => ?_
      rw [ravg_prod]; dsimp only; rw [ravg_const, ravg_prod]; dsimp only; simp_rw [ravg_const]
    rwa [← heq]
  have hψ_ψ' : ravg (fun w : ↥H × ↥H × ↥H × ↥H => ‖ψ w - ψ' w‖ ^ 2) ≤ t ^ 2 := by
    have hpt : ∀ w : ↥H × ↥H × ↥H × ↥H,
        ‖ψ w - ψ' w‖ ^ 2 ≤ (2 + 32 / α) ^ 2 *
          ((if ‖A (zR w)‖ < u / 2 then (1 : ℝ) else 0) + ‖A (zR w) - A' (zR w)‖ ^ 2) := by
      intro w
      by_cases hs : ‖A (zR w)‖ < u / 2
      · rw [ite_eq_left hs]
        have h2 : ‖ψ w - ψ' w‖ ≤ 2 := by
          calc ‖ψ w - ψ' w‖ ≤ ‖ψ w‖ + ‖ψ' w‖ := norm_sub_le _ _
            _ = 2 := by simp [ψ, ψ', norm_normalizePhase]; norm_num
        have h2sq : ‖ψ w - ψ' w‖ ^ 2 ≤ 4 := by nlinarith only [h2, norm_nonneg (ψ w - ψ' w)]
        have hc_ge : 4 ≤ (2 + 32 / α) ^ 2 := by
          have : 0 ≤ 32 / α := by positivity
          nlinarith only [this]
        nlinarith only [h2sq, hc_ge, sq_nonneg ‖A (zR w) - A' (zR w)‖]
      · rw [ite_eq_right hs, zero_add]
        push Not at hs
        have hlip := norm_normalizePhase_sub_le (w := A' (zR w)) (show 0 < u / 2 by positivity) hs
        have h4u : 2 / (u / 2) = 32 / α := by dsimp only [u]; field_simp [hα.ne']; ring
        rw [h4u] at hlip
        have hle : ‖ψ w - ψ' w‖ ≤ (2 + 32 / α) * ‖A (zR w) - A' (zR w)‖ := by
          nlinarith only [hlip, norm_nonneg (A (zR w) - A' (zR w))]
        have hsq := sq_le_sq' (by linarith only [norm_nonneg (ψ w - ψ' w), hle]) hle
        linarith only [hsq, show ((2 + 32 / α) * ‖A (zR w) - A' (zR w)‖) ^ 2 =
          (2 + 32 / α) ^ 2 * ‖A (zR w) - A' (zR w)‖ ^ 2 by ring]
    calc ravg (fun w : ↥H × ↥H × ↥H × ↥H => ‖ψ w - ψ' w‖ ^ 2)
        ≤ (2 + 32 / α) ^ 2 * f1_c (x0, x1, y0, y1) := by
          rw [← ravg_const_mul]; exact ravg_mono hpt
      _ ≤ (2 + 32 / α) ^ 2 * (12 / α * ((76 * e / (α / 8) ^ 2) ^ 2 + 81 * e ^ 2)) :=
          mul_le_mul_of_nonneg_left hE0_le (sq_nonneg _)
      _ ≤ t ^ 2 := hnum2
  have hΔψ := choose_four_cosets_shift_err hα hnum2 ϕ c hϕ H x0 x1 y0 y1 A' hA_norm_shift hE0_le
  refine ⟨H, x0, x1, y0, y1,
    fun a => PaG (x0 + a.1), fun a => PaG (x1 + a.1),
    fun b => PbG (y0 + b.1), fun b => PbG (y1 + b.1),
    ψ, ψ', hH_card, fun w => norm_normalizePhase _, fun w => norm_normalizePhase _, ?_,
    hw0_2, hZ_le, hψ_ψ', hΔψ⟩
  intro w₁ w₂ ha0 ha1 hb0 hb1
  dsimp only [ψ', zR]
  congr 1
  exact hA'_meas (zR w₁) (zR w₂) ha0 ha1 hb0 hb1

end Sec63Main


/- Section 6.4: Removing the dependence on four vertices (`factor_phase_on_cosets`) -/

section Sec64FactorPhase

attribute [local instance 10] Classical.propDecidable

lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_star_self_eq_norm_sq, hz]; simp

lemma star_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, unit_mul_star hz]

lemma card_inf_submodule_bound {p n : ℕ} [Fact p.Prime]
    {H H1 H2 : Submodule (ZMod p) (Fin n → ZMod p)} {D : ℕ}
    (hH1 : H1 ≤ H) (hH2 : H2 ≤ H)
    (hc1 : Fintype.card ↥H ≤ Fintype.card ↥H1 * p ^ D)
    (hc2 : Fintype.card ↥H ≤ Fintype.card ↥H2 * p ^ D) :
    Fintype.card ↥H ≤ Fintype.card ↥(H1 ⊓ H2) * p ^ (2 * D) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hcard : ∀ K : Submodule (ZMod p) (Fin n → ZMod p),
      Fintype.card ↥K = p ^ Module.finrank (ZMod p) ↥K := fun K => by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := ↥K), ZMod.card p]
  rw [hcard H, hcard H1, ← pow_add] at hc1
  rw [hcard H, hcard H2, ← pow_add] at hc2
  have h1 : Module.finrank (ZMod p) ↥H ≤ Module.finrank (ZMod p) ↥H1 + D :=
    (Nat.pow_le_pow_iff_right hp1).mp hc1
  have h2 : Module.finrank (ZMod p) ↥H ≤ Module.finrank (ZMod p) ↥H2 + D :=
    (Nat.pow_le_pow_iff_right hp1).mp hc2
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq H1 H2
  have hsup_le : Module.finrank (ZMod p) ↥(H1 ⊔ H2) ≤ Module.finrank (ZMod p) ↥H :=
    Submodule.finrank_mono (sup_le hH1 hH2)
  have hinf : Module.finrank (ZMod p) ↥H ≤ Module.finrank (ZMod p) ↥(H1 ⊓ H2) + 2 * D := by omega
  rw [hcard H, hcard (H1 ⊓ H2), ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hinf

lemma norm_mul4_sub_le (u1 u2 u3 u4 v1 v2 v3 v4 : ℂ)
    (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (hu3 : ‖u3‖ = 1) (_hu4 : ‖u4‖ = 1)
    (_hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1) (hv3 : ‖v3‖ = 1) (hv4 : ‖v4‖ = 1) :
    ‖u1 * u2 * u3 * u4 - v1 * v2 * v3 * v4‖ ≤
      ‖u1 - v1‖ + ‖u2 - v2‖ + ‖u3 - v3‖ + ‖u4 - v4‖ := by
  have h12 : ‖u1 * u2‖ ≤ 1 := by rw [norm_mul, hu1, hu2, mul_one]
  have h34 : ‖v3 * v4‖ ≤ 1 := by rw [norm_mul, hv3, hv4, mul_one]
  have hre : u1 * u2 * u3 * u4 - v1 * v2 * v3 * v4 =
      (u1 * u2) * (u3 * u4) - (v1 * v2) * (v3 * v4) := by ring
  rw [hre]
  have hA := norm_mul_sub_mul_le (u1 * u2) (u3 * u4) (v1 * v2) (v3 * v4) h12 h34
  have hB := norm_mul_sub_mul_le u1 u2 v1 v2 hu1.le hv2.le
  have hC := norm_mul_sub_mul_le u3 u4 v3 v4 hu3.le hv4.le
  linarith

lemma sqrt_ravg_sum4_le {α : Type*} [Fintype α] {t : ℝ} (ht : 0 < t)
    (f1 f2 f3 f4 : α → ℝ)
    (hf1 : ∀ x, 0 ≤ f1 x) (hf2 : ∀ x, 0 ≤ f2 x) (hf3 : ∀ x, 0 ≤ f3 x) (hf4 : ∀ x, 0 ≤ f4 x)
    (h1 : ravg (fun x => (f1 x) ^ 2) ≤ t ^ 2) (h2 : ravg (fun x => (f2 x) ^ 2) ≤ t ^ 2)
    (h3 : ravg (fun x => (f3 x) ^ 2) ≤ t ^ 2) (h4 : ravg (fun x => (f4 x) ^ 2) ≤ t ^ 2) :
    Real.sqrt (ravg (fun x => (f1 x + f2 x + f3 x + f4 x) ^ 2)) ≤ 4 * t := by
  have heq : (fun x => (f1 x + f2 x + f3 x + f4 x) ^ 2) =
      fun x => ((f1 x + f2 x) + (f3 x + f4 x)) ^ 2 := by ext x; ring
  rw [heq]
  have ha := sqrt_ravg_add_le (fun x => f1 x + f2 x) (fun x => f3 x + f4 x)
    (fun x => by linarith [hf1 x, hf2 x]) (fun x => by linarith [hf3 x, hf4 x])
  have hb := sqrt_ravg_add_le f1 f2 hf1 hf2
  have hc := sqrt_ravg_add_le f3 f4 hf3 hf4
  have hs1 : Real.sqrt (ravg (fun x => (f1 x) ^ 2)) ≤ t := Real.sqrt_le_iff.mpr ⟨ht.le, h1⟩
  have hs2 : Real.sqrt (ravg (fun x => (f2 x) ^ 2)) ≤ t := Real.sqrt_le_iff.mpr ⟨ht.le, h2⟩
  have hs3 : Real.sqrt (ravg (fun x => (f3 x) ^ 2)) ≤ t := Real.sqrt_le_iff.mpr ⟨ht.le, h3⟩
  have hs4 : Real.sqrt (ravg (fun x => (f4 x) ^ 2)) ≤ t := Real.sqrt_le_iff.mpr ⟨ht.le, h4⟩
  calc Real.sqrt (ravg (fun x => ((f1 x + f2 x) + (f3 x + f4 x)) ^ 2))
      ≤ _ + _ := ha
    _ ≤ (_ + _) + (_ + _) := add_le_add hb hc
    _ ≤ (t + t) + (t + t) := add_le_add (add_le_add hs1 hs2) (add_le_add hs3 hs4)
    _ = 4 * t := by ring

lemma ravg_fin6_proj {α : Type*} [Fintype α] [Nonempty α]
    (e : (Fin 6 → α) ≃ (α × α × α × α) × (α × α)) (f : α × α × α × α → ℝ) :
    ravg (fun x : Fin 6 → α => f (e x).1) = ravg f := by
  rw [ravg_equiv e (fun p => f p.1), ravg_prod]
  simp_rw [ravg_const]

def RaQ {α : Type*} (P : α × α × α × α → ℂ) (x : Fin 6 → α) : ℂ :=
  P (x 0, x 1, x 4, x 5) * P (x 2, x 3, x 4, x 5) *
  star (P (x 0, x 3, x 4, x 5)) * star (P (x 2, x 1, x 4, x 5))

def RbQ {α : Type*} (P : α × α × α × α → ℂ) (x : Fin 6 → α) : ℂ :=
  P (x 0, x 1, x 2, x 3) * P (x 0, x 1, x 4, x 5) *
  star (P (x 0, x 1, x 2, x 5)) * star (P (x 0, x 1, x 4, x 3))

lemma norm_RaQ {α : Type*} {P : α × α × α × α → ℂ} (hP : ∀ w, ‖P w‖ = 1)
    (x : Fin 6 → α) : ‖RaQ P x‖ = 1 := by
  simp only [RaQ, norm_mul, norm_star, hP]; norm_num

lemma norm_RbQ {α : Type*} {P : α × α × α × α → ℂ} (hP : ∀ w, ‖P w‖ = 1)
    (x : Fin 6 → α) : ‖RbQ P x‖ = 1 := by
  simp only [RbQ, norm_mul, norm_star, hP]; norm_num

/-- Approximate `RaQ ψ` by an `H1`-invariant phase `Θa` via `parseval_coset_approx`. -/
lemma sec64_Ra_approx {p n S : ℕ} [Fact p.Prime]
    {H : Submodule (ZMod p) (Fin n → ZMod p)} {t : ℝ} (ht : 0 < t)
    (Pa0 Pa1 Pb0 Pb1 : ↥H → Fin S)
    (ψ ψ' : ↥H × ↥H × ↥H × ↥H → ℂ)
    (hψ : ∀ w, ‖ψ w‖ = 1) (hψ' : ∀ w, ‖ψ' w‖ = 1)
    (hψ'_meas : ∀ w₁ w₂ : ↥H × ↥H × ↥H × ↥H,
      Pa0 w₁.1 = Pa0 w₂.1 → Pa1 w₁.2.1 = Pa1 w₂.2.1 →
      Pb0 w₁.2.2.1 = Pb0 w₂.2.2.1 → Pb1 w₁.2.2.2 = Pb1 w₂.2.2.2 →
      ψ' w₁ = ψ' w₂)
    (hψ_ψ' : ravg (fun w => ‖ψ w - ψ' w‖ ^ 2) ≤ t ^ 2)
    (r00 r01 r10 r11 : ↥H → ↥H × ↥H → ℂ)
    (hr00 : ∀ h z, ‖r00 h z‖ = 1) (hr01 : ∀ h z, ‖r01 h z‖ = 1)
    (hr10 : ∀ h z, ‖r10 h z‖ = 1) (hr11 : ∀ h z, ‖r11 h z‖ = 1)
    (hΔψ : ∀ h : ↥H, ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
        r00 h (w.1, w.2.2.1) * r01 h (w.1, w.2.2.2) *
        r10 h (w.2.1, w.2.2.1) * r11 h (w.2.1, w.2.2.2)‖ ^ 2) ≤ t ^ 2) :
    ∃ (H1 : Submodule (ZMod p) (Fin n → ZMod p)) (hH1 : H1 ≤ H)
      (Θa : (Fin 6 → ↥H) → ℂ),
      Fintype.card ↥H ≤ Fintype.card ↥H1 * p ^ (6 * Nat.floor (6 * (S : ℝ) / t ^ 2)) ∧
      (∀ x, ‖Θa x‖ = 1) ∧
      (∀ (x : Fin 6 → ↥H) (u : Fin 6 → ↥H1),
        Θa (fun i => x i + ⟨(u i).1, hH1 (u i).2⟩) = Θa x) ∧
      ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - Θa x‖ ^ 2) ≤ (18 * t) ^ 2 := by
  have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
  let e0145 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 0, x 1, x 4, x 5), (x 2, x 3))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![a, b, e, f, c, d]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let e2345 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 2, x 3, x 4, x 5), (x 0, x 1))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![e, f, a, b, c, d]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let e0345 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 0, x 3, x 4, x 5), (x 1, x 2))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![a, e, f, b, c, d]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let e2145 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 2, x 1, x 4, x 5), (x 0, x 3))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![e, b, a, f, c, d]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let Pa6 : Fin 6 → ↥H → Fin S := ![Pa0, Pa1, Pa0, Pa1, Pb0, Pb1]
  obtain ⟨H1, hH1, hH1_card, hP1⟩ :=
    parseval_coset_approx (H := H) (k := 6) (K := S) (by omega) Pa6 ht
  have hF_bd : ∀ x : Fin 6 → ↥H, ‖RaQ ψ' x‖ ≤ 1 := fun x => (norm_RaQ hψ' x).le
  have hF_meas : ∀ x y : Fin 6 → ↥H, (∀ i, Pa6 i (x i) = Pa6 i (y i)) → RaQ ψ' x = RaQ ψ' y := by
    intro x y hxy; dsimp only [RaQ]
    rw [hψ'_meas (x 0, x 1, x 4, x 5) (y 0, y 1, y 4, y 5) (hxy 0) (hxy 1) (hxy 4) (hxy 5),
      hψ'_meas (x 2, x 3, x 4, x 5) (y 2, y 3, y 4, y 5) (hxy 2) (hxy 3) (hxy 4) (hxy 5),
      hψ'_meas (x 0, x 3, x 4, x 5) (y 0, y 3, y 4, y 5) (hxy 0) (hxy 3) (hxy 4) (hxy 5),
      hψ'_meas (x 2, x 1, x 4, x 5) (y 2, y 1, y 4, y 5) (hxy 2) (hxy 1) (hxy 4) (hxy 5)]
  have hP1_err := hP1 (RaQ ψ') hF_bd hF_meas
  dsimp only at hP1_err
  let IH_a : (Fin 6 → ↥H) → ℂ := fun x =>
    ((1 / (Fintype.card ↥H : ℝ) : ℝ) : ℂ) * ∑ h : ↥H, RaQ ψ' (fun i => x i + h)
  let avgH1 : (Fin 6 → ↥H) → ℂ := fun x =>
    ((1 / ((Fintype.card ↥H1 : ℝ) ^ 6) : ℝ) : ℂ) *
      ∑ h : Fin 6 → ↥H1, IH_a (fun i => x i + ⟨(h i).1, hH1 (h i).2⟩)
  let Θa : (Fin 6 → ↥H) → ℂ := fun x => normalizePhase (avgH1 x)
  have hΘa_inv : ∀ (x : Fin 6 → ↥H) (u : Fin 6 → ↥H1),
      Θa (fun i => x i + ⟨(u i).1, hH1 (u i).2⟩) = Θa x := by
    intro x u; dsimp only [Θa, avgH1]; congr 2; exact sum_shift_inv hH1 IH_a x u
  have hRa_diff : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - RaQ ψ' x‖ ^ 2)) ≤ 4 * t := by
    have hpt : ∀ x : Fin 6 → ↥H, ‖RaQ ψ x - RaQ ψ' x‖ ^ 2 ≤
        (‖ψ (x 0, x 1, x 4, x 5) - ψ' (x 0, x 1, x 4, x 5)‖ +
         ‖ψ (x 2, x 3, x 4, x 5) - ψ' (x 2, x 3, x 4, x 5)‖ +
         ‖ψ (x 0, x 3, x 4, x 5) - ψ' (x 0, x 3, x 4, x 5)‖ +
         ‖ψ (x 2, x 1, x 4, x 5) - ψ' (x 2, x 1, x 4, x 5)‖) ^ 2 := by
      intro x
      have h1 := norm_mul4_sub_le (ψ (x 0, x 1, x 4, x 5)) (ψ (x 2, x 3, x 4, x 5))
        (star (ψ (x 0, x 3, x 4, x 5))) (star (ψ (x 2, x 1, x 4, x 5)))
        (ψ' (x 0, x 1, x 4, x 5)) (ψ' (x 2, x 3, x 4, x 5))
        (star (ψ' (x 0, x 3, x 4, x 5))) (star (ψ' (x 2, x 1, x 4, x 5)))
        (hψ _) (hψ _) (by rw [norm_star]; exact hψ _) (by rw [norm_star]; exact hψ _)
        (hψ' _) (hψ' _) (by rw [norm_star]; exact hψ' _) (by rw [norm_star]; exact hψ' _)
      have hs1 : ‖star (ψ (x 0, x 3, x 4, x 5)) - star (ψ' (x 0, x 3, x 4, x 5))‖ =
          ‖ψ (x 0, x 3, x 4, x 5) - ψ' (x 0, x 3, x 4, x 5)‖ := by rw [← star_sub, norm_star]
      have hs2 : ‖star (ψ (x 2, x 1, x 4, x 5)) - star (ψ' (x 2, x 1, x 4, x 5))‖ =
          ‖ψ (x 2, x 1, x 4, x 5) - ψ' (x 2, x 1, x 4, x 5)‖ := by rw [← star_sub, norm_star]
      rw [hs1, hs2] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hm1 := (ravg_fin6_proj e0145 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    have hm2 := (ravg_fin6_proj e2345 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    have hm3 := (ravg_fin6_proj e0345 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    have hm4 := (ravg_fin6_proj e2145 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    exact (Real.sqrt_le_sqrt (ravg_mono hpt)).trans
      (sqrt_ravg_sum4_le ht _ _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hm1 hm2 hm3 hm4)
  have hRa_shift : ∀ h : ↥H,
      Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - RaQ ψ (fun i => x i + h)‖ ^ 2)) ≤ 4 * t
        := by
    intro h
    let Δ : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))
    let ρ : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      r00 h (w.1, w.2.2.1) * r01 h (w.1, w.2.2.2) *
      r10 h (w.2.1, w.2.2.1) * r11 h (w.2.1, w.2.2.2)
    have hΔ_n : ∀ w, ‖Δ w‖ = 1 := fun w => by simp only [Δ, norm_mul, norm_star, hψ]; norm_num
    have hρ_n : ∀ w, ‖ρ w‖ = 1 := fun w => by
      simp only [ρ, norm_mul, hr00, hr01, hr10, hr11]; norm_num
    have hRa_ρ : ∀ x : Fin 6 → ↥H, RaQ ρ x = 1 := by
      intro x; dsimp only [RaQ, ρ]; simp only [star_mul']
      calc _ = (r00 h (x 0, x 4) * star (r00 h (x 0, x 4))) *
            (r01 h (x 0, x 5) * star (r01 h (x 0, x 5))) *
            (r10 h (x 1, x 4) * star (r10 h (x 1, x 4))) *
            (r11 h (x 1, x 5) * star (r11 h (x 1, x 5))) *
            (r00 h (x 2, x 4) * star (r00 h (x 2, x 4))) *
            (r01 h (x 2, x 5) * star (r01 h (x 2, x 5))) *
            (r10 h (x 3, x 4) * star (r10 h (x 3, x 4))) *
            (r11 h (x 3, x 5) * star (r11 h (x 3, x 5))) := by ring
        _ = 1 := by simp only [unit_mul_star (hr00 _ _), unit_mul_star (hr01 _ _),
            unit_mul_star (hr10 _ _), unit_mul_star (hr11 _ _), mul_one]
    have hpt : ∀ x : Fin 6 → ↥H, ‖RaQ ψ x - RaQ ψ (fun i => x i + h)‖ ^ 2 ≤
        (‖Δ (x 0, x 1, x 4, x 5) - ρ (x 0, x 1, x 4, x 5)‖ +
         ‖Δ (x 2, x 3, x 4, x 5) - ρ (x 2, x 3, x 4, x 5)‖ +
         ‖Δ (x 0, x 3, x 4, x 5) - ρ (x 0, x 3, x 4, x 5)‖ +
         ‖Δ (x 2, x 1, x 4, x 5) - ρ (x 2, x 1, x 4, x 5)‖) ^ 2 := by
      intro x
      have hmul_eq : ‖RaQ ψ x - RaQ ψ (fun i => x i + h)‖ = ‖RaQ Δ x - RaQ ρ x‖ := by
        rw [hRa_ρ x]
        have h1 : RaQ ψ x * star (RaQ ψ (fun i => x i + h)) = RaQ Δ x := by
          simp only [RaQ, Δ, star_mul', star_star]; ring
        have h2 : RaQ ψ x - RaQ ψ (fun i => x i + h) =
            (RaQ Δ x - 1) * RaQ ψ (fun i => x i + h) := by
          rw [sub_mul, one_mul, ← h1, mul_assoc, star_mul_unit (norm_RaQ hψ _), mul_one]
        rw [h2, norm_mul, norm_RaQ hψ _, mul_one]
      rw [hmul_eq]
      have h1 := norm_mul4_sub_le (Δ (x 0, x 1, x 4, x 5)) (Δ (x 2, x 3, x 4, x 5))
        (star (Δ (x 0, x 3, x 4, x 5))) (star (Δ (x 2, x 1, x 4, x 5)))
        (ρ (x 0, x 1, x 4, x 5)) (ρ (x 2, x 3, x 4, x 5))
        (star (ρ (x 0, x 3, x 4, x 5))) (star (ρ (x 2, x 1, x 4, x 5)))
        (hΔ_n _) (hΔ_n _) (by rw [norm_star]; exact hΔ_n _) (by rw [norm_star]; exact hΔ_n _)
        (hρ_n _) (hρ_n _) (by rw [norm_star]; exact hρ_n _) (by rw [norm_star]; exact hρ_n _)
      have hs1 : ‖star (Δ (x 0, x 3, x 4, x 5)) - star (ρ (x 0, x 3, x 4, x 5))‖ =
          ‖Δ (x 0, x 3, x 4, x 5) - ρ (x 0, x 3, x 4, x 5)‖ := by rw [← star_sub, norm_star]
      have hs2 : ‖star (Δ (x 2, x 1, x 4, x 5)) - star (ρ (x 2, x 1, x 4, x 5))‖ =
          ‖Δ (x 2, x 1, x 4, x 5) - ρ (x 2, x 1, x 4, x 5)‖ := by rw [← star_sub, norm_star]
      rw [hs1, hs2] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hm1 := (ravg_fin6_proj e0145 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    have hm2 := (ravg_fin6_proj e2345 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    have hm3 := (ravg_fin6_proj e0345 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    have hm4 := (ravg_fin6_proj e2145 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    exact (Real.sqrt_le_sqrt (ravg_mono hpt)).trans
      (sqrt_ravg_sum4_le ht _ _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hm1 hm2 hm3 hm4)
  have hIH_err : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - IH_a x‖ ^ 2)) ≤ 8 * t := by
    let IH_ψ : (Fin 6 → ↥H) → ℂ := fun x => avg (fun h : ↥H => RaQ ψ (fun i => x i + h))
    have hIH_a_eq : ∀ x, IH_a x = avg (fun h : ↥H => RaQ ψ' (fun i => x i + h)) := by
      intro x; dsimp only [IH_a, avg]; push_cast; rw [one_div]
    have h1 : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - IH_ψ x‖ ^ 2)) ≤ 4 * t := by
      have hle : ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - IH_ψ x‖ ^ 2) ≤ (4 * t) ^ 2 := by
        have hpt : ∀ x : Fin 6 → ↥H, ‖RaQ ψ x - IH_ψ x‖ ^ 2 ≤
            ravg (fun h : ↥H => ‖RaQ ψ x - RaQ ψ (fun i => x i + h)‖ ^ 2) := by
          intro x
          have hsub : RaQ ψ x - IH_ψ x = avg (fun h : ↥H => RaQ ψ x - RaQ ψ (fun i => x i + h))
            := by
            rw [avg_sub, avg_const]
          rw [hsub]; exact norm_avg_sq_le _
        refine (ravg_mono hpt).trans ?_
        rw [ravg_comm, ← ravg_const (α := ↥H) ((4 * t) ^ 2)]
        refine ravg_mono fun h => ?_
        have hh := hRa_shift h
        have hnn : 0 ≤ ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - RaQ ψ (fun i => x i + h)‖ ^ 2) :=
          ravg_nonneg fun _ => sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun x : Fin 6 → ↥H =>
          ‖RaQ ψ x - RaQ ψ (fun i => x i + h)‖ ^ 2))]) hh
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    have h2 : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖IH_ψ x - IH_a x‖ ^ 2)) ≤ 4 * t := by
      have hle : ravg (fun x : Fin 6 → ↥H => ‖IH_ψ x - IH_a x‖ ^ 2) ≤ (4 * t) ^ 2 := by
        have hpt : ∀ x : Fin 6 → ↥H, ‖IH_ψ x - IH_a x‖ ^ 2 ≤
            ravg (fun h : ↥H => ‖RaQ ψ (fun i => x i + h) - RaQ ψ' (fun i => x i + h)‖ ^ 2) := by
          intro x; rw [hIH_a_eq x]; dsimp only [IH_ψ]; rw [← avg_sub]; exact norm_avg_sq_le _
        refine (ravg_mono hpt).trans ?_
        rw [ravg_comm]
        have hsh : ∀ h : ↥H, ravg (fun x : Fin 6 → ↥H =>
            ‖RaQ ψ (fun i => x i + h) - RaQ ψ' (fun i => x i + h)‖ ^ 2) =
            ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - RaQ ψ' x‖ ^ 2) :=
          fun h => ravg_add_right (fun _ => h) (fun x => ‖RaQ ψ x - RaQ ψ' x‖ ^ 2)
        simp_rw [hsh, ravg_const]
        have hnn : 0 ≤ ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - RaQ ψ' x‖ ^ 2) :=
          ravg_nonneg fun _ => sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun x : Fin 6 → ↥H =>
          ‖RaQ ψ x - RaQ ψ' x‖ ^ 2))]) hRa_diff
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    exact (sqrt_ravg_norm_sub_le (RaQ ψ) IH_ψ IH_a).trans (by linarith)
  have hP1_l2 : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖IH_a x - avgH1 x‖ ^ 2)) ≤ t := by
    have h2 : ravg (fun x : Fin 6 → ↥H => ‖IH_a x - avgH1 x‖ ^ 2) =
        (1 / (Fintype.card ↥H : ℝ) ^ 6) * ∑ x : Fin 6 → ↥H, ‖IH_a x - avgH1 x‖ ^ 2 := by
      unfold ravg; simp [Fintype.card_fin, one_div]
    exact Real.sqrt_le_iff.mpr ⟨ht.le, h2.symm ▸ hP1_err⟩
  have havg1_l2 : ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - avgH1 x‖ ^ 2) ≤ (9 * t) ^ 2 := by
    have htri : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - avgH1 x‖ ^ 2)) ≤ 9 * t :=
      (sqrt_ravg_norm_sub_le (RaQ ψ) IH_a avgH1).trans (by linarith only [hIH_err, hP1_l2])
    have hnn : 0 ≤ ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - avgH1 x‖ ^ 2) :=
      ravg_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  refine ⟨H1, hH1, Θa, hH1_card, fun x => norm_normalizePhase _, hΘa_inv, ?_⟩
  have hpt : ∀ x : Fin 6 → ↥H, ‖RaQ ψ x - Θa x‖ ^ 2 ≤ 4 * ‖RaQ ψ x - avgH1 x‖ ^ 2 := by
    intro x
    have h1 := norm_sub_normalizePhase_le (w := RaQ ψ x) (z := avgH1 x) (norm_RaQ hψ x)
    nlinarith [norm_nonneg (RaQ ψ x - Θa x), norm_nonneg (RaQ ψ x - avgH1 x)]
  calc ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - Θa x‖ ^ 2)
      ≤ 4 * ravg (fun x : Fin 6 → ↥H => ‖RaQ ψ x - avgH1 x‖ ^ 2) := by
        rw [← ravg_const_mul]; exact ravg_mono hpt
    _ ≤ 4 * (9 * t) ^ 2 := by linarith
    _ = (18 * t) ^ 2 := by ring

/-- Approximate `RbQ ψ` by an `H2`-invariant phase `Θb` via `parseval_coset_approx`. -/
lemma sec64_Rb_approx {p n S : ℕ} [Fact p.Prime]
    {H : Submodule (ZMod p) (Fin n → ZMod p)} {t : ℝ} (ht : 0 < t)
    (Pa0 Pa1 Pb0 Pb1 : ↥H → Fin S)
    (ψ ψ' : ↥H × ↥H × ↥H × ↥H → ℂ)
    (hψ : ∀ w, ‖ψ w‖ = 1) (hψ' : ∀ w, ‖ψ' w‖ = 1)
    (hψ'_meas : ∀ w₁ w₂ : ↥H × ↥H × ↥H × ↥H,
      Pa0 w₁.1 = Pa0 w₂.1 → Pa1 w₁.2.1 = Pa1 w₂.2.1 →
      Pb0 w₁.2.2.1 = Pb0 w₂.2.2.1 → Pb1 w₁.2.2.2 = Pb1 w₂.2.2.2 →
      ψ' w₁ = ψ' w₂)
    (hψ_ψ' : ravg (fun w => ‖ψ w - ψ' w‖ ^ 2) ≤ t ^ 2)
    (r00 r01 r10 r11 : ↥H → ↥H × ↥H → ℂ)
    (hr00 : ∀ h z, ‖r00 h z‖ = 1) (hr01 : ∀ h z, ‖r01 h z‖ = 1)
    (hr10 : ∀ h z, ‖r10 h z‖ = 1) (hr11 : ∀ h z, ‖r11 h z‖ = 1)
    (hΔψ : ∀ h : ↥H, ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
        r00 h (w.1, w.2.2.1) * r01 h (w.1, w.2.2.2) *
        r10 h (w.2.1, w.2.2.1) * r11 h (w.2.1, w.2.2.2)‖ ^ 2) ≤ t ^ 2) :
    ∃ (H2 : Submodule (ZMod p) (Fin n → ZMod p)) (hH2 : H2 ≤ H)
      (Θb : (Fin 6 → ↥H) → ℂ),
      Fintype.card ↥H ≤ Fintype.card ↥H2 * p ^ (6 * Nat.floor (6 * (S : ℝ) / t ^ 2)) ∧
      (∀ x, ‖Θb x‖ = 1) ∧
      (∀ (x : Fin 6 → ↥H) (u : Fin 6 → ↥H2),
        Θb (fun i => x i + ⟨(u i).1, hH2 (u i).2⟩) = Θb x) ∧
      ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - Θb x‖ ^ 2) ≤ (18 * t) ^ 2 := by
  have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
  let e0123 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 0, x 1, x 2, x 3), (x 4, x 5))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![a, b, c, d, e, f]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let e0145 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 0, x 1, x 4, x 5), (x 2, x 3))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![a, b, e, f, c, d]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let e0125 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 0, x 1, x 2, x 5), (x 3, x 4))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![a, b, c, e, f, d]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let e0143 : (Fin 6 → ↥H) ≃ (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) :=
    { toFun := fun x => ((x 0, x 1, x 4, x 3), (x 2, x 5))
      invFun := fun ⟨⟨a, b, c, d⟩, ⟨e, f⟩⟩ => ![a, b, e, d, c, f]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let Pb6 : Fin 6 → ↥H → Fin S := ![Pa0, Pa1, Pb0, Pb1, Pb0, Pb1]
  obtain ⟨H2, hH2, hH2_card, hP2⟩ :=
    parseval_coset_approx (H := H) (k := 6) (K := S) (by omega) Pb6 ht
  have hF_bd : ∀ x : Fin 6 → ↥H, ‖RbQ ψ' x‖ ≤ 1 := fun x => (norm_RbQ hψ' x).le
  have hF_meas : ∀ x y : Fin 6 → ↥H, (∀ i, Pb6 i (x i) = Pb6 i (y i)) → RbQ ψ' x = RbQ ψ' y := by
    intro x y hxy; dsimp only [RbQ]
    rw [hψ'_meas (x 0, x 1, x 2, x 3) (y 0, y 1, y 2, y 3) (hxy 0) (hxy 1) (hxy 2) (hxy 3),
      hψ'_meas (x 0, x 1, x 4, x 5) (y 0, y 1, y 4, y 5) (hxy 0) (hxy 1) (hxy 4) (hxy 5),
      hψ'_meas (x 0, x 1, x 2, x 5) (y 0, y 1, y 2, y 5) (hxy 0) (hxy 1) (hxy 2) (hxy 5),
      hψ'_meas (x 0, x 1, x 4, x 3) (y 0, y 1, y 4, y 3) (hxy 0) (hxy 1) (hxy 4) (hxy 3)]
  have hP2_err := hP2 (RbQ ψ') hF_bd hF_meas
  dsimp only at hP2_err
  let IH_b : (Fin 6 → ↥H) → ℂ := fun x =>
    ((1 / (Fintype.card ↥H : ℝ) : ℝ) : ℂ) * ∑ h : ↥H, RbQ ψ' (fun i => x i + h)
  let avgH2 : (Fin 6 → ↥H) → ℂ := fun x =>
    ((1 / ((Fintype.card ↥H2 : ℝ) ^ 6) : ℝ) : ℂ) *
      ∑ h : Fin 6 → ↥H2, IH_b (fun i => x i + ⟨(h i).1, hH2 (h i).2⟩)
  let Θb : (Fin 6 → ↥H) → ℂ := fun x => normalizePhase (avgH2 x)
  have hΘb_inv : ∀ (x : Fin 6 → ↥H) (u : Fin 6 → ↥H2),
      Θb (fun i => x i + ⟨(u i).1, hH2 (u i).2⟩) = Θb x := by
    intro x u; dsimp only [Θb, avgH2]; congr 2; exact sum_shift_inv hH2 IH_b x u
  have hRb_diff : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - RbQ ψ' x‖ ^ 2)) ≤ 4 * t := by
    have hpt : ∀ x : Fin 6 → ↥H, ‖RbQ ψ x - RbQ ψ' x‖ ^ 2 ≤
        (‖ψ (x 0, x 1, x 2, x 3) - ψ' (x 0, x 1, x 2, x 3)‖ +
         ‖ψ (x 0, x 1, x 4, x 5) - ψ' (x 0, x 1, x 4, x 5)‖ +
         ‖ψ (x 0, x 1, x 2, x 5) - ψ' (x 0, x 1, x 2, x 5)‖ +
         ‖ψ (x 0, x 1, x 4, x 3) - ψ' (x 0, x 1, x 4, x 3)‖) ^ 2 := by
      intro x
      have h1 := norm_mul4_sub_le (ψ (x 0, x 1, x 2, x 3)) (ψ (x 0, x 1, x 4, x 5))
        (star (ψ (x 0, x 1, x 2, x 5))) (star (ψ (x 0, x 1, x 4, x 3)))
        (ψ' (x 0, x 1, x 2, x 3)) (ψ' (x 0, x 1, x 4, x 5))
        (star (ψ' (x 0, x 1, x 2, x 5))) (star (ψ' (x 0, x 1, x 4, x 3)))
        (hψ _) (hψ _) (by rw [norm_star]; exact hψ _) (by rw [norm_star]; exact hψ _)
        (hψ' _) (hψ' _) (by rw [norm_star]; exact hψ' _) (by rw [norm_star]; exact hψ' _)
      have hs1 : ‖star (ψ (x 0, x 1, x 2, x 5)) - star (ψ' (x 0, x 1, x 2, x 5))‖ =
          ‖ψ (x 0, x 1, x 2, x 5) - ψ' (x 0, x 1, x 2, x 5)‖ := by rw [← star_sub, norm_star]
      have hs2 : ‖star (ψ (x 0, x 1, x 4, x 3)) - star (ψ' (x 0, x 1, x 4, x 3))‖ =
          ‖ψ (x 0, x 1, x 4, x 3) - ψ' (x 0, x 1, x 4, x 3)‖ := by rw [← star_sub, norm_star]
      rw [hs1, hs2] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hm1 := (ravg_fin6_proj e0123 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    have hm2 := (ravg_fin6_proj e0145 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    have hm3 := (ravg_fin6_proj e0125 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    have hm4 := (ravg_fin6_proj e0143 (fun w => ‖ψ w - ψ' w‖ ^ 2)).trans_le hψ_ψ'
    exact (Real.sqrt_le_sqrt (ravg_mono hpt)).trans
      (sqrt_ravg_sum4_le ht _ _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hm1 hm2 hm3 hm4)
  have hRb_shift : ∀ h : ↥H,
      Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - RbQ ψ (fun i => x i + h)‖ ^ 2)) ≤ 4 * t
        := by
    intro h
    let Δ : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))
    let ρ : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      r00 h (w.1, w.2.2.1) * r01 h (w.1, w.2.2.2) *
      r10 h (w.2.1, w.2.2.1) * r11 h (w.2.1, w.2.2.2)
    have hΔ_n : ∀ w, ‖Δ w‖ = 1 := fun w => by simp only [Δ, norm_mul, norm_star, hψ]; norm_num
    have hρ_n : ∀ w, ‖ρ w‖ = 1 := fun w => by
      simp only [ρ, norm_mul, hr00, hr01, hr10, hr11]; norm_num
    have hRb_ρ : ∀ x : Fin 6 → ↥H, RbQ ρ x = 1 := by
      intro x; dsimp only [RbQ, ρ]; simp only [star_mul']
      calc _ = (r00 h (x 0, x 2) * star (r00 h (x 0, x 2))) *
            (r01 h (x 0, x 3) * star (r01 h (x 0, x 3))) *
            (r10 h (x 1, x 2) * star (r10 h (x 1, x 2))) *
            (r11 h (x 1, x 3) * star (r11 h (x 1, x 3))) *
            (r00 h (x 0, x 4) * star (r00 h (x 0, x 4))) *
            (r01 h (x 0, x 5) * star (r01 h (x 0, x 5))) *
            (r10 h (x 1, x 4) * star (r10 h (x 1, x 4))) *
            (r11 h (x 1, x 5) * star (r11 h (x 1, x 5))) := by ring
        _ = 1 := by simp only [unit_mul_star (hr00 _ _), unit_mul_star (hr01 _ _),
            unit_mul_star (hr10 _ _), unit_mul_star (hr11 _ _), mul_one]
    have hpt : ∀ x : Fin 6 → ↥H, ‖RbQ ψ x - RbQ ψ (fun i => x i + h)‖ ^ 2 ≤
        (‖Δ (x 0, x 1, x 2, x 3) - ρ (x 0, x 1, x 2, x 3)‖ +
         ‖Δ (x 0, x 1, x 4, x 5) - ρ (x 0, x 1, x 4, x 5)‖ +
         ‖Δ (x 0, x 1, x 2, x 5) - ρ (x 0, x 1, x 2, x 5)‖ +
         ‖Δ (x 0, x 1, x 4, x 3) - ρ (x 0, x 1, x 4, x 3)‖) ^ 2 := by
      intro x
      have hmul_eq : ‖RbQ ψ x - RbQ ψ (fun i => x i + h)‖ = ‖RbQ Δ x - RbQ ρ x‖ := by
        rw [hRb_ρ x]
        have h1 : RbQ ψ x * star (RbQ ψ (fun i => x i + h)) = RbQ Δ x := by
          simp only [RbQ, Δ, star_mul', star_star]; ring
        have h2 : RbQ ψ x - RbQ ψ (fun i => x i + h) =
            (RbQ Δ x - 1) * RbQ ψ (fun i => x i + h) := by
          rw [sub_mul, one_mul, ← h1, mul_assoc, star_mul_unit (norm_RbQ hψ _), mul_one]
        rw [h2, norm_mul, norm_RbQ hψ _, mul_one]
      rw [hmul_eq]
      have h1 := norm_mul4_sub_le (Δ (x 0, x 1, x 2, x 3)) (Δ (x 0, x 1, x 4, x 5))
        (star (Δ (x 0, x 1, x 2, x 5))) (star (Δ (x 0, x 1, x 4, x 3)))
        (ρ (x 0, x 1, x 2, x 3)) (ρ (x 0, x 1, x 4, x 5))
        (star (ρ (x 0, x 1, x 2, x 5))) (star (ρ (x 0, x 1, x 4, x 3)))
        (hΔ_n _) (hΔ_n _) (by rw [norm_star]; exact hΔ_n _) (by rw [norm_star]; exact hΔ_n _)
        (hρ_n _) (hρ_n _) (by rw [norm_star]; exact hρ_n _) (by rw [norm_star]; exact hρ_n _)
      have hs1 : ‖star (Δ (x 0, x 1, x 2, x 5)) - star (ρ (x 0, x 1, x 2, x 5))‖ =
          ‖Δ (x 0, x 1, x 2, x 5) - ρ (x 0, x 1, x 2, x 5)‖ := by rw [← star_sub, norm_star]
      have hs2 : ‖star (Δ (x 0, x 1, x 4, x 3)) - star (ρ (x 0, x 1, x 4, x 3))‖ =
          ‖Δ (x 0, x 1, x 4, x 3) - ρ (x 0, x 1, x 4, x 3)‖ := by rw [← star_sub, norm_star]
      rw [hs1, hs2] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hm1 := (ravg_fin6_proj e0123 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    have hm2 := (ravg_fin6_proj e0145 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    have hm3 := (ravg_fin6_proj e0125 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    have hm4 := (ravg_fin6_proj e0143 (fun w => ‖Δ w - ρ w‖ ^ 2)).trans_le (hΔψ h)
    exact (Real.sqrt_le_sqrt (ravg_mono hpt)).trans
      (sqrt_ravg_sum4_le ht _ _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hm1 hm2 hm3 hm4)
  have hIH_err : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - IH_b x‖ ^ 2)) ≤ 8 * t := by
    let IH_ψ : (Fin 6 → ↥H) → ℂ := fun x => avg (fun h : ↥H => RbQ ψ (fun i => x i + h))
    have hIH_b_eq : ∀ x, IH_b x = avg (fun h : ↥H => RbQ ψ' (fun i => x i + h)) := by
      intro x; dsimp only [IH_b, avg]; push_cast; rw [one_div]
    have h1 : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - IH_ψ x‖ ^ 2)) ≤ 4 * t := by
      have hle : ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - IH_ψ x‖ ^ 2) ≤ (4 * t) ^ 2 := by
        have hpt : ∀ x : Fin 6 → ↥H, ‖RbQ ψ x - IH_ψ x‖ ^ 2 ≤
            ravg (fun h : ↥H => ‖RbQ ψ x - RbQ ψ (fun i => x i + h)‖ ^ 2) := by
          intro x
          have hsub : RbQ ψ x - IH_ψ x = avg (fun h : ↥H => RbQ ψ x - RbQ ψ (fun i => x i + h))
            := by
            rw [avg_sub, avg_const]
          rw [hsub]; exact norm_avg_sq_le _
        refine (ravg_mono hpt).trans ?_
        rw [ravg_comm, ← ravg_const (α := ↥H) ((4 * t) ^ 2)]
        refine ravg_mono fun h => ?_
        have hh := hRb_shift h
        have hnn : 0 ≤ ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - RbQ ψ (fun i => x i + h)‖ ^ 2) :=
          ravg_nonneg fun _ => sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun x : Fin 6 → ↥H =>
          ‖RbQ ψ x - RbQ ψ (fun i => x i + h)‖ ^ 2))]) hh
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    have h2 : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖IH_ψ x - IH_b x‖ ^ 2)) ≤ 4 * t := by
      have hle : ravg (fun x : Fin 6 → ↥H => ‖IH_ψ x - IH_b x‖ ^ 2) ≤ (4 * t) ^ 2 := by
        have hpt : ∀ x : Fin 6 → ↥H, ‖IH_ψ x - IH_b x‖ ^ 2 ≤
            ravg (fun h : ↥H => ‖RbQ ψ (fun i => x i + h) - RbQ ψ' (fun i => x i + h)‖ ^ 2) := by
          intro x; rw [hIH_b_eq x]; dsimp only [IH_ψ]; rw [← avg_sub]; exact norm_avg_sq_le _
        refine (ravg_mono hpt).trans ?_
        rw [ravg_comm]
        have hsh : ∀ h : ↥H, ravg (fun x : Fin 6 → ↥H =>
            ‖RbQ ψ (fun i => x i + h) - RbQ ψ' (fun i => x i + h)‖ ^ 2) =
            ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - RbQ ψ' x‖ ^ 2) :=
          fun h => ravg_add_right (fun _ => h) (fun x => ‖RbQ ψ x - RbQ ψ' x‖ ^ 2)
        simp_rw [hsh, ravg_const]
        have hnn : 0 ≤ ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - RbQ ψ' x‖ ^ 2) :=
          ravg_nonneg fun _ => sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun x : Fin 6 → ↥H =>
          ‖RbQ ψ x - RbQ ψ' x‖ ^ 2))]) hRb_diff
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    exact (sqrt_ravg_norm_sub_le (RbQ ψ) IH_ψ IH_b).trans (by linarith)
  have hP2_l2 : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖IH_b x - avgH2 x‖ ^ 2)) ≤ t := by
    have h2 : ravg (fun x : Fin 6 → ↥H => ‖IH_b x - avgH2 x‖ ^ 2) =
        (1 / (Fintype.card ↥H : ℝ) ^ 6) * ∑ x : Fin 6 → ↥H, ‖IH_b x - avgH2 x‖ ^ 2 := by
      unfold ravg; simp [Fintype.card_fin, one_div]
    exact Real.sqrt_le_iff.mpr ⟨ht.le, h2.symm ▸ hP2_err⟩
  have havg2_l2 : ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - avgH2 x‖ ^ 2) ≤ (9 * t) ^ 2 := by
    have htri : Real.sqrt (ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - avgH2 x‖ ^ 2)) ≤ 9 * t :=
      (sqrt_ravg_norm_sub_le (RbQ ψ) IH_b avgH2).trans (by linarith only [hIH_err, hP2_l2])
    have hnn : 0 ≤ ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - avgH2 x‖ ^ 2) :=
      ravg_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  refine ⟨H2, hH2, Θb, hH2_card, fun x => norm_normalizePhase _, hΘb_inv, ?_⟩
  have hpt : ∀ x : Fin 6 → ↥H, ‖RbQ ψ x - Θb x‖ ^ 2 ≤ 4 * ‖RbQ ψ x - avgH2 x‖ ^ 2 := by
    intro x
    have h1 := norm_sub_normalizePhase_le (w := RbQ ψ x) (z := avgH2 x) (norm_RbQ hψ x)
    nlinarith [norm_nonneg (RbQ ψ x - Θb x), norm_nonneg (RbQ ψ x - avgH2 x)]
  calc ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - Θb x‖ ^ 2)
      ≤ 4 * ravg (fun x : Fin 6 → ↥H => ‖RbQ ψ x - avgH2 x‖ ^ 2) := by
        rw [← ravg_const_mul]; exact ravg_mono hpt
    _ ≤ 4 * (9 * t) ^ 2 := by linarith
    _ = (18 * t) ^ 2 := by ring

/-- Paper Section 6.4: factor a phase `ψ` on `H⁴` into an `H'`-invariant phase `Θ*` times four
edge phases `d00, d01, d10, d11`, with `d00` well-approximated by an `S`-step phase `d00t`. -/
lemma factor_phase_on_cosets {p n S : ℕ} [Fact p.Prime]
    {H : Submodule (ZMod p) (Fin n → ZMod p)} {t : ℝ} (ht : 0 < t)
    (Pa0 Pa1 Pb0 Pb1 : ↥H → Fin S)
    (ψ ψ' : ↥H × ↥H × ↥H × ↥H → ℂ)
    (hψ : ∀ w, ‖ψ w‖ = 1) (hψ' : ∀ w, ‖ψ' w‖ = 1)
    (hψ'_meas : ∀ w₁ w₂ : ↥H × ↥H × ↥H × ↥H,
      Pa0 w₁.1 = Pa0 w₂.1 → Pa1 w₁.2.1 = Pa1 w₂.2.1 →
      Pb0 w₁.2.2.1 = Pb0 w₂.2.2.1 → Pb1 w₁.2.2.2 = Pb1 w₂.2.2.2 →
      ψ' w₁ = ψ' w₂)
    (hψ_ψ' : ravg (fun w => ‖ψ w - ψ' w‖ ^ 2) ≤ t ^ 2)
    (r00 r01 r10 r11 : ↥H → ↥H × ↥H → ℂ)
    (hr00 : ∀ h z, ‖r00 h z‖ = 1) (hr01 : ∀ h z, ‖r01 h z‖ = 1)
    (hr10 : ∀ h z, ‖r10 h z‖ = 1) (hr11 : ∀ h z, ‖r11 h z‖ = 1)
    (hΔψ : ∀ h : ↥H, ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
        r00 h (w.1, w.2.2.1) * r01 h (w.1, w.2.2.2) *
        r10 h (w.2.1, w.2.2.1) * r11 h (w.2.1, w.2.2.2)‖ ^ 2) ≤ t ^ 2) :
    ∃ (H' : Submodule (ZMod p) (Fin n → ZMod p)) (hH' : H' ≤ H)
      (Θs : ↥H × ↥H × ↥H × ↥H → ℂ)
      (d00 d01 d10 d11 d00t : ↥H × ↥H → ℂ),
      Fintype.card ↥H ≤ Fintype.card ↥H' * p ^ (12 * Nat.floor (6 * (S : ℝ) / t ^ 2)) ∧
      (∀ w, ‖Θs w‖ = 1) ∧
      (∀ (w : ↥H × ↥H × ↥H × ↥H) (h : ↥H'),
        let hH : ↥H := ⟨h.1, hH' h.2⟩
        Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) = Θs w) ∧
      (∀ z, ‖d00 z‖ = 1) ∧ (∀ z, ‖d01 z‖ = 1) ∧
      (∀ z, ‖d10 z‖ = 1) ∧ (∀ z, ‖d11 z‖ = 1) ∧ (∀ z, ‖d00t z‖ = 1) ∧
      (∀ z₁ z₂ : ↥H × ↥H, Pa0 z₁.1 = Pa0 z₂.1 → Pb0 z₁.2 = Pb0 z₂.2 → d00t z₁ = d00t z₂) ∧
      ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
        ‖ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
          d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ ^ 2) ≤ (200 * t) ^ 2 ∧
      ravg (fun z : ↥H × ↥H => ‖d00 z - d00t z‖ ^ 2) ≤ (50 * t) ^ 2 := by
  have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
  obtain ⟨H1, hH1, Θa, hH1_card, hΘa_n, hΘa_inv, hΘa_err⟩ :=
    sec64_Ra_approx ht Pa0 Pa1 Pb0 Pb1 ψ ψ' hψ hψ' hψ'_meas hψ_ψ'
      r00 r01 r10 r11 hr00 hr01 hr10 hr11 hΔψ
  obtain ⟨H2, hH2, Θb, hH2_card, hΘb_n, hΘb_inv, hΘb_err⟩ :=
    sec64_Rb_approx ht Pa0 Pa1 Pb0 Pb1 ψ ψ' hψ hψ' hψ'_meas hψ_ψ'
      r00 r01 r10 r11 hr00 hr01 hr10 hr11 hΔψ
  let H' : Submodule (ZMod p) (Fin n → ZMod p) := H1 ⊓ H2
  have hH' : H' ≤ H := inf_le_left.trans hH1
  have hH'_card : Fintype.card ↥H ≤ Fintype.card ↥H' * p ^ (12 * Nat.floor (6 * (S : ℝ) / t ^ 2))
    := by
    have := card_inf_submodule_bound hH1 hH2 hH1_card hH2_card
    have h12 : 2 * (6 * Nat.floor (6 * (S : ℝ) / t ^ 2)) = 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
      := by
      ring
    rwa [h12] at this
  let E_fix : ↥H × ↥H × ↥H × ↥H → ℝ := fun q =>
    ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RaQ ψ ![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2] -
        Θa ![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2]‖ ^ 2) +
    ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
        Θb ![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2) +
    ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
        Θb ![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2) +
    ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
        Θb ![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2) +
    ravg (fun z : ↥H × ↥H => ‖ψ (z.1, q.2.1, z.2, q.2.2.2) - ψ' (z.1, q.2.1, z.2, q.2.2.2)‖ ^ 2)
  have hE_avg : ravg E_fix ≤ (50 * t) ^ 2 := by
    let _ : Fintype (↥H × ↥H × ↥H × ↥H) := inferInstance
    have hT1 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
        ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          ‖RaQ ψ ![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2] -
            Θa ![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2]‖ ^ 2)) ≤ (18 * t) ^ 2 := by
      let e1 : ((↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H)) ≃ ((Fin 6 → ↥H) × (↥H × ↥H)) :=
        { toFun := fun ⟨q, w⟩ => (![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2], (q.2.2.1, q.2.2.2))
          invFun := fun ⟨x, u, v⟩ => ((x 2, x 3, u, v), (x 0, x 1, x 4, x 5))
          left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨x, _, _⟩ => Prod.ext (by funext i; fin_cases i <;> rfl) rfl }
      have h1 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
          ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
            ‖RaQ ψ ![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2] -
              Θa ![w.1, w.2.1, q.1, q.2.1, w.2.2.1, w.2.2.2]‖ ^ 2)) =
          ravg (fun p : (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H) =>
            ‖RaQ ψ (e1 p).1 - Θa (e1 p).1‖ ^ 2) :=
        (ravg_prod (fun p => ‖RaQ ψ (e1 p).1 - Θa (e1 p).1‖ ^ 2)).symm
      rw [h1, ravg_equiv e1 (fun p => ‖RaQ ψ p.1 - Θa p.1‖ ^ 2), ravg_prod]
      simp_rw [ravg_const]; exact hΘa_err
    have hT2 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
        ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          ‖RbQ ψ ![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
            Θb ![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2)) ≤ (18 * t) ^ 2 := by
      let e2 : ((↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H)) ≃ ((Fin 6 → ↥H) × (↥H × ↥H)) :=
        { toFun := fun ⟨q, w⟩ => (![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2], (q.1, w.2.1))
          invFun := fun ⟨x, u, v⟩ => ((u, x 1, x 4, x 5), (x 0, v, x 2, x 3))
          left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨x, _, _⟩ => Prod.ext (by funext i; fin_cases i <;> rfl) rfl }
      have h1 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
          ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
            ‖RbQ ψ ![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
              Θb ![w.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2)) =
          ravg (fun p : (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H) =>
            ‖RbQ ψ (e2 p).1 - Θb (e2 p).1‖ ^ 2) :=
        (ravg_prod (fun p => ‖RbQ ψ (e2 p).1 - Θb (e2 p).1‖ ^ 2)).symm
      rw [h1, ravg_equiv e2 (fun p => ‖RbQ ψ p.1 - Θb p.1‖ ^ 2), ravg_prod]
      simp_rw [ravg_const]; exact hΘb_err
    have hT3 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
        ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          ‖RbQ ψ ![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
            Θb ![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2)) ≤ (18 * t) ^ 2 := by
      let e3 : ((↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H)) ≃ ((Fin 6 → ↥H) × (↥H × ↥H)) :=
        { toFun := fun ⟨q, w⟩ => (![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2], (q.2.1, w.1))
          invFun := fun ⟨x, u, v⟩ => ((x 0, u, x 4, x 5), (v, x 1, x 2, x 3))
          left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨x, _, _⟩ => Prod.ext (by funext i; fin_cases i <;> rfl) rfl }
      have h1 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
          ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
            ‖RbQ ψ ![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
              Θb ![q.1, w.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2)) =
          ravg (fun p : (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H) =>
            ‖RbQ ψ (e3 p).1 - Θb (e3 p).1‖ ^ 2) :=
        (ravg_prod (fun p => ‖RbQ ψ (e3 p).1 - Θb (e3 p).1‖ ^ 2)).symm
      rw [h1, ravg_equiv e3 (fun p => ‖RbQ ψ p.1 - Θb p.1‖ ^ 2), ravg_prod]
      simp_rw [ravg_const]; exact hΘb_err
    have hT4 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
        ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
          ‖RbQ ψ ![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
            Θb ![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2)) ≤ (18 * t) ^ 2 := by
      let e4 : ((↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H)) ≃ ((Fin 6 → ↥H) × (↥H × ↥H)) :=
        { toFun := fun ⟨q, w⟩ => (![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2], (w.1, w.2.1))
          invFun := fun ⟨x, u, v⟩ => ((x 0, x 1, x 4, x 5), (u, v, x 2, x 3))
          left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨x, _, _⟩ => Prod.ext (by funext i; fin_cases i <;> rfl) rfl }
      have h1 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
          ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
            ‖RbQ ψ ![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2] -
              Θb ![q.1, q.2.1, w.2.2.1, w.2.2.2, q.2.2.1, q.2.2.2]‖ ^ 2)) =
          ravg (fun p : (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H × ↥H × ↥H) =>
            ‖RbQ ψ (e4 p).1 - Θb (e4 p).1‖ ^ 2) :=
        (ravg_prod (fun p => ‖RbQ ψ (e4 p).1 - Θb (e4 p).1‖ ^ 2)).symm
      rw [h1, ravg_equiv e4 (fun p => ‖RbQ ψ p.1 - Θb p.1‖ ^ 2), ravg_prod]
      simp_rw [ravg_const]; exact hΘb_err
    have hT5 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
        ravg (fun z : ↥H × ↥H =>
          ‖ψ (z.1, q.2.1, z.2, q.2.2.2) - ψ' (z.1, q.2.1, z.2, q.2.2.2)‖ ^ 2)) ≤ t ^ 2 := by
      let e5 : ((↥H × ↥H × ↥H × ↥H) × (↥H × ↥H)) ≃ ((↥H × ↥H × ↥H × ↥H) × (↥H × ↥H)) :=
        { toFun := fun ⟨q, z⟩ => ((z.1, q.2.1, z.2, q.2.2.2), (q.1, q.2.2.1))
          invFun := fun ⟨w, u, v⟩ => ((u, w.2.1, v, w.2.2.2), (w.1, w.2.2.1))
          left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
      have h1 : ravg (fun q : ↥H × ↥H × ↥H × ↥H =>
          ravg (fun z : ↥H × ↥H =>
            ‖ψ (z.1, q.2.1, z.2, q.2.2.2) - ψ' (z.1, q.2.1, z.2, q.2.2.2)‖ ^ 2)) =
          ravg (fun p : (↥H × ↥H × ↥H × ↥H) × (↥H × ↥H) =>
            ‖ψ (e5 p).1 - ψ' (e5 p).1‖ ^ 2) :=
        (ravg_prod (fun p => ‖ψ (e5 p).1 - ψ' (e5 p).1‖ ^ 2)).symm
      rw [h1, ravg_equiv e5 (fun p => ‖ψ p.1 - ψ' p.1‖ ^ 2), ravg_prod]
      simp_rw [ravg_const]; exact hψ_ψ'
    dsimp only [E_fix]
    rw [ravg_add, ravg_add, ravg_add, ravg_add]
    nlinarith only [hT1, hT2, hT3, hT4, hT5, sq_nonneg t]
  obtain ⟨⟨a0', a1', b0', b1'⟩, hq_le⟩ := exists_of_ravg_le hE_avg
  have hnn1 : 0 ≤ ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] -
        Θa ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2]‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  have hnn2 : 0 ≤ ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] -
        Θb ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1']‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  have hnn3 : 0 ≤ ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] -
        Θb ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1']‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  have hnn4 : 0 ≤ ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'] -
        Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  have hnn5 : 0 ≤ ravg (fun z : ↥H × ↥H =>
      ‖ψ (z.1, a1', z.2, b1') - ψ' (z.1, a1', z.2, b1')‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  dsimp only [E_fix] at hq_le
  have he1 : ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] -
        Θa ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2]‖ ^ 2) ≤ (50 * t) ^ 2 := by
    linarith only [hq_le, hnn2, hnn3, hnn4, hnn5]
  have he2 : ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] -
        Θb ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1']‖ ^ 2) ≤ (50 * t) ^ 2 := by
    linarith only [hq_le, hnn1, hnn3, hnn4, hnn5]
  have he3 : ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] -
        Θb ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1']‖ ^ 2) ≤ (50 * t) ^ 2 := by
    linarith only [hq_le, hnn1, hnn2, hnn4, hnn5]
  have he4 : ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'] -
        Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']‖ ^ 2) ≤ (50 * t) ^ 2 := by
    linarith only [hq_le, hnn1, hnn2, hnn3, hnn5]
  have he5 : ravg (fun z : ↥H × ↥H =>
      ‖ψ (z.1, a1', z.2, b1') - ψ' (z.1, a1', z.2, b1')‖ ^ 2) ≤ (50 * t) ^ 2 := by
    linarith only [hq_le, hnn1, hnn2, hnn3, hnn4]
  let Θs : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
    Θa ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] *
    Θb ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] *
    Θb ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] *
    star (Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'])
  let d00 : ↥H × ↥H → ℂ := fun z => ψ (z.1, a1', z.2, b1')
  let d01 : ↥H × ↥H → ℂ := fun z => ψ (z.1, a1', b0', z.2) * star (ψ (z.1, a1', b0', b1'))
  let d10 : ↥H × ↥H → ℂ := fun z => ψ (a0', z.1, z.2, b1') * star (ψ (a0', a1', z.2, b1'))
  let d11 : ↥H × ↥H → ℂ := fun z =>
    ψ (a0', z.1, b0', z.2) * ψ (a0', a1', b0', b1') *
    star (ψ (a0', z.1, b0', b1')) * star (ψ (a0', a1', b0', z.2))
  let d00t : ↥H × ↥H → ℂ := fun z => ψ' (z.1, a1', z.2, b1')
  have hΘs_inv : ∀ (w : ↥H × ↥H × ↥H × ↥H) (h : ↥H'),
      let hH : ↥H := ⟨h.1, hH' h.2⟩
      Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) = Θs w := by
    intro w h hH
    let u1 : ↥H1 := ⟨h.1, (Submodule.mem_inf.mp h.2).1⟩
    let u2 : ↥H2 := ⟨h.1, (Submodule.mem_inf.mp h.2).2⟩
    have ha : Θa ![w.1 + hH, w.2.1 + hH, a0', a1', w.2.2.1 + hH, w.2.2.2 + hH] =
        Θa ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] := by
      have := hΘa_inv ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] ![u1, u1, 0, 0, u1, u1]
      convert this using 2; funext i; fin_cases i <;> exact Subtype.ext (by simp [hH, u1])
    have hb1 : Θb ![w.1 + hH, a1', w.2.2.1 + hH, w.2.2.2 + hH, b0', b1'] =
        Θb ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] := by
      have := hΘb_inv ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] ![u2, 0, u2, u2, 0, 0]
      convert this using 2; funext i; fin_cases i <;> exact Subtype.ext (by simp [hH, u2])
    have hb2 : Θb ![a0', w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH, b0', b1'] =
        Θb ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] := by
      have := hΘb_inv ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] ![0, u2, u2, u2, 0, 0]
      convert this using 2; funext i; fin_cases i <;> exact Subtype.ext (by simp [hH, u2])
    have hb3 : Θb ![a0', a1', w.2.2.1 + hH, w.2.2.2 + hH, b0', b1'] =
        Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'] := by
      have := hΘb_inv ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'] ![0, 0, u2, u2, 0, 0]
      convert this using 2; funext i; fin_cases i <;> exact Subtype.ext (by simp [hH, u2])
    dsimp only [Θs]; rw [ha, hb1, hb2, hb3]
  have hfact : ∀ w : ↥H × ↥H × ↥H × ↥H,
      ψ w =
        RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] *
        RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] *
        RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] *
        star (RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']) *
        (d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) * d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2))
          := by
    intro w
    dsimp only [RaQ, RbQ, d00, d01, d10, d11]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, star_mul', star_star]
    have u1 := unit_mul_star (hψ (w.1, a1', w.2.2.1, w.2.2.2))
    have u2 := unit_mul_star (hψ (a0', w.2.1, w.2.2.1, w.2.2.2))
    have u3 := unit_mul_star (hψ (a0', a1', w.2.2.1, w.2.2.2))
    have u4 := unit_mul_star (hψ (w.1, a1', w.2.2.1, b1'))
    have u5 := unit_mul_star (hψ (w.1, a1', b0', w.2.2.2))
    have u6 := unit_mul_star (hψ (w.1, a1', b0', b1'))
    have u7 := unit_mul_star (hψ (a0', w.2.1, w.2.2.1, b1'))
    have u8 := unit_mul_star (hψ (a0', w.2.1, b0', w.2.2.2))
    have u9 := unit_mul_star (hψ (a0', w.2.1, b0', b1'))
    have u10 := unit_mul_star (hψ (a0', a1', w.2.2.1, b1'))
    have u11 := unit_mul_star (hψ (a0', a1', b0', w.2.2.2))
    have u12 := unit_mul_star (hψ (a0', a1', b0', b1'))
    symm
    change (ψ (w.1, w.2.1, w.2.2.1, w.2.2.2) * ψ (a0', a1', w.2.2.1, w.2.2.2) *
          star (ψ (w.1, a1', w.2.2.1, w.2.2.2)) * star (ψ (a0', w.2.1, w.2.2.1, w.2.2.2))) *
          (ψ (w.1, a1', w.2.2.1, w.2.2.2) * ψ (w.1, a1', b0', b1') *
          star (ψ (w.1, a1', w.2.2.1, b1')) * star (ψ (w.1, a1', b0', w.2.2.2))) *
          (ψ (a0', w.2.1, w.2.2.1, w.2.2.2) * ψ (a0', w.2.1, b0', b1') *
          star (ψ (a0', w.2.1, w.2.2.1, b1')) * star (ψ (a0', w.2.1, b0', w.2.2.2))) *
          (star (ψ (a0', a1', w.2.2.1, w.2.2.2)) * star (ψ (a0', a1', b0', b1')) *
          ψ (a0', a1', w.2.2.1, b1') * ψ (a0', a1', b0', w.2.2.2)) *
          (ψ (w.1, a1', w.2.2.1, b1') *
          (ψ (w.1, a1', b0', w.2.2.2) * star (ψ (w.1, a1', b0', b1'))) *
          (ψ (a0', w.2.1, w.2.2.1, b1') * star (ψ (a0', a1', w.2.2.1, b1'))) *
          (ψ (a0', w.2.1, b0', w.2.2.2) * ψ (a0', a1', b0', b1') *
          star (ψ (a0', w.2.1, b0', b1')) * star (ψ (a0', a1', b0', w.2.2.2)))) =
        ψ (w.1, w.2.1, w.2.2.1, w.2.2.2)
    calc _ = ψ (w.1, w.2.1, w.2.2.1, w.2.2.2) *
          (ψ (w.1, a1', w.2.2.1, w.2.2.2) * star (ψ (w.1, a1', w.2.2.1, w.2.2.2))) *
          (ψ (a0', w.2.1, w.2.2.1, w.2.2.2) * star (ψ (a0', w.2.1, w.2.2.1, w.2.2.2))) *
          (ψ (a0', a1', w.2.2.1, w.2.2.2) * star (ψ (a0', a1', w.2.2.1, w.2.2.2))) *
          (ψ (w.1, a1', w.2.2.1, b1') * star (ψ (w.1, a1', w.2.2.1, b1'))) *
          (ψ (w.1, a1', b0', w.2.2.2) * star (ψ (w.1, a1', b0', w.2.2.2))) *
          (ψ (w.1, a1', b0', b1') * star (ψ (w.1, a1', b0', b1'))) *
          (ψ (a0', w.2.1, w.2.2.1, b1') * star (ψ (a0', w.2.1, w.2.2.1, b1'))) *
          (ψ (a0', w.2.1, b0', w.2.2.2) * star (ψ (a0', w.2.1, b0', w.2.2.2))) *
          (ψ (a0', w.2.1, b0', b1') * star (ψ (a0', w.2.1, b0', b1'))) *
          (ψ (a0', a1', w.2.2.1, b1') * star (ψ (a0', a1', w.2.2.1, b1'))) *
          (ψ (a0', a1', b0', w.2.2.2) * star (ψ (a0', a1', b0', w.2.2.2))) *
          (ψ (a0', a1', b0', b1') * star (ψ (a0', a1', b0', b1'))) := by ring
      _ = ψ (w.1, w.2.1, w.2.2.1, w.2.2.2) := by
          simp only [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, mul_one]
  refine ⟨H', hH', Θs, d00, d01, d10, d11, d00t, hH'_card,
    fun w => by simp only [Θs, norm_mul, norm_star, hΘa_n, hΘb_n]; norm_num,
    hΘs_inv,
    fun z => hψ _,
    fun z => by simp only [d01, norm_mul, norm_star, hψ]; norm_num,
    fun z => by simp only [d10, norm_mul, norm_star, hψ]; norm_num,
    fun z => by simp only [d11, norm_mul, norm_star, hψ]; norm_num,
    fun z => hψ' _,
    fun z₁ z₂ ha hb => hψ'_meas (z₁.1, a1', z₁.2, b1') (z₂.1, a1', z₂.2, b1') ha rfl hb rfl,
    ?_, he5⟩
  have hpt : ∀ w : ↥H × ↥H × ↥H × ↥H,
      ‖ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
        d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ ^ 2 ≤
      (‖RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] -
          Θa ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2]‖ +
       ‖RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] -
          Θb ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1']‖ +
       ‖RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] -
          Θb ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1']‖ +
       ‖RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'] -
          Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']‖) ^ 2 := by
    intro w
    have hd_n : ‖d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
        d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ = 1 := by
      simp only [d00, d01, d10, d11, norm_mul, norm_star, hψ]; norm_num
    have hrew : ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
        d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2) =
        (RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] *
         RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] *
         RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] *
         star (RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']) - Θs w) *
        (d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) * d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2))
          := by
      rw [hfact w]; ring
    rw [hrew, norm_mul, hd_n, mul_one]
    have h1 := norm_mul4_sub_le
      (RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2])
      (RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'])
      (RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'])
      (star (RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']))
      (Θa ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2])
      (Θb ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'])
      (Θb ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'])
      (star (Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']))
      (norm_RaQ hψ _) (norm_RbQ hψ _) (norm_RbQ hψ _)
      (by rw [norm_star]; exact norm_RbQ hψ _)
      (hΘa_n _) (hΘb_n _) (hΘb_n _) (by rw [norm_star]; exact hΘb_n _)
    have hs4 : ‖star (RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']) -
        star (Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'])‖ =
        ‖RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1'] -
          Θb ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']‖ := by rw [← star_sub, norm_star]
    rw [hs4] at h1
    exact sq_le_sq' (by linarith [norm_nonneg (RaQ ψ ![w.1, w.2.1, a0', a1', w.2.2.1, w.2.2.2] *
      RbQ ψ ![w.1, a1', w.2.2.1, w.2.2.2, b0', b1'] *
      RbQ ψ ![a0', w.2.1, w.2.2.1, w.2.2.2, b0', b1'] *
      star (RbQ ψ ![a0', a1', w.2.2.1, w.2.2.2, b0', b1']) - Θs w)]) h1
  have h50 : Real.sqrt (ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
        d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ ^ 2)) ≤ 200 * t := by
    have h4 := (Real.sqrt_le_sqrt (ravg_mono hpt)).trans
      (sqrt_ravg_sum4_le (t := 50 * t) (by positivity) _ _ _ _
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) he1 he2 he3 he4)
    linarith only [h4]
  have hnn : 0 ≤ ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
        d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ ^ 2) := ravg_nonneg fun _ => sq_nonneg _
  rw [← Real.sq_sqrt hnn]
  exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
    ‖ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
      d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ ^ 2))]) h50

end Sec64FactorPhase


/- Section 6.5: Local coset phase approximation (`local_coset_phase_approx`) -/

section Sec65LocalCosetApprox

attribute [local instance 10] Classical.propDecidable

lemma one_sub_pow_four_ge {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    1 - 4 * x ≤ (1 - x) ^ 4 := by
  have h1 : 1 - 2 * x ≤ (1 - x) ^ 2 := by nlinarith
  have h2 : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
  by_cases h : 2 * x ≤ 1
  · have h3 : (1 - 2 * x) ^ 2 ≤ ((1 - x) ^ 2) ^ 2 := by nlinarith
    have h4 : 1 - 4 * x ≤ (1 - 2 * x) ^ 2 := by nlinarith
    linarith [show ((1 - x) ^ 2) ^ 2 = (1 - x) ^ 4 by ring]
  · have : 1 - 4 * x ≤ 0 := by linarith
    have : 0 ≤ (1 - x) ^ 4 := by positivity
    linarith

/-- Paper Section 6.5: from the factored phase on `H⁴`, find an `H'`-coset product
`C' = (a* + H') × (b* + H')` and a 1-bounded `v0` supported on `C'` with `TestExpansion`
cost `≤ S` approximating `ϕ` on `C'`. -/
lemma local_coset_phase_approx {p n S : ℕ} [Fact p.Prime] (hS : 1 ≤ S)
    {H H' : Submodule (ZMod p) (Fin n → ZMod p)} (hH' : H' ≤ H)
    {α t e : ℝ} (hα : 0 < α) (ht : 0 < t) (he : 0 < e)
    (ht_small : 2500 * t ≤ 1)
    (x0 x1 y0 y1 : Fin n → ZMod p)
    (Pa0 Pb0 : ↥H → Fin S)
    (ϕ : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (hϕ : ∀ z, ‖ϕ z‖ = 1)
    (m' : (Fin n → ZMod p) → ℂ) (hm' : ∀ d, ‖m' d‖ ≤ 1)
    (Z : (Fin n → ZMod p) × (Fin n → ZMod p) → ℝ) (hZ_nn : ∀ z, 0 ≤ Z z)
    (ψ Θs : ↥H × ↥H × ↥H × ↥H → ℂ)
    (d00 d01 d10 d11 d00t : ↥H × ↥H → ℂ)
    (hψ : ∀ w, ‖ψ w‖ = 1) (hΘs : ∀ w, ‖Θs w‖ = 1)
    (hΘs_inv : ∀ (w : ↥H × ↥H × ↥H × ↥H) (h : ↥H'),
      let hH : ↥H := ⟨h.1, hH' h.2⟩
      Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) = Θs w)
    (hd00 : ∀ z, ‖d00 z‖ = 1) (hd01 : ∀ z, ‖d01 z‖ = 1)
    (hd10 : ∀ z, ‖d10 z‖ = 1) (hd11 : ∀ z, ‖d11 z‖ = 1) (hd00t : ∀ z, ‖d00t z‖ = 1)
    (hd00t_meas : ∀ z₁ z₂ : ↥H × ↥H, Pa0 z₁.1 = Pa0 z₂.1 → Pb0 z₁.2 = Pb0 z₂.2 →
      d00t z₁ = d00t z₂)
    (hw0_ge : α / 2 ≤ ravg (fun z : ↥H × ↥H => ‖m' ((x0 + z.1.1) - (y0 + z.2.1))‖ ^ 2))
    (hZ_le : ravg (fun z : ↥H × ↥H => Z (x0 + z.1.1, y0 + z.2.1)) ≤ 24 * e / α)
    (hψ_fact : ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      ‖ψ w - Θs w * d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) *
        d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)‖ ^ 2) ≤ (200 * t) ^ 2)
    (hd00_err : ravg (fun z : ↥H × ↥H => ‖d00 z - d00t z‖ ^ 2) ≤ (50 * t) ^ 2)
    (hΔψ : ∀ h : ↥H, ravg (fun w : ↥H × ↥H × ↥H × ↥H =>
      let ρ := fun (a b : Fin n → ZMod p) => ϕ (a, b) * star (ϕ (a + h.1, b + h.1))
      ‖ψ w * star (ψ (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) -
        ρ (x0 + w.1.1) (y0 + w.2.2.1.1) * star (ρ (x0 + w.1.1) (y1 + w.2.2.2.1)) *
        star (ρ (x1 + w.2.1.1) (y0 + w.2.2.1.1)) * ρ (x1 + w.2.1.1) (y1 + w.2.2.2.1)‖ ^ 2) ≤
      t ^ 2)
    (h_stab : ∀ (K : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥K]
      (a0 b0 : Fin n → ZMod p) (g : ↥K × ↥K → ℂ), (∀ z, ‖g z‖ ≤ 1) →
      ∃ (u v w : (Fin n → ZMod p) → ℂ)
        (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
        ravg (fun z : ↥K × ↥K =>
          ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
            ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
        32768 * (1 - cubeAvg g)) :
    ∃ (aS bS : Fin n → ZMod p) (v0 : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
      (E0 : TestExpansion p n),
      (∀ z, ‖v0 z‖ ≤ 1) ∧
      (∀ x y, ¬ (x - aS ∈ H' ∧ y - bS ∈ H') → v0 (x, y) = 0) ∧
      (∀ z, E0.eval z = v0 z) ∧
      E0.cost ≤ (S : ℝ) ∧
      α / 4 ≤ ravg (fun z : ↥H' × ↥H' => ‖m' ((aS + z.1.1) - (bS + z.2.1))‖ ^ 2) ∧
      ravg (fun z : ↥H' × ↥H' => Z (aS + z.1.1, bS + z.2.1)) ≤ 300 * e / α ^ 2 ∧
      ravg (fun z : ↥H' × ↥H' => ‖ϕ (aS + z.1.1, bS + z.2.1) - v0 (aS + z.1.1, bS + z.2.1)‖ ^ 2) ≤
        2 * 10 ^ 9 * t / α := by
  have : Nonempty ↥H := ⟨⟨0, H.zero_mem⟩⟩
  have : Nonempty ↥H' := ⟨⟨0, H'.zero_mem⟩⟩
  let incl : ↥H' → ↥H := fun u => ⟨u.1, hH' u.2⟩
  let g00 : ↥H × ↥H → ℂ := fun z => ϕ (x0 + z.1.1, y0 + z.2.1) * star (d00 z)
  let g01 : ↥H × ↥H → ℂ := fun z => star (ϕ (x0 + z.1.1, y1 + z.2.1)) * star (d01 z)
  let g10 : ↥H × ↥H → ℂ := fun z => star (ϕ (x1 + z.1.1, y0 + z.2.1)) * star (d10 z)
  let g11 : ↥H × ↥H → ℂ := fun z => ϕ (x1 + z.1.1, y1 + z.2.1) * star (d11 z)
  have hg00_n : ∀ z, ‖g00 z‖ = 1 := fun z => by simp [g00, hϕ, hd00]
  have hg01_n : ∀ z, ‖g01 z‖ = 1 := fun z => by simp [g01, hϕ, hd01]
  have hg10_n : ∀ z, ‖g10 z‖ = 1 := fun z => by simp [g10, hϕ, hd10]
  have hg11_n : ∀ z, ‖g11 z‖ = 1 := fun z => by simp [g11, hϕ, hd11]
  -- Step 1: for each `h : ↥H'`, `1 - 1604 * t ≤ boxNorm4' (Δ_{hH} g00)`.
  have hbn_ge : ∀ h : ↥H',
      1 - 1604 * t ≤ boxNorm4' (multiplicativeDerivative (incl h, incl h) g00) := by
    intro h
    let hH : ↥H := incl h
    let dProd : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      d00 (w.1, w.2.2.1) * d01 (w.1, w.2.2.2) * d10 (w.2.1, w.2.2.1) * d11 (w.2.1, w.2.2.2)
    have hdProd_n : ∀ w, ‖dProd w‖ = 1 := fun w => by
      simp only [dProd, norm_mul, hd00, hd01, hd10, hd11]; norm_num
    let ρ := fun (a b : Fin n → ZMod p) => ϕ (a, b) * star (ϕ (a + hH.1, b + hH.1))
    let ρProd : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      ρ (x0 + w.1.1) (y0 + w.2.2.1.1) * star (ρ (x0 + w.1.1) (y1 + w.2.2.2.1)) *
      star (ρ (x1 + w.2.1.1) (y0 + w.2.2.1.1)) * ρ (x1 + w.2.1.1) (y1 + w.2.2.2.1)
    let DProd : ↥H × ↥H × ↥H × ↥H → ℂ := fun w =>
      multiplicativeDerivative (hH, hH) g00 (w.1, w.2.2.1) *
      multiplicativeDerivative (hH, hH) g01 (w.1, w.2.2.2) *
      multiplicativeDerivative (hH, hH) g10 (w.2.1, w.2.2.1) *
      multiplicativeDerivative (hH, hH) g11 (w.2.1, w.2.2.2)
    have hD_eq : ∀ w : ↥H × ↥H × ↥H × ↥H,
        ‖DProd w - 1‖ =
          ‖ρProd w - (Θs w * dProd w) * star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH,
            w.2.2.2 + hH) *
            dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))‖ := by
      intro w
      have h1 : DProd w = ρProd w * star (dProd w) *
          dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) := by
        simp only [DProd, ρProd, ρ, dProd, g00, g01, g10, g11, multiplicativeDerivative,
          Prod.mk_add_mk, Submodule.coe_add, add_assoc, star_mul', star_star]
        ring
      have hΘ : Θs w * star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)) = 1 := by
        rw [hΘs_inv w h, unit_mul_star (hΘs w)]
      have h2 : (DProd w - 1) * (dProd w * star (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH,
        w.2.2.2 + hH))) =
          ρProd w - (Θs w * dProd w) * star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
            dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)) := by
        rw [h1, sub_mul, one_mul]
        have u1 := star_mul_unit (hdProd_n w)
        have u2 := unit_mul_star (hdProd_n (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))
        calc ρProd w * star (dProd w) *
              dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
              (dProd w * star (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))) -
              dProd w * star (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))
            = ρProd w * (star (dProd w) * dProd w) *
              (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
                star (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))) -
              1 * (dProd w * star (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)))
                := by ring
          _ = ρProd w - (Θs w * star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))) *
              (dProd w * star (dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))) := by
              rw [u1, u2, hΘ]; ring
          _ = _ := by simp only [star_mul']; ring
      rw [← h2, norm_mul, norm_mul, norm_star, hdProd_n, hdProd_n, mul_one, mul_one]
    -- Bound `√(ravg ‖DProd - 1‖²) ≤ 401 * t`.
    have hD_l2 : Real.sqrt (ravg (fun w : ↥H × ↥H × ↥H × ↥H => ‖DProd w - 1‖ ^ 2)) ≤ 401 * t := by
      let f1 : ↥H × ↥H × ↥H × ↥H → ℝ := fun w =>
        ‖ρProd w - ψ w * star (ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))‖
      let f2 : ↥H × ↥H × ↥H × ↥H → ℝ := fun w => ‖ψ w - Θs w * dProd w‖
      let f3 : ↥H × ↥H × ↥H × ↥H → ℝ := fun w =>
        ‖ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) -
          Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
          dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)‖
      have hpt : ∀ w, ‖DProd w - 1‖ ^ 2 ≤ (f1 w + (f2 w + f3 w)) ^ 2 := by
        intro w
        rw [hD_eq w]
        have htri : ‖ρProd w - (Θs w * dProd w) *
            star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
              dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))‖ ≤
            f1 w + ‖ψ w * star (ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)) -
              (Θs w * dProd w) * star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
                dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))‖ := by
          have := norm_add_le
            (ρProd w - ψ w * star (ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)))
            (ψ w * star (ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)) -
              (Θs w * dProd w) * star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
                dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)))
          simpa [f1, sub_add_sub_cancel] using this
        have hmul := norm_mul_sub_mul_le (ψ w)
          (star (ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)))
          (Θs w * dProd w)
          (star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
            dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)))
          (hψ w).le (by rw [norm_star, norm_mul, hΘs, hdProd_n, mul_one])
        have hst : ‖star (ψ (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)) -
            star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
              dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))‖ = f3 w := by
          rw [← star_sub, norm_star]
        have hle : ‖ρProd w - (Θs w * dProd w) *
            star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
              dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH))‖ ≤ f1 w + (f2 w + f3 w)
                := by
          dsimp only [f2] at hmul ⊢; linarith
        exact sq_le_sq' (by linarith [norm_nonneg (ρProd w - (Θs w * dProd w) *
          star (Θs (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH) *
            dProd (w.1 + hH, w.2.1 + hH, w.2.2.1 + hH, w.2.2.2 + hH)))]) hle
      have h1 : Real.sqrt (ravg (fun w => (f1 w) ^ 2)) ≤ t := by
        have hrev : ravg (fun w => (f1 w) ^ 2) ≤ t ^ 2 := by
          have := hΔψ hH
          exact (ravg_congr fun w => by dsimp only [f1]; rw [norm_sub_rev]).trans_le this
        exact Real.sqrt_le_iff.mpr ⟨ht.le, hrev⟩
      have h2 : Real.sqrt (ravg (fun w => (f2 w) ^ 2)) ≤ 200 * t := by
        have hrew : ravg (fun w => (f2 w) ^ 2) ≤ (200 * t) ^ 2 :=
          (ravg_congr fun w => by dsimp only [f2, dProd]; congr 2; ring).trans_le hψ_fact
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hrew⟩
      have h3 : Real.sqrt (ravg (fun w => (f3 w) ^ 2)) ≤ 200 * t := by
        let eSh : (↥H × ↥H × ↥H × ↥H) ≃ (↥H × ↥H × ↥H × ↥H) :=
          Equiv.prodCongr (Equiv.addRight hH)
            (Equiv.prodCongr (Equiv.addRight hH)
              (Equiv.prodCongr (Equiv.addRight hH) (Equiv.addRight hH)))
        have heq : ravg (fun w => (f3 w) ^ 2) = ravg (fun w => (f2 w) ^ 2) :=
          ravg_equiv eSh (fun w => (f2 w) ^ 2)
        rw [heq]; exact h2
      have h0 := Real.sqrt_le_sqrt (ravg_mono hpt)
      have ha := sqrt_ravg_add_le f1 (fun w => f2 w + f3 w)
        (fun _ => norm_nonneg _) (fun _ => by positivity)
      have hb := sqrt_ravg_add_le f2 f3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      linarith only [h0, ha, hb, h1, h2, h3]
    -- `1 - 401 * t ≤ ‖avg DProd‖`.
    have havg_ge : 1 - 401 * t ≤ ‖avg DProd‖ := by
      have hsub : ‖avg DProd - 1‖ ≤ 401 * t := by
        have h1 : avg DProd - 1 = avg (fun w => DProd w - 1) := by rw [avg_sub, avg_const]
        rw [h1]
        have h2 := norm_avg_sq_le (fun w => DProd w - 1)
        have h3 : ‖avg (fun w => DProd w - 1)‖ ≤
            Real.sqrt (ravg (fun w => ‖DProd w - 1‖ ^ 2)) := Real.le_sqrt_of_sq_le h2
        linarith
      have htri : ‖(1 : ℂ)‖ ≤ ‖avg DProd‖ + ‖avg DProd - 1‖ := by
        calc ‖(1 : ℂ)‖ = ‖avg DProd - (avg DProd - 1)‖ := by ring_nf
          _ ≤ ‖avg DProd‖ + ‖avg DProd - 1‖ := norm_sub_le _ _
      rw [norm_one] at htri; linarith
    -- Apply `rect_cauchy_schwarz` with `g00, star g01, star g10, g11`.
    have hcs := rect_cauchy_schwarz
      (multiplicativeDerivative (hH, hH) g00)
      (fun z => star (multiplicativeDerivative (hH, hH) g01 z))
      (fun z => star (multiplicativeDerivative (hH, hH) g10 z))
      (multiplicativeDerivative (hH, hH) g11)
    have hD_match : avg (fun w : ↥H × ↥H × ↥H × ↥H =>
        multiplicativeDerivative (hH, hH) g00 (w.1, w.2.2.1) *
        star (star (multiplicativeDerivative (hH, hH) g01 (w.1, w.2.2.2))) *
        star (star (multiplicativeDerivative (hH, hH) g10 (w.2.1, w.2.2.1))) *
        multiplicativeDerivative (hH, hH) g11 (w.2.1, w.2.2.2)) = avg DProd :=
      avg_congr fun w => by simp only [DProd, star_star]
    rw [hD_match] at hcs
    have hb01 : boxNorm4' (fun z => star (multiplicativeDerivative (hH, hH) g01 z)) ≤ 1 :=
      boxNorm4'_le_one fun z => by
        simp [multiplicativeDerivative, hg01_n]
    have hb10 : boxNorm4' (fun z => star (multiplicativeDerivative (hH, hH) g10 z)) ≤ 1 :=
      boxNorm4'_le_one fun z => by
        simp [multiplicativeDerivative, hg10_n]
    have hb11 : boxNorm4' (multiplicativeDerivative (hH, hH) g11) ≤ 1 :=
      boxNorm4'_le_one fun z => by
        simp [multiplicativeDerivative, hg11_n]
    have hpow4 : (1 - 401 * t) ^ 4 ≤ boxNorm4' (multiplicativeDerivative (hH, hH) g00) := by
      have h0 : 0 ≤ 1 - 401 * t := by linarith
      have hle4 : (1 - 401 * t) ^ 4 ≤ ‖avg DProd‖ ^ 4 := by gcongr
      have hprod_le : boxNorm4' (multiplicativeDerivative (hH, hH) g00) *
          boxNorm4' (fun z => star (multiplicativeDerivative (hH, hH) g01 z)) *
          boxNorm4' (fun z => star (multiplicativeDerivative (hH, hH) g10 z)) *
          boxNorm4' (multiplicativeDerivative (hH, hH) g11) ≤
          boxNorm4' (multiplicativeDerivative (hH, hH) g00) := by
        have hnn0 := boxNorm4'_nonneg (multiplicativeDerivative (hH, hH) g00)
        have hnn1 := boxNorm4'_nonneg (fun z => star (multiplicativeDerivative (hH, hH) g01 z))
        have hnn2 := boxNorm4'_nonneg (fun z => star (multiplicativeDerivative (hH, hH) g10 z))
        have hnn3 := boxNorm4'_nonneg (multiplicativeDerivative (hH, hH) g11)
        have h12 : boxNorm4' (fun z => star (multiplicativeDerivative (hH, hH) g01 z)) *
            boxNorm4' (fun z => star (multiplicativeDerivative (hH, hH) g10 z)) *
            boxNorm4' (multiplicativeDerivative (hH, hH) g11) ≤ 1 :=
          mul_le_one_of_le_one (mul_le_one_of_le_one hb01 hnn2 hb10) hnn3 hb11
        nlinarith
      linarith
    have hbern := one_sub_pow_four_ge (x := 401 * t) (by positivity) (by linarith)
    linarith
  -- Step 2: average `boxNorm4'_le_coset_avg` over `h : ↥H'`.
  let g00_c : ↥H × ↥H → ↥H' × ↥H' → ℂ := fun c z => g00 (c.1 + incl z.1, c.2 + incl z.2)
  have hcube_avg : 1 - 1604 * t ≤ ravg (fun c : ↥H × ↥H => cubeAvg (g00_c c)) := by
    have h1 : 1 - 1604 * t ≤ ravg (fun h : ↥H' =>
        ravg (fun c : ↥H × ↥H =>
          boxNorm4' (fun z : ↥H' × ↥H' =>
            multiplicativeDerivative (incl h, incl h) g00 (c.1 + incl z.1, c.2 + incl z.2)))) := by
      rw [← ravg_const (α := ↥H') (1 - 1604 * t)]
      refine ravg_mono fun h => (hbn_ge h).trans (boxNorm4'_le_coset_avg hH' _)
    rw [ravg_comm] at h1
    refine h1.trans_eq (ravg_congr fun c => ?_)
    unfold cubeAvg
    refine ravg_congr fun h => ?_
    rw [boxNorm4_eq_boxNorm4']
    congr 1; ext ⟨u, v⟩
    simp only [g00_c, multiplicativeDerivative, Prod.mk_add_mk, incl, add_assoc]
    rfl
  -- Step 3: Markov selection of `c* = (c1*, c2*) ∈ H × H`.
  let w0_c : ↥H × ↥H → ℝ := fun c =>
    ravg (fun z : ↥H' × ↥H' => ‖m' ((x0 + (c.1 + incl z.1).1) - (y0 + (c.2 + incl z.2).1))‖ ^ 2)
  let f1_c : ↥H × ↥H → ℝ := fun c =>
    (1 - cubeAvg (g00_c c)) +
    ravg (fun z : ↥H' × ↥H' => ‖d00 (c.1 + incl z.1, c.2 + incl z.2) -
      d00t (c.1 + incl z.1, c.2 + incl z.2)‖ ^ 2)
  let f2_c : ↥H × ↥H → ℝ := fun c =>
    ravg (fun z : ↥H' × ↥H' => Z (x0 + (c.1 + incl z.1).1, y0 + (c.2 + incl z.2).1))
  have hshift2 : ∀ (f : ↥H × ↥H → ℝ),
      ravg (fun c : ↥H × ↥H => ravg (fun z : ↥H' × ↥H' => f (c.1 + incl z.1, c.2 + incl z.2))) =
      ravg f := by
    intro f
    rw [ravg_comm]
    have hpt : ∀ z : ↥H' × ↥H',
        ravg (fun c : ↥H × ↥H => f (c.1 + incl z.1, c.2 + incl z.2)) = ravg f := by
      intro z
      exact ravg_equiv (Equiv.prodCongr (Equiv.addRight (incl z.1)) (Equiv.addRight (incl z.2))) f
    simp_rw [hpt, ravg_const]
  have hw0_avg : α / 2 ≤ ravg (fun c : ↥H × ↥H => if True then w0_c c else 0) := by
    simp only [↓reduceIte]
    have : ravg w0_c = ravg (fun z : ↥H × ↥H => ‖m' ((x0 + z.1.1) - (y0 + z.2.1))‖ ^ 2) :=
      hshift2 (fun z => ‖m' ((x0 + z.1.1) - (y0 + z.2.1))‖ ^ 2)
    rw [this]; exact hw0_ge
  have hf1_avg : ravg (fun c : ↥H × ↥H => if True then f1_c c else 0) ≤ 1605 * t := by
    simp only [↓reduceIte]
    dsimp only [f1_c]
    rw [ravg_add, ravg_sub, ravg_const, hshift2 (fun z => ‖d00 z - d00t z‖ ^ 2)]
    nlinarith [hd00_err, hcube_avg]
  have hf2_avg : ravg (fun c : ↥H × ↥H => if True then f2_c c else 0) ≤ 24 * e / α := by
    simp only [↓reduceIte]
    have : ravg f2_c = ravg (fun z : ↥H × ↥H => Z (x0 + z.1.1, y0 + z.2.1)) :=
      hshift2 (fun z => Z (x0 + z.1.1, y0 + z.2.1))
    rw [this]; exact hZ_le
  have hcube_le1 : ∀ c : ↥H × ↥H, cubeAvg (g00_c c) ≤ 1 := fun c => by
    unfold cubeAvg
    rw [← ravg_const (α := ↥H') (1 : ℝ)]
    refine ravg_mono fun h => ?_
    rw [boxNorm4_eq_boxNorm4']
    exact boxNorm4'_le_one fun z => by simp [multiplicativeDerivative, g00_c, hg00_n]
  obtain ⟨cS, _, hw0_cS, hf1_cS, hf2_cS⟩ :=
    exists_good_markov3 (fun _ : ↥H × ↥H => True) w0_c f1_c f2_c
      (fun _ => ravg_nonneg fun _ => sq_nonneg _)
      (fun c => by
        rw [← ravg_const (α := ↥H' × ↥H') (1 : ℝ)]
        exact ravg_mono fun z => by
          have hm1 := hm' ((x0 + (c.1 + incl z.1).1) - (y0 + (c.2 + incl z.2).1))
          nlinarith [norm_nonneg (m' ((x0 + (c.1 + incl z.1).1) - (y0 + (c.2 + incl z.2).1)))])
      (fun c => by
        have := hcube_le1 c
        have := ravg_nonneg (f := fun z : ↥H' × ↥H' =>
          ‖d00 (c.1 + incl z.1, c.2 + incl z.2) - d00t (c.1 + incl z.1, c.2 + incl z.2)‖ ^ 2)
          (fun _ => sq_nonneg _)
        linarith)
      (fun _ => ravg_nonneg fun _ => hZ_nn _)
      (by positivity : 0 ≤ α / 4) (by linarith : α / 4 < α / 2)
      (by positivity : 0 < 1605 * t) (by positivity : 0 < 24 * e / α)
      (by convert hw0_avg) (by convert hf1_avg) (by convert hf2_avg)
  -- Step 4: apply `h_stab` on `H'` at `aS = x0 + cS.1`, `bS = y0 + cS.2`.
  let aS : Fin n → ZMod p := x0 + cS.1.1
  let bS : Fin n → ZMod p := y0 + cS.2.1
  obtain ⟨u, v, w, B, hu, hv, hw, hstab_err⟩ :=
    h_stab H' aS bS (g00_c cS) (fun z => (hg00_n _).le)
  let s0Term : TestTerm p n :=
    { a := u, b := v, c := w, B := B
      ha := fun x => (hu x).le, hb := fun y => (hv y).le, hc := fun d => (hw d).le }
  -- Extend `d00t` to an `S`-step 1-bounded function on `G × G`.
  let zeroS : Fin S := ⟨0, hS⟩
  let Pa_ext : (Fin n → ZMod p) → Fin S := fun x =>
    if hx : x - x0 ∈ H then Pa0 ⟨x - x0, hx⟩ else zeroS
  let Pb_ext : (Fin n → ZMod p) → Fin S := fun y =>
    if hy : y - y0 ∈ H then Pb0 ⟨y - y0, hy⟩ else zeroS
  let tbl : Fin S → Fin S → ℂ := fun i j =>
    if h : ∃ a b : ↥H, Pa0 a = i ∧ Pb0 b = j then d00t (h.choose, h.choose_spec.choose) else 0
  let d00t_ext : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ := fun z => tbl (Pa_ext z.1) (Pb_ext z.2)
  have hd00t_ext_bd : ∀ z, ‖d00t_ext z‖ ≤ 1 := fun z => by
    dsimp only [d00t_ext, tbl]; split_ifs
    · exact (hd00t _).le
    · simp
  have hd00t_ext_step : IsStep S d00t_ext := ⟨Pa_ext, Pb_ext, tbl, fun _ _ => rfl⟩
  have hd00t_ext_eq : ∀ a b : ↥H, d00t_ext (x0 + a.1, y0 + b.1) = d00t (a, b) := by
    intro a b
    have ha : (x0 + a.1) - x0 ∈ H := by simp [a.2]
    have hb : (y0 + b.1) - y0 ∈ H := by simp [b.2]
    have ha' : (⟨(x0 + a.1) - x0, ha⟩ : ↥H) = a := Subtype.ext (by simp)
    have hb' : (⟨(y0 + b.1) - y0, hb⟩ : ↥H) = b := Subtype.ext (by simp)
    have hex : ∃ a' b' : ↥H, Pa0 a' = Pa0 a ∧ Pb0 b' = Pb0 b := ⟨a, b, rfl, rfl⟩
    dsimp only [d00t_ext, Pa_ext, Pb_ext, tbl]
    rw [dite_eq_left ha, dite_eq_left hb, ha', hb', dite_eq_left hex]
    exact hd00t_meas _ _ hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2
  obtain ⟨Ed, hEd_eval, hEd_cost⟩ := TestExpansion.of_isStep hd00t_ext_bd hd00t_ext_step
  let E0 : TestExpansion p n := (Ed.mul [(1, s0Term)]).restrictSet (fun x => x - aS ∈ H')
    (fun y => y - bS ∈ H')
  let v0 : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ := E0.eval
  have hv0_eq : ∀ z : (Fin n → ZMod p) × (Fin n → ZMod p),
      v0 z = if z.1 - aS ∈ H' ∧ z.2 - bS ∈ H' then d00t_ext z * s0Term.eval z else 0 := by
    intro z
    dsimp only [v0, E0]
    rw [TestExpansion.eval_restrictSet, TestExpansion.eval_mul, hEd_eval]
    simp [TestExpansion.eval]
  have hE0_cost : E0.cost ≤ (S : ℝ) := by
    dsimp only [E0]
    rw [TestExpansion.cost_restrictSet, TestExpansion.cost_mul]
    have hs1 : TestExpansion.cost [(1, s0Term)] = 1 := by simp [TestExpansion.cost]
    rw [hs1, mul_one]; exact hEd_cost
  have hv0_bd : ∀ z, ‖v0 z‖ ≤ 1 := fun z => by
    rw [hv0_eq z]; split_ifs
    · rw [norm_mul]
      have hs0_n : ‖s0Term.eval z‖ = 1 := by
        have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        simp [TestTerm.eval, s0Term, hu, hv, hw]
      rw [hs0_n, mul_one]; exact hd00t_ext_bd z
    · simp
  have hv0_supp : ∀ x y, ¬ (x - aS ∈ H' ∧ y - bS ∈ H') → v0 (x, y) = 0 := fun x y h => by
    rw [hv0_eq (x, y), ite_eq_right h]
  have hw0_final : α / 4 ≤ ravg (fun z : ↥H' × ↥H' => ‖m' ((aS + z.1.1) - (bS + z.2.1))‖ ^ 2) := by
    refine hw0_cS.trans_eq (ravg_congr fun z => ?_)
    simp only [aS, bS, incl, Submodule.coe_add, add_assoc]
  have hZ_final : ravg (fun z : ↥H' × ↥H' => Z (aS + z.1.1, bS + z.2.1)) ≤ 300 * e / α ^ 2 := by
    have heq : f2_c cS = ravg (fun z : ↥H' × ↥H' => Z (aS + z.1.1, bS + z.2.1)) :=
      ravg_congr fun z => by simp only [aS, bS, incl, Submodule.coe_add, add_assoc]
    rw [← heq]
    have hsimp : 3 * (24 * e / α) / (α / 2 - α / 4) = 288 * e / α ^ 2 := by
      field_simp [hα.ne']; ring
    have hle : 288 * e / α ^ 2 ≤ 300 * e / α ^ 2 := by
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
    linarith
  have hϕ_v0 : ravg (fun z : ↥H' × ↥H' =>
      ‖ϕ (aS + z.1.1, bS + z.2.1) - v0 (aS + z.1.1, bS + z.2.1)‖ ^ 2) ≤ 2 * 10 ^ 9 * t / α := by
    have hpt : ∀ z : ↥H' × ↥H',
        ‖ϕ (aS + z.1.1, bS + z.2.1) - v0 (aS + z.1.1, bS + z.2.1)‖ ^ 2 ≤
          2 * ‖g00_c cS z - s0Term.eval (aS + z.1.1, bS + z.2.1)‖ ^ 2 +
          2 * ‖d00 (cS.1 + incl z.1, cS.2 + incl z.2) - d00t (cS.1 + incl z.1, cS.2 + incl z.2)‖ ^ 2
            := by
      intro z
      have hmem : (aS + z.1.1) - aS ∈ H' ∧ (bS + z.2.1) - bS ∈ H' := by
        simp [z.1.2, z.2.2]
      rw [hv0_eq (aS + z.1.1, bS + z.2.1), ite_eq_left hmem]
      have hd_eq : d00t_ext (aS + z.1.1, bS + z.2.1) = d00t (cS.1 + incl z.1, cS.2 + incl z.2) := by
        have h1 : aS + z.1.1 = x0 + (cS.1 + incl z.1).1 := by simp [aS, incl, add_assoc]
        have h2 : bS + z.2.1 = y0 + (cS.2 + incl z.2).1 := by simp [bS, incl, add_assoc]
        rw [h1, h2, hd00t_ext_eq]
      rw [hd_eq]
      have hϕ_eq : ϕ (aS + z.1.1, bS + z.2.1) =
          d00 (cS.1 + incl z.1, cS.2 + incl z.2) * g00_c cS z := by
        have h1 : aS + z.1.1 = x0 + (cS.1 + incl z.1).1 := by simp [aS, incl, add_assoc]
        have h2 : bS + z.2.1 = y0 + (cS.2 + incl z.2).1 := by simp [bS, incl, add_assoc]
        dsimp only [g00_c, g00]
        rw [← h1, ← h2]
        calc ϕ (aS + z.1.1, bS + z.2.1)
            = (d00 (cS.1 + incl z.1, cS.2 + incl z.2) *
                star (d00 (cS.1 + incl z.1, cS.2 + incl z.2))) * ϕ (aS + z.1.1, bS + z.2.1) := by
              rw [unit_mul_star (hd00 _), one_mul]
          _ = _ := by ring
      rw [hϕ_eq]
      have hs0_n : ‖s0Term.eval (aS + z.1.1, bS + z.2.1)‖ = 1 := by
        have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        simp [TestTerm.eval, s0Term, hu, hv, hw]
      have hmul := norm_mul_sub_mul_le (d00 (cS.1 + incl z.1, cS.2 + incl z.2)) (g00_c cS z)
        (d00t (cS.1 + incl z.1, cS.2 + incl z.2)) (s0Term.eval (aS + z.1.1, bS + z.2.1))
        (hd00 _).le hs0_n.le
      nlinarith [norm_nonneg (d00 (cS.1 + incl z.1, cS.2 + incl z.2) * g00_c cS z -
          d00t (cS.1 + incl z.1, cS.2 + incl z.2) * s0Term.eval (aS + z.1.1, bS + z.2.1)),
        sq_nonneg (‖g00_c cS z - s0Term.eval (aS + z.1.1, bS + z.2.1)‖ -
          ‖d00 (cS.1 + incl z.1, cS.2 + incl z.2) - d00t (cS.1 + incl z.1, cS.2 + incl z.2)‖)]
    have havg_le : ravg (fun z : ↥H' × ↥H' =>
        ‖ϕ (aS + z.1.1, bS + z.2.1) - v0 (aS + z.1.1, bS + z.2.1)‖ ^ 2) ≤
        65536 * f1_c cS := by
      refine (ravg_mono hpt).trans ?_
      rw [ravg_add, ravg_const_mul, ravg_const_mul]
      have h1 : ravg (fun z : ↥H' × ↥H' => ‖g00_c cS z - s0Term.eval (aS + z.1.1,
        bS + z.2.1)‖ ^ 2) ≤
          32768 * (1 - cubeAvg (g00_c cS)) := hstab_err
      have hnn1 : 0 ≤ 1 - cubeAvg (g00_c cS) := by linarith [hcube_le1 cS]
      have hnn2 : 0 ≤ ravg (fun z : ↥H' × ↥H' =>
          ‖d00 (cS.1 + incl z.1, cS.2 + incl z.2) - d00t (cS.1 + incl z.1, cS.2 + incl z.2)‖ ^ 2) :=
        ravg_nonneg fun _ => sq_nonneg _
      dsimp only [f1_c]; linarith
    have hf1_bd : f1_c cS ≤ 20000 * t / α := by
      have hsimp : 3 * (1605 * t) / (α / 2 - α / 4) = 19260 * t / α := by
        field_simp [hα.ne']; ring
      have hle : 19260 * t / α ≤ 20000 * t / α :=
        div_le_div_of_nonneg_right (by linarith) hα.le
      linarith
    have hnum : 65536 * (20000 * t / α) ≤ 2 * 10 ^ 9 * t / α := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    linarith
  exact ⟨aS, bS, v0, E0, hv0_bd, hv0_supp, fun _ => rfl, hE0_cost, hw0_final, hZ_final, hϕ_v0⟩

end Sec65LocalCosetApprox


/- Section 6.6: Transport along diagonals and Proposition 6.3 (`scalar_coset_approximation`) -/

section Sec66TransportAndMain

attribute [local instance 10] Classical.propDecidable

lemma sum_coset {p n : ℕ} [Fact p.Prime] {β : Type*} [AddCommMonoid β]
    (H' : Submodule (ZMod p) (Fin n → ZMod p)) (c : Fin n → ZMod p) (F : (Fin n → ZMod p) → β) :
    ∑ h : Fin n → ZMod p, (if h - c ∈ H' then F h else 0) = ∑ u : ↥H', F (c + u.1) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (u : ↥H') _ => c + u.1)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u.2]⟩)
    (fun u₁ _ u₂ _ hEq => Subtype.ext (add_left_cancel hEq))
    (fun h hh => ⟨⟨h - c, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _,
      add_sub_cancel c h⟩)
    (fun _ _ => rfl)

/-- Paper Section 6.6: transport a local coset approximation `v0` on `C' = (aS + H') × (bS + H')`
along diagonals to `V = {(a, b) | a - b ∈ aS - bS + H'}`. -/
lemma transport_step {p n Ke S : ℕ} [Fact p.Prime]
    (H' : Submodule (ZMod p) (Fin n → ZMod p))
    (aS bS : Fin n → ZMod p)
    (ϕ : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (hϕ : ∀ z, ‖ϕ z‖ = 1)
    (gh : (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hgh_bd : ∀ h z, ‖gh h z‖ ≤ 1) (hgh_step : ∀ h, IsStep Ke (gh h))
    (m' : (Fin n → ZMod p) → ℂ)
    (v0 : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (E0 : TestExpansion p n)
    (hv0_bd : ∀ z, ‖v0 z‖ ≤ 1)
    (hv0_supp : ∀ x y, ¬ (x - aS ∈ H' ∧ y - bS ∈ H') → v0 (x, y) = 0)
    (hE0_eval : ∀ z, E0.eval z = v0 z) (hE0_cost : E0.cost ≤ (S : ℝ))
    {err0 errZ α : ℝ}
    (herr0 : ravg (fun z : ↥H' × ↥H' =>
      ‖ϕ (aS + z.1.1, bS + z.2.1) - v0 (aS + z.1.1, bS + z.2.1)‖ ^ 2) ≤ err0)
    (herrZ : ravg (fun z : ↥H' × ↥H' =>
      ravg (fun h : Fin n → ZMod p =>
        ‖gh h (aS + z.1.1 - h, bS + z.2.1 - h) -
          ϕ (aS + z.1.1 - h, bS + z.2.1 - h) * star (ϕ (aS + z.1.1, bS + z.2.1))‖ ^ 2)) ≤ errZ)
    (hw0 : α / 4 ≤ ravg (fun z : ↥H' × ↥H' => ‖m' ((aS + z.1.1) - (bS + z.2.1))‖ ^ 2)) :
    let G := Fin n → ZMod p
    let q : ℝ := (Fintype.card ↥H' : ℝ) / (Fintype.card G : ℝ)
    let Vd : G → Prop := fun d => d - (aS - bS) ∈ H'
    ∃ (v1 : G × G → ℂ) (E1 : TestExpansion p n),
      (∀ z, ‖v1 z‖ ≤ 1) ∧
      (∀ z, ¬ Vd (z.1 - z.2) → v1 z = 0) ∧
      (∀ z, E1.eval z = v1 z) ∧
      E1.cost ≤ q⁻¹ * (Ke : ℝ) * (S : ℝ) ∧
      ravg (fun z : G × G => if Vd (z.1 - z.2) then ‖ϕ z - v1 z‖ ^ 2 else 0) ≤
        q * (2 * err0 + 2 * errZ) ∧
      q * (α / 4) ≤ ravg (fun d : G => if Vd d then ‖m' d‖ ^ 2 else 0) := by
  intro G q Vd
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH'pos : (0 : ℝ) < (Fintype.card ↥H' : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : 0 < q := div_pos hH'pos hGpos
  let v1 : G × G → ℂ := fun z =>
    ((q⁻¹ : ℝ) : ℂ) * avg (fun h : G => gh h z * v0 (z + (h, h)))
  -- Support: `v1 z = 0` off `Vd (z.1 - z.2)`.
  have hv1_supp : ∀ z : G × G, ¬ Vd (z.1 - z.2) → v1 z = 0 := by
    intro z hnz
    have hzero : ∀ h : G, gh h z * v0 (z + (h, h)) = 0 := by
      intro h
      have hnc : ¬ ((z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H') := by
        rintro ⟨h1, h2⟩
        apply hnz
        have hsub := H'.sub_mem h1 h2
        have heq : (z.1 + h - aS) - (z.2 + h - bS) = (z.1 - z.2) - (aS - bS) := by abel
        rwa [heq] at hsub
      change gh h z * v0 (z.1 + h, z.2 + h) = 0
      rw [hv0_supp (z.1 + h) (z.2 + h) hnc, mul_zero]
    dsimp only [v1, avg]
    simp [hzero]
  -- On `Vd (z.1 - z.2)`, `v1 z` is an average over `u : ↥H'`.
  have hv1_eq_avg : ∀ z : G × G, Vd (z.1 - z.2) →
      v1 z = avg (fun u : ↥H' =>
        gh (aS - z.1 + u.1) z * v0 (z + (aS - z.1 + u.1, aS - z.1 + u.1))) := by
    intro z _hz
    have hsum : ∑ h : G, gh h z * v0 (z + (h, h)) =
        ∑ u : ↥H', gh (aS - z.1 + u.1) z * v0 (z + (aS - z.1 + u.1, aS - z.1 + u.1)) := by
      have h1 : ∑ h : G, gh h z * v0 (z + (h, h)) =
          ∑ h : G, (if h - (aS - z.1) ∈ H' then gh h z * v0 (z + (h, h)) else 0) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hh : h - (aS - z.1) ∈ H'
        · rw [ite_eq_left hh]
        · rw [ite_eq_right hh]
          have hnc : ¬ ((z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H') := by
            rintro ⟨h1, _⟩
            apply hh
            have heq : h - (aS - z.1) = (z.1 + h) - aS := by abel
            rwa [heq]
          change gh h z * v0 (z.1 + h, z.2 + h) = 0
          rw [hv0_supp (z.1 + h) (z.2 + h) hnc, mul_zero]
      rw [h1, sum_coset H']
    dsimp only [v1, avg]
    rw [hsum, ← mul_assoc]
    congr 1
    have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hHne : (Fintype.card ↥H' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp only [q]
    push_cast; field_simp [hGne, hHne]
  -- Pointwise 1-boundedness of `v1`.
  have hv1_bd : ∀ z : G × G, ‖v1 z‖ ≤ 1 := by
    intro z
    by_cases hz : Vd (z.1 - z.2)
    · rw [hv1_eq_avg z hz]
      have : Nonempty ↥H' := ⟨⟨0, H'.zero_mem⟩⟩
      refine (norm_avg_le _).trans ?_
      rw [← ravg_const (α := ↥H') (1 : ℝ)]
      refine ravg_mono fun u => ?_
      rw [norm_mul]
      exact mul_le_one_of_le_one (hgh_bd _ z) (norm_nonneg _) (hv0_bd _)
    · rw [hv1_supp z hz, norm_zero]; exact zero_le_one
  -- `TestExpansion` for `v1` of cost `≤ q⁻¹ * Ke * S`.
  have hE1_ex : ∃ E1 : TestExpansion p n, (∀ z, E1.eval z = v1 z) ∧
      E1.cost ≤ q⁻¹ * (Ke : ℝ) * (S : ℝ) := by
    have hgh_exp : ∀ h : G, ∃ Eh : TestExpansion p n,
        (∀ z, Eh.eval z = gh h z) ∧ Eh.cost ≤ (Ke : ℝ) :=
      fun h => TestExpansion.of_isStep (hgh_bd h) (hgh_step h)
    choose Egh hEgh_eval hEgh_cost using hgh_exp
    let Eterm : G → TestExpansion p n := fun h => (Egh h).mul (E0.translate h)
    obtain ⟨Esum, hEsum_eval, hEsum_cost⟩ := TestExpansion.of_finset_sum Finset.univ Eterm
    let cfac : ℝ := q⁻¹ * (Fintype.card G : ℝ)⁻¹
    refine ⟨Esum.smul (cfac : ℂ), ?_, ?_⟩
    · intro z
      rw [TestExpansion.eval_smul, hEsum_eval]
      dsimp only [v1, avg, cfac]
      rw [Complex.ofReal_mul, mul_assoc]
      congr 1; simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [Eterm]
      rw [TestExpansion.eval_mul, hEgh_eval, TestExpansion.eval_translate, hE0_eval]
    · rw [TestExpansion.cost_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hEsum_cost]
      have hsum_le : ∑ h : G, (Eterm h).cost ≤ (Fintype.card G : ℝ) * ((Ke : ℝ) * (S : ℝ)) := by
        calc ∑ h : G, (Eterm h).cost
            ≤ ∑ _h : G, ((Ke : ℝ) * (S : ℝ)) := by
              refine Finset.sum_le_sum fun h _ => ?_
              dsimp only [Eterm]
              rw [TestExpansion.cost_mul, TestExpansion.cost_translate]
              exact mul_le_mul (hEgh_cost h) hE0_cost E0.cost_nonneg (Nat.cast_nonneg _)
          _ = (Fintype.card G : ℝ) * ((Ke : ℝ) * (S : ℝ)) := by simp
      calc cfac * ∑ h : G, (Eterm h).cost
          ≤ cfac * ((Fintype.card G : ℝ) * ((Ke : ℝ) * (S : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = q⁻¹ * (Ke : ℝ) * (S : ℝ) := by dsimp only [cfac]; field_simp [hGpos.ne']
  -- `L²` transport error bound (Paper eq. 82).
  have hv1_err : ravg (fun z : G × G => if Vd (z.1 - z.2) then ‖ϕ z - v1 z‖ ^ 2 else 0) ≤
      q * (2 * err0 + 2 * errZ) := by
    have hpt_V : ∀ z : G × G,
        (if Vd (z.1 - z.2) then ‖ϕ z - v1 z‖ ^ 2 else 0) ≤
        (Fintype.card ↥H' : ℝ)⁻¹ * ∑ h : G,
          if (z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H' then
            ‖ϕ z - gh h z * v0 (z + (h, h))‖ ^ 2 else 0 := by
      intro z
      by_cases hz : Vd (z.1 - z.2)
      · rw [ite_eq_left hz, hv1_eq_avg z hz]
        have : Nonempty ↥H' := ⟨⟨0, H'.zero_mem⟩⟩
        have hsub : ϕ z - avg (fun u : ↥H' =>
            gh (aS - z.1 + u.1) z * v0 (z + (aS - z.1 + u.1, aS - z.1 + u.1))) =
            avg (fun u : ↥H' =>
              ϕ z - gh (aS - z.1 + u.1) z * v0 (z + (aS - z.1 + u.1, aS - z.1 + u.1))) := by
          rw [avg_sub, avg_const]
        rw [hsub]
        refine (norm_avg_sq_le _).trans_eq ?_
        unfold ravg; congr 1
        rw [← sum_coset H' (aS - z.1) (fun h => ‖ϕ z - gh h z * v0 (z + (h, h))‖ ^ 2)]
        refine Finset.sum_congr rfl fun h _ => ?_
        have hiff : h - (aS - z.1) ∈ H' ↔ (z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H' := by
          constructor
          · intro hh
            have h1 : (z.1 + h) - aS ∈ H' := by
              have heq : (z.1 + h) - aS = h - (aS - z.1) := by abel
              rwa [heq]
            have h2 : (z.2 + h) - bS ∈ H' := by
              have hsub2 := H'.sub_mem h1 hz
              have heq : ((z.1 + h) - aS) - ((z.1 - z.2) - (aS - bS)) = (z.2 + h) - bS := by abel
              rwa [heq] at hsub2
            exact ⟨h1, h2⟩
          · rintro ⟨h1, _⟩
            have heq : h - (aS - z.1) = (z.1 + h) - aS := by abel
            rwa [heq]
        simp [hiff]
      · rw [ite_eq_right hz]
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hsum_eq : ravg (fun z : G × G =>
        (Fintype.card ↥H' : ℝ)⁻¹ * ∑ h : G,
          if (z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H' then
            ‖ϕ z - gh h z * v0 (z + (h, h))‖ ^ 2 else 0) =
        q * ravg (fun z' : ↥H' × ↥H' =>
          ravg (fun h : G =>
            ‖ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) -
              gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) * v0 (aS + z'.1.1, bS + z'.2.1)‖ ^ 2)) := by
      unfold ravg
      simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
      have hswap : ∑ z : G × G, ∑ h : G,
            (if (z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H' then
              ‖ϕ z - gh h z * v0 (z + (h, h))‖ ^ 2 else 0) =
          ∑ z' : ↥H' × ↥H', ∑ h : G,
            ‖ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) -
              gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) * v0 (aS + z'.1.1, bS + z'.2.1)‖ ^ 2 := by
        rw [Finset.sum_comm]
        have hshift : ∀ h : G,
            ∑ z : G × G, (if (z.1 + h) - aS ∈ H' ∧ (z.2 + h) - bS ∈ H' then
              ‖ϕ z - gh h z * v0 (z + (h, h))‖ ^ 2 else 0) =
            ∑ z' : ↥H' × ↥H',
              ‖ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) -
                gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) * v0 (aS + z'.1.1, bS + z'.2.1)‖ ^ 2 := by
          intro h
          let eSh : (G × G) ≃ (G × G) :=
            Equiv.prodCongr (Equiv.addRight h) (Equiv.addRight h)
          rw [← Equiv.sum_comp eSh.symm]
          have hrew : ∀ w : G × G,
              (if ((eSh.symm w).1 + h) - aS ∈ H' ∧ ((eSh.symm w).2 + h) - bS ∈ H' then
                ‖ϕ (eSh.symm w) - gh h (eSh.symm w) * v0 (eSh.symm w + (h, h))‖ ^ 2 else 0) =
              (if w.1 - aS ∈ H' then
                (if w.2 - bS ∈ H' then
                  ‖ϕ (w.1 - h, w.2 - h) - gh h (w.1 - h, w.2 - h) * v0 w‖ ^ 2 else 0) else 0) := by
            intro w
            have he1 : (eSh.symm w).1 = w.1 - h := by simp [eSh, sub_eq_add_neg]
            have he2 : (eSh.symm w).2 = w.2 - h := by simp [eSh, sub_eq_add_neg]
            have he3 : (eSh.symm w).1 + h = w.1 := by rw [he1, sub_add_cancel]
            have he4 : (eSh.symm w).2 + h = w.2 := by rw [he2, sub_add_cancel]
            have he5 : eSh.symm w + (h, h) = w := Prod.ext he3 he4
            have he6 : eSh.symm w = (w.1 - h, w.2 - h) := Prod.ext he1 he2
            rw [he3, he4, he5, he6]
            by_cases h1 : w.1 - aS ∈ H' <;> by_cases h2 : w.2 - bS ∈ H' <;> simp [h1, h2]
          simp_rw [hrew, Fintype.sum_prod_type]
          have hite : ∀ x : G,
              (∑ y : G, if x - aS ∈ H' then
                (if y - bS ∈ H' then
                  ‖ϕ (x - h, y - h) - gh h (x - h, y - h) * v0 (x, y)‖ ^ 2 else 0) else 0) =
              if x - aS ∈ H' then
                (∑ y : G, if y - bS ∈ H' then
                  ‖ϕ (x - h, y - h) - gh h (x - h, y - h) * v0 (x, y)‖ ^ 2 else 0) else 0 :=
            fun x => by by_cases hx : x - aS ∈ H' <;> simp [hx]
          simp_rw [hite]
          rw [sum_coset H' aS (fun x => ∑ y : G, if y - bS ∈ H' then
            ‖ϕ (x - h, y - h) - gh h (x - h, y - h) * v0 (x, y)‖ ^ 2 else 0)]
          refine Finset.sum_congr rfl fun u _ => ?_
          exact sum_coset H' bS (fun y =>
            ‖ϕ (aS + u.1 - h, y - h) - gh h (aS + u.1 - h, y - h) * v0 (aS + u.1, y)‖ ^ 2)
        simp_rw [hshift]
        exact Finset.sum_comm
      rw [hswap]
      dsimp only [q]
      have hGne : (Fintype.card G : ℝ) ≠ 0 := hGpos.ne'
      have hHne : (Fintype.card ↥H' : ℝ) ≠ 0 := hH'pos.ne'
      field_simp [hGne, hHne]
    refine (ravg_mono hpt_V).trans ?_
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
    have hpt2 : ∀ (z' : ↥H' × ↥H') (h : G),
        ‖ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) -
          gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) * v0 (aS + z'.1.1, bS + z'.2.1)‖ ^ 2 ≤
        2 * ‖ϕ (aS + z'.1.1, bS + z'.2.1) - v0 (aS + z'.1.1, bS + z'.2.1)‖ ^ 2 +
        2 * ‖gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) -
          ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) * star (ϕ (aS + z'.1.1, bS + z'.2.1))‖ ^ 2 := by
      intro z' h
      set p1 := (aS + z'.1.1 - h, bS + z'.2.1 - h)
      set p2 := (aS + z'.1.1, bS + z'.2.1)
      have hsplit : ϕ p1 - gh h p1 * v0 p2 =
          (ϕ p1 * star (ϕ p2)) * (ϕ p2 - v0 p2) +
          (ϕ p1 * star (ϕ p2) - gh h p1) * v0 p2 := by
        have u := star_mul_unit (hϕ p2)
        calc ϕ p1 - gh h p1 * v0 p2
            = ϕ p1 * (star (ϕ p2) * ϕ p2) - gh h p1 * v0 p2 := by rw [u, mul_one]
          _ = _ := by ring
      rw [hsplit]
      have htri : ‖(ϕ p1 * star (ϕ p2)) * (ϕ p2 - v0 p2) +
          (ϕ p1 * star (ϕ p2) - gh h p1) * v0 p2‖ ≤
          ‖ϕ p2 - v0 p2‖ + ‖gh h p1 - ϕ p1 * star (ϕ p2)‖ := by
        calc _ ≤ ‖(ϕ p1 * star (ϕ p2)) * (ϕ p2 - v0 p2)‖ +
                ‖(ϕ p1 * star (ϕ p2) - gh h p1) * v0 p2‖ := norm_add_le _ _
          _ = ‖ϕ p2 - v0 p2‖ + ‖ϕ p1 * star (ϕ p2) - gh h p1‖ * ‖v0 p2‖ := by
              rw [norm_mul, norm_mul, norm_mul, norm_star, hϕ p1, hϕ p2, one_mul, one_mul]
          _ ≤ ‖ϕ p2 - v0 p2‖ + ‖ϕ p1 * star (ϕ p2) - gh h p1‖ * 1 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv0_bd p2) (norm_nonneg _))
          _ = ‖ϕ p2 - v0 p2‖ + ‖gh h p1 - ϕ p1 * star (ϕ p2)‖ := by
              rw [mul_one, norm_sub_rev (ϕ p1 * star (ϕ p2))]
      nlinarith [norm_nonneg ((ϕ p1 * star (ϕ p2)) * (ϕ p2 - v0 p2) +
          (ϕ p1 * star (ϕ p2) - gh h p1) * v0 p2),
        sq_nonneg (‖ϕ p2 - v0 p2‖ - ‖gh h p1 - ϕ p1 * star (ϕ p2)‖)]
    have havg2 : ravg (fun z' : ↥H' × ↥H' =>
        ravg (fun h : G =>
          ‖ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) -
            gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) * v0 (aS + z'.1.1, bS + z'.2.1)‖ ^ 2)) ≤
        2 * ravg (fun z' : ↥H' × ↥H' => ‖ϕ (aS + z'.1.1, bS + z'.2.1) - v0 (aS + z'.1.1,
          bS + z'.2.1)‖ ^ 2) +
        2 * ravg (fun z' : ↥H' × ↥H' =>
          ravg (fun h : G =>
            ‖gh h (aS + z'.1.1 - h, bS + z'.2.1 - h) -
              ϕ (aS + z'.1.1 - h, bS + z'.2.1 - h) * star (ϕ (aS + z'.1.1, bS + z'.2.1))‖ ^ 2))
                := by
      rw [← ravg_const_mul, ← ravg_const_mul, ← ravg_add]
      refine ravg_mono fun z' => ?_
      refine (ravg_mono (hpt2 z')).trans_eq ?_
      rw [ravg_add, ravg_const, ravg_const_mul]
    linarith
  -- Mass drop on `Vd` (Paper eq. 83).
  have hmass_drop : q * (α / 4) ≤ ravg (fun d : G => if Vd d then ‖m' d‖ ^ 2 else 0) := by
    have heq : ravg (fun d : G => if Vd d then ‖m' d‖ ^ 2 else 0) =
        q * ravg (fun z : ↥H' × ↥H' => ‖m' ((aS + z.1.1) - (bS + z.2.1))‖ ^ 2) := by
      have hH2 : ravg (fun z : ↥H' × ↥H' => ‖m' ((aS + z.1.1) - (bS + z.2.1))‖ ^ 2) =
          ravg (fun w : ↥H' => ‖m' (aS - bS + w.1)‖ ^ 2) := by
        rw [ravg_prod, ravg_comm]
        have hpt : ∀ v : ↥H', ravg (fun u : ↥H' => ‖m' ((aS + u.1) - (bS + v.1))‖ ^ 2) =
            ravg (fun w : ↥H' => ‖m' (aS - bS + w.1)‖ ^ 2) := by
          intro v
          rw [← ravg_add_right v (fun u : ↥H' => ‖m' ((aS + u.1) - (bS + v.1))‖ ^ 2)]
          refine ravg_congr fun u => ?_
          congr 3; simp only [Submodule.coe_add]; abel
        simp_rw [hpt]
        have : Nonempty ↥H' := ⟨⟨0, H'.zero_mem⟩⟩
        exact ravg_const _
      rw [hH2]
      unfold ravg
      rw [sum_coset H' (aS - bS) (fun d => ‖m' d‖ ^ 2)]
      dsimp only [q]
      have hGne : (Fintype.card G : ℝ) ≠ 0 := hGpos.ne'
      have hHne : (Fintype.card ↥H' : ℝ) ≠ 0 := hH'pos.ne'
      field_simp [hGne, hHne]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hw0 hq_pos.le
  obtain ⟨E1, hE1_eval, hE1_cost⟩ := hE1_ex
  exact ⟨v1, E1, hv1_bd, hv1_supp, hE1_eval, hE1_cost, hv1_err, hmass_drop⟩

/-- Explicit precision parameters `t(α₀, s)` and `e(α₀, s)` for Proposition 6.3. -/
noncomputable def scalarStepT (α₀ s : ℝ) : ℝ := α₀ ^ 2 * s ^ 2 / 10 ^ 12

noncomputable def scalarStepE (α₀ s : ℝ) : ℝ := α₀ ^ 6 * s ^ 2 / 10 ^ 18

lemma scalarStepE_pos {α₀ s : ℝ} (hα : 0 < α₀) (hs : 0 < s) :
    0 < scalarStepE α₀ s := by
  unfold scalarStepE; positivity

lemma scalarStep_params {α₀ s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α₀) (hα0_le : α₀ ≤ 1) :
    let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    0 < t ∧ 0 < e ∧ e ≤ 1 ∧ 2500 * t ≤ 1 ∧
      (38 * e / (α₀ / 8) ^ 2) ^ 2 ≤ α₀ / 8 ∧
      (2 + 32 / α₀) ^ 2 *
        (12 / α₀ * ((76 * e / (α₀ / 8) ^ 2) ^ 2 + 81 * e ^ 2)) ≤ t ^ 2 ∧
      (4 / α₀) * (4 * 10 ^ 9 * t / α₀ + 600 * e / α₀ ^ 2) ≤ (s / 4) ^ 2 := by
  intro t e
  have ht_pos : 0 < t := by dsimp only [t, scalarStepT]; positivity
  have he_pos : 0 < e := by dsimp only [e, scalarStepE]; positivity
  have hs_le1 : s ≤ 1 := hs1.le
  have hα_pow2 : α₀ ^ 2 ≤ α₀ := by nlinarith
  have hα_pow4 : α₀ ^ 4 ≤ α₀ ^ 2 := by nlinarith [sq_nonneg α₀]
  have hα_pow6 : α₀ ^ 6 ≤ α₀ ^ 4 := by nlinarith [sq_nonneg (α₀ ^ 2)]
  have hs_pow2 : s ^ 2 ≤ 1 := by nlinarith
  have ht_le : t ≤ 1 / 10 ^ 12 := by
    dsimp only [t, scalarStepT]
    have h1 : α₀ ^ 2 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg α₀, sq_nonneg s]
    linarith
  have he_le1 : e ≤ 1 := by
    dsimp only [e, scalarStepE]
    have h1 : α₀ ^ 6 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (α₀ ^ 3), sq_nonneg s]
    linarith
  have ht_small : 2500 * t ≤ 1 := by linarith
  have he_eq : e = α₀ ^ 4 * t / 10 ^ 6 := by
    dsimp only [e, t, scalarStepE, scalarStepT]; ring
  have hnum1 : (38 * e / (α₀ / 8) ^ 2) ^ 2 ≤ α₀ / 8 := by
    have h1 : 38 * e / (α₀ / 8) ^ 2 = 2432 * α₀ ^ 4 * s ^ 2 / 10 ^ 18 := by
      dsimp only [e, scalarStepE]; field_simp [hα0.ne']; ring
    rw [h1]
    have h2 : 2432 * α₀ ^ 4 * s ^ 2 / 10 ^ 18 ≤ α₀ / 10 ^ 14 := by
      have : α₀ ^ 4 * s ^ 2 ≤ α₀ := by nlinarith [sq_nonneg α₀, sq_nonneg s]
      linarith
    have h3 : (2432 * α₀ ^ 4 * s ^ 2 / 10 ^ 18) ^ 2 ≤ (α₀ / 10 ^ 14) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : (α₀ / 10 ^ 14) ^ 2 ≤ α₀ / 8 := by nlinarith
    linarith
  have hnum2 : (2 + 32 / α₀) ^ 2 *
      (12 / α₀ * ((76 * e / (α₀ / 8) ^ 2) ^ 2 + 81 * e ^ 2)) ≤ t ^ 2 := by
    have h1 : 76 * e / (α₀ / 8) ^ 2 = 4864 * α₀ ^ 2 * t / 10 ^ 6 := by
      rw [he_eq]; field_simp [hα0.ne']; ring
    have h2 : 2 + 32 / α₀ ≤ 34 / α₀ := by
      have h2a : 2 ≤ 2 / α₀ := by rw [le_div_iff₀ hα0]; linarith
      have h2b : 2 / α₀ + 32 / α₀ = 34 / α₀ := by ring
      linarith
    have h2sq : (2 + 32 / α₀) ^ 2 ≤ (34 / α₀) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h3 : (76 * e / (α₀ / 8) ^ 2) ^ 2 + 81 * e ^ 2 ≤ 3 * 10 ^ 7 * α₀ ^ 4 * t ^ 2 / 10 ^ 12 := by
      rw [h1, he_eq]
      have ha8 : α₀ ^ 8 ≤ α₀ ^ 4 := by nlinarith [sq_nonneg (α₀ ^ 2)]
      nlinarith [sq_nonneg t, sq_nonneg (α₀ ^ 2)]
    have h4 : 12 / α₀ * ((76 * e / (α₀ / 8) ^ 2) ^ 2 + 81 * e ^ 2) ≤
        36 * 10 ^ 7 * α₀ ^ 3 * t ^ 2 / 10 ^ 12 := by
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 12 / α₀)
      have hsimp : 12 / α₀ * (3 * 10 ^ 7 * α₀ ^ 4 * t ^ 2 / 10 ^ 12) =
          36 * 10 ^ 7 * α₀ ^ 3 * t ^ 2 / 10 ^ 12 := by field_simp [hα0.ne']; ring
      linarith
    have h5 : (34 / α₀) ^ 2 * (36 * 10 ^ 7 * α₀ ^ 3 * t ^ 2 / 10 ^ 12) =
        1156 * 36 * 10 ^ 7 / 10 ^ 12 * α₀ * t ^ 2 := by field_simp [hα0.ne']; ring
    have h6 : (2 + 32 / α₀) ^ 2 * (12 / α₀ * ((76 * e / (α₀ / 8) ^ 2) ^ 2 + 81 * e ^ 2)) ≤
        (34 / α₀) ^ 2 * (36 * 10 ^ 7 * α₀ ^ 3 * t ^ 2 / 10 ^ 12) :=
      mul_le_mul h2sq h4 (by positivity) (by positivity)
    rw [h5] at h6
    have h7 : 1156 * 36 * 10 ^ 7 / 10 ^ 12 * α₀ * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    linarith
  have hnum_err : (4 / α₀) * (4 * 10 ^ 9 * t / α₀ + 600 * e / α₀ ^ 2) ≤ (s / 4) ^ 2 := by
    have hsimp : (4 / α₀) * (4 * 10 ^ 9 * t / α₀ + 600 * e / α₀ ^ 2) =
        (16 * 10 ^ 9 / 10 ^ 12 + 2400 * α₀ ^ 3 / 10 ^ 18) * s ^ 2 := by
      dsimp only [t, e, scalarStepT, scalarStepE]
      field_simp [hα0.ne']; ring
    rw [hsimp]
    have hα3 : α₀ ^ 3 ≤ 1 := by nlinarith only [hα0, hα0_le, sq_nonneg α₀]
    nlinarith only [hα3, sq_nonneg s]
  exact ⟨ht_pos, he_pos, he_le1, ht_small, hnum1, hnum2, hnum_err⟩

/-- Single peeling step combining Sections 6.3–6.6 (`choose_four_cosets`,
`factor_phase_on_cosets`, `local_coset_phase_approx`, `transport_step`). -/
lemma scalar_peel_step {p n Ke : ℕ} [Fact p.Prime] (hKe : 1 ≤ Ke)
    {α₀ t e : ℝ} (hα0 : 0 < α₀) (hα0_le : α₀ ≤ 1)
    (ht_pos : 0 < t) (he_pos : 0 < e) (he_le1 : e ≤ 1) (ht_small : 2500 * t ≤ 1)
    (hnum1 : (38 * e / (α₀ / 8) ^ 2) ^ 2 ≤ α₀ / 8)
    (hnum2 : (2 + 32 / α₀) ^ 2 *
      (12 / α₀ * ((76 * e / (α₀ / 8) ^ 2) ^ 2 + 81 * e ^ 2)) ≤ t ^ 2)
    (ϕ c ce : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (m' : (Fin n → ZMod p) → ℂ)
    (gh : (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hϕ : ∀ z, ‖ϕ z‖ = 1) (hc_bd : ∀ z, ‖c z‖ ≤ 1) (hm'_bd : ∀ d, ‖m' d‖ ≤ 1)
    (hcube_E : α₀ ≤ cubeAvg (fun z => c z * m' (z.1 - z.2) * ϕ z))
    (hce_bd : ∀ z, ‖ce z‖ ≤ 1) (hce_step : IsStep Ke ce)
    (hce_err : ravg (fun z => ‖c z - ce z‖ ^ 2) ≤ e ^ 2)
    (hgh_bd : ∀ h z, ‖gh h z‖ ≤ 1) (hgh_step : ∀ h, IsStep Ke (gh h))
    (hgh_err : ravg (fun h => ravg (fun z =>
      ‖ϕ z * star (ϕ (z + (h, h))) - gh h z‖ ^ 2)) ≤ e ^ 2)
    (h_stab : ∀ (K : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥K]
      (a0 b0 : Fin n → ZMod p) (g : ↥K × ↥K → ℂ), (∀ z, ‖g z‖ ≤ 1) →
      ∃ (u v w : (Fin n → ZMod p) → ℂ)
        (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
        ravg (fun z : ↥K × ↥K =>
          ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
            ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
        32768 * (1 - cubeAvg g)) :
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := Ke ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    let G := Fin n → ZMod p
    ∃ (Vd : G → Prop) (q : ℝ) (v1 : G × G → ℂ) (E1 : TestExpansion p n),
      0 < q ∧ ((p : ℝ) ^ J)⁻¹ ≤ q ∧
      (∀ z, ‖v1 z‖ ≤ 1) ∧
      (∀ z, ¬ Vd (z.1 - z.2) → v1 z = 0) ∧
      (∀ z, E1.eval z = v1 z) ∧
      E1.cost ≤ q⁻¹ * (Ke : ℝ) * (S : ℝ) ∧
      ravg (fun z : G × G => if Vd (z.1 - z.2) then ‖ϕ z - v1 z‖ ^ 2 else 0) ≤
        q * (2 * (2 * 10 ^ 9 * t / α₀) + 2 * (300 * e / α₀ ^ 2)) ∧
      q * (α₀ / 4) ≤ ravg (fun d : G => if Vd d then ‖m' d‖ ^ 2 else 0) := by
  intro Q S J G
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ hKe
  let pJ : ℝ := (p : ℝ) ^ J
  have hpJ_pos : 0 < pJ := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) J
  obtain ⟨H, x0, x1, y0, y1, Pa0, Pa1, Pb0, Pb1, ψ, ψ', hH_card, hψ, hψ', hψ'_meas,
    hw0_H, hZ_H, hψ_ψ', hΔψ⟩ :=
    choose_four_cosets hα0 hα0_le ht_pos he_pos he_le1 hnum1 hnum2
      ϕ c ce m' gh hϕ hc_bd hm'_bd hcube_E hce_bd hce_step hce_err hgh_bd hgh_step hgh_err
  let r00 : ↥H → ↥H × ↥H → ℂ := fun h z =>
    ϕ (x0 + z.1.1, y0 + z.2.1) * star (ϕ (x0 + z.1.1 + h.1, y0 + z.2.1 + h.1))
  let r01 : ↥H → ↥H × ↥H → ℂ := fun h z =>
    star (ϕ (x0 + z.1.1, y1 + z.2.1) * star (ϕ (x0 + z.1.1 + h.1, y1 + z.2.1 + h.1)))
  let r10 : ↥H → ↥H × ↥H → ℂ := fun h z =>
    star (ϕ (x1 + z.1.1, y0 + z.2.1) * star (ϕ (x1 + z.1.1 + h.1, y0 + z.2.1 + h.1)))
  let r11 : ↥H → ↥H × ↥H → ℂ := fun h z =>
    ϕ (x1 + z.1.1, y1 + z.2.1) * star (ϕ (x1 + z.1.1 + h.1, y1 + z.2.1 + h.1))
  obtain ⟨H', hH', Θs, d00, d01, d10, d11, d00t, hH'_card, hΘs, hΘs_inv,
    hd00, hd01, hd10, hd11, hd00t, hd00t_meas, hψ_fact, hd00_err⟩ :=
    factor_phase_on_cosets ht_pos Pa0 Pa1 Pb0 Pb1 ψ ψ' hψ hψ' hψ'_meas hψ_ψ'
      r00 r01 r10 r11
      (fun h z => by simp [r00, hϕ]) (fun h z => by simp [r01, hϕ])
      (fun h z => by simp [r10, hϕ]) (fun h z => by simp [r11, hϕ]) hΔψ
  let Z : G × G → ℝ := fun z' =>
    ravg (fun h : G => ‖gh h (z'.1 - h, z'.2 - h) -
      ϕ (z'.1 - h, z'.2 - h) * star (ϕ z')‖ ^ 2)
  obtain ⟨aS, bS, v0, E0, hv0_bd, hv0_supp, hE0_eval, hE0_cost, hw0_C, hZ_C, hϕ_v0⟩ :=
    local_coset_phase_approx hS_pos hH' hα0 ht_pos he_pos ht_small x0 x1 y0 y1 Pa0 Pb0
      ϕ hϕ m' hm'_bd Z (fun _ => ravg_nonneg fun _ => sq_nonneg _)
      ψ Θs d00 d01 d10 d11 d00t hψ hΘs hΘs_inv hd00 hd01 hd10 hd11 hd00t hd00t_meas
      hw0_H hZ_H hψ_fact hd00_err hΔψ h_stab
  obtain ⟨v1, E1, hv1_bd, hv1_supp, hE1_eval, hE1_cost, hv1_err, hmass_drop⟩ :=
    transport_step H' aS bS ϕ hϕ gh hgh_bd hgh_step m' v0 E0 hv0_bd hv0_supp
      hE0_eval hE0_cost hϕ_v0 hZ_C hw0_C
  let q : ℝ := (Fintype.card ↥H' : ℝ) / (Fintype.card G : ℝ)
  let Vd : G → Prop := fun d => d - (aS - bS) ∈ H'
  have hG_le_H' : Fintype.card G ≤ Fintype.card ↥H' * p ^ J := by
    calc Fintype.card G
        ≤ Fintype.card ↥H * p ^ (4 * Nat.floor (4 * (S : ℝ) / e ^ 2)) := hH_card
      _ ≤ (Fintype.card ↥H' * p ^ (12 * Nat.floor (6 * (S : ℝ) / t ^ 2))) *
            p ^ (4 * Nat.floor (4 * (S : ℝ) / e ^ 2)) :=
          Nat.mul_le_mul_right _ hH'_card
      _ = Fintype.card ↥H' * p ^ J := by
          rw [mul_assoc, ← pow_add]; congr 2; dsimp only [J]; omega
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hq_ge : pJ⁻¹ ≤ q := by
    have hR : (Fintype.card G : ℝ) ≤ (Fintype.card ↥H' : ℝ) * pJ := by
      have := Nat.cast_le (α := ℝ).mpr hG_le_H'
      simpa [pJ] using this
    rw [inv_le_iff_one_le_mul₀' hpJ_pos]
    dsimp only [q]
    rw [mul_div_assoc', one_le_div (Nat.cast_pos.mpr Fintype.card_pos)]
    linarith
  exact ⟨Vd, q, v1, E1, hq_pos, hq_ge, hv1_bd, hv1_supp, hE1_eval, hE1_cost, hv1_err, hmass_drop⟩

/-- Paper Proposition 6.3 (`scalar_coset_approximation`):
if every non-negligible diagonal restriction of `c * m * ϕ` has `cubeAvg ≥ α₀`, and `c`, `ρ_h`
have `Ke`-step (resp. `Ks`-step) approximations at precision `e = scalarStepE α₀ s` (resp. `s/4`),
then `c * m * ϕ` is approximated within `s` in `L²` by a `TestExpansion` of cost bounded
independently of `n`. -/
lemma scalar_coset_approximation {p n Ke Ks : ℕ} [Fact p.Prime] (hKe : 1 ≤ Ke)
    {s α₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α₀) (hα0_le : α₀ ≤ 1)
    (ϕ c ce cs : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (ω : (Fin n → ZMod p) → ℝ) (m : (Fin n → ZMod p) → ℂ)
    (gh : (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hϕ : ∀ z, ‖ϕ z‖ = 1)
    (hc : ∀ a b, ‖c (a, b)‖ ≤ ω (a - b))
    (hω0 : ∀ d, 0 ≤ ω d) (hω1 : ∀ d, ω d ≤ 1)
    (hm : ∀ d, ‖m d‖ ≤ 1)
    (hcube : ∀ (E : (Fin n → ZMod p) → Prop),
      (s / 2) ^ 2 ≤ ravg (fun d : Fin n → ZMod p => if E d then (ω d * ‖m d‖) ^ 2 else 0) →
      α₀ ≤ cubeAvg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        c z * (if E (z.1 - z.2) then m (z.1 - z.2) else 0) * ϕ z))
    (hce_bd : ∀ z, ‖ce z‖ ≤ 1) (hce_step : IsStep Ke ce)
    (hce_err : ravg (fun z => ‖c z - ce z‖ ^ 2) ≤ (scalarStepE α₀ s) ^ 2)
    (hcs_bd : ∀ z, ‖cs z‖ ≤ 1) (hcs_step : IsStep Ks cs)
    (hcs_err : ravg (fun z => ‖c z - cs z‖ ^ 2) ≤ (s / 4) ^ 2)
    (hgh_bd : ∀ h z, ‖gh h z‖ ≤ 1) (hgh_step : ∀ h, IsStep Ke (gh h))
    (hgh_err : ravg (fun h => ravg (fun z =>
      ‖ϕ z * star (ϕ (z + (h, h))) - gh h z‖ ^ 2)) ≤ (scalarStepE α₀ s) ^ 2)
    (h_stab : ∀ (K : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥K]
      (a0 b0 : Fin n → ZMod p) (g : ↥K × ↥K → ℂ), (∀ z, ‖g z‖ ≤ 1) →
      ∃ (u v w : (Fin n → ZMod p) → ℂ)
        (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
        ravg (fun z : ↥K × ↥K =>
          ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
            ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
        32768 * (1 - cubeAvg g)) :
    let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := Ke ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    ∃ Exp : TestExpansion p n,
      Exp.cost ≤ 4 * (Ks : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (Ke : ℝ) ∧
      ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖c z * m (z.1 - z.2) * ϕ z - Exp.eval z‖ ^ 2) ≤ s ^ 2 := by
  intro t e Q S J
  let G := Fin n → ZMod p
  obtain ⟨ht_pos, he_pos, he_le1, ht_small, hnum1, hnum2, hnum_err⟩ :=
    scalarStep_params hs0 hs1 hα0 hα0_le
  have hc_bd : ∀ z : G × G, ‖c z‖ ≤ 1 := fun ⟨a, b⟩ => (hc a b).trans (hω1 (a - b))
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ hKe
  let errStep : ℝ := 4 * 10 ^ 9 * t / α₀ + 600 * e / α₀ ^ 2
  have herrStep_nn : 0 ≤ errStep := by dsimp only [errStep]; positivity
  let pJ : ℝ := (p : ℝ) ^ J
  have hpJ_pos : 0 < pJ := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) J
  let stepDrop : ℝ := pJ⁻¹ * (α₀ / 4)
  have hstepDrop_pos : 0 < stepDrop := by positivity
  -- Inductive peeling of diagonals by `fuel : ℕ`.
  have hpeel : ∀ (fuel : ℕ) (E : G → Prop),
      ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) ≤ (fuel : ℝ) * stepDrop →
      ∃ (E_rem : G → Prop) (v : G × G → ℂ) (Ev : TestExpansion p n),
        (∀ d, E_rem d → E d) ∧
        ravg (fun d : G => if E_rem d then (ω d * ‖m d‖) ^ 2 else 0) < (s / 2) ^ 2 ∧
        (∀ z, ‖v z‖ ≤ 1) ∧
        (∀ z, (¬ E (z.1 - z.2) ∨ E_rem (z.1 - z.2)) → v z = 0) ∧
        (∀ z, Ev.eval z = v z) ∧
        Ev.cost ≤ (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
          ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) * (pJ ^ 2 * (Ke : ℝ) * (S : ℝ)) ∧
        ravg (fun z : G × G =>
          if E (z.1 - z.2) ∧ ¬ E_rem (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - v z‖ ^ 2 else 0) ≤
          (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
            ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) * errStep := by
    intro fuel
    induction fuel with
    | zero =>
      intro E hfuel
      have h0 : ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) ≤ 0 := by simpa using hfuel
      have hωm : ravg (fun d : G => if E d then (ω d * ‖m d‖) ^ 2 else 0) < (s / 2) ^ 2 := by
        have hle : ravg (fun d : G => if E d then (ω d * ‖m d‖) ^ 2 else 0) ≤
            ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) := by
          refine ravg_mono fun d => ?_
          by_cases hE : E d
          · rw [ite_eq_left hE, ite_eq_left hE, mul_pow]
            have hωsq : (ω d) ^ 2 ≤ 1 := by nlinarith only [hω0 d, hω1 d]
            nlinarith only [hωsq, sq_nonneg ‖m d‖]
          · simp [hE]
        have hs2 : 0 < (s / 2) ^ 2 := by positivity
        linarith only [h0, hle, hs2]
      refine ⟨E, fun _ => 0, [], fun _ h => h, hωm, fun _ => by simp, fun _ _ => rfl,
        fun _ => by simp [TestExpansion.eval], by simp [TestExpansion.cost], ?_⟩
      have hLHS : ravg (fun z : G × G =>
          if E (z.1 - z.2) ∧ ¬ E (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - 0‖ ^ 2 else 0) = 0 :=
        (ravg_congr fun z => by simp).trans ravg_zero
      rw [hLHS, sub_self, mul_zero, zero_mul]
    | succ k ih =>
      intro E hfuel
      by_cases hdone : ravg (fun d : G => if E d then (ω d * ‖m d‖) ^ 2 else 0) < (s / 2) ^ 2
      · refine ⟨E, fun _ => 0, [], fun _ h => h, hdone, fun _ => by simp, fun _ _ => rfl,
          fun _ => by simp [TestExpansion.eval], by simp [TestExpansion.cost], ?_⟩
        have hLHS : ravg (fun z : G × G =>
            if E (z.1 - z.2) ∧ ¬ E (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - 0‖ ^ 2 else 0) = 0 :=
          (ravg_congr fun z => by simp).trans ravg_zero
        rw [hLHS, sub_self, mul_zero, zero_mul]
      · push Not at hdone
        let m' : G → ℂ := fun d => if E d then m d else 0
        have hm'_bd : ∀ d, ‖m' d‖ ≤ 1 := fun d => by
          dsimp only [m']; split_ifs
          · exact hm d
          · simp
        have hcube_E : α₀ ≤ cubeAvg (fun z => c z * m' (z.1 - z.2) * ϕ z) := hcube E hdone
        obtain ⟨Vd, q, v1, E1, hq_pos, hq_ge, hv1_bd, hv1_supp, hE1_eval, hE1_cost, hv1_err,
          hmass_drop⟩ :=
          scalar_peel_step hKe hα0 hα0_le ht_pos he_pos he_le1 ht_small hnum1 hnum2
            ϕ c ce m' gh hϕ hc_bd hm'_bd hcube_E hce_bd hce_step hce_err
            hgh_bd hgh_step hgh_err h_stab
        have hq_inv_le : q⁻¹ ≤ pJ := by
          rw [inv_le_comm₀ hq_pos hpJ_pos]; exact hq_ge
        -- Peel `Vd` from `E`: define `E' d := E d ∧ ¬ Vd d`.
        let E' : G → Prop := fun d => E d ∧ ¬ Vd d
        have hmass_split : ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
            ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0) =
            ravg (fun d : G => if Vd d then ‖m' d‖ ^ 2 else 0) := by
          rw [← ravg_sub]
          refine ravg_congr fun d => ?_
          dsimp only [E', m']
          by_cases hE : E d <;> by_cases hV : Vd d <;> simp [hE, hV]
        have hΔ_ge : q * (α₀ / 4) ≤ ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
            ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0) := by
          rw [hmass_split]; exact hmass_drop
        have hfuel' : ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0) ≤ (k : ℝ) * stepDrop := by
          have h1 : stepDrop ≤ q * (α₀ / 4) :=
            mul_le_mul_of_nonneg_right hq_ge (by positivity)
          have hcast : ((k + 1 : ℕ) : ℝ) * stepDrop = (k : ℝ) * stepDrop + stepDrop := by
            push_cast; ring
          linarith
        -- Apply induction hypothesis to `E'`.
        obtain ⟨E_rem, v_rest, Ev_rest, hsub', hrem_lt, hv_rest_bd, hv_rest_supp,
          hEv_rest_eval, hEv_rest_cost, hv_rest_err⟩ := ih E' (by convert hfuel')
        -- Combine `m' * v1` (supported on `E ∧ Vd`) with `v_rest` (supported on `E' \ E_rem`).
        let E1_m : TestExpansion p n := E1.mulDiag m' hm'_bd
        let Ev : TestExpansion p n := E1_m ++ Ev_rest
        let v : G × G → ℂ := fun z => m' (z.1 - z.2) * v1 z + v_rest z
        have hEv_eval : ∀ z, Ev.eval z = v z := fun z => by
          dsimp only [Ev, E1_m, v]
          rw [TestExpansion.eval_append, TestExpansion.eval_mulDiag, hE1_eval, hEv_rest_eval]
        have hv_bd : ∀ z, ‖v z‖ ≤ 1 := by
          intro z
          dsimp only [v]
          by_cases h1 : E' (z.1 - z.2)
          · have hnv : ¬ Vd (z.1 - z.2) := h1.2
            rw [hv1_supp z hnv, mul_zero, zero_add]
            exact hv_rest_bd z
          · rw [hv_rest_supp z (Or.inl h1), add_zero, norm_mul]
            exact mul_le_one_of_le_one (hm'_bd _) (norm_nonneg _) (hv1_bd z)
        have hv_supp : ∀ z, (¬ E (z.1 - z.2) ∨ E_rem (z.1 - z.2)) → v z = 0 := by
          intro z hz
          dsimp only [v]
          rcases hz with hne | hrem
          · have hne' : ¬ E' (z.1 - z.2) := fun h => hne h.1
            rw [hv_rest_supp z (Or.inl hne'), add_zero]
            simp [m', hne]
          · have hE' : E' (z.1 - z.2) := hsub' _ hrem
            rw [hv1_supp z hE'.2, mul_zero, zero_add, hv_rest_supp z (Or.inr hrem)]
        have hcost_step : E1_m.cost ≤ (4 / α₀) *
            (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0)) *
            (pJ ^ 2 * (Ke : ℝ) * (S : ℝ)) := by
          dsimp only [E1_m]
          rw [TestExpansion.cost_mulDiag]
          have hq_le_Δ : q ≤ (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0)) := by
            have h1 : (4 / α₀) * (q * (α₀ / 4)) = q := by field_simp [hα0.ne']
            nlinarith only [h1, mul_le_mul_of_nonneg_left hΔ_ge (by positivity : 0 ≤ 4 / α₀)]
          have h1 : q⁻¹ ≤ pJ ^ 2 * q := by
            have : q⁻¹ * q⁻¹ ≤ pJ * pJ := mul_le_mul hq_inv_le hq_inv_le (by positivity) hpJ_pos.le
            have h2 : q⁻¹ = (q⁻¹ * q⁻¹) * q := by field_simp [hq_pos.ne']
            rw [h2, sq]; exact mul_le_mul_of_nonneg_right this hq_pos.le
          have h2 : q⁻¹ ≤ (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0)) * pJ ^ 2 := by
            nlinarith only [h1, mul_le_mul_of_nonneg_left hq_le_Δ (sq_nonneg pJ)]
          have hKS : 0 ≤ (Ke : ℝ) * (S : ℝ) := by positivity
          calc E1.cost ≤ q⁻¹ * (Ke : ℝ) * (S : ℝ) := hE1_cost
            _ = q⁻¹ * ((Ke : ℝ) * (S : ℝ)) := by ring
            _ ≤ ((4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
                  ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0)) * pJ ^ 2) *
                ((Ke : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_right h2 hKS
            _ = _ := by ring
        have hEv_cost : Ev.cost ≤ (4 / α₀) *
            (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) *
            (pJ ^ 2 * (Ke : ℝ) * (S : ℝ)) := by
          dsimp only [Ev]
          rw [TestExpansion.cost_append]
          have hEv_rest_cost' : Ev_rest.cost ≤ (4 / α₀) *
              (ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0) -
                ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) *
              (pJ ^ 2 * (Ke : ℝ) * (S : ℝ)) := by convert hEv_rest_cost
          linarith only [hcost_step, hEv_rest_cost']
        have hEv_err : ravg (fun z : G × G =>
            if E (z.1 - z.2) ∧ ¬ E_rem (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - v z‖ ^ 2 else 0) ≤
            (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) * errStep := by
          have hpt : ∀ z : G × G,
              (if E (z.1 - z.2) ∧ ¬ E_rem (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - v z‖ ^ 2 else 0) ≤
              (if Vd (z.1 - z.2) then ‖ϕ z - v1 z‖ ^ 2 else 0) +
              (if E' (z.1 - z.2) ∧ ¬ E_rem (z.1 - z.2) then
                ‖m (z.1 - z.2) * ϕ z - v_rest z‖ ^ 2 else 0) := by
            intro z
            dsimp only [v, E']
            by_cases hE : E (z.1 - z.2)
            · by_cases hrem : E_rem (z.1 - z.2)
              · simp [hE, hrem]; split_ifs <;> positivity
              · by_cases hV : Vd (z.1 - z.2)
                · rw [ite_eq_left ⟨hE, hrem⟩, ite_eq_left hV, ite_eq_right (fun h => h.1.2 hV), add_zero]
                  have hne' : ¬ E' (z.1 - z.2) := fun h => h.2 hV
                  rw [hv_rest_supp z (Or.inl hne'), add_zero]
                  have hm'eq : m' (z.1 - z.2) = m (z.1 - z.2) := by simp [m', hE]
                  rw [hm'eq, ← mul_sub, norm_mul, mul_pow]
                  have hm2 : ‖m (z.1 - z.2)‖ ^ 2 ≤ 1 := by
                    nlinarith only [hm (z.1 - z.2), norm_nonneg (m (z.1 - z.2))]
                  nlinarith only [hm2, sq_nonneg ‖ϕ z - v1 z‖]
                · rw [ite_eq_left ⟨hE, hrem⟩, ite_eq_right hV, ite_eq_left ⟨⟨hE, hV⟩, hrem⟩, zero_add]
                  rw [hv1_supp z hV, mul_zero, zero_add]
            · simp [hE]; split_ifs <;> positivity
          have hq_le_Δ : q ≤ (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0)) := by
            have h1 : (4 / α₀) * (q * (α₀ / 4)) = q := by field_simp [hα0.ne']
            nlinarith only [h1, mul_le_mul_of_nonneg_left hΔ_ge (by positivity : 0 ≤ 4 / α₀)]
          have herr1 : q * (2 * (2 * 10 ^ 9 * t / α₀) + 2 * (300 * e / α₀ ^ 2)) ≤
              (4 / α₀) * (ravg (fun d : G => if E d then ‖m d‖ ^ 2 else 0) -
                ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0)) * errStep := by
            have hEq : 2 * (2 * 10 ^ 9 * t / α₀) + 2 * (300 * e / α₀ ^ 2) = errStep := by
              dsimp only [errStep]; ring
            rw [hEq]
            exact mul_le_mul_of_nonneg_right hq_le_Δ herrStep_nn
          have hsum := (ravg_mono hpt).trans_eq (ravg_add _ _)
          have hv_rest_err' : ravg (fun z : G × G =>
              if E' (z.1 - z.2) ∧ ¬ E_rem (z.1 - z.2) then
                ‖m (z.1 - z.2) * ϕ z - v_rest z‖ ^ 2 else 0) ≤
              (4 / α₀) * (ravg (fun d : G => if E' d then ‖m d‖ ^ 2 else 0) -
                ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) * errStep := by
            convert hv_rest_err
          linarith only [hsum, hv1_err, herr1, hv_rest_err']
        exact ⟨E_rem, v, Ev, fun d hd => (hsub' d hd).1, hrem_lt, hv_bd, hv_supp,
          hEv_eval, hEv_cost, hEv_err⟩
  -- Invoke `hpeel` with `E = fun _ => True` and `fuel = Nat.ceil (stepDrop⁻¹)`.
  let fuel0 : ℕ := Nat.ceil stepDrop⁻¹
  have hfuel0 : ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) ≤ (fuel0 : ℝ) * stepDrop := by
    have hle1 : ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) ≤ 1 := by
      simp only [↓reduceIte]
      rw [← ravg_const (α := G) (1 : ℝ)]
      exact ravg_mono fun d => by nlinarith only [hm d, norm_nonneg (m d)]
    have h1 : 1 ≤ (fuel0 : ℝ) * stepDrop := by
      have hc0 : stepDrop⁻¹ ≤ (fuel0 : ℝ) := Nat.le_ceil _
      have := mul_le_mul_of_nonneg_right hc0 hstepDrop_pos.le
      rwa [inv_mul_cancel₀ hstepDrop_pos.ne'] at this
    linarith
  obtain ⟨E_rem, v, Ev, _, hrem_lt, hv_bd, hv_supp, hEv_eval, hEv_cost, hv_err⟩ :=
    hpeel fuel0 (fun _ => True) (by convert hfuel0)
  -- Multiply `Ev` by `Ecs` (step expansion for `cs`).
  obtain ⟨Ecs, hEcs_eval, hEcs_cost⟩ := TestExpansion.of_isStep hcs_bd hcs_step
  refine ⟨Ecs.mul Ev, ?_, ?_⟩
  · -- Cost bound: `≤ 4 * Ks / α₀ * p^(2*J) * S * Ke`.
    rw [TestExpansion.cost_mul]
    have hdiff_le1 : ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) -
        ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0) ≤ 1 := by
      have h1 : ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) ≤ 1 := by
        simp only [↓reduceIte]; rw [← ravg_const (α := G) (1 : ℝ)]
        exact ravg_mono fun d => by nlinarith only [hm d, norm_nonneg (m d)]
      have h2 : 0 ≤ ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0) :=
        ravg_nonneg fun _ => by split_ifs <;> positivity
      linarith only [h1, h2]
    have hEv_le : Ev.cost ≤ 4 / α₀ * (pJ ^ 2 * (Ke : ℝ) * (S : ℝ)) := by
      have hEv_cost' : Ev.cost ≤ (4 / α₀) *
          (ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) -
            ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) *
          (pJ ^ 2 * (Ke : ℝ) * (S : ℝ)) := by convert hEv_cost
      have hmul := mul_le_mul_of_nonneg_left hdiff_le1 (by positivity : 0 ≤ 4 / α₀)
      have hmul2 :=
        mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ pJ ^ 2 * (Ke : ℝ) * (S : ℝ))
      linarith only [hEv_cost', hmul2]
    have hp2J : pJ ^ 2 = (p : ℝ) ^ (2 * J) := by dsimp only [pJ]; rw [← pow_mul, mul_comm]
    calc Ecs.cost * Ev.cost
        ≤ (Ks : ℝ) * (4 / α₀ * (pJ ^ 2 * (Ke : ℝ) * (S : ℝ))) :=
          mul_le_mul hEcs_cost hEv_le Ev.cost_nonneg (Nat.cast_nonneg _)
      _ = 4 * (Ks : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (Ke : ℝ) := by rw [hp2J]; ring
  · -- Total `L²` error `≤ s` (Paper Sec 6.6: `s/4 + s/2 + s/4 = s`).
    have herr_removed : Real.sqrt (ravg (fun z : G × G =>
        if ¬ E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0)) ≤
        s / 4 := by
      have hpt : ∀ z : G × G,
          (if ¬ E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) ≤
          (if True ∧ ¬ E_rem (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - v z‖ ^ 2 else 0) := by
        intro z
        by_cases hrem : E_rem (z.1 - z.2)
        · simp [hrem]
        · rw [ite_eq_left hrem, ite_eq_left ⟨trivial, hrem⟩]
          have hfac : c z * m (z.1 - z.2) * ϕ z - c z * v z = c z * (m (z.1 - z.2) * ϕ z - v z)
            := by
            ring
          rw [hfac, norm_mul, mul_pow]
          have hc2 : ‖c z‖ ^ 2 ≤ 1 := by nlinarith only [hc_bd z, norm_nonneg (c z)]
          nlinarith only [hc2, sq_nonneg ‖m (z.1 - z.2) * ϕ z - v z‖]
      have hdiff_le1 : ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) -
          ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0) ≤ 1 := by
        have h1 : ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) ≤ 1 := by
          simp only [↓reduceIte]; rw [← ravg_const (α := G) (1 : ℝ)]
          exact ravg_mono fun d => by nlinarith only [hm d, norm_nonneg (m d)]
        have h2 : 0 ≤ ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0) :=
          ravg_nonneg fun _ => by split_ifs <;> positivity
        linarith only [h1, h2]
      have hle : ravg (fun z : G × G =>
          if ¬ E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) ≤
          (s / 4) ^ 2 := by
        have hv_err' : ravg (fun z : G × G =>
            if True ∧ ¬ E_rem (z.1 - z.2) then ‖m (z.1 - z.2) * ϕ z - v z‖ ^ 2 else 0) ≤
            (4 / α₀) * (ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) -
              ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) * errStep := by
          convert hv_err
        have h1 := (ravg_mono hpt).trans hv_err'
        have h2 : (4 / α₀) * (ravg (fun d : G => if True then ‖m d‖ ^ 2 else 0) -
            ravg (fun d : G => if E_rem d then ‖m d‖ ^ 2 else 0)) * errStep ≤
            (4 / α₀) * errStep := by
          have := mul_le_mul_of_nonneg_left hdiff_le1 (by positivity : 0 ≤ 4 / α₀)
          have := mul_le_mul_of_nonneg_right this herrStep_nn
          linarith only [this]
        have hnum_err' : (4 / α₀) * errStep ≤ (s / 4) ^ 2 := hnum_err
        linarith only [h1, h2, hnum_err']
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    have herr_rem : Real.sqrt (ravg (fun z : G × G =>
        if E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0)) ≤
        s / 2 := by
      have hpt : ∀ z : G × G,
          (if E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) ≤
          (if E_rem (z.1 - z.2) then (ω (z.1 - z.2) * ‖m (z.1 - z.2)‖) ^ 2 else 0) := by
        intro z
        by_cases hrem : E_rem (z.1 - z.2)
        · rw [ite_eq_left hrem, ite_eq_left hrem, hv_supp z (Or.inr hrem), mul_zero, sub_zero,
            norm_mul, norm_mul, hϕ z, mul_one]
          have h1 := hc z.1 z.2
          have h2 : ‖c z‖ * ‖m (z.1 - z.2)‖ ≤ ω (z.1 - z.2) * ‖m (z.1 - z.2)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          exact sq_le_sq' (by linarith [mul_nonneg (norm_nonneg (c z)) (norm_nonneg (m (z.1 -
            z.2)))]) h2
        · simp [hrem]
      have hdiag : ravg (fun z : G × G =>
          if E_rem (z.1 - z.2) then (ω (z.1 - z.2) * ‖m (z.1 - z.2)‖) ^ 2 else 0) =
          ravg (fun d : G => if E_rem d then (ω d * ‖m d‖) ^ 2 else 0) := by
        rw [ravg_prod, ravg_comm]
        have hpt2 : ∀ y : G, ravg (fun x : G =>
            if E_rem (x - y) then (ω (x - y) * ‖m (x - y)‖) ^ 2 else 0) =
            ravg (fun d : G => if E_rem d then (ω d * ‖m d‖) ^ 2 else 0) := by
          intro y
          have := ravg_add_right (-y) (fun d : G => if E_rem d then (ω d * ‖m d‖) ^ 2 else 0)
          rw [← this]; refine ravg_congr fun x => by simp [sub_eq_add_neg]
        simp_rw [hpt2, ravg_const]
      have hle : ravg (fun z : G × G =>
          if E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) ≤
          (s / 2) ^ 2 :=
        (ravg_mono hpt).trans (hdiag.symm ▸ hrem_lt.le)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    have herr_cv : Real.sqrt (ravg (fun z : G × G => ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2)) ≤
        3 * s / 4 := by
      have hsplit : ravg (fun z : G × G => ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2) =
          ravg (fun z : G × G =>
            if ¬ E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) +
          ravg (fun z : G × G =>
            if E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) := by
        rw [← ravg_add]; refine ravg_congr fun z => by by_cases h : E_rem (z.1 - z.2) <;> simp [h]
      rw [hsplit]
      have h1 : ravg (fun z : G × G =>
          if ¬ E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) ≤
          (s / 4) ^ 2 := by
        have hnn := ravg_nonneg (f := fun z : G × G =>
          if ¬ E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0)
          (fun _ => by split_ifs <;> positivity)
        rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) herr_removed 2
      have h2 : ravg (fun z : G × G =>
          if E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0) ≤
          (s / 2) ^ 2 := by
        have hnn := ravg_nonneg (f := fun z : G × G =>
          if E_rem (z.1 - z.2) then ‖c z * m (z.1 - z.2) * ϕ z - c z * v z‖ ^ 2 else 0)
          (fun _ => by split_ifs <;> positivity)
        rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) herr_rem 2
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h1, h2, sq_nonneg s]⟩
    have herr_cs : Real.sqrt (ravg (fun z : G × G => ‖c z * v z - (Ecs.mul Ev).eval z‖ ^ 2)) ≤
        s / 4 := by
      have hle : ravg (fun z : G × G => ‖c z * v z - (Ecs.mul Ev).eval z‖ ^ 2) ≤ (s / 4) ^ 2 := by
        refine (ravg_mono fun z => ?_).trans hcs_err
        rw [TestExpansion.eval_mul, hEcs_eval, hEv_eval, ← sub_mul, norm_mul, mul_pow]
        have hv2 : ‖v z‖ ^ 2 ≤ 1 := by nlinarith only [hv_bd z, norm_nonneg (v z)]
        nlinarith only [hv2, sq_nonneg ‖c z - cs z‖]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    have htot : Real.sqrt (ravg (fun z : G × G =>
        ‖c z * m (z.1 - z.2) * ϕ z - (Ecs.mul Ev).eval z‖ ^ 2)) ≤ s :=
      (sqrt_ravg_norm_sub_le (fun z => c z * m (z.1 - z.2) * ϕ z)
        (fun z => c z * v z) (fun z => (Ecs.mul Ev).eval z)).trans
        (by linarith only [herr_cv, herr_cs])
    have hnn := ravg_nonneg (f := fun z : G × G =>
      ‖c z * m (z.1 - z.2) * ϕ z - (Ecs.mul Ev).eval z‖ ^ 2) (fun _ => sq_nonneg _)
    rw [← Real.sq_sqrt hnn]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (ravg (fun z : G × G =>
      ‖c z * m (z.1 - z.2) * ϕ z - (Ecs.mul Ev).eval z‖ ^ 2))]) htot

end Sec66TransportAndMain


end ScalarCosetApproximation

end Green55
