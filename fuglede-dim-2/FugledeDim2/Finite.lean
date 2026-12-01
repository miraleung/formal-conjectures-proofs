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

public import FugledeDim2.Defs
public import Mathlib

@[expose] public section

namespace Fuglede

/-
# Finite spectral non-tiling counterexample in `ZMod 60 × ZMod 12`

Formalization of Section 4 of Tao Zhang, *Both directions of Fuglede's conjecture fail in
dimension two* (`arXiv:2607.15632`).

We construct explicit 60-element sets `A_plus, Λ_plus : Finset (ZMod 60 × ZMod 12)` such that
`Λ_plus` is an orthogonal spectrum of `A_plus` (`Λ_plus_orth`), while `A_plus` does not tile
`ZMod 60 × ZMod 12` by translation (`A_plus_not_tiles`).
-/

namespace FugledeDim2.Finite

open scoped Matrix BigOperators

/- ### Group abbreviations and seed sets in `ZMod 12 × ZMod 12` -/

abbrev G60_12 := ZMod 60 × ZMod 12
abbrev H12 := ZMod 12 × ZMod 12
abbrev K12_5 := H12 × ZMod 5

/-- Seed function `f : ZMod 12 → ZMod 12` with values `(0,5,0,7,9,2,10,4,7,8,10,10)`. -/
def f (y : ZMod 12) : ZMod 12 :=
  match y.val with
  | 0 => 0
  | 1 => 5
  | 2 => 0
  | 3 => 7
  | 4 => 9
  | 5 => 2
  | 6 => 10
  | 7 => 4
  | 8 => 7
  | 9 => 8
  | 10 => 10
  | _ => 10

/-- Graph `E = {(f(y), y) : y ∈ ZMod 12}` in `ZMod 12 × ZMod 12`. -/
def E : Finset H12 :=
  Finset.univ.image (fun y : ZMod 12 => (f y, y))

/-- Vertical subgroup `V₀ = {(0, k) : k ∈ ZMod 12}`. -/
def V₀ : Finset H12 :=
  Finset.univ.image (fun k : ZMod 12 => ((0 : ZMod 12), k))

/-- Diagonal subgroup `V₁ = {(k, k) : k ∈ ZMod 12}`. -/
def V₁ : Finset H12 :=
  Finset.univ.image (fun k : ZMod 12 => (k, k))

/-- Subgroup `H₀ = ⟨(4, 2)⟩ ⊆ ZMod 12 × ZMod 12` of order 6. -/
def H₀ : Finset H12 :=
  Finset.univ.image (fun k : ZMod 6 => (((4 * k.val : ℕ) : ZMod 12), ((2 * k.val : ℕ) : ZMod 12)))

/-- Parametrization of `V₂ = H₀ ∪ ((1, 2) + H₀)` by `ZMod 6 × ZMod 2`. -/
def v2Param (p : ZMod 6 × ZMod 2) : H12 :=
  (((4 * p.1.val + p.2.val : ℕ) : ZMod 12), ((2 * p.1.val + 2 * p.2.val : ℕ) : ZMod 12))

/-- Third seed set `V₂ = H₀ ∪ ((1, 2) + H₀)`. -/
def V₂ : Finset H12 :=
  H₀ ∪ H₀.image (fun x => ((1 : ZMod 12), (2 : ZMod 12)) + x)

/-- Five-layer set `A_tilde = (V₀ × {0,1,2}) ∪ (V₁ × {4}) ∪ (V₂ × {3})`. -/
def A_tilde : Finset K12_5 :=
  (V₀ ×ˢ ({0, 1, 2} : Finset (ZMod 5))) ∪
  (V₁ ×ˢ ({4} : Finset (ZMod 5))) ∪
  (V₂ ×ˢ ({3} : Finset (ZMod 5)))

/-- Layer assignment `j(0) = j(1) = j(2) = V₀`, `j(3) = V₂`, `j(4) = V₁`. -/
def V_layer (t : ZMod 5) : Finset H12 :=
  match t.val with
  | 0 => V₀
  | 1 => V₀
  | 2 => V₀
  | 3 => V₂
  | _ => V₁

/- ### Chinese remainder isomorphisms `Φ` and `Ψ` -/

lemma mod12_mul_eq_zmod60 (c : ZMod 60) (hc : c * 12 = 0) (n : ℕ) :
    c * ((n % 12 : ℕ) : ZMod 60) = c * (n : ZMod 60) := by
  have hdiv : n = 12 * (n / 12) + n % 12 := (Nat.div_add_mod n 12).symm
  conv_rhs => rw [hdiv]
  push_cast
  calc
    c * ((n % 12 : ℕ) : ZMod 60)
      = 0 * ((n / 12 : ℕ) : ZMod 60) + c * ((n % 12 : ℕ) : ZMod 60) := by ring
    _ = (c * 12) * ((n / 12 : ℕ) : ZMod 60) + c * ((n % 12 : ℕ) : ZMod 60) := by rw [hc]
    _ = c * (12 * ((n / 12 : ℕ) : ZMod 60) + ((n % 12 : ℕ) : ZMod 60)) := by ring

lemma mod5_mul_eq_zmod60 (c : ZMod 60) (hc : c * 5 = 0) (n : ℕ) :
    c * ((n % 5 : ℕ) : ZMod 60) = c * (n : ZMod 60) := by
  have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  conv_rhs => rw [hdiv]
  push_cast
  calc
    c * ((n % 5 : ℕ) : ZMod 60)
      = 0 * ((n / 5 : ℕ) : ZMod 60) + c * ((n % 5 : ℕ) : ZMod 60) := by ring
    _ = (c * 5) * ((n / 5 : ℕ) : ZMod 60) + c * ((n % 5 : ℕ) : ZMod 60) := by rw [hc]
    _ = c * (5 * ((n / 5 : ℕ) : ZMod 60) + ((n % 5 : ℕ) : ZMod 60)) := by ring

lemma val_castHom_12 (a : ZMod 60) :
    (ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) a).val = a.val % 12 := by
  have hcast : ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) a = (a.val : ZMod 12) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ a.val
  rw [hcast, ZMod.val_natCast]

lemma val_castHom_5 (a : ZMod 60) :
    (ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) a).val = a.val % 5 := by
  have hcast : ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) a = (a.val : ZMod 5) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ a.val
  rw [hcast, ZMod.val_natCast]

/-- Physical-space CRT isomorphism `Φ(x, y, t) = (25x + 36t, y)`. -/
def Φ : K12_5 ≃+ G60_12 where
  toFun p := (25 * (p.1.1.val : ZMod 60) + 36 * (p.2.val : ZMod 60), p.1.2)
  invFun q :=
    ((ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) q.1, q.2),
     ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) q.1)
  left_inv := by
    rintro ⟨⟨x, y⟩, t⟩
    apply Prod.ext
    · apply Prod.ext
      · simp only [map_add, map_mul, map_ofNat, map_natCast]
        have h25 : (25 : ZMod 12) = 1 := by decide
        have h36 : (36 : ZMod 12) = 0 := by decide
        rw [h25, h36, one_mul, zero_mul, add_zero, ZMod.natCast_zmod_val]
      · rfl
    · simp only [map_add, map_mul, map_ofNat, map_natCast]
      have h25 : (25 : ZMod 5) = 0 := by decide
      have h36 : (36 : ZMod 5) = 1 := by decide
      rw [h25, h36, zero_mul, one_mul, zero_add, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · simp only
      rw [val_castHom_12, val_castHom_5]
      rw [mod12_mul_eq_zmod60 25 (by decide), mod5_mul_eq_zmod60 36 (by decide)]
      rw [ZMod.natCast_zmod_val]
      have h61 : (25 : ZMod 60) + 36 = 1 := by decide
      calc
        25 * a + 36 * a = (25 + 36) * a := by ring
        _ = 1 * a := by rw [h61]
        _ = a := one_mul a
    · rfl
  map_add' := by
    rintro ⟨⟨x₁, y₁⟩, t₁⟩ ⟨⟨x₂, y₂⟩, t₂⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
      rw [mod12_mul_eq_zmod60 25 (by decide), mod5_mul_eq_zmod60 36 (by decide)]
      push_cast
      ring
    · rfl

/-- Frequency-space (dual) CRT isomorphism `Ψ(u, v, r) = (5u + 12r, v)`. -/
def Ψ : K12_5 ≃+ G60_12 where
  toFun p := (5 * (p.1.1.val : ZMod 60) + 12 * (p.2.val : ZMod 60), p.1.2)
  invFun q :=
    ((5 * ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) q.1, q.2),
     3 * ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) q.1)
  left_inv := by
    rintro ⟨⟨u, v⟩, r⟩
    apply Prod.ext
    · apply Prod.ext
      · simp only [map_add, map_mul, map_ofNat, map_natCast]
        have h25 : (5 : ZMod 12) * 5 = 1 := by decide
        have h60 : (5 : ZMod 12) * 12 = 0 := by decide
        calc
          5 * (5 * (u.val : ZMod 12) + 12 * (r.val : ZMod 12))
            = (5 * 5) * (u.val : ZMod 12) + (5 * 12) * (r.val : ZMod 12) := by ring
          _ = 1 * (u.val : ZMod 12) + 0 * (r.val : ZMod 12) := by rw [h25, h60]
          _ = u := by rw [one_mul, zero_mul, add_zero, ZMod.natCast_zmod_val]
      · rfl
    · simp only [map_add, map_mul, map_ofNat, map_natCast]
      have h15 : (3 : ZMod 5) * 5 = 0 := by decide
      have h36 : (3 : ZMod 5) * 12 = 1 := by decide
      calc
        3 * (5 * (u.val : ZMod 5) + 12 * (r.val : ZMod 5))
          = (3 * 5) * (u.val : ZMod 5) + (3 * 12) * (r.val : ZMod 5) := by ring
        _ = 0 * (u.val : ZMod 5) + 1 * (r.val : ZMod 5) := by rw [h15, h36]
        _ = r := by rw [zero_mul, one_mul, zero_add, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · simp only
      have h1 : (5 * ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) a).val = (5 * a.val) % 12 := by
        rw [ZMod.val_mul, val_castHom_12]
        have h5 : (5 : ZMod 12).val = 5 := rfl
        rw [h5, Nat.mul_mod_mod]
      have h2 : (3 * ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) a).val = (3 * a.val) % 5 := by
        rw [ZMod.val_mul, val_castHom_5]
        have h3 : (3 : ZMod 5).val = 3 := rfl
        rw [h3, Nat.mul_mod_mod]
      rw [h1, h2]
      rw [mod12_mul_eq_zmod60 5 (by decide), mod5_mul_eq_zmod60 12 (by decide)]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h61 : (5 : ZMod 60) * 5 + 12 * 3 = 1 := by decide
      calc
        5 * (5 * a) + 12 * (3 * a) = (5 * 5 + 12 * 3) * a := by ring
        _ = 1 * a := by rw [h61]
        _ = a := one_mul a
    · rfl
  map_add' := by
    rintro ⟨⟨u₁, v₁⟩, r₁⟩ ⟨⟨u₂, v₂⟩, r₂⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
      rw [mod12_mul_eq_zmod60 5 (by decide), mod5_mul_eq_zmod60 12 (by decide)]
      push_cast
      ring
    · rfl

/-- The 60-point spectral non-tiling set `A_plus = Φ(A_tilde)` in `ZMod 60 × ZMod 12`. -/
def A_plus : Finset G60_12 :=
  A_tilde.image Φ

/-- The 60-point spectrum `Λ_plus = Ψ(E × ZMod 5)` in `ZMod 60 × ZMod 12`. -/
def Λ_plus : Finset G60_12 :=
  (E ×ˢ (Finset.univ : Finset (ZMod 5))).image Ψ

/- ### Cardinalities and layer decomposition -/

lemma E_card : E.card = 12 := by
  unfold E
  rw [Finset.card_image_of_injective]
  · simp
  · intro y₁ y₂ h
    exact congrArg Prod.snd h

lemma V₀_card : V₀.card = 12 := by
  unfold V₀
  rw [Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    exact congrArg Prod.snd h

lemma V₁_card : V₁.card = 12 := by
  unfold V₁
  rw [Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    exact congrArg Prod.fst h

lemma v2Param_injective : Function.Injective v2Param := by
  intro p₁ p₂ h
  rcases p₁ with ⟨k₁, d₁⟩
  rcases p₂ with ⟨k₂, d₂⟩
  have hfin : ∀ a₁ a₂ : ZMod 6, ∀ b₁ b₂ : ZMod 2,
      v2Param (a₁, b₁) = v2Param (a₂, b₂) → (a₁, b₁) = (a₂, b₂) := by decide
  exact hfin k₁ k₂ d₁ d₂ h

lemma V₂_eq_image_v2Param : V₂ = Finset.univ.image v2Param := by
  ext ⟨x, y⟩
  revert x y
  decide

lemma V₂_card : V₂.card = 12 := by
  rw [V₂_eq_image_v2Param, Finset.card_image_of_injective _ v2Param_injective]
  simp

lemma V_layer_card (t : ZMod 5) : (V_layer t).card = 12 := by
  fin_cases t
  · exact V₀_card
  · exact V₀_card
  · exact V₀_card
  · exact V₂_card
  · exact V₁_card

lemma mem_A_tilde_iff (h : H12) (t : ZMod 5) :
    (h, t) ∈ A_tilde ↔ h ∈ V_layer t := by
  unfold A_tilde
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  fin_cases t
  · change ((h ∈ V₀ ∧ ((0 : ZMod 5) = 0 ∨ (0 : ZMod 5) = 1 ∨ (0 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (0 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (0 : ZMod 5) = 3) ↔ h ∈ V₀
    simp [show (0 : ZMod 5) ≠ 4 by decide, show (0 : ZMod 5) ≠ 3 by decide]
  · change ((h ∈ V₀ ∧ ((1 : ZMod 5) = 0 ∨ (1 : ZMod 5) = 1 ∨ (1 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (1 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (1 : ZMod 5) = 3) ↔ h ∈ V₀
    simp [show (1 : ZMod 5) ≠ 4 by decide, show (1 : ZMod 5) ≠ 3 by decide]
  · change ((h ∈ V₀ ∧ ((2 : ZMod 5) = 0 ∨ (2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (2 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (2 : ZMod 5) = 3) ↔ h ∈ V₀
    simp [show (2 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide]
  · change ((h ∈ V₀ ∧ ((3 : ZMod 5) = 0 ∨ (3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (3 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (3 : ZMod 5) = 3) ↔ h ∈ V₂
    simp [show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide]
  · change ((h ∈ V₀ ∧ ((4 : ZMod 5) = 0 ∨ (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (4 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (4 : ZMod 5) = 3) ↔ h ∈ V₁
    simp [show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]

lemma A_tilde_eq_biUnion :
    A_tilde = Finset.univ.biUnion (fun t : ZMod 5 => (V_layer t).image (fun h => (h, t))) := by
  ext ⟨⟨x, y⟩, t⟩
  simp [mem_A_tilde_iff]

lemma A_tilde_card : A_tilde.card = 60 := by
  rw [A_tilde_eq_biUnion, Finset.card_biUnion]
  · have hsum :
        ∑ t : ZMod 5, ((V_layer t).image (fun h => (h, t))).card = ∑ t : ZMod 5, (V_layer t).card := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_image_of_injective]
      intro a b hab
      exact congrArg Prod.fst hab
    rw [hsum]
    simp [V_layer_card]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨h₁, _, rfl⟩
    rcases hp₂ with ⟨h₂, _, heq⟩
    exact hne (congrArg Prod.snd heq).symm

lemma A_plus_card : A_plus.card = 60 := by
  unfold A_plus
  rw [Finset.card_image_of_injective _ Φ.injective, A_tilde_card]

lemma Λ_plus_card : Λ_plus.card = 60 := by
  unfold Λ_plus
  rw [Finset.card_image_of_injective _ Ψ.injective, Finset.card_product, E_card]
  simp

/- ### Exponential character helpers and geometric sums -/

noncomputable def e (q : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * q)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero : e 0 = 1 := by
  unfold e
  simp

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [Complex.ofReal_intCast, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_eq_of_sub_int (x y : ℝ) (k : ℤ) (h : x - y = k) : e x = e y := by
  have hx : x = y + k := by linarith
  rw [hx, e_add, e_int, mul_one]

lemma e_mul_nat (x : ℝ) (n : ℕ) : e ((n : ℝ) * x) = (e x) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma sum_e_zmod_eq_zero {n : ℕ} [NeZero n] (k : ZMod n) (hk : k ≠ 0) :
    ∑ x : ZMod n, e (((k.val : ℝ) * (x.val : ℝ)) / (n : ℝ)) = 0 := by
  set z : ℂ := e ((k.val : ℝ) / (n : ℝ))
  have hn_pos : (0 : ℕ) < n := NeZero.pos n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm : ∀ x : ZMod n, e (((k.val : ℝ) * (x.val : ℝ)) / (n : ℝ)) = z ^ x.val := by
    intro x
    have hmul : ((k.val : ℝ) * (x.val : ℝ)) / (n : ℝ) = (x.val : ℝ) * ((k.val : ℝ) / (n : ℝ)) := by
      ring
    rw [hmul, e_mul_nat]
  simp_rw [hterm]
  have hsum_range : ∑ x : ZMod n, z ^ x.val = ∑ i ∈ Finset.range n, z ^ i := by
    refine Finset.sum_bij (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ hval
      exact ZMod.val_injective n hval
    · intro i hi
      refine ⟨(i : ZMod n), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
    · intro _ _
      rfl
  rw [hsum_range]
  have hzn : z ^ n = 1 := by
    rw [← e_mul_nat]
    have hmul : (n : ℝ) * ((k.val : ℝ) / (n : ℝ)) = ((k.val : ℤ) : ℝ) := by
      push_cast
      field_simp [hn_ne]
    rw [hmul, e_int]
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    unfold z e at hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨m, hm⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (2 : ℂ) * Real.pi * Complex.I * (((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by
      calc
        (2 : ℂ) * Real.pi * Complex.I * (((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by ring
    have hEqC : (((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI hm'
    have hEqR : (k.val : ℝ) / (n : ℝ) = (m : ℝ) := by exact_mod_cast hEqC
    have hEqInt : (k.val : ℤ) = m * (n : ℤ) := by
      have hR : (k.val : ℝ) = (m : ℝ) * (n : ℝ) := by
        rwa [div_eq_iff hn_ne] at hEqR
      exact_mod_cast hR
    have hk_pos : 0 < k.val := by
      rcases Nat.eq_zero_or_pos k.val with h0 | hpos
      · exact False.elim (hk ((ZMod.val_eq_zero k).mp h0))
      · exact hpos
    have hk_lt : k.val < n := ZMod.val_lt k
    have hm_pos : 0 < m := by nlinarith
    have hm_lt : m < 1 := by nlinarith
    omega
  have hgeom : (z - 1) * ∑ i ∈ Finset.range n, z ^ i = z ^ n - 1 := by
    have := mul_geom_sum z n
    simpa [mul_comm] using this
  have hprod : (z - 1) * ∑ i ∈ Finset.range n, z ^ i = 0 := by
    rw [hgeom, hzn, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz_ne_one)

/- ### Lemma 4.2: `E` is a spectrum of `V₀`, `V₁`, and `V₂` -/

noncomputable def dot12 (a b : H12) : ℝ :=
  ((a.1.val : ℝ) * (b.1.val : ℝ) + (a.2.val : ℝ) * (b.2.val : ℝ)) / 12

lemma e_dot12_congr (a₁ a₂ b : H12) :
    e (dot12 (a₂ - a₁) b) = e (dot12 a₂ b) * star (e (dot12 a₁ b)) := by
  rw [star_e, ← e_add]
  have h1 : (12 : ℤ) ∣ ((a₂.1 - a₁.1).val : ℤ) - ((a₂.1.val : ℤ) - (a₁.1.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; simp)
  have h2 : (12 : ℤ) ∣ ((a₂.2 - a₁.2).val : ℤ) - ((a₂.2.val : ℤ) - (a₁.2.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; simp)
  rcases h1 with ⟨q₁, hq₁⟩
  rcases h2 with ⟨q₂, hq₂⟩
  refine e_eq_of_sub_int _ _ (q₁ * (b.1.val : ℤ) + q₂ * (b.2.val : ℤ)) ?_
  have hq₁R : (((a₂.1 - a₁.1).val : ℝ) - ((a₂.1.val : ℝ) - (a₁.1.val : ℝ))) = 12 * (q₁ : ℝ) := by
    exact_mod_cast hq₁
  have hq₂R : (((a₂.2 - a₁.2).val : ℝ) - ((a₂.2.val : ℝ) - (a₁.2.val : ℝ))) = 12 * (q₂ : ℝ) := by
    exact_mod_cast hq₂
  have hb₁R : (((a₂.1 - a₁.1).val : ℝ) - ((a₂.1.val : ℝ) - (a₁.1.val : ℝ))) * (b.1.val : ℝ) =
      12 * (q₁ : ℝ) * (b.1.val : ℝ) := congrArg (· * (b.1.val : ℝ)) hq₁R
  have hb₂R : (((a₂.2 - a₁.2).val : ℝ) - ((a₂.2.val : ℝ) - (a₁.2.val : ℝ))) * (b.2.val : ℝ) =
      12 * (q₂ : ℝ) * (b.2.val : ℝ) := congrArg (· * (b.2.val : ℝ)) hq₂R
  unfold dot12
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  linarith

lemma e_div12_of_zmod12 (x y : ℤ) (h : (x : ZMod 12) = (y : ZMod 12)) :
    e ((x : ℝ) / 12) = e ((y : ℝ) / 12) := by
  have hdvd : (12 : ℤ) ∣ x - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; rw [h, sub_self])
  rcases hdvd with ⟨q, hq⟩
  refine e_eq_of_sub_int _ _ q ?_
  have hqR : (x : ℝ) - (y : ℝ) = 12 * (q : ℝ) := by exact_mod_cast hq
  linarith

/-- Explicit bijection `ZMod 6 × ZMod 2 ≃ ZMod 12` matching table (22) for `(r, ε) ↦ y`. -/
def rsToY (p : ZMod 6 × ZMod 2) : ZMod 12 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 0, _ => 10
  | 1, 0 => 9
  | 1, _ => 11
  | 2, 0 => 2
  | 2, _ => 6
  | 3, 0 => 5
  | 3, _ => 7
  | 4, 0 => 4
  | 4, _ => 8
  | 5, 0 => 3
  | _, _ => 1

def yToRS (y : ZMod 12) : ZMod 6 × ZMod 2 :=
  match y.val with
  | 0 => (0, 0)
  | 1 => (5, 1)
  | 2 => (2, 0)
  | 3 => (5, 0)
  | 4 => (4, 0)
  | 5 => (3, 0)
  | 6 => (2, 1)
  | 7 => (3, 1)
  | 8 => (4, 1)
  | 9 => (1, 0)
  | 10 => (0, 1)
  | _ => (1, 1)

def rsEquiv : ZMod 6 × ZMod 2 ≃ ZMod 12 where
  toFun := rsToY
  invFun := yToRS
  left_inv := by decide
  right_inv := by decide

def sRep (r : ZMod 6) : ZMod 12 :=
  match r.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 0
  | 4 => 5
  | _ => 1

lemma v2_dot_E_mod12 (k : ZMod 6) (δ : ZMod 2) (r : ZMod 6) (ε : ZMod 2) :
    let a := v2Param (k, δ)
    let y := rsEquiv (r, ε)
    (((a.1.val : ℤ) * ((f y).val : ℤ) + (a.2.val : ℤ) * (y.val : ℤ)) : ZMod 12) =
      (((2 * (k.val : ℤ) * (r.val : ℤ) + (δ.val : ℤ) * ((sRep r).val : ℤ) +
          6 * (δ.val : ℤ) * (ε.val : ℤ)) : ℤ) : ZMod 12) := by
  revert k δ r ε
  decide

lemma two_mul_sub_zmod6_mod12 (k₁ k₂ : ZMod 6) :
    (2 * ((k₁ - k₂).val : ℤ) : ZMod 12) = (2 * ((k₁.val : ℤ) - (k₂.val : ℤ)) : ZMod 12) := by
  revert k₁ k₂
  decide

lemma six_mul_sub_zmod2_mod12 (δ₁ δ₂ : ZMod 2) :
    (6 * ((δ₁ - δ₂).val : ℤ) : ZMod 12) = (6 * ((δ₁.val : ℤ) - (δ₂.val : ℤ)) : ZMod 12) := by
  revert δ₁ δ₂
  decide

/-- First half of Lemma 4.2 for `V₂`: `V₂` is a spectrum of `E`. -/
lemma V₂_orth_on_E (p₁ p₂ : ZMod 6 × ZMod 2) (hne : p₁ ≠ p₂) :
    ∑ y : ZMod 12,
      e (dot12 (v2Param p₁) (f y, y)) * star (e (dot12 (v2Param p₂) (f y, y))) = 0 := by
  rcases p₁ with ⟨k₁, δ₁⟩
  rcases p₂ with ⟨k₂, δ₂⟩
  rw [← Equiv.sum_comp rsEquiv]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ r : ZMod 6, ∀ ε : ZMod 2,
      e (dot12 (v2Param (k₁, δ₁)) (f (rsEquiv (r, ε)), rsEquiv (r, ε))) *
        star (e (dot12 (v2Param (k₂, δ₂)) (f (rsEquiv (r, ε)), rsEquiv (r, ε)))) =
      e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) *
        e ((((δ₁.val : ℝ) - (δ₂.val : ℝ)) * ((sRep r).val : ℝ)) / 12) *
        e (((δ₁ - δ₂).val : ℝ) * (ε.val : ℝ) / 2) := by
    intro r ε
    rw [star_e, ← e_add, ← e_add, ← e_add]
    set a₁ := v2Param (k₁, δ₁)
    set a₂ := v2Param (k₂, δ₂)
    set y := rsEquiv (r, ε)
    have hL :
        dot12 a₁ (f y, y) + -dot12 a₂ (f y, y) =
          ((((a₁.1.val : ℤ) * ((f y).val : ℤ) + (a₁.2.val : ℤ) * (y.val : ℤ)) -
            ((a₂.1.val : ℤ) * ((f y).val : ℤ) + (a₂.2.val : ℤ) * (y.val : ℤ)) : ℤ) : ℝ) / 12 := by
      unfold dot12
      push_cast
      ring
    have hR :
        (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6 +
          (((δ₁.val : ℝ) - (δ₂.val : ℝ)) * ((sRep r).val : ℝ)) / 12) +
          ((δ₁ - δ₂).val : ℝ) * (ε.val : ℝ) / 2 =
        (((2 * ((k₁ - k₂).val : ℤ) * (r.val : ℤ) +
          ((δ₁.val : ℤ) - (δ₂.val : ℤ)) * ((sRep r).val : ℤ) +
          6 * ((δ₁ - δ₂).val : ℤ) * (ε.val : ℤ)) : ℤ) : ℝ) / 12 := by
      push_cast
      ring
    rw [hL, hR]
    apply e_div12_of_zmod12
    have hm1 := v2_dot_E_mod12 k₁ δ₁ r ε
    have hm2 := v2_dot_E_mod12 k₂ δ₂ r ε
    have hk := two_mul_sub_zmod6_mod12 k₁ k₂
    have hδ := six_mul_sub_zmod2_mod12 δ₁ δ₂
    push_cast at hm1 hm2 hk hδ ⊢
    calc
      (((a₁.1.val : ZMod 12) * ((f y).val : ZMod 12) + (a₁.2.val : ZMod 12) * (y.val : ZMod 12)) -
        ((a₂.1.val : ZMod 12) * ((f y).val : ZMod 12) + (a₂.2.val : ZMod 12) * (y.val : ZMod 12)))
        = (2 * (k₁.val : ZMod 12) * (r.val : ZMod 12) + (δ₁.val : ZMod 12) * ((sRep r).val : ZMod 12) +
            6 * (δ₁.val : ZMod 12) * (ε.val : ZMod 12)) -
          (2 * (k₂.val : ZMod 12) * (r.val : ZMod 12) + (δ₂.val : ZMod 12) * ((sRep r).val : ZMod 12) +
            6 * (δ₂.val : ZMod 12) * (ε.val : ZMod 12)) := by
            rw [hm1, hm2]
      _ = (2 * ((k₁.val : ZMod 12) - (k₂.val : ZMod 12))) * (r.val : ZMod 12) +
          ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12)) * ((sRep r).val : ZMod 12) +
          (6 * ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12))) * (ε.val : ZMod 12) := by ring
      _ = (2 * ((k₁ - k₂).val : ZMod 12)) * (r.val : ZMod 12) +
          ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12)) * ((sRep r).val : ZMod 12) +
          (6 * ((δ₁ - δ₂).val : ZMod 12)) * (ε.val : ZMod 12) := by
            rw [← hk, ← hδ]
      _ = 2 * ((k₁ - k₂).val : ZMod 12) * (r.val : ZMod 12) +
          ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12)) * ((sRep r).val : ZMod 12) +
          6 * ((δ₁ - δ₂).val : ZMod 12) * (ε.val : ZMod 12) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hδ : δ₁ = δ₂
  · subst hδ
    have hk_ne : k₁ - k₂ ≠ 0 := by
      intro h0
      exact hne (Prod.ext (sub_eq_zero.mp h0) rfl)
    have hinner : ∀ r : ZMod 6,
        e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) *
          e ((((δ₁.val : ℝ) - (δ₁.val : ℝ)) * ((sRep r).val : ℝ)) / 12) *
          ∑ ε : ZMod 2, e (((δ₁ - δ₁).val : ℝ) * (ε.val : ℝ) / 2) =
        2 * e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) := by
      intro r
      simp [e_zero]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum6 : ∑ r : ZMod 6, e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) = 0 := by
      simpa using sum_e_zmod_eq_zero (n := 6) (k₁ - k₂) hk_ne
    rw [hsum6, mul_zero]
  · have hδ_ne : δ₁ - δ₂ ≠ 0 := sub_ne_zero.mpr hδ
    have hsum2 : ∑ ε : ZMod 2, e (((δ₁ - δ₂).val : ℝ) * (ε.val : ℝ) / 2) = 0 := by
      simpa using sum_e_zmod_eq_zero (n := 2) (δ₁ - δ₂) hδ_ne
    simp_rw [hsum2, mul_zero, Finset.sum_const_zero]

/-- Spectral symmetry via `M * Mᴴ = 12 • 1 → Mᴴ * M = 12 • 1`: `E` is a spectrum of `V₂`. -/
lemma E_orth_on_V₂ (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V₂, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  let M : Matrix (ZMod 12) (ZMod 12) ℂ :=
    Matrix.of fun i j => e (dot12 (v2Param (rsEquiv.symm i)) (f j, j))
  have hMMH : ((12 : ℂ)⁻¹ • M) * Mᴴ = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    have hpull :
        ∑ j : ZMod 12, ((12 : ℂ)⁻¹ * M i₁ j) * star (M i₂ j) =
          (12 : ℂ)⁻¹ * ∑ j : ZMod 12, M i₁ j * star (M i₂ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    dsimp only [M, Matrix.of_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      have hdiag : ∀ j : ZMod 12,
          e (dot12 (v2Param (rsEquiv.symm i₁)) (f j, j)) *
            star (e (dot12 (v2Param (rsEquiv.symm i₁)) (f j, j))) = 1 := by
        intro j
        rw [star_e, ← e_add, add_neg_cancel, e_zero]
      simp_rw [hdiag]
      simp
    · have hp_ne : rsEquiv.symm i₁ ≠ rsEquiv.symm i₂ := fun h => hi (rsEquiv.symm.injective h)
      rw [V₂_orth_on_E _ _ hp_ne, mul_zero, ite_eq_right hi]
  have hMHM : Mᴴ * ((12 : ℂ)⁻¹ • M) = 1 := mul_eq_one_comm.mp hMMH
  have hentry := congrFun (congrFun hMHM y₁) y₂
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    Matrix.one_apply, ite_eq_right hne] at hentry
  dsimp only [M, Matrix.of_apply] at hentry
  have hsum0 :
      ∑ i : ZMod 12,
        star (e (dot12 (v2Param (rsEquiv.symm i)) (f y₁, y₁))) *
          e (dot12 (v2Param (rsEquiv.symm i)) (f y₂, y₂)) = 0 := by
    have hfactor :
        ∑ x : ZMod 12,
          star (e (dot12 (v2Param (rsEquiv.symm x)) (f y₁, y₁))) *
            ((12 : ℂ)⁻¹ * e (dot12 (v2Param (rsEquiv.symm x)) (f y₂, y₂))) =
        (12 : ℂ)⁻¹ *
          ∑ x : ZMod 12,
            star (e (dot12 (v2Param (rsEquiv.symm x)) (f y₁, y₁))) *
              e (dot12 (v2Param (rsEquiv.symm x)) (f y₂, y₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (by norm_num)
  rw [V₂_eq_image_v2Param, Finset.sum_image (fun _ _ _ _ h => v2Param_injective h)]
  rw [← Equiv.sum_comp rsEquiv.symm]
  convert hsum0 using 2 with i
  have hcomm : ∀ a b : H12, dot12 a b = dot12 b a := by
    intro a b
    unfold dot12
    ring
  rw [e_dot12_congr, hcomm (f y₂, y₂), hcomm (f y₁, y₁), mul_comm]

lemma E_orth_on_V₀ (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V₀, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  unfold V₀
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  have hterm : ∀ k : ZMod 12,
      e (dot12 ((f y₂, y₂) - (f y₁, y₁)) (0, k)) =
        e ((((y₂ - y₁).val : ℝ) * (k.val : ℝ)) / 12) := by
    intro k
    unfold dot12
    simp
  simp_rw [hterm]
  simpa using sum_e_zmod_eq_zero (n := 12) (y₂ - y₁) (sub_ne_zero.mpr hne.symm)

lemma f_add_id_injective : Function.Injective (fun y : ZMod 12 => f y + y) := by
  decide

lemma E_orth_on_V₁ (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V₁, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  unfold V₁
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  set d : ZMod 12 := (f y₂ + y₂) - (f y₁ + y₁)
  have hd_ne : d ≠ 0 := by
    intro h0
    exact hne (f_add_id_injective (sub_eq_zero.mp h0).symm)
  have hterm : ∀ k : ZMod 12,
      e (dot12 ((f y₂, y₂) - (f y₁, y₁)) (k, k)) = e (((d.val : ℝ) * (k.val : ℝ)) / 12) := by
    intro k
    have hL :
        dot12 ((f y₂, y₂) - (f y₁, y₁)) (k, k) =
          (((((f y₂ - f y₁).val : ℤ) + ((y₂ - y₁).val : ℤ)) * (k.val : ℤ) : ℤ) : ℝ) / 12 := by
      unfold dot12
      simp only [Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
    have hR : ((d.val : ℝ) * (k.val : ℝ)) / 12 = ((((d.val : ℤ) * (k.val : ℤ)) : ℤ) : ℝ) / 12 := by
      push_cast
      ring
    rw [hL, hR]
    apply e_div12_of_zmod12
    push_cast
    simp only [ZMod.natCast_zmod_val, d]
    ring
  simp_rw [hterm]
  simpa using sum_e_zmod_eq_zero (n := 12) d hd_ne

lemma E_orth_on_layer (t : ZMod 5) (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V_layer t, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  fin_cases t
  · exact E_orth_on_V₀ y₁ y₂ hne
  · exact E_orth_on_V₀ y₁ y₂ hne
  · exact E_orth_on_V₀ y₁ y₂ hne
  · exact E_orth_on_V₂ y₁ y₂ hne
  · exact E_orth_on_V₁ y₁ y₂ hne

/- ### Theorem 1: Orthogonality of `Λ_plus` on `A_plus` -/

lemma crt_char_eq (e₁ e₂ h : H12) (r₁ r₂ t : ZMod 5) :
    let u := Ψ (e₁, r₁)
    let v := Ψ (e₂, r₂)
    let a := Φ (h, t)
    Complex.exp (2 * Real.pi * Complex.I *
      ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
       (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ))) =
    e (dot12 (e₂ - e₁) h) * e (((r₂ - r₁).val : ℝ) * (t.val : ℝ) / 5) := by
  intro u v a
  have hcast :
      Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ))) =
      e ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ)) := by
    unfold e
    push_cast
    rfl
  rw [hcast, ← e_add]
  have hmod60 :
      ((((v.1.val : ℤ) - (u.1.val : ℤ)) * (a.1.val : ℤ) -
        5 * (((e₂.1 - e₁.1).val : ℤ) * (h.1.val : ℤ)) -
        12 * (((r₂ - r₁).val : ℤ) * (t.val : ℤ)) : ℤ) : ZMod 60) = 0 := by
    have hv1 : (v.1.val : ZMod 60) = 5 * (e₂.1.val : ZMod 60) + 12 * (r₂.val : ZMod 60) := by
      simp [v, Ψ]
    have hu1 : (u.1.val : ZMod 60) = 5 * (e₁.1.val : ZMod 60) + 12 * (r₁.val : ZMod 60) := by
      simp [u, Ψ]
    have ha1 : (a.1.val : ZMod 60) = 25 * (h.1.val : ZMod 60) + 36 * (t.val : ZMod 60) := by
      simp [a, Φ]
    have he12 : (5 : ZMod 60) * ((e₂.1 - e₁.1).val : ZMod 60) =
        5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) := by
      have hdiff : ((e₂.1 - e₁.1).val : ℤ) - ((e₂.1.val : ℤ) - (e₁.1.val : ℤ)) ≡ 0 [ZMOD 12] := by
        rw [Int.modEq_zero_iff_dvd]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; simp)
      rcases Int.modEq_zero_iff_dvd.mp hdiff with ⟨q, hq⟩
      have hq60 := congrArg (Int.cast (R := ZMod 60)) hq
      have h512 : (5 : ZMod 60) * 12 = 0 := by decide
      push_cast at hq60
      calc
        (5 : ZMod 60) * ((e₂.1 - e₁.1).val : ZMod 60)
          = 5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) +
              5 * (((e₂.1 - e₁.1).val : ZMod 60) - ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60))) := by
              ring
        _ = 5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) + (5 * 12) * (q : ZMod 60) := by
              rw [hq60]; ring
        _ = 5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) := by rw [h512, zero_mul, add_zero]
    have hr5 : (12 : ZMod 60) * ((r₂ - r₁).val : ZMod 60) =
        12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) := by
      have hdiff : ((r₂ - r₁).val : ℤ) - ((r₂.val : ℤ) - (r₁.val : ℤ)) ≡ 0 [ZMOD 5] := by
        rw [Int.modEq_zero_iff_dvd]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; simp)
      rcases Int.modEq_zero_iff_dvd.mp hdiff with ⟨q, hq⟩
      have hq60 := congrArg (Int.cast (R := ZMod 60)) hq
      have h125 : (12 : ZMod 60) * 5 = 0 := by decide
      push_cast at hq60
      calc
        (12 : ZMod 60) * ((r₂ - r₁).val : ZMod 60)
          = 12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) +
              12 * (((r₂ - r₁).val : ZMod 60) - ((r₂.val : ZMod 60) - (r₁.val : ZMod 60))) := by
              ring
        _ = 12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) + (12 * 5) * (q : ZMod 60) := by
              rw [hq60]; ring
        _ = 12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) := by rw [h125, zero_mul, add_zero]
    push_cast
    rw [hv1, hu1, ha1]
    have h125 : (5 : ZMod 60) * 25 = 5 := by decide
    have h180 : (5 : ZMod 60) * 36 = 0 := by decide
    have h300 : (12 : ZMod 60) * 25 = 0 := by decide
    have h432 : (12 : ZMod 60) * 36 = 12 := by decide
    calc
      ((5 * (e₂.1.val : ZMod 60) + 12 * (r₂.val : ZMod 60)) -
        (5 * (e₁.1.val : ZMod 60) + 12 * (r₁.val : ZMod 60))) *
        (25 * (h.1.val : ZMod 60) + 36 * (t.val : ZMod 60)) -
        5 * (((e₂.1 - e₁.1).val : ZMod 60) * (h.1.val : ZMod 60)) -
        12 * (((r₂ - r₁).val : ZMod 60) * (t.val : ZMod 60))
        = (5 * 25) * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) * (h.1.val : ZMod 60) +
          (5 * 36) * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) * (t.val : ZMod 60) +
          (12 * 25) * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) * (h.1.val : ZMod 60) +
          (12 * 36) * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) * (t.val : ZMod 60) -
          (5 * ((e₂.1 - e₁.1).val : ZMod 60)) * (h.1.val : ZMod 60) -
          (12 * ((r₂ - r₁).val : ZMod 60)) * (t.val : ZMod 60) := by ring
      _ = 0 := by rw [h125, h180, h300, h432, he12, hr5]; ring
  have hmod12 :
      ((((v.2.val : ℤ) - (u.2.val : ℤ)) * (a.2.val : ℤ) -
        ((e₂.2 - e₁.2).val : ℤ) * (h.2.val : ℤ) : ℤ) : ZMod 12) = 0 := by
    have hv2 : v.2 = e₂.2 := rfl
    have hu2 : u.2 = e₁.2 := rfl
    have ha2 : a.2 = h.2 := rfl
    rw [hv2, hu2, ha2]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 60).mp hmod60 with ⟨q₁, hq₁⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hmod12 with ⟨q₂, hq₂⟩
  refine e_eq_of_sub_int _ _ (q₁ + q₂) ?_
  have hq₁R :
      (((v.1.val : ℝ) - (u.1.val : ℝ)) * (a.1.val : ℝ) -
        5 * (((e₂.1 - e₁.1).val : ℝ) * (h.1.val : ℝ)) -
        12 * (((r₂ - r₁).val : ℝ) * (t.val : ℝ))) = 60 * (q₁ : ℝ) := by
    exact_mod_cast hq₁
  have hq₂R :
      (((v.2.val : ℝ) - (u.2.val : ℝ)) * (a.2.val : ℝ) -
        ((e₂.2 - e₁.2).val : ℝ) * (h.2.val : ℝ)) = 12 * (q₂ : ℝ) := by
    exact_mod_cast hq₂
  unfold dot12
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  linarith

lemma Λ_plus_orth :
    ∀ u ∈ Λ_plus, ∀ v ∈ Λ_plus, u ≠ v →
      ∑ a ∈ A_plus,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
           (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ))) = 0 := by
  intro u hu v hv huv
  unfold Λ_plus at hu hv
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hu hv
  rcases hu with ⟨⟨e₁, r₁⟩, he₁, rfl⟩
  rcases hv with ⟨⟨e₂, r₂⟩, he₂, rfl⟩
  unfold E at he₁ he₂
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨y₁, rfl⟩
  rcases he₂ with ⟨y₂, rfl⟩
  have hne : ((f y₁, y₁), r₁) ≠ ((f y₂, y₂), r₂) := fun h => huv (congrArg Ψ h)
  unfold A_plus
  rw [Finset.sum_image (fun _ _ _ _ h => Φ.injective h)]
  rw [A_tilde_eq_biUnion, Finset.sum_biUnion]
  · have hstep :
        ∑ t : ZMod 5,
          ∑ x ∈ (V_layer t).image (fun h => (h, t)),
            Complex.exp (2 * Real.pi * Complex.I *
              ((((Ψ ((f y₂, y₂), r₂)).1.val : ℝ) - ((Ψ ((f y₁, y₁), r₁)).1.val : ℝ)) / 60 *
                ((Φ x).1.val : ℝ) +
               (((Ψ ((f y₂, y₂), r₂)).2.val : ℝ) - ((Ψ ((f y₁, y₁), r₁)).2.val : ℝ)) / 12 *
                ((Φ x).2.val : ℝ))) =
        ∑ t : ZMod 5,
          (∑ h ∈ V_layer t, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) h)) *
            e (((r₂ - r₁).val : ℝ) * (t.val : ℝ) / 5) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact crt_char_eq (f y₁, y₁) (f y₂, y₂) h r₁ r₂ t
    rw [hstep]
    by_cases hy : y₁ = y₂
    · subst hy
      have hr : r₂ - r₁ ≠ 0 := by
        intro h0
        have : r₁ = r₂ := (sub_eq_zero.mp h0).symm
        exact hne (by simp [this])
      have hlayer : ∀ t : ZMod 5,
          ∑ h ∈ V_layer t, e (dot12 ((f y₁, y₁) - (f y₁, y₁)) h) = 12 := by
        intro t
        have hdot : ∀ h : H12, e (dot12 ((f y₁, y₁) - (f y₁, y₁)) h) = 1 := by
          intro h
          simp [dot12, e_zero]
        simp_rw [hdot]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, V_layer_card t]
        norm_num
      simp_rw [hlayer, ← Finset.mul_sum]
      have hsum5 : ∑ t : ZMod 5, e (((r₂ - r₁).val : ℝ) * (t.val : ℝ) / 5) = 0 := by
        simpa using sum_e_zmod_eq_zero (n := 5) (r₂ - r₁) hr
      rw [hsum5, mul_zero]
    · have hzero : ∀ t : ZMod 5,
          ∑ h ∈ V_layer t, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) h) = 0 := fun t =>
        E_orth_on_layer t y₁ y₂ hy
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
  · intro t₁ _ t₂ _ ht
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨h₁, _, rfl⟩
    rcases hp₂ with ⟨h₂, _, heq⟩
    exact ht (congrArg Prod.snd heq).symm

/- ### Tiling infrastructure and Proposition 4.3 (`no_common_complement`) -/

/-- Translational tiling `A + B = G` (every `g ∈ G` has a unique representation `a + b`). -/
def Tiles {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∀ g : G, ∃! p : {a // a ∈ A} × {b // b ∈ B}, p.1.1 + p.2.1 = g

lemma Tiles.unique_rep {G : Type*} [AddCommGroup G] {A B : Finset G} (hT : Tiles A B)
    {a₁ a₂ b₁ b₂ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (heq : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hT (a₁ + b₁) with ⟨p, _, huniq⟩
  let p₁ : {a // a ∈ A} × {b // b ∈ B} := (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
  let p₂ : {a // a ∈ A} × {b // b ∈ B} := (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
  have h1 : p₁ = p := huniq p₁ rfl
  have h2 : p₂ = p := huniq p₂ heq.symm
  have h12 : p₁ = p₂ := h1.trans h2.symm
  exact ⟨congrArg (fun x => x.1.1) h12, congrArg (fun x => x.2.1) h12⟩

lemma Tiles.card_mul {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (hT : Tiles A B) : A.card * B.card = Fintype.card G := by
  have hbij : Function.Bijective (fun p : {a // a ∈ A} × {b // b ∈ B} => p.1.1 + p.2.1) := by
    constructor
    · intro p₁ p₂ h
      rcases p₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
      rcases p₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      rcases hT.unique_rep ha₁ ha₂ hb₁ hb₂ h with ⟨rfl, rfl⟩
      rfl
    · intro g
      rcases hT g with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
  have hcard := Fintype.card_of_bijective hbij
  simpa [Fintype.card_prod, Fintype.card_coe] using hcard

lemma Tiles.of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (e : G₁ ≃+ G₂) {A : Finset G₁} {B : Finset G₂}
    (hT : Tiles (A.image e) B) : Tiles A (B.image e.symm) := by
  intro g
  rcases hT (e g) with ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, hab, huniq⟩
  simp only [Finset.mem_image] at ha'
  rcases ha' with ⟨a, ha, rfl⟩
  refine ⟨(⟨a, ha⟩, ⟨e.symm b', Finset.mem_image.mpr ⟨b', hb', rfl⟩⟩), ?_, ?_⟩
  · apply e.injective
    simpa [map_add] using hab
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hsum
    simp only [Finset.mem_image] at hb₁
    rcases hb₁ with ⟨b₁', hb₁', rfl⟩
    have hsum' : e a₁ + b₁' = e g := by
      have := congrArg e hsum
      simpa [map_add] using this
    have heq := huniq (⟨e a₁, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩, ⟨b₁', hb₁'⟩) hsum'
    have ha_eq : a₁ = a := e.injective (congrArg (fun x => x.1.1) heq)
    have hb_eq : b₁' = b' := congrArg (fun x => x.2.1) heq
    subst ha_eq
    subst hb_eq
    rfl

lemma Tiles.translate_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hT : Tiles A B) (g₀ : G) : Tiles A (B.image (fun b => b - g₀)) := by
  intro g
  rcases hT (g + g₀) with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩
  refine ⟨(⟨a, ha⟩, ⟨b - g₀, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩), ?_, ?_⟩
  · dsimp only
    calc
      a + (b - g₀) = (a + b) - g₀ := by abel
      _ = (g + g₀) - g₀ := by rw [hab]
      _ = g := by abel
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hsum
    simp only [Finset.mem_image] at hb₁
    rcases hb₁ with ⟨b₁', hb₁', rfl⟩
    have hsum' : a₁ + b₁' = g + g₀ := by
      dsimp only at hsum
      calc
        a₁ + b₁' = a₁ + (b₁' - g₀) + g₀ := by abel
        _ = g + g₀ := by rw [hsum]
    have heq := huniq (⟨a₁, ha₁⟩, ⟨b₁', hb₁'⟩) hsum'
    have ha_eq : a₁ = a := congrArg (fun x => x.1.1) heq
    have hb_eq : b₁' = b := congrArg (fun x => x.2.1) heq
    subst ha_eq
    subst hb_eq
    rfl

/-- Quotient homomorphism `φ : ZMod 12 × ZMod 12 →+ ZMod 4 × ZMod 6`, `(x, y) ↦ (x mod 4, x + y mod 6)`. -/
def φ : H12 →+ ZMod 4 × ZMod 6 where
  toFun p :=
    (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) p.1,
     ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) (p.1 + p.2))
  map_zero' := by simp
  map_add' p q := by
    ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring

lemma φ_surjective : Function.Surjective φ := by
  rintro ⟨r, s⟩
  refine ⟨((r.val : ZMod 12), ((s.val : ZMod 12) - (r.val : ZMod 12))), ?_⟩
  apply Prod.ext
  · change ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) (r.val : ZMod 12) = r
    rw [map_natCast, ZMod.natCast_zmod_val]
  · change ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) ((r.val : ZMod 12) + ((s.val : ZMod 12) - (r.val : ZMod 12))) = s
    rw [add_sub_cancel, map_natCast, ZMod.natCast_zmod_val]

lemma ker_φ_subset_V₂ (p : H12) (hp : φ p = 0) : p ∈ V₂ := by
  rcases p with ⟨x, y⟩
  revert x y hp
  decide

lemma V₂_image_φ :
    V₂.image φ = ({((0 : ZMod 4), (0 : ZMod 6)), ((1 : ZMod 4), (3 : ZMod 6))} : Finset (ZMod 4 × ZMod 6)) := by
  decide

lemma cast12_to_4_fiber_card (r : ZMod 4) :
    (Finset.univ.filter (fun x : ZMod 12 => ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) x = r)).card = 3 := by
  revert r
  decide

lemma parity_add_sub_12 (x y : ZMod 12) :
    (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) (x + y)).val % 2 = 0 ↔ (x - y).val % 2 = 0 := by
  revert x y
  decide

lemma zmod6_add3_odd (t : ZMod 6) (ht : t.val % 2 = 0) : (t + 3).val % 2 ≠ 0 := by
  revert t ht; decide

lemma zmod6_add3_even (s : ZMod 6) (hs : s.val % 2 ≠ 0) : (s + 3).val % 2 = 0 := by
  revert s hs; decide

lemma zmod6_add3_add3 (s : ZMod 6) : s + 3 + 3 = s := by
  revert s; decide

/-- Proposition 4.3: `V₀, V₁, V₂` have no common tiling complement in `ZMod 12 × ZMod 12`. -/
lemma no_common_complement :
    ¬ ∃ C : Finset H12, Tiles V₀ C ∧ Tiles V₁ C ∧ Tiles V₂ C := by
  rintro ⟨C, hT0, hT1, hT2⟩
  -- Step 1: `C` is a graph `{(x, g x) : x ∈ ZMod 12}`.
  have hC_card : C.card = 12 := by
    have hmul := hT0.card_mul
    rw [V₀_card] at hmul
    have hcardH : Fintype.card H12 = 144 := by simp [H12]
    omega
  have hfst_inj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁.1 = c₂.1 → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ h1
    have hv₁ : ((0 : ZMod 12), c₂.2) ∈ V₀ := Finset.mem_image.mpr ⟨c₂.2, Finset.mem_univ _, rfl⟩
    have hv₂ : ((0 : ZMod 12), c₁.2) ∈ V₀ := Finset.mem_image.mpr ⟨c₁.2, Finset.mem_univ _, rfl⟩
    have hsum : ((0 : ZMod 12), c₂.2) + c₁ = ((0 : ZMod 12), c₁.2) + c₂ := by
      ext
      · simp [h1]
      · simp [add_comm]
    exact (hT0.unique_rep hv₁ hv₂ hc₁ hc₂ hsum).2
  have hfst_surj : ∀ x : ZMod 12, ∃ y : ZMod 12, (x, y) ∈ C := by
    intro x
    rcases hT0 (x, 0) with ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, hac, _⟩
    unfold V₀ at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨k, rfl⟩
    have hx : c.1 = x := by
      have := congrArg Prod.fst hac
      simpa using this
    exact ⟨c.2, by rwa [← hx]⟩
  choose g hg using hfst_surj
  have hC_eq : C = Finset.univ.image (fun x : ZMod 12 => (x, g x)) := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have heq := hfst_inj (x, y) hxy (x, g x) (hg x) rfl
      have hy : y = g x := congrArg Prod.snd heq
      subst hy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · intro hmem
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨x', hx'⟩
      have hx : x' = x := congrArg Prod.fst hx'
      have hy : g x' = y := congrArg Prod.snd hx'
      subst hx; subst hy
      exact hg x'
  -- Step 2: `h(x) = x - g(x)` is a permutation of `ZMod 12`.
  let h : ZMod 12 → ZMod 12 := fun x => x - g x
  have hh_bij : Function.Bijective h := by
    rw [Finite.injective_iff_bijective.symm]
    intro x₁ x₂ h12
    have hgk : x₂ - x₁ = g x₂ - g x₁ := by
      dsimp only [h] at h12
      linear_combination -h12
    set k := x₂ - x₁
    have hv₁ : (k, k) ∈ V₁ := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hv₂ : ((0 : ZMod 12), (0 : ZMod 12)) ∈ V₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hsum : (k, k) + (x₁, g x₁) = (0, 0) + (x₂, g x₂) := by
      ext
      · simp [k]
      · simp [k, hgk]
    have heq := (hT1.unique_rep hv₁ hv₂ (hg x₁) (hg x₂) hsum).2
    exact congrArg Prod.fst heq
  -- Step 3: `φ` is injective on `C`, and `Q + P = ZMod 4 × ZMod 6` is a direct tiling.
  have hφ_inj_C : Set.InjOn φ (C : Set H12) := by
    intro c₁ hc₁ c₂ hc₂ hφ
    have hker : φ (c₁ - c₂) = 0 := by rw [map_sub, hφ, sub_self]
    have hmemV₂ : c₁ - c₂ ∈ V₂ := ker_φ_subset_V₂ (c₁ - c₂) hker
    have h0V₂ : (0 : H12) ∈ V₂ := by decide
    have hsum : (c₁ - c₂) + c₂ = 0 + c₁ := by abel
    exact (hT2.unique_rep hmemV₂ h0V₂ hc₂ hc₁ hsum).2.symm
  let P : Finset (ZMod 4 × ZMod 6) := C.image φ
  let Q : Finset (ZMod 4 × ZMod 6) := {((0 : ZMod 4), (0 : ZMod 6)), ((1 : ZMod 4), (3 : ZMod 6))}
  have hP_card : P.card = 12 := by
    rw [Finset.card_image_of_injOn hφ_inj_C, hC_card]
  have hQ_card : Q.card = 2 := by decide
  have hQP_tiles : Tiles Q P := by
    let addMap : {q // q ∈ Q} × {p // p ∈ P} → ZMod 4 × ZMod 6 := fun x => x.1.1 + x.2.1
    have hsurj : Function.Surjective addMap := by
      intro z
      rcases φ_surjective z with ⟨w, rfl⟩
      rcases hT2 w with ⟨⟨⟨v, hv⟩, ⟨c, hc⟩⟩, hvc, _⟩
      have hφv : φ v ∈ Q := by
        dsimp only [Q]
        rw [← V₂_image_φ]
        exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hφc : φ c ∈ P := Finset.mem_image.mpr ⟨c, hc, rfl⟩
      refine ⟨(⟨φ v, hφv⟩, ⟨φ c, hφc⟩), ?_⟩
      dsimp only [addMap]
      rw [← map_add, hvc]
    have hcard_eq : Fintype.card ({q // q ∈ Q} × {p // p ∈ P}) = Fintype.card (ZMod 4 × ZMod 6) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hQ_card, hP_card]
      simp
    have hbij : Function.Bijective addMap :=
      (Fintype.bijective_iff_surjective_and_card addMap).mpr ⟨hsurj, hcard_eq⟩
    intro z
    rcases hbij.2 z with ⟨x, hx⟩
    exact ⟨x, hx, fun y hy => hbij.1 (hy.trans hx.symm)⟩
  -- Step 4: Parity count on fibers `S r = {s : ZMod 6 | (r, s) ∈ P}`.
  let S : ZMod 4 → Finset (ZMod 6) := fun r => Finset.univ.filter (fun s => (r, s) ∈ P)
  have hmem_iff : ∀ r : ZMod 4, ∀ s : ZMod 6, (r, s) ∈ P ↔ (r - 1, s + 3) ∉ P := by
    intro r s
    have h0Q : ((0 : ZMod 4), (0 : ZMod 6)) ∈ Q := by simp [Q]
    have h1Q : ((1 : ZMod 4), (3 : ZMod 6)) ∈ Q := by simp [Q]
    constructor
    · intro h1 h2
      have hsum : ((0 : ZMod 4), (0 : ZMod 6)) + (r, s) =
          ((1 : ZMod 4), (3 : ZMod 6)) + (r - 1, s + 3) := by
        ext
        · simp
        · simp only [Prod.snd_add, zero_add]
          have : (3 : ZMod 6) + (s + 3) = s := by
            have h6 : (3 : ZMod 6) + 3 = 0 := by decide
            calc (3 : ZMod 6) + (s + 3) = s + (3 + 3) := by ring
            _ = s := by rw [h6, add_zero]
          exact this.symm
      have h01 := (hQP_tiles.unique_rep h0Q h1Q h1 h2 hsum).1
      have : (0 : ZMod 4) = 1 := congrArg Prod.fst h01
      exact (by decide : (0 : ZMod 4) ≠ 1) this
    · intro hnot
      rcases hQP_tiles (r, s) with ⟨⟨⟨q, hq⟩, ⟨p, hp⟩⟩, hqp, _⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · have hp_eq : p = (r, s) := by
          ext
          · have := congrArg Prod.fst hqp; simpa using this
          · have := congrArg Prod.snd hqp; simpa using this
        rwa [← hp_eq]
      · have hp_eq : p = (r - 1, s + 3) := by
          ext
          · have := congrArg Prod.fst hqp
            dsimp only [Prod.fst_add] at this
            linear_combination this
          · have := congrArg Prod.snd hqp
            dsimp only [Prod.snd_add] at this
            have h6 : (3 : ZMod 6) + 3 = 0 := by decide
            calc
              p.2 = (3 + p.2) + 3 - (3 + 3) := by ring
              _ = s + 3 := by rw [this, h6, sub_zero]
        exact False.elim (hnot (hp_eq ▸ hp))
  have hS_card : ∀ r : ZMod 4, (S r).card = 3 := by
    intro r
    have hbij :
        S r =
          (Finset.univ.filter (fun x : ZMod 12 => ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) x = r)).image
            (fun x : ZMod 12 => ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) (x + g x)) := by
      ext s
      simp only [S, P, hC_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨x', y'⟩, ⟨x, hxy⟩, hφ⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        refine ⟨x, ?_, ?_⟩
        · exact congrArg Prod.fst hφ
        · exact congrArg Prod.snd hφ
      · rintro ⟨x, hx, hs⟩
        refine ⟨(x, g x), ⟨x, rfl⟩, ?_⟩
        exact Prod.ext hx hs
    rw [hbij, Finset.card_image_of_injOn]
    · exact cast12_to_4_fiber_card r
    · intro x₁ hx₁ x₂ hx₂ hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hφ_eq : φ (x₁, g x₁) = φ (x₂, g x₂) := Prod.ext (hx₁.trans hx₂.symm) hs
      have heq := hφ_inj_C (hg x₁) (hg x₂) hφ_eq
      exact congrArg Prod.fst heq
  let ev (r : ZMod 4) : ℕ := ((S r).filter (fun s : ZMod 6 => s.val % 2 = 0)).card
  let od (r : ZMod 4) : ℕ := ((S r).filter (fun s : ZMod 6 => s.val % 2 ≠ 0)).card
  have hev_add_od : ∀ r : ZMod 4, ev r + od r = 3 := by
    intro r
    dsimp only [ev, od]
    have hdisj :
        Disjoint ((S r).filter (fun s : ZMod 6 => s.val % 2 = 0))
          ((S r).filter (fun s : ZMod 6 => s.val % 2 ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_filter] at hs₁ hs₂
      exact hs₂.2 hs₁.2
    have hunion :
        (S r).filter (fun s : ZMod 6 => s.val % 2 = 0) ∪
          (S r).filter (fun s : ZMod 6 => s.val % 2 ≠ 0) = S r := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h0 : s.val % 2 = 0 <;> simp [h0]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card r]
  have hev_step : ∀ r : ZMod 4, ev r + od (r - 1) = 3 := by
    intro r
    let evSet := (S r).filter (fun s : ZMod 6 => s.val % 2 = 0)
    let odSet := (S (r - 1)).filter (fun s : ZMod 6 => s.val % 2 ≠ 0)
    let allOdd : Finset (ZMod 6) := Finset.univ.filter (fun s : ZMod 6 => s.val % 2 ≠ 0)
    have hshift : evSet.image (fun s : ZMod 6 => s + 3) = allOdd \ odSet := by
      ext s
      simp only [evSet, odSet, allOdd, S, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ⟨htP, htev⟩, rfl⟩
        have hodd : (t + 3).val % 2 ≠ 0 := zmod6_add3_odd t htev
        have hnotP : (r - 1, t + 3) ∉ P := (hmem_iff r t).mp htP
        exact ⟨hodd, fun h => hnotP h.1⟩
      · rintro ⟨hodd, hnot⟩
        refine ⟨s + 3, ?_, zmod6_add3_add3 s⟩
        have hev' : (s + 3).val % 2 = 0 := zmod6_add3_even s hodd
        have hnotP : (r - 1, (s + 3) + 3) ∉ P := by
          rw [zmod6_add3_add3]
          exact fun hP => hnot ⟨hP, hodd⟩
        exact ⟨(hmem_iff r (s + 3)).mpr hnotP, hev'⟩
    have hsub : odSet ⊆ allOdd := by
      intro s hs
      simp only [odSet, allOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.2
    have hcard_shift : ev r = (allOdd \ odSet).card := by
      dsimp only [ev]
      rw [← hshift, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
    have hallOdd_card : allOdd.card = 3 := by decide
    have hsdiff : (allOdd \ odSet).card = allOdd.card - odSet.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [← hcard_shift, hallOdd_card] at hsdiff
    have hod_le : odSet.card ≤ 3 := by
      have := Finset.card_le_card hsub
      simpa [hallOdd_card] using this
    change ev r + odSet.card = 3
    omega
  have hev_const : ∀ r : ZMod 4, ev r = ev 0 := by
    have hstep : ∀ r : ZMod 4, ev r = ev (r - 1) := by
      intro r
      have h1 := hev_step r
      have h2 := hev_add_od (r - 1)
      omega
    have h1 : ev 1 = ev 0 := by
      have h10 : (1 : ZMod 4) - 1 = 0 := by decide
      simpa [h10] using hstep 1
    have h2 : ev 2 = ev 1 := by
      have h21 : (2 : ZMod 4) - 1 = 1 := by decide
      simpa [h21] using hstep 2
    have h3 : ev 3 = ev 2 := by
      have h32 : (3 : ZMod 4) - 1 = 2 := by decide
      simpa [h32] using hstep 3
    intro r
    fin_cases r
    · rfl
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
  -- Step 5: Total even second coordinates in `P` is both `4 * ev 0` and `6`.
  have htotal_4 : (P.filter (fun p => p.2.val % 2 = 0)).card = 4 * ev 0 := by
    have hpart :
        (P.filter (fun p => p.2.val % 2 = 0)).card = ∑ r : ZMod 4, ev r := by
      have hbiU :
          P.filter (fun p => p.2.val % 2 = 0) =
            Finset.univ.biUnion
              (fun r : ZMod 4 =>
                ((S r).filter (fun s : ZMod 6 => s.val % 2 = 0)).image (fun s => (r, s))) := by
        ext ⟨r, s⟩
        simp [S]
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd hab)]
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨s₁, _, rfl⟩
        rcases hp₂ with ⟨s₂, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hpart]
    simp [hev_const]
  have htotal_6 : (P.filter (fun p => p.2.val % 2 = 0)).card = 6 := by
    have hP_even :
        P.filter (fun p => p.2.val % 2 = 0) =
          (Finset.univ.filter (fun x : ZMod 12 => (h x).val % 2 = 0)).image (fun x => φ (x, g x)) := by
      ext p
      simp only [P, hC_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨x', y'⟩, ⟨x, hxy⟩, rfl⟩, hev_p⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        refine ⟨x, ?_, rfl⟩
        exact (parity_add_sub_12 x (g x)).mp hev_p
      · rintro ⟨x, hhx, rfl⟩
        refine ⟨⟨(x, g x), ⟨x, rfl⟩, rfl⟩, ?_⟩
        exact (parity_add_sub_12 x (g x)).mpr hhx
    rw [hP_even, Finset.card_image_of_injOn]
    · have hbij_card :
          (Finset.univ.filter (fun x : ZMod 12 => (h x).val % 2 = 0)).card =
            (Finset.univ.filter (fun z : ZMod 12 => z.val % 2 = 0)).card := by
        refine Finset.card_bij (fun x _ => h x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ heq
          exact hh_bij.1 heq
        · intro z hz
          rcases hh_bij.2 z with ⟨x, rfl⟩
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hz
      rw [hbij_card]
      decide
    · intro x₁ _ x₂ _ hφ_eq
      have heq := hφ_inj_C (hg x₁) (hg x₂) hφ_eq
      exact congrArg Prod.fst heq
  omega

/- ### Theorem 2: `A_plus` does not tile `ZMod 60 × ZMod 12` -/

/-- Difference-set slab condition (eq. 25): `H × (ZMod 5 \ {0}) ⊆ A_tilde - A_tilde`. -/
lemma A_tilde_full_slab (h : H12) (t : ZMod 5) (ht : t ≠ 0) :
    ∃ p₁ ∈ A_tilde, ∃ p₂ ∈ A_tilde, p₁ - p₂ = (h, t) := by
  rcases h with ⟨a, b⟩
  have hV0 : ∀ k : ZMod 12, ((0 : ZMod 12), k) ∈ V₀ := fun k =>
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hV1 : ∀ k : ZMod 12, (k, k) ∈ V₁ := fun k =>
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  fin_cases t
  · exact False.elim (ht rfl)
  · refine ⟨(((0 : ZMod 12), b - a), (0 : ZMod 5)), ?_, ((-a, -a), (4 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV0 (b - a)
    · rw [mem_A_tilde_iff]; exact hV1 (-a)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (0 : ZMod 5) - 4 = 1; decide)
  · refine ⟨(((0 : ZMod 12), b - a), (1 : ZMod 5)), ?_, ((-a, -a), (4 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV0 (b - a)
    · rw [mem_A_tilde_iff]; exact hV1 (-a)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (1 : ZMod 5) - 4 = 2; decide)
  · refine ⟨(((0 : ZMod 12), b - a), (2 : ZMod 5)), ?_, ((-a, -a), (4 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV0 (b - a)
    · rw [mem_A_tilde_iff]; exact hV1 (-a)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (2 : ZMod 5) - 4 = 3; decide)
  · refine ⟨((a, a), (4 : ZMod 5)), ?_, (((0 : ZMod 12), a - b), (0 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV1 a
    · rw [mem_A_tilde_iff]; exact hV0 (a - b)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (4 : ZMod 5) - 0 = 4; decide)

lemma A_plus_not_tiles :
    ¬ ∃ B : Finset G60_12,
        ∀ g : G60_12, ∃! p : {a // a ∈ A_plus} × {b // b ∈ B}, p.1.1 + p.2.1 = g := by
  rintro ⟨B, hB⟩
  have hT_tilde : Tiles A_tilde (B.image Φ.symm) := Tiles.of_addEquiv Φ hB
  set T := B.image Φ.symm
  -- `T` is nonempty (using representation of `0`).
  rcases hT_tilde 0 with ⟨⟨_, ⟨⟨c₀, t₀⟩, hct₀⟩⟩, _, _⟩
  -- Translate `T` by `-(0, t₀)` so that `(c₀, 0) ∈ T'`.
  let T' : Finset K12_5 := T.image (fun p => p - (0, t₀))
  have hT' : Tiles A_tilde T' := hT_tilde.translate_right (0, t₀)
  have h0T' : (c₀, (0 : ZMod 5)) ∈ T' := by
    refine Finset.mem_image.mpr ⟨(c₀, t₀), hct₀, ?_⟩
    simp
  -- Every element of `T'` has last coordinate `0`.
  have hT'_fiber : ∀ p ∈ T', p.2 = 0 := by
    rintro ⟨c, t⟩ hct
    by_contra ht
    rcases A_tilde_full_slab (c - c₀) t ht with ⟨p₁, hp₁, p₂, hp₂, hpdiff⟩
    have hsum : p₁ + (c₀, (0 : ZMod 5)) = p₂ + (c, t) := by
      have hdiff' : p₁ - p₂ = (c, t) - (c₀, (0 : ZMod 5)) := by
        rw [hpdiff]
        ext <;> simp
      calc
        p₁ + (c₀, (0 : ZMod 5)) = (p₁ - p₂) + p₂ + (c₀, (0 : ZMod 5)) := by abel
        _ = ((c, t) - (c₀, (0 : ZMod 5))) + p₂ + (c₀, (0 : ZMod 5)) := by rw [hdiff']
        _ = p₂ + (c, t) := by abel
    have hct_eq := (hT'.unique_rep hp₁ hp₂ h0T' hct hsum).2
    exact ht (congrArg Prod.snd hct_eq).symm
  -- Project `T'` onto `H12` to obtain a common tiling complement `C` of `V₀, V₁, V₂`.
  let C : Finset H12 := T'.image Prod.fst
  have hmemC : ∀ c : H12, c ∈ C ↔ (c, (0 : ZMod 5)) ∈ T' := by
    intro c
    simp only [C, Finset.mem_image]
    constructor
    · rintro ⟨⟨c', t'⟩, hct', rfl⟩
      have ht0 : t' = 0 := hT'_fiber (c', t') hct'
      simpa [ht0] using hct'
    · intro h0
      exact ⟨(c, 0), h0, rfl⟩
  have hlayer_tiles : ∀ t : ZMod 5, Tiles (V_layer t) C := by
    intro t h
    rcases hT' (h, t) with ⟨⟨⟨⟨a, ta⟩, ha⟩, ⟨⟨c, tc⟩, hc⟩⟩, hac, huniq⟩
    have htc0 : tc = 0 := hT'_fiber (c, tc) hc
    have hta : ta = t := by
      have := congrArg Prod.snd hac
      simpa [htc0] using this
    have ha_layer : a ∈ V_layer t := by
      rw [← mem_A_tilde_iff, ← hta]
      exact ha
    have hc_C : c ∈ C := (hmemC c).mpr (by rwa [← htc0])
    have hac_h : a + c = h := by
      have := congrArg Prod.fst hac
      simpa using this
    refine ⟨(⟨a, ha_layer⟩, ⟨c, hc_C⟩), hac_h, ?_⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨c₁, hc₁⟩⟩ hsum₁
    have ha₁' : (a₁, t) ∈ A_tilde := (mem_A_tilde_iff a₁ t).mpr ha₁
    have hc₁' : (c₁, (0 : ZMod 5)) ∈ T' := (hmemC c₁).mp hc₁
    have hsum₁' : (a₁, t) + (c₁, (0 : ZMod 5)) = (h, t) := by
      ext <;> simp [hsum₁]
    have heq := huniq (⟨(a₁, t), ha₁'⟩, ⟨(c₁, 0), hc₁'⟩) hsum₁'
    have ha_eq : a₁ = a := congrArg (fun x => x.1.1.1) heq
    have hc_eq : c₁ = c := congrArg (fun x => x.2.1.1) heq
    subst ha_eq; subst hc_eq
    rfl
  exact no_common_complement ⟨C, hlayer_tiles 0, hlayer_tiles 4, hlayer_tiles 3⟩


end FugledeDim2.Finite

end Fuglede
