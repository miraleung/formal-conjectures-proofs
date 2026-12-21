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
public import SymbolLengthMilnorK.MilnorKTheory
public import SymbolLengthMilnorK.MvRatFuncDefs

/-!
# Degree-2 Lower Bound for Symbol Length in Milnor K-Theory

Clean-room Lean 4 proof of
`SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge`:
for $m \ge 1$ and prime $p$, every symbol-length bound $k$ of
$K^M_2(\mathbb{C}(x_1, \dots, x_m))/p$ satisfies $m - 1 \le k$
(Becher and Hoffmann [BecherHoffmann2004, Proposition 4.5]).
-/

@[expose] public section

open MilnorK

namespace SymbolLengthMilnorKTheory
/-
====================================================================================================
Section 1: General Algebraic API for Milnor K-Theory (`MilnorK F ℓ`)
====================================================================================================
-/

private theorem milnorK_neg_mul {F : Type*} [Field F] (ℓ : ℕ) (x y : MilnorK F ℓ) :
    (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  exact eq_neg_of_add_eq_zero_right h

private theorem milnorK_mul_neg {F : Type*} [Field F] (ℓ : ℕ) (x y : MilnorK F ℓ) :
    x * (-y) = -(x * y) := by
  have h : x * y + x * (-y) = 0 := by rw [← mul_add, add_neg_cancel, mul_zero]
  exact eq_neg_of_add_eq_zero_right h

/-- In any Milnor K-ring `K^M_*(F)/ℓ`, every unit `a` satisfies `{a}{-a} = 0`. -/
theorem of_mul_neg_self {F : Type*} [Field F] (ℓ : ℕ) (a : Fˣ) :
    of ℓ a * of ℓ (-a) = 0 := by
  by_cases ha : (a : F) = 1
  · have h1 : a = 1 := Units.ext ha
    rw [h1, of_one, zero_mul]
  · have h1ma : (1 : F) - (a : F) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    let b : Fˣ := Units.mk0 (1 - (a : F)) h1ma
    have hab : (a : F) + (b : F) = 1 := by simp [b]
    have h1 : of ℓ a * of ℓ b = 0 := of_mul_of_eq_zero ℓ a b hab
    have h1mai : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
      intro h
      have hinv : ((a⁻¹ : Fˣ) : F) = 1 := (sub_eq_zero.1 h).symm
      have : a⁻¹ = 1 := Units.ext hinv
      exact ha (congrArg Units.val (inv_eq_one.1 this))
    let c : Fˣ := Units.mk0 (1 - (a⁻¹ : Fˣ)) h1mai
    have hac : (a⁻¹ : Fˣ) + (c : F) = 1 := by simp [c]
    have h2 : of ℓ a⁻¹ * of ℓ c = 0 := of_mul_of_eq_zero ℓ a⁻¹ c hac
    have hc_eq : c = (-a)⁻¹ * b := by
      apply Units.ext
      simp only [c, b, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg]
      have ha0 : (a : F) ≠ 0 := a.ne_zero
      field_simp [ha0]
      ring
    rw [hc_eq, of_inv, of_mul, of_inv, milnorK_neg_mul] at h2
    have h4 : of ℓ a * (-of ℓ (-a) + of ℓ b) = 0 := neg_eq_zero.1 h2
    rw [mul_add, h1, add_zero, milnorK_mul_neg, neg_eq_zero] at h4
    exact h4

/-- In `K^M_*(F)/ℓ`, `{a}{a} = {a}{-1}` for every unit `a : Fˣ`. -/
theorem of_mul_self {F : Type*} [Field F] (ℓ : ℕ) (a : Fˣ) :
    of ℓ a * of ℓ a = of ℓ a * of ℓ (-1) := by
  have hneg : (-a : Fˣ) = (-1 : Fˣ) * a := by
    apply Units.ext
    simp
  have h := of_mul_neg_self ℓ a
  rw [hneg, of_mul, mul_add] at h
  have h2 : of ℓ (-1 : Fˣ) + of ℓ (-1 : Fˣ) = 0 := by
    rw [← of_mul]
    have : (-1 : Fˣ) * (-1 : Fˣ) = 1 := by
      apply Units.ext
      simp
    rw [this, of_one]
  have hneg1 : -of ℓ (-1 : Fˣ) = of ℓ (-1 : Fˣ) := by
    exact neg_eq_of_add_eq_zero_left h2
  calc of ℓ a * of ℓ a = -(of ℓ a * of ℓ (-1 : Fˣ)) := eq_neg_of_add_eq_zero_right h
    _ = of ℓ a * (-of ℓ (-1 : Fˣ)) := (milnorK_mul_neg ℓ _ _).symm
    _ = of ℓ a * of ℓ (-1 : Fˣ) := by rw [hneg1]

/-- Graded anti-commutativity of degree-1 generators in `K^M_*(F)/ℓ`: `{a}{b} = -({b}{a})`. -/
theorem of_mul_comm_neg {F : Type*} [Field F] (ℓ : ℕ) (a b : Fˣ) :
    of ℓ a * of ℓ b = -(of ℓ b * of ℓ a) := by
  have h := of_mul_neg_self ℓ (a * b)
  have hneg : (-(a * b) : Fˣ) = (-a) * b := by
    apply Units.ext
    simp
  have hnegb : (-b : Fˣ) = (-1 : Fˣ) * b := by
    apply Units.ext
    simp
  have hnega : (-a : Fˣ) = (-1 : Fˣ) * a := by
    apply Units.ext
    simp
  rw [hneg, of_mul, of_mul, add_mul, mul_add, mul_add, of_mul_neg_self, zero_add] at h
  have hba : of ℓ b * of ℓ (-a) = of ℓ b * of ℓ (-1) + of ℓ b * of ℓ a := by
    rw [hnega, of_mul, mul_add]
  have hbb : of ℓ b * of ℓ (-1) + of ℓ b * of ℓ b = 0 := by
    rw [← mul_add, ← of_mul, ← hnegb, of_mul_neg_self]
  rw [hba] at h
  have hsum : of ℓ a * of ℓ b + of ℓ b * of ℓ a = 0 := by
    calc of ℓ a * of ℓ b + of ℓ b * of ℓ a
        = of ℓ a * of ℓ b + of ℓ b * of ℓ a + (of ℓ b * of ℓ (-1) + of ℓ b * of ℓ b) := by
            rw [hbb, add_zero]
      _ = of ℓ a * of ℓ b + (of ℓ b * of ℓ (-1) + of ℓ b * of ℓ a + of ℓ b * of ℓ b) := by abel
      _ = 0 := h
  exact eq_neg_of_add_eq_zero_left hsum

/-- Functorial ring homomorphism `K^M_*(F)/ℓ →+* K^M_*(E)/ℓ` induced by a field homomorphism
`f : F →+* E`. -/
noncomputable def mapRingHom {F E : Type*} [Field F] [Field E] (ℓ : ℕ) (f : F →+* E) :
    MilnorK F ℓ →+* MilnorK E ℓ :=
  let g : Additive Fˣ →+ MilnorK E ℓ :=
    { toFun := fun a ↦ of ℓ (Units.map f.toMonoidHom a.toMul)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ g.toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab =>
      have hab' : ((Units.map f.toMonoidHom a : Eˣ) : E) +
          ((Units.map f.toMonoidHom b : Eˣ) : E) = 1 := by
        simpa using congrArg f hab
      simpa [g] using of_mul_of_eq_zero ℓ (Units.map f.toMonoidHom a)
        (Units.map f.toMonoidHom b) hab'
    | natCast =>
      simp⟩

theorem mapRingHom_of {F E : Type*} [Field F] [Field E] (ℓ : ℕ) (f : F →+* E) (a : Fˣ) :
    mapRingHom ℓ f (of ℓ a) = of ℓ (Units.map f.toMonoidHom a) := by
  simp [mapRingHom, of, RingQuot.lift_mkRingHom_apply]

theorem mapRingHom_symbol {F E : Type*} [Field F] [Field E] (ℓ : ℕ) (f : F →+* E) {n : ℕ}
    (a : Fin n → Fˣ) :
    mapRingHom ℓ f (symbol ℓ a) = symbol ℓ (fun i ↦ Units.map f.toMonoidHom (a i)) := by
  simp [symbol, map_list_prod, List.map_ofFn, Function.comp_def, mapRingHom_of]

theorem mapRingHom_comp {F E L : Type*} [Field F] [Field E] [Field L] (ℓ : ℕ)
    (g : E →+* L) (f : F →+* E) :
    (mapRingHom ℓ g).comp (mapRingHom ℓ f) = mapRingHom ℓ (g.comp f) := by
  apply RingQuot.ringQuot_ext
  have h : (((mapRingHom ℓ g).comp (mapRingHom ℓ f)).comp
      (RingQuot.mkRingHom (MilnorK.Rel F ℓ))).toIntAlgHom =
      ((mapRingHom ℓ (g.comp f)).comp
      (RingQuot.mkRingHom (MilnorK.Rel F ℓ))).toIntAlgHom := by
    apply TensorAlgebra.hom_ext
    ext a
    change mapRingHom ℓ g (mapRingHom ℓ f (of ℓ a.toMul)) =
      mapRingHom ℓ (g.comp f) (of ℓ a.toMul)
    simp only [mapRingHom_of]
    congr 1
  exact congrArg AlgHom.toRingHom h

theorem mapRingHom_id {F : Type*} [Field F] (ℓ : ℕ) :
    mapRingHom ℓ (RingHom.id F) = RingHom.id (MilnorK F ℓ) := by
  apply RingQuot.ringQuot_ext
  have h : ((mapRingHom ℓ (RingHom.id F)).comp
      (RingQuot.mkRingHom (MilnorK.Rel F ℓ))).toIntAlgHom =
      ((RingHom.id (MilnorK F ℓ)).comp
      (RingQuot.mkRingHom (MilnorK.Rel F ℓ))).toIntAlgHom := by
    apply TensorAlgebra.hom_ext
    ext a
    change mapRingHom ℓ (RingHom.id F) (of ℓ a.toMul) = of ℓ a.toMul
    simp [mapRingHom_of]
  exact congrArg AlgHom.toRingHom h

/-- A field isomorphism `e : F ≃+* E` induces a ring isomorphism `K^M_*(F)/ℓ ≃+* K^M_*(E)/ℓ`. -/
noncomputable def mapRingEquiv {F E : Type*} [Field F] [Field E] (ℓ : ℕ) (e : F ≃+* E) :
    MilnorK F ℓ ≃+* MilnorK E ℓ where
  toFun := mapRingHom ℓ e.toRingHom
  invFun := mapRingHom ℓ e.symm.toRingHom
  left_inv x := by
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id F := RingHom.ext e.symm_apply_apply
    have h : (mapRingHom ℓ e.symm.toRingHom).comp (mapRingHom ℓ e.toRingHom) =
        RingHom.id (MilnorK F ℓ) := by
      rw [mapRingHom_comp, he, mapRingHom_id]
    exact RingHom.congr_fun h x
  right_inv x := by
    have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id E := RingHom.ext e.apply_symm_apply
    have h : (mapRingHom ℓ e.toRingHom).comp (mapRingHom ℓ e.symm.toRingHom) =
        RingHom.id (MilnorK E ℓ) := by
      rw [mapRingHom_comp, he, mapRingHom_id]
    exact RingHom.congr_fun h x
  map_mul' := (mapRingHom ℓ e.toRingHom).map_mul
  map_add' := (mapRingHom ℓ e.toRingHom).map_add

private theorem symbolLengthBounds_subset_of_ringEquiv {A B : Type*} [Field A] [Field B]
    (ℓ n : ℕ) (φ : A ≃+* B) :
    symbolLengthBounds A ℓ n ⊆ symbolLengthBounds B ℓ n := by
  intro m hm x hx
  have hx' : mapRingHom ℓ φ.symm.toRingHom x ∈ MilnorK.grade A ℓ n := by
    have hle : (MilnorK.grade B ℓ n).map (mapRingHom ℓ φ.symm.toRingHom).toAddMonoidHom ≤
        MilnorK.grade A ℓ n := by
      rw [MilnorK.grade, AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      change mapRingHom ℓ φ.symm.toRingHom (symbol ℓ a) ∈ MilnorK.grade A ℓ n
      rw [mapRingHom_symbol]
      exact symbol_mem_grade A ℓ _
    exact hle ⟨x, hx, rfl⟩
  obtain ⟨k, hk, s, hs⟩ := hm _ hx'
  refine ⟨k, hk, fun i j ↦ Units.map φ.toRingHom.toMonoidHom (s i j), ?_⟩
  have hcomp := congrArg (mapRingHom ℓ φ.toRingHom) hs
  have hlhs : mapRingHom ℓ φ.toRingHom (mapRingHom ℓ φ.symm.toRingHom x) = x :=
    (mapRingEquiv ℓ φ).apply_symm_apply x
  rw [hlhs, map_sum] at hcomp
  simpa only [mapRingHom_symbol] using hcomp

/-- `symbolLengthBounds` is invariant under field isomorphism `e : F ≃+* E`. -/
theorem symbolLengthBounds_congr {F E : Type*} [Field F] [Field E] (ℓ n : ℕ) (e : F ≃+* E) :
    symbolLengthBounds F ℓ n = symbolLengthBounds E ℓ n :=
  Set.Subset.antisymm (symbolLengthBounds_subset_of_ringEquiv ℓ n e)
    (symbolLengthBounds_subset_of_ringEquiv ℓ n e.symm)

/-- When `d ∣ ℓ`, there is a canonical reduction homomorphism `K^M_*(F)/ℓ →+* K^M_*(F)/d`. -/
noncomputable def modRingHom {F : Type*} [Field F] {d ℓ : ℕ} (hd : d ∣ ℓ) :
    MilnorK F ℓ →+* MilnorK F d :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ (ofHom (F := F) d).toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab => simpa using of_mul_of_eq_zero d a b hab
    | natCast =>
      rcases hd with ⟨c, rfl⟩
      simp [natCast_eq_zero]⟩

theorem modRingHom_of {F : Type*} [Field F] {d ℓ : ℕ} (hd : d ∣ ℓ) (a : Fˣ) :
    modRingHom hd (of ℓ a) = of d a := by
  simp [modRingHom, of, RingQuot.lift_mkRingHom_apply]

theorem modRingHom_symbol {F : Type*} [Field F] {d ℓ : ℕ} (hd : d ∣ ℓ) {n : ℕ} (a : Fin n → Fˣ) :
    modRingHom hd (symbol ℓ a) = symbol d a := by
  simp [symbol, map_list_prod, List.map_ofFn, Function.comp_def, modRingHom_of]

/-- Modulo `1`, the Milnor K-ring `K^M_*(F)/1` is trivial (`0 = 1`), so its symbol length is `0`. -/
theorem grade_eq_bot_of_ell_one (F : Type*) [Field F] (n : ℕ) : grade F 1 n = ⊥ := by
  have h10 : (1 : MilnorK F 1) = 0 := by simpa using natCast_eq_zero (F := F) 1
  rw [eq_bot_iff]
  intro x _
  rw [AddSubgroup.mem_bot]
  calc x = 1 * x := (one_mul x).symm
    _ = 0 * x := by rw [h10]
    _ = 0 := zero_mul x

/-
====================================================================================================
Section 2: Lexicographic Monomial Valuation & Leading-Coefficient Root Multiplicity on
`MvRatFunc (Fin (r + 1)) ℂ`
====================================================================================================
-/

/-- Explicit ring isomorphism `MvPolynomial (Fin (r + 1)) ℂ ≃+* MvPolynomial (Fin r) (Polynomial ℂ)`
isolating variable `0` as the base polynomial variable `Polynomial.X`. -/
private noncomputable def mvPolyFinSuccEquiv (r : ℕ) :
    MvPolynomial (Fin (r + 1)) ℂ ≃+* MvPolynomial (Fin r) (Polynomial ℂ) :=
  let toFun : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial (Fin r) (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      (Fin.cases (MvPolynomial.C Polynomial.X) (fun i ↦ MvPolynomial.X i))
  let invFun : MvPolynomial (Fin r) (Polynomial ℂ) →+* MvPolynomial (Fin (r + 1)) ℂ :=
    MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (fun i ↦ MvPolynomial.X i.succ)
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      have h : invFun.comp toFun = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [toFun, invFun]
        · intro i
          cases i using Fin.cases with
          | zero => simp [toFun, invFun]
          | succ j => simp [toFun, invFun]
      exact RingHom.congr_fun h x
    right_inv := fun x ↦ by
      have h : toFun.comp invFun = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial]
            simp [toFun, invFun]
        · intro j
          simp [toFun, invFun]
      exact RingHom.congr_fun h x
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- Induced field isomorphism
`MvRatFunc (Fin (r + 1)) ℂ ≃+* FractionRing (MvPolynomial (Fin r) (Polynomial ℂ))`. -/
private noncomputable def mvRatFuncFinSuccEquiv (r : ℕ) :
    MvRatFunc (Fin (r + 1)) ℂ ≃+* FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)) :=
  IsFractionRing.ringEquivOfRingEquiv (mvPolyFinSuccEquiv r)

/-- Generic Grothendieck-group extension of a multiplicative map `f : A → M` (on nonzero elements of
an integral domain `A` into an additive commutative group `M`) to `(FractionRing A)ˣ →+ M`. -/
private noncomputable def fractionUnitsHom {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M]
    (f : A → M) (hmul : ∀ a b : A, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b) :
    Additive (FractionRing A)ˣ →+ M :=
  have hpair : ∀ u : (FractionRing A)ˣ,
      ∃ p q : A, p ≠ 0 ∧ q ≠ 0 ∧
        algebraMap A (FractionRing A) p / algebraMap A (FractionRing A) q = (u : FractionRing A) :=
    fun u ↦ by
      obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := A) (u : FractionRing A)
      have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hp0 : p ≠ 0 := by
        intro hp
        rw [hp, map_zero, zero_div] at hpq
        exact u.ne_zero hpq.symm
      exact ⟨p, q, hp0, hq0, hpq⟩
  have hwd : ∀ {p₁ q₁ p₂ q₂ : A}, p₁ ≠ 0 → q₁ ≠ 0 → p₂ ≠ 0 → q₂ ≠ 0 →
      algebraMap A (FractionRing A) p₁ / algebraMap A (FractionRing A) q₁ =
        algebraMap A (FractionRing A) p₂ / algebraMap A (FractionRing A) q₂ →
      f p₁ - f q₁ = f p₂ - f q₂ := by
    intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ heq
    have hq₁' : algebraMap A (FractionRing A) q₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hq₁
    have hq₂' : algebraMap A (FractionRing A) q₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hq₂
    have hcross' : algebraMap A (FractionRing A) (p₁ * q₂) =
        algebraMap A (FractionRing A) (p₂ * q₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hq₁' hq₂').1 heq
    have hcross : p₁ * q₂ = p₂ * q₁ := IsFractionRing.injective A (FractionRing A) hcross'
    have h1 := hmul p₁ q₂ hp₁ hq₂
    have h2 := hmul p₂ q₁ hp₂ hq₁
    rw [hcross] at h1
    have h3 : f p₁ + f q₂ = f p₂ + f q₁ := h1.symm.trans h2
    exact sub_eq_sub_iff_add_eq_add.2 h3
  have hf1 : f 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    exact (add_eq_left.1 h.symm)
  { toFun := fun u ↦
      let h := hpair u.toMul
      f h.choose - f h.choose_spec.choose
    map_zero' := by
      let h := hpair 1
      have heq := hwd h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
        one_ne_zero one_ne_zero (by simpa using h.choose_spec.choose_spec.2.2)
      simpa [hf1] using heq
    map_add' := fun u v ↦ by
      let hu := hpair u.toMul
      let hv := hpair v.toMul
      let huv := hpair (u.toMul * v.toMul)
      set p₁ := hu.choose
      set q₁ := hu.choose_spec.choose
      set p₂ := hv.choose
      set q₂ := hv.choose_spec.choose
      have hp₁ : p₁ ≠ 0 := hu.choose_spec.choose_spec.1
      have hq₁ : q₁ ≠ 0 := hu.choose_spec.choose_spec.2.1
      have hp₂ : p₂ ≠ 0 := hv.choose_spec.choose_spec.1
      have hq₂ : q₂ ≠ 0 := hv.choose_spec.choose_spec.2.1
      have hdiv : algebraMap A (FractionRing A) (p₁ * p₂) /
          algebraMap A (FractionRing A) (q₁ * q₂) =
          ((u.toMul * v.toMul : (FractionRing A)ˣ) : _) := by
        rw [map_mul, map_mul, ← div_mul_div_comm, hu.choose_spec.choose_spec.2.2,
          hv.choose_spec.choose_spec.2.2, Units.val_mul]
      have heq := hwd huv.choose_spec.choose_spec.1 huv.choose_spec.choose_spec.2.1
        (mul_ne_zero hp₁ hp₂) (mul_ne_zero hq₁ hq₂)
        (huv.choose_spec.choose_spec.2.2.trans hdiv.symm)
      change f huv.choose - f huv.choose_spec.choose = (f p₁ - f q₁) + (f p₂ - f q₂)
      rw [heq, hmul p₁ p₂ hp₁ hp₂, hmul q₁ q₂ hq₁ hq₂]
      abel }

private theorem fractionUnitsHom_div {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M]
    (f : A → M) (hmul : ∀ a b : A, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b)
    (u : (FractionRing A)ˣ) {p q : A} (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : algebraMap A (FractionRing A) p / algebraMap A (FractionRing A) q = (u : _)) :
    fractionUnitsHom f hmul (Additive.ofMul u) = f p - f q := by
  dsimp only [fractionUnitsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  set h := (by
    obtain ⟨p', q', hq', hpq'⟩ := IsFractionRing.div_surjective (A := A) (u : FractionRing A)
    have hq0 : q' ≠ 0 := nonZeroDivisors.ne_zero hq'
    have hp0 : p' ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_div] at hpq'
      exact u.ne_zero hpq'.symm
    exact ⟨p', q', hp0, hq0, hpq'⟩ :
      ∃ p' q' : A, p' ≠ 0 ∧ q' ≠ 0 ∧
        algebraMap A (FractionRing A) p' / algebraMap A (FractionRing A) q' = (u : FractionRing A))
  have hq₁' : algebraMap A (FractionRing A) h.choose_spec.choose ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2
      h.choose_spec.choose_spec.2.1
  have hq₂' : algebraMap A (FractionRing A) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hq
  have hcross' : algebraMap A (FractionRing A) (h.choose * q) =
      algebraMap A (FractionRing A) (p * h.choose_spec.choose) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hq₁' hq₂').1 (h.choose_spec.choose_spec.2.2.trans heq.symm)
  have hcross : h.choose * q = p * h.choose_spec.choose :=
    IsFractionRing.injective A (FractionRing A) hcross'
  have h1 := hmul h.choose q h.choose_spec.choose_spec.1 hq
  have h2 := hmul p h.choose_spec.choose hp h.choose_spec.choose_spec.2.1
  rw [hcross] at h1
  exact sub_eq_sub_iff_add_eq_add.2 (h1.symm.trans h2)

/-- Lexicographic degree homomorphism on `(FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)))ˣ`. -/
private noncomputable def ratLexDeg (r : ℕ) :
    Additive (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)))ˣ →+ (Fin r → ℤ) :=
  fractionUnitsHom (fun P i ↦ ((MonomialOrder.lex.degree P i : ℕ) : ℤ)) fun P Q hP hQ ↦ by
    ext i
    simp [MonomialOrder.degree_mul hP hQ]

/-- Root multiplicity of the lexicographic leading coefficient at `α : ℂ`. -/
private noncomputable def ratRootMult (r : ℕ) (α : ℂ) :
    Additive (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)))ˣ →+ ℤ :=
  fractionUnitsHom
    (fun P ↦ (Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff P) : ℤ))
    fun P Q hP hQ ↦ by
      have hlcP : MonomialOrder.lex.leadingCoeff P ≠ 0 :=
        MonomialOrder.leadingCoeff_ne_zero_iff.2 hP
      have hlcQ : MonomialOrder.lex.leadingCoeff Q ≠ 0 :=
        MonomialOrder.leadingCoeff_ne_zero_iff.2 hQ
      rw [MonomialOrder.leadingCoeff_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hlcP hlcQ),
        Nat.cast_add]

/-- **Steinberg trichotomy for `(ratLexDeg, ratRootMult)`**: if `a + b = 1` in
`FractionRing (MvPolynomial (Fin r) (Polynomial ℂ))`, then either `a` is trivial in both maps, `b`
is trivial in both maps, both have zero lexicographic degree, or both have identical lexicographic
degree and identical leading-coefficient root multiplicities at every `α : ℂ`. -/
private theorem ratVal_steinberg_trichotomy {r : ℕ}
    (a b : (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)))ˣ)
    (hab : (a : FractionRing (MvPolynomial (Fin r) (Polynomial ℂ))) + (b : _) = 1) :
    (ratLexDeg r (Additive.ofMul a) = 0 ∧ ∀ α, ratRootMult r α (Additive.ofMul a) = 0) ∨
    (ratLexDeg r (Additive.ofMul b) = 0 ∧ ∀ α, ratRootMult r α (Additive.ofMul b) = 0) ∨
    (ratLexDeg r (Additive.ofMul a) = 0 ∧ ratLexDeg r (Additive.ofMul b) = 0) ∨
    (ratLexDeg r (Additive.ofMul a) = ratLexDeg r (Additive.ofMul b) ∧
      ∀ α, ratRootMult r α (Additive.ofMul a) = ratRootMult r α (Additive.ofMul b)) := by
  let A := MvPolynomial (Fin r) (Polynomial ℂ)
  let K := FractionRing A
  obtain ⟨p₁, q₁, hq₁m, ha_eq⟩ := IsFractionRing.div_surjective (A := A) (a : K)
  obtain ⟨p₂, q₂, hq₂m, hb_eq⟩ := IsFractionRing.div_surjective (A := A) (b : K)
  have hq₁ : q₁ ≠ 0 := nonZeroDivisors.ne_zero hq₁m
  have hq₂ : q₂ ≠ 0 := nonZeroDivisors.ne_zero hq₂m
  have hp₁ : p₁ ≠ 0 := fun h ↦ a.ne_zero (by rw [← ha_eq, h, map_zero, zero_div])
  have hp₂ : p₂ ≠ 0 := fun h ↦ b.ne_zero (by rw [← hb_eq, h, map_zero, zero_div])
  have hq₁K : algebraMap A K q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hq₁
  have hq₂K : algebraMap A K q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hq₂
  have hsumA : p₁ * q₂ + p₂ * q₁ = q₁ * q₂ := by
    apply IsFractionRing.injective A K
    rw [map_add, map_mul, map_mul, map_mul]
    have h1 : algebraMap A K p₁ / algebraMap A K q₁ +
        algebraMap A K p₂ / algebraMap A K q₂ = 1 := by
      rw [ha_eq, hb_eq, hab]
    rw [div_add_div _ _ hq₁K hq₂K, div_eq_one_iff_eq (mul_ne_zero hq₁K hq₂K)] at h1
    rw [mul_comm (algebraMap A K p₂)]
    exact h1
  set x : A := p₁ * q₂
  set y : A := p₂ * q₁
  set z : A := q₁ * q₂
  have hx0 : x ≠ 0 := mul_ne_zero hp₁ hq₂
  have hy0 : y ≠ 0 := mul_ne_zero hp₂ hq₁
  have hz0 : z ≠ 0 := mul_ne_zero hq₁ hq₂
  have hdeg_a : ratLexDeg r (Additive.ofMul a) =
      (fun i ↦ ((MonomialOrder.lex.degree p₁ i : ℕ) : ℤ) -
        ((MonomialOrder.lex.degree q₁ i : ℕ) : ℤ)) :=
    fractionUnitsHom_div _ _ a hp₁ hq₁ ha_eq
  have hdeg_b : ratLexDeg r (Additive.ofMul b) =
      (fun i ↦ ((MonomialOrder.lex.degree p₂ i : ℕ) : ℤ) -
        ((MonomialOrder.lex.degree q₂ i : ℕ) : ℤ)) :=
    fractionUnitsHom_div _ _ b hp₂ hq₂ hb_eq
  have hmult_a : ∀ α, ratRootMult r α (Additive.ofMul a) =
      (Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff p₁) : ℤ) -
        (Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff q₁) : ℤ) :=
    fun α ↦ fractionUnitsHom_div _ _ a hp₁ hq₁ ha_eq
  have hmult_b : ∀ α, ratRootMult r α (Additive.ofMul b) =
      (Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff p₂) : ℤ) -
        (Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff q₂) : ℤ) :=
    fun α ↦ fractionUnitsHom_div _ _ b hp₂ hq₂ hb_eq
  rcases lt_trichotomy (MonomialOrder.lex.toSyn (MonomialOrder.lex.degree y))
      (MonomialOrder.lex.toSyn (MonomialOrder.lex.degree x)) with hlt | heq | hgt
  · left
    have hdz : MonomialOrder.lex.degree z = MonomialOrder.lex.degree x := by
      rw [← hsumA]
      exact MonomialOrder.degree_add_of_lt hlt
    have hlcz : MonomialOrder.lex.leadingCoeff z = MonomialOrder.lex.leadingCoeff x := by
      rw [← hsumA]
      exact MonomialOrder.leadingCoeff_add_of_lt hlt
    rw [MonomialOrder.degree_mul hq₁ hq₂, MonomialOrder.degree_mul hp₁ hq₂] at hdz
    have hdp : MonomialOrder.lex.degree p₁ = MonomialOrder.lex.degree q₁ :=
      (add_right_cancel hdz).symm
    rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_mul] at hlcz
    have hlcp : MonomialOrder.lex.leadingCoeff p₁ = MonomialOrder.lex.leadingCoeff q₁ :=
      (mul_right_cancel₀ (MonomialOrder.leadingCoeff_ne_zero_iff.2 hq₂) hlcz).symm
    refine ⟨?_, fun α ↦ ?_⟩
    · rw [hdeg_a, hdp]
      ext i
      simp
    · rw [hmult_a, hlcp, sub_self]
  · have hdeg_xy : MonomialOrder.lex.degree y = MonomialOrder.lex.degree x :=
      MonomialOrder.lex.toSyn.injective heq
    have hdeg_ab : ratLexDeg r (Additive.ofMul a) = ratLexDeg r (Additive.ofMul b) := by
      rw [MonomialOrder.degree_mul hp₂ hq₁, MonomialOrder.degree_mul hp₁ hq₂] at hdeg_xy
      rw [hdeg_a, hdeg_b]
      ext i
      have hi := congrArg (fun f : Fin r →₀ ℕ ↦ (f i : ℤ)) hdeg_xy
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add] at hi
      omega
    have hle : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree z) ≤
        MonomialOrder.lex.toSyn (MonomialOrder.lex.degree x) := by
      rw [← hsumA]
      calc MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (x + y))
          ≤ MonomialOrder.lex.toSyn (MonomialOrder.lex.degree x) ⊔
            MonomialOrder.lex.toSyn (MonomialOrder.lex.degree y) :=
            MonomialOrder.degree_add_le
        _ = MonomialOrder.lex.toSyn (MonomialOrder.lex.degree x) := by rw [heq, sup_idem]
    rcases eq_or_lt_of_le hle with hzeq | hzlt
    · right; right; left
      have hdz : MonomialOrder.lex.degree z = MonomialOrder.lex.degree x :=
        MonomialOrder.lex.toSyn.injective hzeq
      rw [MonomialOrder.degree_mul hq₁ hq₂, MonomialOrder.degree_mul hp₁ hq₂] at hdz
      have hdp : MonomialOrder.lex.degree p₁ = MonomialOrder.lex.degree q₁ :=
        (add_right_cancel hdz).symm
      have ha0 : ratLexDeg r (Additive.ofMul a) = 0 := by
        rw [hdeg_a, hdp]
        ext i
        simp
      exact ⟨ha0, hdeg_ab.symm.trans ha0⟩
    · right; right; right
      refine ⟨hdeg_ab, fun α ↦ ?_⟩
      have hcoeff0 : x.coeff (MonomialOrder.lex.degree x) + y.coeff (MonomialOrder.lex.degree x) = 0 := by
        have h0 : (x + y).coeff (MonomialOrder.lex.degree x) = 0 := by
          rw [hsumA]
          exact MonomialOrder.coeff_eq_zero_of_lt hzlt
        have h1 : (x + y).coeff (MonomialOrder.lex.degree x) =
            x.coeff (MonomialOrder.lex.degree x) + y.coeff (MonomialOrder.lex.degree x) :=
          DFunLike.congr_fun
            (AddMonoidAlgebra.coeff_add (x : MvPolynomial (Fin r) (Polynomial ℂ)) y)
            (MonomialOrder.lex.degree x)
        rwa [h1] at h0
      have hlc_sum : MonomialOrder.lex.leadingCoeff x + MonomialOrder.lex.leadingCoeff y = 0 := by
        simpa [MonomialOrder.leadingCoeff, hdeg_xy] using hcoeff0
      have hlc_neg : MonomialOrder.lex.leadingCoeff y = -MonomialOrder.lex.leadingCoeff x :=
        eq_neg_of_add_eq_zero_right hlc_sum
      have hlc_y_ne : MonomialOrder.lex.leadingCoeff y ≠ 0 :=
        MonomialOrder.leadingCoeff_ne_zero_iff.2 hy0
      have hlc_x_ne : MonomialOrder.lex.leadingCoeff x ≠ 0 :=
        MonomialOrder.leadingCoeff_ne_zero_iff.2 hx0
      have hrm_eq :
          Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff y) =
            Polynomial.rootMultiplicity α (MonomialOrder.lex.leadingCoeff x) := by
        have hrm_neg : ∀ q : Polynomial ℂ, q ≠ 0 →
            Polynomial.rootMultiplicity α (-q) = Polynomial.rootMultiplicity α q := by
          intro q hq
          have h1 : (-1 : Polynomial ℂ) * q = -q := by ring
          rw [← h1, Polynomial.rootMultiplicity_mul (mul_ne_zero (by norm_num) hq)]
          have hneg1 : Polynomial.rootMultiplicity α (-1 : Polynomial ℂ) = 0 := by
            rw [Polynomial.rootMultiplicity_eq_zero_iff]
            intro h
            simp [Polynomial.IsRoot] at h
          rw [hneg1, zero_add]
        rw [hlc_neg, hrm_neg _ hlc_x_ne]
      rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_mul] at hrm_eq
      rw [Polynomial.rootMultiplicity_mul (by rwa [← MonomialOrder.leadingCoeff_mul]),
        Polynomial.rootMultiplicity_mul (by rwa [← MonomialOrder.leadingCoeff_mul])] at hrm_eq
      rw [hmult_a, hmult_b]
      omega
  · right; left
    have hdz : MonomialOrder.lex.degree z = MonomialOrder.lex.degree y := by
      rw [← hsumA, add_comm]
      exact MonomialOrder.degree_add_of_lt hgt
    have hlcz : MonomialOrder.lex.leadingCoeff z = MonomialOrder.lex.leadingCoeff y := by
      rw [← hsumA, add_comm]
      exact MonomialOrder.leadingCoeff_add_of_lt hgt
    rw [MonomialOrder.degree_mul hq₁ hq₂, MonomialOrder.degree_mul hp₂ hq₁] at hdz
    have hdp : MonomialOrder.lex.degree p₂ = MonomialOrder.lex.degree q₂ := by
      rw [add_comm (MonomialOrder.lex.degree q₁)] at hdz
      exact (add_right_cancel hdz).symm
    rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_mul] at hlcz
    have hlcp : MonomialOrder.lex.leadingCoeff p₂ = MonomialOrder.lex.leadingCoeff q₂ := by
      rw [mul_comm (MonomialOrder.lex.leadingCoeff q₁)] at hlcz
      exact (mul_right_cancel₀ (MonomialOrder.leadingCoeff_ne_zero_iff.2 hq₁) hlcz).symm
    refine ⟨?_, fun α ↦ ?_⟩
    · rw [hdeg_b, hdp]
      ext i
      simp
    · rw [hmult_b, hlcp, sub_self]

/-
====================================================================================================
Section 3: Degree-2 Block-Matrix Invariant & Proof of `variants.degree_two_ge`
====================================================================================================
-/

/-- Explicit 3-graded truncated ring over `ZMod p` used to detect the degree-2 symbol-length lower
bound `m - 1` (Becher–Hoffmann Prop. 4.5). Its degree-2 component holds `(B, C)` where
`B = u₁ w₂ᵀ - u₂ w₁ᵀ` and `C = w₁ w₂ᵀ - w₂ w₁ᵀ`. -/
private structure TruncDeg2Ring (p r : ℕ) where
  s : ZMod p
  u : Fin r → ZMod p
  w : Fin r → ZMod p
  B : Matrix (Fin r) (Fin r) (ZMod p)
  C : Matrix (Fin r) (Fin r) (ZMod p)

private theorem TruncDeg2Ring.ext_iff {p r : ℕ} (x y : TruncDeg2Ring p r) :
    x = y ↔ x.s = y.s ∧ x.u = y.u ∧ x.w = y.w ∧ x.B = y.B ∧ x.C = y.C := by
  cases x; cases y; simp

private def outerProd {R : Type*} [Mul R] {r : ℕ} (a b : Fin r → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ a i * b j

private instance instZeroTruncDeg2Ring (p r : ℕ) : Zero (TruncDeg2Ring p r) :=
  ⟨⟨0, 0, 0, 0, 0⟩⟩

private instance instOneTruncDeg2Ring (p r : ℕ) : One (TruncDeg2Ring p r) :=
  ⟨⟨1, 0, 0, 0, 0⟩⟩

private instance instAddTruncDeg2Ring (p r : ℕ) : Add (TruncDeg2Ring p r) :=
  ⟨fun x y ↦ ⟨x.s + y.s, x.u + y.u, x.w + y.w, x.B + y.B, x.C + y.C⟩⟩

private instance instNegTruncDeg2Ring (p r : ℕ) : Neg (TruncDeg2Ring p r) :=
  ⟨fun x ↦ ⟨-x.s, -x.u, -x.w, -x.B, -x.C⟩⟩

private instance instMulTruncDeg2Ring (p r : ℕ) : Mul (TruncDeg2Ring p r) :=
  ⟨fun x y ↦
    ⟨x.s * y.s,
     x.s • y.u + y.s • x.u,
     x.s • y.w + y.s • x.w,
     x.s • y.B + y.s • x.B + (outerProd x.u y.w - outerProd y.u x.w),
     x.s • y.C + y.s • x.C + (outerProd x.w y.w - outerProd y.w x.w)⟩⟩

private theorem TruncDeg2Ring.zero_s {p r : ℕ} : (0 : TruncDeg2Ring p r).s = 0 := rfl
private theorem TruncDeg2Ring.zero_u {p r : ℕ} : (0 : TruncDeg2Ring p r).u = 0 := rfl
private theorem TruncDeg2Ring.zero_w {p r : ℕ} : (0 : TruncDeg2Ring p r).w = 0 := rfl
private theorem TruncDeg2Ring.zero_B {p r : ℕ} : (0 : TruncDeg2Ring p r).B = 0 := rfl
private theorem TruncDeg2Ring.zero_C {p r : ℕ} : (0 : TruncDeg2Ring p r).C = 0 := rfl

private theorem TruncDeg2Ring.one_s {p r : ℕ} : (1 : TruncDeg2Ring p r).s = 1 := rfl
private theorem TruncDeg2Ring.one_u {p r : ℕ} : (1 : TruncDeg2Ring p r).u = 0 := rfl
private theorem TruncDeg2Ring.one_w {p r : ℕ} : (1 : TruncDeg2Ring p r).w = 0 := rfl
private theorem TruncDeg2Ring.one_B {p r : ℕ} : (1 : TruncDeg2Ring p r).B = 0 := rfl
private theorem TruncDeg2Ring.one_C {p r : ℕ} : (1 : TruncDeg2Ring p r).C = 0 := rfl

private theorem TruncDeg2Ring.add_s {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x + y).s = x.s + y.s := rfl
private theorem TruncDeg2Ring.add_u {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x + y).u = x.u + y.u := rfl
private theorem TruncDeg2Ring.add_w {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x + y).w = x.w + y.w := rfl
private theorem TruncDeg2Ring.add_B {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x + y).B = x.B + y.B := rfl
private theorem TruncDeg2Ring.add_C {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x + y).C = x.C + y.C := rfl

private theorem TruncDeg2Ring.neg_s {p r : ℕ} (x : TruncDeg2Ring p r) : (-x).s = -x.s := rfl
private theorem TruncDeg2Ring.neg_u {p r : ℕ} (x : TruncDeg2Ring p r) : (-x).u = -x.u := rfl
private theorem TruncDeg2Ring.neg_w {p r : ℕ} (x : TruncDeg2Ring p r) : (-x).w = -x.w := rfl
private theorem TruncDeg2Ring.neg_B {p r : ℕ} (x : TruncDeg2Ring p r) : (-x).B = -x.B := rfl
private theorem TruncDeg2Ring.neg_C {p r : ℕ} (x : TruncDeg2Ring p r) : (-x).C = -x.C := rfl

private theorem TruncDeg2Ring.mul_s {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x * y).s = x.s * y.s := rfl
private theorem TruncDeg2Ring.mul_u {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x * y).u = x.s • y.u + y.s • x.u := rfl
private theorem TruncDeg2Ring.mul_w {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x * y).w = x.s • y.w + y.s • x.w := rfl
private theorem TruncDeg2Ring.mul_B {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x * y).B = x.s • y.B + y.s • x.B + (outerProd x.u y.w - outerProd y.u x.w) := rfl
private theorem TruncDeg2Ring.mul_C {p r : ℕ} (x y : TruncDeg2Ring p r) :
    (x * y).C = x.s • y.C + y.s • x.C + (outerProd x.w y.w - outerProd y.w x.w) := rfl

private instance instRingTruncDeg2Ring (p r : ℕ) : Ring (TruncDeg2Ring p r) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨zero_add _, zero_add _, zero_add _, zero_add _, zero_add _⟩
  add_zero x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨add_zero _, add_zero _, add_zero _, add_zero _, add_zero _⟩
  add_comm x y := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨add_comm _ _, add_comm _ _, add_comm _ _, add_comm _ _, add_comm _ _⟩
  neg_add_cancel x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel _, neg_add_cancel _,
      neg_add_cancel _⟩
  mul_assoc x y z := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨mul_assoc _ _ _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [TruncDeg2Ring.mul_u, TruncDeg2Ring.mul_s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · ext i
      simp only [TruncDeg2Ring.mul_w, TruncDeg2Ring.mul_s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [TruncDeg2Ring.mul_B, TruncDeg2Ring.mul_s, TruncDeg2Ring.mul_u, TruncDeg2Ring.mul_w,
        outerProd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [TruncDeg2Ring.mul_C, TruncDeg2Ring.mul_s, TruncDeg2Ring.mul_w, outerProd,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  one_mul x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨one_mul _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [TruncDeg2Ring.mul_u, TruncDeg2Ring.one_s, TruncDeg2Ring.one_u]
    · ext i
      simp [TruncDeg2Ring.mul_w, TruncDeg2Ring.one_s, TruncDeg2Ring.one_w]
    · ext i j
      simp [TruncDeg2Ring.mul_B, TruncDeg2Ring.one_s, TruncDeg2Ring.one_u, TruncDeg2Ring.one_w,
        TruncDeg2Ring.one_B, outerProd]
    · ext i j
      simp [TruncDeg2Ring.mul_C, TruncDeg2Ring.one_s, TruncDeg2Ring.one_w, TruncDeg2Ring.one_C,
        outerProd]
  mul_one x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨mul_one _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [TruncDeg2Ring.mul_u, TruncDeg2Ring.one_s, TruncDeg2Ring.one_u]
    · ext i
      simp [TruncDeg2Ring.mul_w, TruncDeg2Ring.one_s, TruncDeg2Ring.one_w]
    · ext i j
      simp [TruncDeg2Ring.mul_B, TruncDeg2Ring.one_s, TruncDeg2Ring.one_u, TruncDeg2Ring.one_w,
        TruncDeg2Ring.one_B, outerProd]
    · ext i j
      simp [TruncDeg2Ring.mul_C, TruncDeg2Ring.one_s, TruncDeg2Ring.one_w, TruncDeg2Ring.one_C,
        outerProd]
  left_distrib x y z := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨left_distrib _ _ _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [TruncDeg2Ring.mul_u, TruncDeg2Ring.add_u, TruncDeg2Ring.add_s, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · ext i
      simp only [TruncDeg2Ring.mul_w, TruncDeg2Ring.add_w, TruncDeg2Ring.add_s, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [TruncDeg2Ring.mul_B, TruncDeg2Ring.add_B, TruncDeg2Ring.add_s, TruncDeg2Ring.add_u,
        TruncDeg2Ring.add_w, outerProd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Pi.add_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [TruncDeg2Ring.mul_C, TruncDeg2Ring.add_C, TruncDeg2Ring.add_s, TruncDeg2Ring.add_w,
        outerProd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Pi.add_apply, smul_eq_mul]
      ring
  right_distrib x y z := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨right_distrib _ _ _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [TruncDeg2Ring.mul_u, TruncDeg2Ring.add_u, TruncDeg2Ring.add_s, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · ext i
      simp only [TruncDeg2Ring.mul_w, TruncDeg2Ring.add_w, TruncDeg2Ring.add_s, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [TruncDeg2Ring.mul_B, TruncDeg2Ring.add_B, TruncDeg2Ring.add_s, TruncDeg2Ring.add_u,
        TruncDeg2Ring.add_w, outerProd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Pi.add_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [TruncDeg2Ring.mul_C, TruncDeg2Ring.add_C, TruncDeg2Ring.add_s, TruncDeg2Ring.add_w,
        outerProd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Pi.add_apply, smul_eq_mul]
      ring
  zero_mul x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨zero_mul _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [TruncDeg2Ring.mul_u, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_u]
    · ext i
      simp [TruncDeg2Ring.mul_w, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_w]
    · ext i j
      simp [TruncDeg2Ring.mul_B, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_u, TruncDeg2Ring.zero_w,
        TruncDeg2Ring.zero_B, outerProd]
    · ext i j
      simp [TruncDeg2Ring.mul_C, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_w, TruncDeg2Ring.zero_C,
        outerProd]
  mul_zero x := by
    rw [TruncDeg2Ring.ext_iff]
    refine ⟨mul_zero _, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [TruncDeg2Ring.mul_u, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_u]
    · ext i
      simp [TruncDeg2Ring.mul_w, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_w]
    · ext i j
      simp [TruncDeg2Ring.mul_B, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_u, TruncDeg2Ring.zero_w,
        TruncDeg2Ring.zero_B, outerProd]
    · ext i j
      simp [TruncDeg2Ring.mul_C, TruncDeg2Ring.zero_s, TruncDeg2Ring.zero_w, TruncDeg2Ring.zero_C,
        outerProd]

private theorem truncDeg2Ring_natCast (p r n : ℕ) :
    (n : TruncDeg2Ring p r) = ⟨(n : ZMod p), 0, 0, 0, 0⟩ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, TruncDeg2Ring.ext_iff]
    exact ⟨by simp [TruncDeg2Ring.zero_s], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ, ih, TruncDeg2Ring.ext_iff]
    refine ⟨by simp [TruncDeg2Ring.add_s, TruncDeg2Ring.one_s], ?_, ?_, ?_, ?_⟩
    · simp [TruncDeg2Ring.add_u, TruncDeg2Ring.one_u]
    · simp [TruncDeg2Ring.add_w, TruncDeg2Ring.one_w]
    · simp [TruncDeg2Ring.add_B, TruncDeg2Ring.one_B]
    · simp [TruncDeg2Ring.add_C, TruncDeg2Ring.one_C]

private theorem truncDeg2Ring_sum_B {ι : Type*} {p r : ℕ} (S : Finset ι)
    (f : ι → TruncDeg2Ring p r) :
    (∑ t ∈ S, f t).B = ∑ t ∈ S, (f t).B := by
  induction S using Finset.cons_induction_on with
  | empty => rfl
  | cons a S ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, TruncDeg2Ring.add_B, ih]

private theorem truncDeg2Ring_sum_C {ι : Type*} {p r : ℕ} (S : Finset ι)
    (f : ι → TruncDeg2Ring p r) :
    (∑ t ∈ S, f t).C = ∑ t ∈ S, (f t).C := by
  induction S using Finset.cons_induction_on with
  | empty => rfl
  | cons a S ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, TruncDeg2Ring.add_C, ih]

/-- Ring homomorphism from `MilnorK (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ))) p` to
`TruncDeg2Ring p r`, mapping `{a}` to `(0, u(a), w(a), 0, 0)`. -/
private noncomputable def milnorToTruncDeg2 (p r : ℕ) :
    MilnorK (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ))) p →+* TruncDeg2Ring p r :=
  let F := FractionRing (MvPolynomial (Fin r) (Polynomial ℂ))
  let uMap : Additive Fˣ →+ (Fin r → ZMod p) :=
    { toFun := fun a i ↦ (ratRootMult r (i.1 : ℂ) a : ZMod p)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let wMap : Additive Fˣ →+ (Fin r → ZMod p) :=
    { toFun := fun a i ↦ (ratLexDeg r a i : ZMod p)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let deg1 : Additive Fˣ →+ TruncDeg2Ring p r :=
    { toFun := fun a ↦ ⟨0, uMap a, wMap a, 0, 0⟩
      map_zero' := by
        rw [TruncDeg2Ring.ext_iff]
        exact ⟨rfl, by simp [TruncDeg2Ring.zero_u], by simp [TruncDeg2Ring.zero_w], rfl, rfl⟩
      map_add' := fun a b ↦ by
        rw [TruncDeg2Ring.ext_iff]
        exact ⟨by simp [TruncDeg2Ring.add_s], by simp [TruncDeg2Ring.add_u],
          by simp [TruncDeg2Ring.add_w], by simp [TruncDeg2Ring.add_B],
          by simp [TruncDeg2Ring.add_C]⟩ }
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ deg1.toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, TensorAlgebra.lift_ι_apply,
        AddMonoidHom.coe_toIntLinearMap, map_zero]
      change (⟨0, uMap (Additive.ofMul a), wMap (Additive.ofMul a), 0, 0⟩ : TruncDeg2Ring p r) *
        ⟨0, uMap (Additive.ofMul b), wMap (Additive.ofMul b), 0, 0⟩ = 0
      rw [TruncDeg2Ring.ext_iff]
      refine ⟨by simp [TruncDeg2Ring.mul_s, TruncDeg2Ring.zero_s],
        by ext i; simp [TruncDeg2Ring.mul_u, TruncDeg2Ring.zero_u],
        by ext i; simp [TruncDeg2Ring.mul_w, TruncDeg2Ring.zero_w], ?_, ?_⟩
      · ext i j
        simp only [TruncDeg2Ring.mul_B, TruncDeg2Ring.zero_B, outerProd, Matrix.of_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, zero_smul, add_zero, zero_add]
        rcases ratVal_steinberg_trichotomy a b hab with ⟨ha0, hma⟩ | ⟨hb0, hmb⟩ |
          ⟨ha0, hb0⟩ | ⟨hdeg, hmult⟩
        · simp [uMap, wMap, ha0, hma]
        · simp [uMap, wMap, hb0, hmb]
        · simp [wMap, ha0, hb0]
        · simp [uMap, wMap, hdeg, hmult]
      · ext i j
        simp only [TruncDeg2Ring.mul_C, TruncDeg2Ring.zero_C, outerProd, Matrix.of_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, zero_smul, add_zero, zero_add]
        rcases ratVal_steinberg_trichotomy a b hab with ⟨ha0, _⟩ | ⟨hb0, _⟩ |
          ⟨ha0, hb0⟩ | ⟨hdeg, _⟩
        · simp [wMap, ha0]
        · simp [wMap, hb0]
        · simp [wMap, ha0, hb0]
        · simp [wMap, hdeg]
    | natCast =>
      simp only [AlgHom.toRingHom_eq_coe, map_natCast, map_zero, truncDeg2Ring_natCast,
        ZMod.natCast_self]
      rfl⟩

private theorem milnorToTruncDeg2_symbol_pair (p r : ℕ)
    (a b : (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)))ˣ) :
    let u₁ : Fin r → ZMod p := fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul a) : ZMod p)
    let w₁ : Fin r → ZMod p := fun i ↦ (ratLexDeg r (Additive.ofMul a) i : ZMod p)
    let u₂ : Fin r → ZMod p := fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul b) : ZMod p)
    let w₂ : Fin r → ZMod p := fun i ↦ (ratLexDeg r (Additive.ofMul b) i : ZMod p)
    milnorToTruncDeg2 p r (symbol p ![a, b]) =
      ⟨0, 0, 0, outerProd u₁ w₂ - outerProd u₂ w₁, outerProd w₁ w₂ - outerProd w₂ w₁⟩ := by
  dsimp only
  rw [symbol_pair, map_mul]
  have hof : ∀ c : (FractionRing (MvPolynomial (Fin r) (Polynomial ℂ)))ˣ,
      milnorToTruncDeg2 p r (of p c) =
        ⟨0, fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul c) : ZMod p),
          fun i ↦ (ratLexDeg r (Additive.ofMul c) i : ZMod p), 0, 0⟩ := fun c ↦ by
    simp [milnorToTruncDeg2, of, RingQuot.lift_mkRingHom_apply]
  rw [hof a, hof b, TruncDeg2Ring.ext_iff]
  refine ⟨by simp [TruncDeg2Ring.mul_s], by ext i; simp [TruncDeg2Ring.mul_u],
    by ext i; simp [TruncDeg2Ring.mul_w], ?_, ?_⟩
  · ext i j; simp [TruncDeg2Ring.mul_B, outerProd]
  · ext i j; simp [TruncDeg2Ring.mul_C, outerProd]

/-- Block-matrix rank lower bound: if a sum of `k` rank-`≤ 2` skew-symmetric matrices on
`Fin r ⊕ Fin r` has upper-right block `1`, lower-left block `-1`, and lower-right block `0`, then
`r ≤ k`. -/
private theorem le_of_block_skew_sum {R : Type*} [Field R] {r k : ℕ}
    (u₁ w₁ u₂ w₂ : Fin k → Fin r → R)
    (hB : ∑ t : Fin k, (outerProd (u₁ t) (w₂ t) - outerProd (u₂ t) (w₁ t)) = 1)
    (hC : ∑ t : Fin k, (outerProd (w₁ t) (w₂ t) - outerProd (w₂ t) (w₁ t)) = 0) :
    r ≤ k := by
  let V := Fin r ⊕ Fin r → R
  let A : Matrix (Fin r) (Fin r) R :=
    ∑ t : Fin k, (outerProd (u₁ t) (u₂ t) - outerProd (u₂ t) (u₁ t))
  let M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R := Matrix.fromBlocks A 1 (-1) 0
  let v₁ : Fin k → V := fun t ↦ Sum.elim (u₁ t) (w₁ t)
  let v₂ : Fin k → V := fun t ↦ Sum.elim (u₂ t) (w₂ t)
  -- Check `M` is the sum of `k` outer-product skew matrices `v₁ t ⊗ v₂ t - v₂ t ⊗ v₁ t`.
  have hM_eq : ∀ x : V, M.mulVec x =
      ∑ t : Fin k, ((∑ j, v₂ t j * x j) • v₁ t - (∑ j, v₁ t j * x j) • v₂ t) := by
    intro x
    ext q
    rw [Finset.sum_apply]
    simp only [Fintype.sum_sum_type, v₁, v₂]
    cases q with
    | inl i =>
      have hAi : ∀ j, A i j = ∑ t : Fin k, (u₁ t i * u₂ t j - u₂ t i * u₁ t j) := fun j ↦ by
        simp [A, outerProd, Matrix.sum_apply]
      have hBi : ∀ j, (1 : Matrix (Fin r) (Fin r) R) i j =
          ∑ t : Fin k, (u₁ t i * w₂ t j - u₂ t i * w₁ t j) := fun j ↦ by
        rw [← hB]
        simp [outerProd, Matrix.sum_apply]
      simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Sum.elim_inl, hAi, hBi, Finset.sum_mul]
      have hc1 : (∑ j : Fin r, ∑ t : Fin k, (u₁ t i * u₂ t j - u₂ t i * u₁ t j) *
          x (Sum.inl j)) =
          ∑ t : Fin k, ∑ j : Fin r, (u₁ t i * u₂ t j - u₂ t i * u₁ t j) * x (Sum.inl j) :=
        Finset.sum_comm
      have hc2 : (∑ j : Fin r, ∑ t : Fin k, (u₁ t i * w₂ t j - u₂ t i * w₁ t j) *
          x (Sum.inr j)) =
          ∑ t : Fin k, ∑ j : Fin r, (u₁ t i * w₂ t j - u₂ t i * w₁ t j) * x (Sum.inr j) :=
        Finset.sum_comm
      rw [hc1, hc2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change _ =
        (∑ a : Fin r, u₂ t a * x (Sum.inl a) + ∑ a : Fin r, w₂ t a * x (Sum.inr a)) * u₁ t i -
        (∑ a : Fin r, u₁ t a * x (Sum.inl a) + ∑ a : Fin r, w₁ t a * x (Sum.inr a)) * u₂ t i
      simp only [sub_mul, Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
      have h1 : ∀ a : Fin r, u₁ t i * u₂ t a * x (Sum.inl a) = u₂ t a * x (Sum.inl a) * u₁ t i :=
        fun _ ↦ by ring
      have h2 : ∀ a : Fin r, u₂ t i * u₁ t a * x (Sum.inl a) = u₁ t a * x (Sum.inl a) * u₂ t i :=
        fun _ ↦ by ring
      have h3 : ∀ a : Fin r, u₁ t i * w₂ t a * x (Sum.inr a) = w₂ t a * x (Sum.inr a) * u₁ t i :=
        fun _ ↦ by ring
      have h4 : ∀ a : Fin r, u₂ t i * w₁ t a * x (Sum.inr a) = w₁ t a * x (Sum.inr a) * u₂ t i :=
        fun _ ↦ by ring
      simp_rw [h1, h2, h3, h4]
      ring
    | inr i =>
      have hBi : ∀ j, (-1 : Matrix (Fin r) (Fin r) R) i j =
          ∑ t : Fin k, (w₁ t i * u₂ t j - w₂ t i * u₁ t j) := fun j ↦ by
        have h1 : (1 : Matrix (Fin r) (Fin r) R) j i =
            ∑ t : Fin k, (u₁ t j * w₂ t i - u₂ t j * w₁ t i) := by
          rw [← hB]
          simp [outerProd, Matrix.sum_apply]
        have hsym : (1 : Matrix (Fin r) (Fin r) R) i j =
            (1 : Matrix (Fin r) (Fin r) R) j i := by
          simp [Matrix.one_apply, eq_comm]
        rw [Matrix.neg_apply, hsym, h1, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      have hCi : ∀ j, (0 : Matrix (Fin r) (Fin r) R) i j =
          ∑ t : Fin k, (w₁ t i * w₂ t j - w₂ t i * w₁ t j) := fun j ↦ by
        rw [← hC]
        simp [outerProd, Matrix.sum_apply]
      simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Sum.elim_inr, hBi, hCi, Finset.sum_mul]
      have hc1 : (∑ j : Fin r, ∑ t : Fin k, (w₁ t i * u₂ t j - w₂ t i * u₁ t j) *
          x (Sum.inl j)) =
          ∑ t : Fin k, ∑ j : Fin r, (w₁ t i * u₂ t j - w₂ t i * u₁ t j) * x (Sum.inl j) :=
        Finset.sum_comm
      have hc2 : (∑ j : Fin r, ∑ t : Fin k, (w₁ t i * w₂ t j - w₂ t i * w₁ t j) *
          x (Sum.inr j)) =
          ∑ t : Fin k, ∑ j : Fin r, (w₁ t i * w₂ t j - w₂ t i * w₁ t j) * x (Sum.inr j) :=
        Finset.sum_comm
      rw [hc1, hc2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change _ =
        (∑ a : Fin r, u₂ t a * x (Sum.inl a) + ∑ a : Fin r, w₂ t a * x (Sum.inr a)) * w₁ t i -
        (∑ a : Fin r, u₁ t a * x (Sum.inl a) + ∑ a : Fin r, w₁ t a * x (Sum.inr a)) * w₂ t i
      simp only [sub_mul, Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
      have h1 : ∀ a : Fin r, w₁ t i * u₂ t a * x (Sum.inl a) = u₂ t a * x (Sum.inl a) * w₁ t i :=
        fun _ ↦ by ring
      have h2 : ∀ a : Fin r, w₂ t i * u₁ t a * x (Sum.inl a) = u₁ t a * x (Sum.inl a) * w₂ t i :=
        fun _ ↦ by ring
      have h3 : ∀ a : Fin r, w₁ t i * w₂ t a * x (Sum.inr a) = w₂ t a * x (Sum.inr a) * w₁ t i :=
        fun _ ↦ by ring
      have h4 : ∀ a : Fin r, w₂ t i * w₁ t a * x (Sum.inr a) = w₁ t a * x (Sum.inr a) * w₂ t i :=
        fun _ ↦ by ring
      simp_rw [h1, h2, h3, h4]
      ring
  -- `M.mulVecLin` is injective: `M (x₁, x₂) = (A x₁ + x₂, -x₁) = 0 → x₁ = 0 ∧ x₂ = 0`.
  have hMinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx_inr : ∀ i : Fin r, x (Sum.inl i) = 0 := by
      intro i
      have h0 : M.mulVec x (Sum.inr i) = 0 := congrFun hx (Sum.inr i)
      simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
        ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_eq_zero] at h0
      exact h0
    have hx_inl : ∀ i : Fin r, x (Sum.inr i) = 0 := by
      intro i
      have h0 : M.mulVec x (Sum.inl i) = 0 := congrFun hx (Sum.inl i)
      simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, hx_inr, mul_zero, Finset.sum_const_zero, zero_add,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    ext q
    cases q with
    | inl i => exact hx_inr i
    | inr i => exact hx_inl i
  -- The range of `M.mulVecLin` is contained in the range of a linear map from
  -- `Fin k ⊕ Fin k → R`.
  let gen : Fin k ⊕ Fin k → V := Sum.elim v₁ v₂
  let L : (Fin k ⊕ Fin k → R) →ₗ[R] V :=
    { toFun := fun c ↦ ∑ i, c i • gen i
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum] }
  have hrange_le : LinearMap.range M.mulVecLin ≤ LinearMap.range L := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Sum.elim (fun t ↦ ∑ j, v₂ t j * x j) (fun t ↦ -(∑ j, v₁ t j * x j)), ?_⟩
    change ∑ i, Sum.elim (fun t ↦ ∑ j, v₂ t j * x j)
        (fun t ↦ -(∑ j, v₁ t j * x j)) i • gen i = M.mulVec x
    rw [hM_eq x, Fintype.sum_sum_type]
    simp only [gen, Sum.elim_inl, Sum.elim_inr, neg_smul, sub_eq_add_neg,
      ← Finset.sum_add_distrib]
  have hfin_range : Module.finrank R (LinearMap.range M.mulVecLin) = 2 * r := by
    rw [LinearMap.finrank_range_of_inj hMinj]
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  have hfin_L : Module.finrank R (LinearMap.range L) ≤ 2 * k := by
    calc Module.finrank R (LinearMap.range L)
        ≤ Module.finrank R (Fin k ⊕ Fin k → R) := LinearMap.finrank_range_le L
      _ = 2 * k := by simp [Fintype.card_sum, Fintype.card_fin]; omega
  have hle := (Submodule.finrank_mono hrange_le).trans hfin_L
  rw [hfin_range] at hle
  omega

/--
The matching lower bound in degree $2$ [BecherHoffmann2004, Proposition 4.5], by an argument going
back to Nakayama: for distinct monic irreducibles $f_1, \dots, f_{m-1}$ in $\mathbb{C}[x_1]$ the
tensor product of the symbol algebras $(f_i, x_{i+1})_p$ is a division algebra over
$\mathbb{C}(x_1, \dots, x_m)$, so no $k < m - 1$ bounds the symbol length of
$K^M_2(\mathbb{C}(x_1, \dots, x_m))/p$.
-/
theorem symbol_length_problem_degree_two_ge (m : ℕ) (hm : 1 ≤ m) (p : ℕ)
    (hp : p.Prime) :
    ∀ k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p 2, m - 1 ≤ k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro k hk
  rw [symbolLengthBounds_congr p 2 (mvRatFuncFinSuccEquiv r)] at hk
  let A := MvPolynomial (Fin r) (Polynomial ℂ)
  let F := FractionRing A
  have _ : Fact p.Prime := ⟨hp⟩
  -- Construct `f_i = C (X - C i)` and `g_i = X i` as units in `F`.
  let fPoly : Fin r → A := fun i ↦ MvPolynomial.C (Polynomial.X - Polynomial.C (i.1 : ℂ))
  let gPoly : Fin r → A := fun i ↦ MvPolynomial.X i
  have hf_ne : ∀ i : Fin r, fPoly i ≠ 0 := fun i h ↦
    Polynomial.X_sub_C_ne_zero (i.1 : ℂ) (MvPolynomial.C_injective _ _ (by simpa [fPoly] using h))
  have hg_ne : ∀ i : Fin r, gPoly i ≠ 0 := fun i ↦ MvPolynomial.X_ne_zero i
  let fUnit : Fin r → Fˣ := fun i ↦
    Units.mk0 (algebraMap A F (fPoly i))
      ((map_ne_zero_iff _ (IsFractionRing.injective A F)).2 (hf_ne i))
  let gUnit : Fin r → Fˣ := fun i ↦
    Units.mk0 (algebraMap A F (gPoly i))
      ((map_ne_zero_iff _ (IsFractionRing.injective A F)).2 (hg_ne i))
  -- Compute `(ratLexDeg, ratRootMult)` on `fUnit i` and `gUnit i`.
  have h1_deg : MonomialOrder.lex.degree (1 : A) = 0 := by
    rw [← map_one MvPolynomial.C, MonomialOrder.degree_C]
  have h1_lc : MonomialOrder.lex.leadingCoeff (1 : A) = 1 := by
    rw [← map_one MvPolynomial.C, MonomialOrder.leadingCoeff_C]
  have hrm_one : ∀ α : ℂ, Polynomial.rootMultiplicity α (1 : Polynomial ℂ) = 0 := fun α ↦ by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro h
    simp [Polynomial.IsRoot] at h
  have hf_deg : ∀ i : Fin r, ratLexDeg r (Additive.ofMul (fUnit i)) = 0 := fun i ↦ by
    have hdiv : algebraMap A F (fPoly i) / algebraMap A F 1 = (fUnit i : F) := by simp [fUnit]
    dsimp only [ratLexDeg]
    rw [fractionUnitsHom_div _ _ (fUnit i) (hf_ne i) one_ne_zero hdiv]
    ext j
    simp only [Pi.sub_apply, Pi.zero_apply, h1_deg, Finsupp.coe_zero, Nat.cast_zero, sub_zero]
    dsimp only [fPoly]
    rw [MonomialOrder.degree_C]
    rfl
  have hf_mult : ∀ i j : Fin r,
      ratRootMult r (j.1 : ℂ) (Additive.ofMul (fUnit i)) = if j = i then 1 else 0 := fun i j ↦ by
    have hdiv : algebraMap A F (fPoly i) / algebraMap A F 1 = (fUnit i : F) := by simp [fUnit]
    dsimp only [ratRootMult]
    rw [fractionUnitsHom_div _ _ (fUnit i) (hf_ne i) one_ne_zero hdiv, h1_lc, hrm_one,
      Nat.cast_zero, sub_zero]
    dsimp only [fPoly]
    rw [MonomialOrder.leadingCoeff_C, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (j.1 : ℂ) ≠ (i.1 : ℂ) := by
        intro hc
        exact hji (Fin.ext (Nat.cast_injective hc))
      simp [hji, hne]
  have hg_deg : ∀ i j : Fin r,
      ratLexDeg r (Additive.ofMul (gUnit i)) j = if j = i then 1 else 0 := fun i j ↦ by
    have hdiv : algebraMap A F (gPoly i) / algebraMap A F 1 = (gUnit i : F) := by simp [gUnit]
    dsimp only [ratLexDeg]
    rw [fractionUnitsHom_div _ _ (gUnit i) (hg_ne i) one_ne_zero hdiv]
    simp only [gPoly, Pi.sub_apply, h1_deg, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
      sub_zero, MonomialOrder.degree_X]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hg_mult : ∀ i j : Fin r,
      ratRootMult r (j.1 : ℂ) (Additive.ofMul (gUnit i)) = 0 := fun i j ↦ by
    have hdiv : algebraMap A F (gPoly i) / algebraMap A F 1 = (gUnit i : F) := by simp [gUnit]
    dsimp only [ratRootMult]
    rw [fractionUnitsHom_div _ _ (gUnit i) (hg_ne i) one_ne_zero hdiv, h1_lc]
    dsimp only [gPoly]
    rw [MonomialOrder.leadingCoeff_X, sub_self]
  -- Define target class `α = ∑ i, {f_i, g_i} ∈ grade F p 2`.
  let α : MilnorK F p := ∑ i : Fin r, symbol p ![fUnit i, gUnit i]
  have hα_mem : α ∈ MilnorK.grade F p 2 :=
    AddSubgroup.sum_mem _ fun i _ ↦ symbol_mem_grade F p ![fUnit i, gUnit i]
  obtain ⟨k', hk'k, s, hs⟩ := hk α hα_mem
  have hmap := congrArg (milnorToTruncDeg2 p r) hs
  rw [map_sum, map_sum] at hmap
  have hs_pair : ∀ t : Fin k', symbol p (s t) = symbol p ![s t 0, s t 1] := fun t ↦ by
    congr 1
    ext j
    fin_cases j <;> rfl
  have hfg_pair : ∀ t : Fin r,
      milnorToTruncDeg2 p r (symbol p ![fUnit t, gUnit t]) =
        ⟨0, 0, 0,
          outerProd (fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul (fUnit t)) : ZMod p))
            (fun i ↦ (ratLexDeg r (Additive.ofMul (gUnit t)) i : ZMod p)) -
          outerProd (fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul (gUnit t)) : ZMod p))
            (fun i ↦ (ratLexDeg r (Additive.ofMul (fUnit t)) i : ZMod p)),
          outerProd (fun i ↦ (ratLexDeg r (Additive.ofMul (fUnit t)) i : ZMod p))
            (fun i ↦ (ratLexDeg r (Additive.ofMul (gUnit t)) i : ZMod p)) -
          outerProd (fun i ↦ (ratLexDeg r (Additive.ofMul (gUnit t)) i : ZMod p))
            (fun i ↦ (ratLexDeg r (Additive.ofMul (fUnit t)) i : ZMod p))⟩ :=
    fun t ↦ milnorToTruncDeg2_symbol_pair p r (fUnit t) (gUnit t)
  simp_rw [hs_pair, milnorToTruncDeg2_symbol_pair, hfg_pair] at hmap
  have hB_eq : (∑ t : Fin k',
      (outerProd (fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul (s t 0)) : ZMod p))
          (fun i ↦ (ratLexDeg r (Additive.ofMul (s t 1)) i : ZMod p)) -
        outerProd (fun i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul (s t 1)) : ZMod p))
          (fun i ↦ (ratLexDeg r (Additive.ofMul (s t 0)) i : ZMod p)))) = 1 := by
    have h := congrArg TruncDeg2Ring.B hmap
    rw [truncDeg2Ring_sum_B, truncDeg2Ring_sum_B] at h
    rw [← h]
    ext i j
    simp only [Matrix.sum_apply, Matrix.sub_apply, outerProd, Matrix.of_apply, hf_deg, hf_mult,
      hg_deg, hg_mult, Pi.zero_apply, Int.cast_zero, mul_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hib : i = b
      · subst hib; simp [Ne.symm hij]
      · simp [hib]
  have hC_eq : (∑ t : Fin k',
      (outerProd (fun i ↦ (ratLexDeg r (Additive.ofMul (s t 0)) i : ZMod p))
          (fun i ↦ (ratLexDeg r (Additive.ofMul (s t 1)) i : ZMod p)) -
        outerProd (fun i ↦ (ratLexDeg r (Additive.ofMul (s t 1)) i : ZMod p))
          (fun i ↦ (ratLexDeg r (Additive.ofMul (s t 0)) i : ZMod p)))) = 0 := by
    have h := congrArg TruncDeg2Ring.C hmap
    rw [truncDeg2Ring_sum_C, truncDeg2Ring_sum_C] at h
    rw [← h]
    ext i j
    simp [Matrix.sum_apply, outerProd, hf_deg]
  exact (le_of_block_skew_sum
    (fun t i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul (s t 0)) : ZMod p))
    (fun t i ↦ (ratLexDeg r (Additive.ofMul (s t 0)) i : ZMod p))
    (fun t i ↦ (ratRootMult r (i.1 : ℂ) (Additive.ofMul (s t 1)) : ZMod p))
    (fun t i ↦ (ratLexDeg r (Additive.ofMul (s t 1)) i : ZMod p))
    hB_eq hC_eq).trans hk'k


end SymbolLengthMilnorKTheory
