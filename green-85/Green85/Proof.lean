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
# Green's Open Problem 85

*Carbery’s rectangle problem*

References:
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.85)
- [CCW99] Carbery, Anthony, Michael Christ, and James Wright. "Multidimensional van der Corput and sublevel set estimates." Journal of the American Mathematical Society 12.4 (1999): 981-1015 Section 6.
- [Ke00] Keleti, Tamás. "Density and covering properties of intervals of ℝn." Mathematika 47.1-2 (2000): 229-242.
- [KKM02] Katz, Nets Hawk, Elliot Krop, and Mauro Maggioni. "Remarks on the box problem." Mathematical Research Letters 9.4 (2002): 515-520.
- [Mu02] Mubayi, Dhruv. "Some exact results and new asymptotics for hypergraph Turán numbers." Combinatorics, Probability and Computing 11.3 (2002): 299-309 Conjecture 1.4.
- [CPZ20] Conlon, David, Cosmin Pohoata, and Dmitriy Zakharov. "Random multilinear maps and the Erd\H {o} s box problem." arXiv preprint arXiv:2011.09024 (2020).
- [Ko26] Kovač, Vjekoslav. "Nontrivial bounds for Carbery's rectangle problem." Hexagon preprint
  hexagon:2611.01444v1 (2026).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Green85

/- ### Section 1: Quadratic tower of finite fields of characteristic 3 -/

/-- Quadratic field extension `K[√u]` represented as pairs `(lo, hi) : K × K`. -/
private structure QuadExt (K : Type) (u : K) where
  lo : K
  hi : K
deriving DecidableEq

private lemma quadExt_ext {K : Type} {u : K} {x y : QuadExt K u}
    (hlo : x.lo = y.lo) (hhi : x.hi = y.hi) : x = y := by
  cases x; cases y; simp_all

private lemma exists_nonsquare {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) : ∃ u : K, ∀ x : K, x * x ≠ u := by
  have hnotinj : ¬ Function.Injective (fun x : K => x * x) := by
    intro hinj
    have h1 : (1 : K) = -1 := hinj (by ring)
    apply h2
    calc
      (2 : K) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h1]
      _ = 0 := by ring
  have hnotsurj : ¬ Function.Surjective (fun x : K => x * x) := by
    rwa [← Finite.injective_iff_surjective]
  simpa [Function.Surjective] using hnotsurj

@[instance_reducible]
private noncomputable def quadExtField {K : Type} [Field K]
    (u : K) (hu : ∀ x : K, x * x ≠ u) : Field (QuadExt K u) :=
  letI : Add (QuadExt K u) := ⟨fun x y => ⟨x.lo + y.lo, x.hi + y.hi⟩⟩
  letI : Neg (QuadExt K u) := ⟨fun x => ⟨-x.lo, -x.hi⟩⟩
  letI : Zero (QuadExt K u) := ⟨⟨0, 0⟩⟩
  letI : One (QuadExt K u) := ⟨⟨1, 0⟩⟩
  letI : Mul (QuadExt K u) :=
    ⟨fun x y => ⟨x.lo * y.lo + u * x.hi * y.hi, x.lo * y.hi + x.hi * y.lo⟩⟩
  letI : Inv (QuadExt K u) :=
    ⟨fun x =>
      let d := x.lo * x.lo - u * x.hi * x.hi
      ⟨x.lo / d, -x.hi / d⟩⟩
  Field.ofMinimalAxioms (QuadExt K u)
    (add_assoc := fun a b c => quadExt_ext (add_assoc _ _ _) (add_assoc _ _ _))
    (zero_add := fun a => quadExt_ext (zero_add _) (zero_add _))
    (neg_add_cancel := fun a => quadExt_ext (neg_add_cancel _) (neg_add_cancel _))
    (mul_assoc := fun a b c => quadExt_ext
      (by
        change (a.lo * b.lo + u * a.hi * b.hi) * c.lo + u * (a.lo * b.hi + a.hi * b.lo) * c.hi =
          a.lo * (b.lo * c.lo + u * b.hi * c.hi) + u * a.hi * (b.lo * c.hi + b.hi * c.lo)
        ring)
      (by
        change (a.lo * b.lo + u * a.hi * b.hi) * c.hi + (a.lo * b.hi + a.hi * b.lo) * c.lo =
          a.lo * (b.lo * c.hi + b.hi * c.lo) + a.hi * (b.lo * c.lo + u * b.hi * c.hi)
        ring))
    (mul_comm := fun a b => quadExt_ext
      (by change a.lo * b.lo + u * a.hi * b.hi = b.lo * a.lo + u * b.hi * a.hi; ring)
      (by change a.lo * b.hi + a.hi * b.lo = b.lo * a.hi + b.hi * a.lo; ring))
    (one_mul := fun a => quadExt_ext
      (by change 1 * a.lo + u * 0 * a.hi = a.lo; ring)
      (by change 1 * a.hi + 0 * a.lo = a.hi; ring))
    (mul_inv_cancel := fun a ha => by
      have hd : a.lo * a.lo - u * a.hi * a.hi ≠ 0 := by
        intro h0
        by_cases hhi : a.hi = 0
        · have hlo : a.lo = 0 := by
            have : a.lo * a.lo = 0 := by
              rw [hhi] at h0
              simpa using h0
            exact mul_self_eq_zero.mp this
          exact ha (quadExt_ext hlo hhi)
        · apply hu (a.lo / a.hi)
          rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hhi hhi)]
          linear_combination h0
      apply quadExt_ext
      · change a.lo * (a.lo / (a.lo * a.lo - u * a.hi * a.hi)) +
          u * a.hi * (-a.hi / (a.lo * a.lo - u * a.hi * a.hi)) = 1
        have hrew : a.lo * (a.lo / (a.lo * a.lo - u * a.hi * a.hi)) +
            u * a.hi * (-a.hi / (a.lo * a.lo - u * a.hi * a.hi)) =
            (a.lo * a.lo - u * a.hi * a.hi) / (a.lo * a.lo - u * a.hi * a.hi) := by ring
        rw [hrew, div_self hd]
      · change a.lo * (-a.hi / (a.lo * a.lo - u * a.hi * a.hi)) +
          a.hi * (a.lo / (a.lo * a.lo - u * a.hi * a.hi)) = 0
        ring)
    (inv_zero := quadExt_ext
      (by change (0 : K) / (0 * 0 - u * 0 * 0) = 0; simp)
      (by change -(0 : K) / (0 * 0 - u * 0 * 0) = 0; simp))
    (left_distrib := fun a b c => quadExt_ext
      (by
        change a.lo * (b.lo + c.lo) + u * a.hi * (b.hi + c.hi) =
          (a.lo * b.lo + u * a.hi * b.hi) + (a.lo * c.lo + u * a.hi * c.hi)
        ring)
      (by
        change a.lo * (b.hi + c.hi) + a.hi * (b.lo + c.lo) =
          (a.lo * b.hi + a.hi * b.lo) + (a.lo * c.hi + a.hi * c.lo)
        ring))
    (exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg QuadExt.lo h)⟩)

private def quadExtEquivProd (K : Type) (u : K) : QuadExt K u ≃ K × K where
  toFun x := (x.lo, x.hi)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private structure TowerLevel where
  carrier : Type
  fieldInst : Field carrier
  fintypeInst : Fintype carrier
  decEqInst : DecidableEq carrier
  two_ne_zero : (2 : carrier) ≠ 0

private noncomputable def tower : ℕ → TowerLevel
  | 0 =>
    { carrier := ZMod 3
      fieldInst := inferInstance
      fintypeInst := inferInstance
      decEqInst := inferInstance
      two_ne_zero := by decide }
  | m + 1 =>
    let prev := tower m
    letI : Field prev.carrier := prev.fieldInst
    letI : Fintype prev.carrier := prev.fintypeInst
    letI : DecidableEq prev.carrier := prev.decEqInst
    let hu := exists_nonsquare prev.two_ne_zero
    let u := Classical.choose hu
    let hu_spec := Classical.choose_spec hu
    letI fInst : Field (QuadExt prev.carrier u) := quadExtField u hu_spec
    { carrier := QuadExt prev.carrier u
      fieldInst := fInst
      fintypeInst := Fintype.ofEquiv (prev.carrier × prev.carrier) (quadExtEquivProd _ _).symm
      decEqInst := inferInstance
      two_ne_zero := by
        intro h
        have h2eq : (2 : QuadExt prev.carrier u) = ⟨(2 : prev.carrier), 0⟩ := by
          rw [← one_add_one_eq_two, ← one_add_one_eq_two]
          apply quadExt_ext
          · rfl
          · change (0 : prev.carrier) + 0 = 0
            ring
        rw [h2eq] at h
        exact prev.two_ne_zero (congrArg QuadExt.lo h) }

private abbrev FT (m : ℕ) : Type := (tower m).carrier

private noncomputable instance ftField (m : ℕ) : Field (FT m) := (tower m).fieldInst
private noncomputable instance ftFintype (m : ℕ) : Fintype (FT m) := (tower m).fintypeInst
private noncomputable instance ftDecEq (m : ℕ) : DecidableEq (FT m) := (tower m).decEqInst

private noncomputable def stepU (m : ℕ) : FT m :=
  Classical.choose (exists_nonsquare (tower m).two_ne_zero)

private noncomputable def embedStep (m : ℕ) : FT m →+* FT (m + 1) where
  toFun x := (⟨x, 0⟩ : QuadExt (FT m) (stepU m))
  map_one' := rfl
  map_mul' x y := quadExt_ext (by change x * y = x * y + stepU m * 0 * 0; ring)
    (by change (0 : FT m) = x * 0 + 0 * y; ring)
  map_zero' := rfl
  map_add' x y := quadExt_ext rfl (by change (0 : FT m) = 0 + 0; ring)

private noncomputable def projStep (m : ℕ) : FT (m + 1) →+ FT m where
  toFun x := (x : QuadExt (FT m) (stepU m)).lo
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma projStep_embedStep (m : ℕ) (x : FT m) :
    projStep m (embedStep m x) = x := rfl

private lemma projStep_embedStep_mul (m : ℕ) (c : FT m) (x : FT (m + 1)) :
    projStep m (embedStep m c * x) = c * projStep m x := by
  change c * x.lo + stepU m * 0 * x.hi = c * x.lo
  ring

private noncomputable def embedTo {m T : ℕ} (h : m ≤ T) : FT m →+* FT T :=
  match T with
  | 0 =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ RingHom.id (FT 0)
  | T + 1 =>
    if heq : m = T + 1 then
      heq ▸ RingHom.id (FT (T + 1))
    else
      (embedStep T).comp (embedTo (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

private noncomputable def projTo {m T : ℕ} (h : m ≤ T) : FT T →+ FT m :=
  match T with
  | 0 =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ AddMonoidHom.id (FT 0)
  | T + 1 =>
    if heq : m = T + 1 then
      heq ▸ AddMonoidHom.id (FT (T + 1))
    else
      (projTo (Nat.le_of_lt_succ (lt_of_le_of_ne h heq))).comp (projStep T)

private lemma embedTo_refl (m : ℕ) (x : FT m) : embedTo (le_refl m) x = x := by
  cases m <;> simp [embedTo]

private lemma projTo_refl (m : ℕ) (x : FT m) : projTo (le_refl m) x = x := by
  cases m <;> simp [projTo]

private lemma embedTo_succ {m T : ℕ} (h : m ≤ T) (x : FT m) :
    embedTo (Nat.le_succ_of_le h) x = embedStep T (embedTo h x) := by
  have hne : m ≠ T + 1 := by omega
  simp [embedTo, hne]

private lemma projTo_succ {m T : ℕ} (h : m ≤ T) (x : FT (T + 1)) :
    projTo (Nat.le_succ_of_le h) x = projTo h (projStep T x) := by
  have hne : m ≠ T + 1 := by omega
  simp [projTo, hne]

private lemma projTo_embedTo {m T : ℕ} (h : m ≤ T) (x : FT m) :
    projTo h (embedTo h x) = x := by
  induction T with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    simp [embedTo, projTo]
  | succ T ih =>
    by_cases heq : m = T + 1
    · subst heq; simp [embedTo, projTo]
    · have h' : m ≤ T := Nat.le_of_lt_succ (lt_of_le_of_ne h heq)
      rw [embedTo_succ h', projTo_succ h', projStep_embedStep, ih h']

private lemma projTo_embedTo_mul {m T : ℕ} (h : m ≤ T) (c : FT m) (x : FT T) :
    projTo h (embedTo h c * x) = c * projTo h x := by
  induction T with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    simp [embedTo, projTo]
  | succ T ih =>
    by_cases heq : m = T + 1
    · subst heq; simp [embedTo, projTo]
    · have h' : m ≤ T := Nat.le_of_lt_succ (lt_of_le_of_ne h heq)
      simp only [embedTo_succ h', projTo_succ h', projStep_embedStep_mul, ih h']

private lemma projTo_trans {j m T : ℕ} (h₁ : j ≤ m) (h₂ : m ≤ T) (x : FT T) :
    projTo (h₁.trans h₂) x = projTo h₁ (projTo h₂ x) := by
  induction T with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero h₁
    simp [projTo]
  | succ T ih =>
    by_cases hm : m = T + 1
    · subst hm; simp [projTo_refl]
    · have h₂' : m ≤ T := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hm)
      have h₁₂' : j ≤ T := h₁.trans h₂'
      rw [projTo_succ h₁₂', projTo_succ h₂', ih h₂']

/-- Additive equivalence between `FT m` and base-3 digit vectors `Fin (2^m) → ZMod 3`. -/
private noncomputable def digits : (m : ℕ) → FT m ≃+ (Fin (2 ^ m) → ZMod 3)
  | 0 =>
    { toFun := fun x _ => x
      invFun := fun f => f ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by ext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl }
  | m + 1 =>
    let d := digits m
    { toFun := fun x i =>
        if hi : i.val < 2 ^ m then
          d (x : QuadExt (FT m) (stepU m)).lo ⟨i.val, hi⟩
        else
          d (x : QuadExt (FT m) (stepU m)).hi ⟨i.val - 2 ^ m, by
            have hi' : i.val < 2 ^ m * 2 := by simpa [pow_succ] using i.isLt
            omega⟩
      invFun := fun f =>
        (⟨d.symm (fun i => f ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩),
          d.symm (fun i => f ⟨i.val + 2 ^ m, by have := i.isLt; rw [pow_succ]; omega⟩)⟩ :
          QuadExt (FT m) (stepU m))
      left_inv := fun x => by
        apply quadExt_ext
        · change d.symm (fun i => if hi : i.val < 2 ^ m then d x.lo ⟨i.val, hi⟩ else _) = x.lo
          simp [d.symm_apply_apply]
        · change d.symm (fun i => if hi : i.val + 2 ^ m < 2 ^ m then _ else
            d x.hi ⟨i.val + 2 ^ m - 2 ^ m, _⟩) = x.hi
          have hcond : ∀ i : Fin (2 ^ m), ¬ (i.val + 2 ^ m < 2 ^ m) := fun i => by omega
          simp [hcond, d.symm_apply_apply]
      right_inv := fun f => by
        ext i
        by_cases hi : i.val < 2 ^ m
        · simp [hi]
        · have hsub : i.val - 2 ^ m + 2 ^ m = i.val := by omega
          simp [hi, hsub]
      map_add' := fun x y => by
        ext i
        by_cases hi : i.val < 2 ^ m
        · simp [hi]; exact congrFun (d.map_add x.lo y.lo) ⟨i.val, hi⟩
        · simp [hi]
          exact congrFun (d.map_add x.hi y.hi) ⟨i.val - 2 ^ m, by
            have hi' : i.val < 2 ^ m * 2 := by simpa [pow_succ] using i.isLt
            omega⟩ }

private lemma digits_step_lo (m : ℕ) (x : FT (m + 1)) (i : Fin (2 ^ m)) :
    digits (m + 1) x ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩ =
      digits m (projStep m x) i := by
  change (if hi : i.val < 2 ^ m then digits m x.lo ⟨i.val, hi⟩ else _) = digits m x.lo i
  simp [i.isLt]

private lemma digits_embedStep (m : ℕ) (x : FT m) (i : Fin (2 ^ (m + 1))) :
    digits (m + 1) (embedStep m x) i =
      if hi : i.val < 2 ^ m then digits m x ⟨i.val, hi⟩ else 0 := by
  change (if hi : i.val < 2 ^ m then digits m x ⟨i.val, hi⟩ else digits m 0 _) = _
  by_cases hi : i.val < 2 ^ m
  · simp [hi]
  · simp [hi]

private lemma digits_projTo {m T : ℕ} (h : m ≤ T) (x : FT T) (i : Fin (2 ^ m)) :
    digits m (projTo h x) i =
      digits T x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) h)⟩ := by
  induction T with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    fin_cases i
    simp [projTo]
  | succ T ih =>
    by_cases heq : m = T + 1
    · subst heq; simp [projTo_refl]
    · have h' : m ≤ T := Nat.le_of_lt_succ (lt_of_le_of_ne h heq)
      rw [projTo_succ h', ih h', ← digits_step_lo]

private lemma digits_embedTo {m T : ℕ} (h : m ≤ T) (x : FT m) (i : Fin (2 ^ T)) :
    digits T (embedTo h x) i =
      if hi : i.val < 2 ^ m then digits m x ⟨i.val, hi⟩ else 0 := by
  induction T with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    fin_cases i
    simp [embedTo]
  | succ T ih =>
    by_cases heq : m = T + 1
    · subst heq; simp [embedTo_refl, i.isLt]
    · have h' : m ≤ T := Nat.le_of_lt_succ (lt_of_le_of_ne h heq)
      rw [embedTo_succ h', digits_embedStep]
      by_cases hT : i.val < 2 ^ T
      · simp only [hT, ↓reduceDIte, ih h']
      · have hm : ¬ (i.val < 2 ^ m) := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h'
          omega
        simp [hT, hm]

private lemma eq_embedTo_of_digits_zero {m T : ℕ} (h : m ≤ T) (x : FT T)
    (hx : ∀ i : Fin (2 ^ T), 2 ^ m ≤ i.val → digits T x i = 0) :
    embedTo h (projTo h x) = x := by
  apply (digits T).injective
  ext i
  rw [digits_embedTo h]
  by_cases hi : i.val < 2 ^ m
  · simp only [hi, ↓reduceDIte]
    exact digits_projTo h x ⟨i.val, hi⟩
  · simp only [hi, ↓reduceDIte]
    exact (hx i (Nat.le_of_not_lt hi)).symm

private lemma projTo_eq_zero_iff {m T : ℕ} (h : m ≤ T) (x : FT T) :
    projTo h x = 0 ↔ ∀ i : Fin (2 ^ T), i.val < 2 ^ m → digits T x i = 0 := by
  constructor
  · intro h0 i hi
    have := digits_projTo h x ⟨i.val, hi⟩
    rw [h0, map_zero] at this
    exact this.symm
  · intro hdig
    apply (digits m).injective
    ext i
    rw [map_zero, digits_projTo h]
    exact hdig ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) h)⟩ i.isLt

private lemma card_FT (m : ℕ) : Fintype.card (FT m) = 3 ^ (2 ^ m) := by
  rw [Fintype.card_congr (digits m).toEquiv]
  simp

private lemma card_ker_projTo {m T : ℕ} (h : m ≤ T) :
    (Finset.univ.filter (fun x : FT T => projTo h x = 0)).card = 3 ^ (2 ^ T - 2 ^ m) := by
  have hpow : 2 ^ m ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) h
  let S : Finset (Fin (2 ^ T) → ZMod 3) :=
    Finset.univ.filter (fun f => ∀ i : Fin (2 ^ T), i.val < 2 ^ m → f i = 0)
  have hcard1 : (Finset.univ.filter (fun x : FT T => projTo h x = 0)).card = S.card := by
    refine Finset.card_bij (fun x _ => digits T x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
      exact (projTo_eq_zero_iff h x).mp hx
    · intro x₁ _ x₂ _ heq
      exact (digits T).injective heq
    · intro f hf
      refine ⟨(digits T).symm f, ?_, (digits T).apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf ⊢
      rw [projTo_eq_zero_iff h]
      intro i hi
      rw [(digits T).apply_symm_apply]
      exact hf i hi
  rw [hcard1]
  let e : { f : Fin (2 ^ T) → ZMod 3 // ∀ i : Fin (2 ^ T), i.val < 2 ^ m → f i = 0 } ≃
      (Fin (2 ^ T - 2 ^ m) → ZMod 3) :=
    { toFun := fun f j => f.1 ⟨j.val + 2 ^ m, by omega⟩
      invFun := fun g => ⟨fun i => if hi : i.val < 2 ^ m then 0 else g ⟨i.val - 2 ^ m, by omega⟩,
        fun i hi => by simp [hi]⟩
      left_inv := fun f => by
        ext i
        by_cases hi : i.val < 2 ^ m
        · simp [hi, f.2 i hi]
        · have hsub : i.val - 2 ^ m + 2 ^ m = i.val := by omega
          simp [hi, hsub]
      right_inv := fun g => by
        ext j
        have hnot : ¬ (j.val + 2 ^ m < 2 ^ m) := by omega
        simp [hnot] }
  have hS : S.card = Fintype.card
      { f : Fin (2 ^ T) → ZMod 3 // ∀ i : Fin (2 ^ T), i.val < 2 ^ m → f i = 0 } := by
    rw [Fintype.card_subtype]
  rw [hS, Fintype.card_congr e]
  simp

/- ### Section 2: Rounds, words, reserved positions, and sets `XSet` -/

private def m0 (s : ℕ) : ℕ := s + 1
private def numRounds (s : ℕ) : ℕ := 3 ^ (s + 1)
private def roundEnd (s r : ℕ) : ℕ := m0 s + (3 ^ r - 1)
private def towerHeight (s : ℕ) : ℕ := roundEnd s (numRounds s)
private abbrev ambientDim (s : ℕ) : ℕ := 2 ^ towerHeight s

private def roundLevels (s r : ℕ) : Finset ℕ :=
  Finset.Ioc (roundEnd s r) (roundEnd s (r + 1))

private abbrev Word (r : ℕ) : Type :=
  { w : Fin (r + 1) → ZMod 3 // w (Fin.last r) ≠ 0 }

private lemma card_roundLevels (s r : ℕ) : (roundLevels s r).card = 2 * 3 ^ r := by
  have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
  have h2 : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow (r + 1) 3 (by omega)
  rw [roundLevels, Nat.card_Ioc, roundEnd, roundEnd, pow_succ]
  omega

private def wordEquivProd (r : ℕ) :
    Word r ≃ (Fin r → ZMod 3) × { z : ZMod 3 // z ≠ 0 } where
  toFun w := (fun i => w.1 i.castSucc, ⟨w.1 (Fin.last r), w.2⟩)
  invFun p :=
    ⟨Fin.snoc p.1 p.2.1, by simp [p.2.2]⟩
  left_inv w := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv p := by
    ext i
    · simp
    · simp

private lemma card_word (r : ℕ) : Fintype.card (Word r) = 2 * 3 ^ r := by
  rw [Fintype.card_congr (wordEquivProd r), Fintype.card_prod, Fintype.card_fun]
  have hz : Fintype.card { z : ZMod 3 // z ≠ 0 } = 2 := by decide
  rw [hz]
  simp [mul_comm]

private noncomputable def roundWordEquiv (s r : ℕ) :
    { m : ℕ // m ∈ roundLevels s r } ≃ Word r :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_roundLevels])).trans
    (Fintype.equivFinOfCardEq (card_word r)).symm

private noncomputable def levelOf (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) : ℕ :=
  ((roundWordEquiv s r.val).symm w).1

private lemma levelOf_mem (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    levelOf s r w ∈ roundLevels s r.val :=
  ((roundWordEquiv s r.val).symm w).2

private lemma levelOf_gt (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    roundEnd s r.val < levelOf s r w :=
  (Finset.mem_Ioc.mp (levelOf_mem s r w)).1

private lemma levelOf_le_roundEnd (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    levelOf s r w ≤ roundEnd s (r.val + 1) :=
  (Finset.mem_Ioc.mp (levelOf_mem s r w)).2

private lemma roundEnd_mono (s : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    roundEnd s r₁ ≤ roundEnd s r₂ := by
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) h
  have := Nat.one_le_pow r₁ 3 (by omega)
  simp only [roundEnd]
  omega

private lemma roundEnd_strictMono (s : ℕ) {r₁ r₂ : ℕ} (h : r₁ < r₂) :
    roundEnd s r₁ < roundEnd s r₂ := by
  have := Nat.pow_lt_pow_right (by omega : 1 < 3) h
  have := Nat.one_le_pow r₁ 3 (by omega)
  simp only [roundEnd]
  omega

private lemma levelOf_le (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    levelOf s r w ≤ towerHeight s :=
  (levelOf_le_roundEnd s r w).trans (roundEnd_mono s r.isLt)

private lemma m0_lt_levelOf (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    m0 s < levelOf s r w :=
  lt_of_le_of_lt (by simp [roundEnd]) (levelOf_gt s r w)

private lemma levelOf_lt_of_round_lt {s : ℕ} {r₁ r₂ : Fin (numRounds s)}
    (h : r₁.val < r₂.val) (w₁ : Word r₁.val) (w₂ : Word r₂.val) :
    levelOf s r₁ w₁ < levelOf s r₂ w₂ :=
  lt_of_le_of_lt ((levelOf_le_roundEnd s r₁ w₁).trans (roundEnd_mono s h)) (levelOf_gt s r₂ w₂)

private lemma round_le_of_levelOf_le {s : ℕ} {r₁ r₂ : Fin (numRounds s)}
    {w₁ : Word r₁.val} {w₂ : Word r₂.val} (h : levelOf s r₁ w₁ ≤ levelOf s r₂ w₂) :
    r₁.val ≤ r₂.val := by
  by_contra hgt
  have := levelOf_lt_of_round_lt (Nat.lt_of_not_le hgt) w₂ w₁
  omega

private lemma levelOf_inj {s : ℕ} {r₁ r₂ : Fin (numRounds s)}
    {w₁ : Word r₁.val} {w₂ : Word r₂.val} (h : levelOf s r₁ w₁ = levelOf s r₂ w₂) :
    r₁ = r₂ ∧ HEq w₁ w₂ := by
  have hr : r₁ = r₂ := Fin.ext (le_antisymm (round_le_of_levelOf_le (le_of_eq h))
    (round_le_of_levelOf_le (le_of_eq h.symm)))
  subst hr
  refine ⟨rfl, heq_of_eq ?_⟩
  apply (roundWordEquiv s r₁.val).symm.injective
  exact Subtype.ext h

/-- Reserved digit position for round `i` (0-indexed). -/
private def resPos (s : ℕ) (i : Fin (numRounds s)) : ℕ :=
  2 ^ (roundEnd s i.val)

private lemma resPos_lt_ambient (s : ℕ) (i : Fin (numRounds s)) :
    resPos s i < ambientDim s :=
  Nat.pow_lt_pow_right (by omega) (roundEnd_strictMono s i.isLt)

private lemma two_pow_m0_ge (s : ℕ) : s + 1 < 2 ^ (m0 s) := by
  rw [m0]
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ]
    omega

private lemma two_pow_levelOf_gt_two_mul_s (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    2 * s + 2 < 2 ^ (levelOf s r w) := by
  have h1 : m0 s + 1 ≤ levelOf s r w := m0_lt_levelOf s r w
  have h2 : 2 ^ (m0 s + 1) ≤ 2 ^ (levelOf s r w) := Nat.pow_le_pow_right (by omega) h1
  have h3 := two_pow_m0_ge s
  rw [pow_succ] at h2
  omega

private lemma resPos_lt_topBlock (s : ℕ) {r : Fin (numRounds s)} (i : Fin (numRounds s))
    (hi : i.val ≤ r.val) (w : Word r.val) : resPos s i < 2 ^ (levelOf s r w) - s := by
  have h1 : roundEnd s i.val + 1 ≤ levelOf s r w :=
    lt_of_le_of_lt (roundEnd_mono s hi) (levelOf_gt s r w)
  have h2 : 2 * resPos s i ≤ 2 ^ (levelOf s r w) := by
    rw [resPos, mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) h1
  have h3 := two_pow_levelOf_gt_two_mul_s s r w
  omega

private lemma two_pow_le_resPos_of_lt (s : ℕ) {r : Fin (numRounds s)} (i : Fin (numRounds s))
    (hi : r.val < i.val) (w : Word r.val) : 2 ^ (levelOf s r w) ≤ resPos s i := by
  rw [resPos]
  exact Nat.pow_le_pow_right (by omega) ((levelOf_le_roundEnd s r w).trans (roundEnd_mono s hi))

/-- Top block of `s` digits at the top of level `m`: indices `[2^m - s, 2^m)`. -/
private def hasTopBlock (s m : ℕ) (hm : m ≤ towerHeight s) (hbig : s ≤ 2 ^ m)
    (x : FT (towerHeight s)) : Prop :=
  ∀ l : Fin s,
    digits (towerHeight s) x
      ⟨2 ^ m - s + l.val, by
        have h1 : 2 ^ m ≤ 2 ^ towerHeight s := Nat.pow_le_pow_right (by omega) hm
        have := l.isLt
        omega⟩ = if l.val = 0 then 1 else 0

private def prefixWord {r : ℕ} (w : Word r) (i : Fin r) (hi : w.1 i.castSucc ≠ 0) : Word i.val :=
  ⟨fun k => w.1 ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩, hi⟩

/-- The subset `X_K ⊆ FT (towerHeight s)` associated to `(r, w)`. -/
private noncomputable def XSet (s : ℕ) (r : Fin (numRounds s)) (w : Word r.val) :
    Finset (FT (towerHeight s)) :=
  open scoped Classical in
  Finset.univ.filter fun x =>
    (∀ i : Fin (ambientDim s), 2 ^ (levelOf s r w) ≤ i.val → digits (towerHeight s) x i = 0) ∧
    (∀ i : Fin (r.val + 1),
      digits (towerHeight s) x ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩,
        resPos_lt_ambient s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩⟩ = w.1 i) ∧
    hasTopBlock s (levelOf s r w) (levelOf_le s r w)
      (by have := two_pow_levelOf_gt_two_mul_s s r w; omega) x ∧
    (∀ (i : Fin r.val) (hi : w.1 i.castSucc ≠ 0),
      let r' : Fin (numRounds s) := ⟨i.val, lt_trans i.isLt r.isLt⟩
      let w' := prefixWord w i hi
      ¬ hasTopBlock s (levelOf s r' w') (levelOf_le s r' w')
        (by have := two_pow_levelOf_gt_two_mul_s s r' w'; omega) x)

private lemma XSet_digit_zero_ge {s : ℕ} {r : Fin (numRounds s)} {w : Word r.val}
    {x : FT (towerHeight s)} (hx : x ∈ XSet s r w)
    (i : Fin (ambientDim s)) (hi : 2 ^ (levelOf s r w) ≤ i.val) :
    digits (towerHeight s) x i = 0 := by
  classical
  exact ((Finset.mem_filter.mp hx).2).1 i hi

private lemma XSet_digit_resPos {s : ℕ} {r : Fin (numRounds s)} {w : Word r.val}
    {x : FT (towerHeight s)} (hx : x ∈ XSet s r w) (i : Fin (r.val + 1)) :
    digits (towerHeight s) x ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩,
      resPos_lt_ambient s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩⟩ = w.1 i := by
  classical
  exact ((Finset.mem_filter.mp hx).2).2.1 i

private lemma XSet_hasTopBlock {s : ℕ} {r : Fin (numRounds s)} {w : Word r.val}
    {x : FT (towerHeight s)} (hx : x ∈ XSet s r w) :
    hasTopBlock s (levelOf s r w) (levelOf_le s r w)
      (by have := two_pow_levelOf_gt_two_mul_s s r w; omega) x := by
  classical
  exact ((Finset.mem_filter.mp hx).2).2.2.1

private lemma XSet_not_prefix_topBlock {s : ℕ} {r : Fin (numRounds s)} {w : Word r.val}
    {x : FT (towerHeight s)} (hx : x ∈ XSet s r w)
    (i : Fin r.val) (hi : w.1 i.castSucc ≠ 0) :
    let r' : Fin (numRounds s) := ⟨i.val, lt_trans i.isLt r.isLt⟩
    let w' := prefixWord w i hi
    ¬ hasTopBlock s (levelOf s r' w') (levelOf_le s r' w')
      (by have := two_pow_levelOf_gt_two_mul_s s r' w'; omega) x := by
  classical
  exact ((Finset.mem_filter.mp hx).2).2.2.2 i hi

private lemma XSet_digit_top_first {s : ℕ} (hs : 1 ≤ s) {r : Fin (numRounds s)} {w : Word r.val}
    {x : FT (towerHeight s)} (hx : x ∈ XSet s r w) :
    digits (towerHeight s) x ⟨2 ^ (levelOf s r w) - s, by
      have h1 : 2 ^ (levelOf s r w) ≤ 2 ^ towerHeight s :=
        Nat.pow_le_pow_right (by omega) (levelOf_le s r w)
      have h2 := two_pow_levelOf_gt_two_mul_s s r w
      omega⟩ = 1 := by
  have h := XSet_hasTopBlock hx ⟨0, hs⟩
  simpa using h

private lemma XSet_digit_zero_of_lt_level {s : ℕ} {r₁ r₂ : Fin (numRounds s)}
    {w₁ : Word r₁.val} {w₂ : Word r₂.val} {x : FT (towerHeight s)}
    (hx : x ∈ XSet s r₁ w₁) (hlt : levelOf s r₁ w₁ < levelOf s r₂ w₂)
    (i : Fin (ambientDim s)) (hi : 2 ^ (levelOf s r₂ w₂) - s ≤ i.val) :
    digits (towerHeight s) x i = 0 := by
  apply XSet_digit_zero_ge hx
  have hpow : 2 * 2 ^ (levelOf s r₁ w₁) ≤ 2 ^ (levelOf s r₂ w₂) := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) hlt
  have hbig := two_pow_levelOf_gt_two_mul_s s r₁ w₁
  omega

private lemma XSet_pairwise_disjoint {s : ℕ} (hs : 1 ≤ s)
    {r₁ r₂ : Fin (numRounds s)} {w₁ : Word r₁.val} {w₂ : Word r₂.val}
    {x : FT (towerHeight s)} (h₁ : x ∈ XSet s r₁ w₁) (h₂ : x ∈ XSet s r₂ w₂) :
    r₁ = r₂ ∧ HEq w₁ w₂ := by
  apply levelOf_inj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz := XSet_digit_zero_of_lt_level h₁ hlt ⟨2 ^ (levelOf s r₂ w₂) - s, by
      have hle : 2 ^ (levelOf s r₂ w₂) ≤ ambientDim s :=
        Nat.pow_le_pow_right (by omega) (levelOf_le s r₂ w₂)
      have hbig := two_pow_levelOf_gt_two_mul_s s r₂ w₂
      omega⟩ (le_refl _)
    have h1 := XSet_digit_top_first hs h₂
    rw [hz] at h1
    exact (by decide : (0 : ZMod 3) ≠ 1) h1
  · have hz := XSet_digit_zero_of_lt_level h₂ hgt ⟨2 ^ (levelOf s r₁ w₁) - s, by
      have hle : 2 ^ (levelOf s r₁ w₁) ≤ ambientDim s :=
        Nat.pow_le_pow_right (by omega) (levelOf_le s r₁ w₁)
      have hbig := two_pow_levelOf_gt_two_mul_s s r₁ w₁
      omega⟩ (le_refl _)
    have h1 := XSet_digit_top_first hs h₁
    rw [hz] at h1
    exact (by decide : (0 : ZMod 3) ≠ 1) h1

/- ### Section 3: Exact cardinality of `XSet` and density lower bound -/

/-- Disjoint-block counting lemma for functions into `ZMod 3`. -/
private lemma card_filter_disjoint_block {α : Type*} [Fintype α] [DecidableEq α]
    (U B : Finset α) (hdisj : Disjoint U B)
    (Q : (α → ZMod 3) → Prop) [DecidablePred Q]
    (hQ : ∀ f g : α → ZMod 3, (∀ a ∈ U, f a = g a) → (Q f ↔ Q g))
    (P : (B → ZMod 3) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun f : α → ZMod 3 => Q f ∧ P (fun b => f b.1))).card * 3 ^ B.card =
      (Finset.univ.filter Q).card * (Finset.univ.filter P).card := by
  let e : (α → ZMod 3) ≃ (B → ZMod 3) × ({ a : α // a ∉ B } → ZMod 3) :=
    { toFun := fun f => (fun b => f b.1, fun a => f a.1)
      invFun := fun p a => if ha : a ∈ B then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
      left_inv := fun f => by ext a; by_cases ha : a ∈ B <;> simp [ha]
      right_inv := fun p => by
        ext a
        · simp [a.2]
        · simp [a.2] }
  let Q' : ({ a : α // a ∉ B } → ZMod 3) → Prop :=
    fun h => Q (e.symm (fun _ => 0, h))
  open scoped Classical in
  have hQ_eq : ∀ f : α → ZMod 3, Q f ↔ Q' (e f).2 := by
    intro f
    apply hQ
    intro a ha
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj ha
    simp [e, haB]
  have hcard1 :
      (Finset.univ.filter (fun f : α → ZMod 3 => Q f ∧ P (fun b => f b.1))).card =
        (Finset.univ.filter P).card * (Finset.univ.filter Q').card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hf ⊢
      exact ⟨hf.2, (hQ_eq f).mp hf.1⟩
    · intro f₁ _ f₂ _ heq; exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      have heq : e (e.symm p) = p := e.apply_symm_apply p
      refine ⟨(hQ_eq (e.symm p)).mpr (by rw [heq]; exact hp.2), ?_⟩
      change P (e (e.symm p)).1
      rw [heq]
      exact hp.1
  have hcard2 :
      (Finset.univ.filter Q).card = 3 ^ B.card * (Finset.univ.filter Q').card := by
    have hBcard : (Finset.univ : Finset (B → ZMod 3)).card = 3 ^ B.card := by
      simp
    rw [← hBcard, ← Finset.card_product]
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hf ⊢
      exact (hQ_eq f).mp hf
    · intro f₁ _ f₂ _ heq; exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact (hQ_eq (e.symm p)).mpr (by rw [e.apply_symm_apply]; exact hp)
  rw [hcard1, hcard2]
  ring

private def prefixFinset {r : ℕ} (w : Word r) : Finset (Fin r) :=
  Finset.univ.filter (fun i : Fin r => w.1 i.castSucc ≠ 0)

private lemma card_XSet_ratio (s : ℕ) (hs : 1 ≤ s) (r : Fin (numRounds s)) (w : Word r.val) :
    ((XSet s r w).card : ℝ) / (3 : ℝ) ^ (2 ^ (levelOf s r w)) =
      (3 : ℝ)⁻¹ ^ (r.val + 1) * (3 : ℝ)⁻¹ ^ s *
        (1 - (3 : ℝ)⁻¹ ^ s) ^ (prefixFinset w).card := by
  classical
  set m := levelOf s r w
  have hmT : m ≤ towerHeight s := levelOf_le s r w
  have h2m_le : 2 ^ m ≤ ambientDim s := Nat.pow_le_pow_right (by omega) hmT
  have h2m_big : 2 * s + 2 < 2 ^ m := two_pow_levelOf_gt_two_mul_s s r w
  -- Move from `XSet s r w ⊆ FT (towerHeight s)` to functions `Fin (2^m) → ZMod 3`.
  let topBlkOf : (m' : ℕ) → (hm' : m' ≤ m) → (hbig : s ≤ 2 ^ m') → Finset (Fin (2 ^ m)) :=
    fun m' hm' hbig =>
      (Finset.univ : Finset (Fin s)).image fun l =>
        ⟨2 ^ m' - s + l.val, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm'
          have := l.isLt
          omega⟩
  have hcard_topBlk : ∀ m' (hm' : m' ≤ m) (hbig : s ≤ 2 ^ m'),
      (topBlkOf m' hm' hbig).card = s := by
    intro m' hm' hbig
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ heq
      have := congrArg Fin.val heq
      dsimp at this
      exact Fin.ext (by omega)
  let resSet : Finset (Fin (2 ^ m)) :=
    (Finset.univ : Finset (Fin (r.val + 1))).image fun i =>
      ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, by
        have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
          resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ (Nat.le_of_lt_succ i.isLt) w
        omega⟩
  have hres_inj : Function.Injective (fun i : Fin (r.val + 1) =>
      (⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, by
        have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
          resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ (Nat.le_of_lt_succ i.isLt) w
        omega⟩ : Fin (2 ^ m))) := by
    intro i₁ i₂ heq
    have hval : 2 ^ roundEnd s i₁.val = 2 ^ roundEnd s i₂.val := congrArg Fin.val heq
    have heq2 : roundEnd s i₁.val = roundEnd s i₂.val :=
      Nat.pow_right_injective (by omega : 1 < 2) hval
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd heq2 (ne_of_lt (roundEnd_strictMono s hlt))
    · exact absurd heq2 (ne_of_gt (roundEnd_strictMono s hgt))
  have hcard_resSet : resSet.card = r.val + 1 := by
    rw [Finset.card_image_of_injective _ hres_inj]
    simp
  let isTopPat (m' : ℕ) (hm' : m' ≤ m) (hbig : s ≤ 2 ^ m') (f : Fin (2 ^ m) → ZMod 3) : Prop :=
    ∀ l : Fin s, f ⟨2 ^ m' - s + l.val, by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm'
      have := l.isLt; omega⟩ = if l.val = 0 then 1 else 0
  let prefLvl : (i : Fin r.val) → (hi : w.1 i.castSucc ≠ 0) → ℕ :=
    fun i hi => levelOf s ⟨i.val, lt_trans i.isLt r.isLt⟩ (prefixWord w i hi)
  have hpref_lt : ∀ (i : Fin r.val) (hi : w.1 i.castSucc ≠ 0), prefLvl i hi < m :=
    fun i hi => levelOf_lt_of_round_lt i.isLt _ _
  have hpref_big : ∀ (i : Fin r.val) (hi : w.1 i.castSucc ≠ 0), 2 * s + 2 < 2 ^ prefLvl i hi :=
    fun i hi => two_pow_levelOf_gt_two_mul_s s _ _
  -- Step 1: Identify `(XSet s r w).card` with filtered functions on `Fin (2^m)`.
  let P_all : (Fin (2 ^ m) → ZMod 3) → Prop := fun f =>
    (∀ i : Fin (r.val + 1),
      f ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, by
        have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
          resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ (Nat.le_of_lt_succ i.isLt) w
        omega⟩ = w.1 i) ∧
    isTopPat m (le_refl m) (by omega) f ∧
    (∀ i (hiMem : i ∈ prefixFinset w),
      let hi : w.1 i.castSucc ≠ 0 := (Finset.mem_filter.mp hiMem).2
      ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi)) (by have := hpref_big i hi; omega) f)
  have hXcard : (XSet s r w).card = (Finset.univ.filter P_all).card := by
    refine Finset.card_bij
      (fun x _ => fun i : Fin (2 ^ m) =>
        digits (towerHeight s) x ⟨i.val, lt_of_lt_of_le i.isLt h2m_le⟩)
      ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => XSet_digit_resPos hx i, fun l => XSet_hasTopBlock hx l, ?_⟩
      intro i hiMem
      have hi : w.1 i.castSucc ≠ 0 := (Finset.mem_filter.mp hiMem).2
      exact XSet_not_prefix_topBlock hx i hi
    · intro x₁ hx₁ x₂ hx₂ heq
      apply (digits (towerHeight s)).injective
      ext i
      by_cases hi : i.val < 2 ^ m
      · exact congrFun heq ⟨i.val, hi⟩
      · rw [XSet_digit_zero_ge hx₁ i (Nat.le_of_not_lt hi),
            XSet_digit_zero_ge hx₂ i (Nat.le_of_not_lt hi)]
    · intro f hf
      let fFull : Fin (ambientDim s) → ZMod 3 := fun i =>
        if hi : i.val < 2 ^ m then f ⟨i.val, hi⟩ else 0
      refine ⟨(digits (towerHeight s)).symm fFull, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [XSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [(digits (towerHeight s)).apply_symm_apply]
          have hi' : 2 ^ m ≤ i.val := hi
          have : ¬ (i.val < 2 ^ m) := by omega
          simp [fFull, this]
        · intro i
          rw [(digits (towerHeight s)).apply_symm_apply]
          have hlt : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m := by
            have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
              resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩
                (Nat.le_of_lt_succ i.isLt) w
            omega
          dsimp only [fFull]
          rw [dite_eq_left hlt]
          exact hf.1 i
        · intro l
          rw [(digits (towerHeight s)).apply_symm_apply]
          have hlt : 2 ^ m - s + l.val < 2 ^ m := by have := l.isLt; omega
          change fFull ⟨2 ^ m - s + l.val, _⟩ = _
          dsimp only [fFull]
          rw [dite_eq_left hlt]
          exact hf.2.1 l
        · intro i hi htb
          apply hf.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          intro l
          have hlt : 2 ^ prefLvl i hi - s + l.val < 2 ^ m := by
            have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_of_lt (hpref_lt i hi))
            have h2 := hpref_big i hi
            have := l.isLt
            omega
          have h0 := htb l
          rw [(digits (towerHeight s)).apply_symm_apply] at h0
          change fFull ⟨2 ^ prefLvl i hi - s + l.val, _⟩ = _ at h0
          dsimp only [fFull] at h0
          rw [dite_eq_left hlt] at h0
          exact h0
      · ext i
        rw [(digits (towerHeight s)).apply_symm_apply]
        simp [fFull, i.isLt]
  rw [hXcard]
  -- Step 2: Count base constraints (reserved positions + top block of m).
  let P_base : (Fin (2 ^ m) → ZMod 3) → Prop := fun f =>
    (∀ i : Fin (r.val + 1),
      f ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, by
        have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
          resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ (Nat.le_of_lt_succ i.isLt) w
        omega⟩ = w.1 i) ∧
    isTopPat m (le_refl m) (by omega) f
  let U_base : Finset (Fin (2 ^ m)) := resSet ∪ topBlkOf m (le_refl m) (by omega)
  have hcard_base :
      ((Finset.univ.filter P_base).card : ℝ) / (3 : ℝ) ^ (2 ^ m) =
        (3 : ℝ)⁻¹ ^ (r.val + 1) * (3 : ℝ)⁻¹ ^ s := by
    let P_res : (Fin (2 ^ m) → ZMod 3) → Prop := fun f =>
      ∀ i : Fin (r.val + 1),
        f ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, by
          have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
            resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ (Nat.le_of_lt_succ i.isLt) w
          omega⟩ = w.1 i
    -- Count `P_res` via `card_filter_disjoint_block` with `U = ∅, B = resSet`.
    let targetRes : resSet → ZMod 3 := fun b =>
      w.1 (Classical.choose (Finset.mem_image.mp b.2))
    have hP_res_iff : ∀ f : Fin (2 ^ m) → ZMod 3,
        P_res f ↔ (fun b : resSet => f b.1) = targetRes := by
      intro f
      constructor
      · intro hf
        ext b
        have hspec := Classical.choose_spec (Finset.mem_image.mp b.2)
        dsimp [targetRes]
        calc
          f b.1 = f ⟨resPos s ⟨(Classical.choose (Finset.mem_image.mp b.2)).val,
              lt_of_lt_of_le (Classical.choose (Finset.mem_image.mp b.2)).isLt r.isLt⟩, _⟩ :=
            congrArg f hspec.2.symm
          _ = w.1 (Classical.choose (Finset.mem_image.mp b.2)) :=
            hf (Classical.choose (Finset.mem_image.mp b.2))
      · intro hf i
        let b : resSet := ⟨⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, by
          have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s :=
            resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩
              (Nat.le_of_lt_succ i.isLt) w
          omega⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        have hb := congrFun hf b
        have hspec := Classical.choose_spec (Finset.mem_image.mp b.2)
        have hi_eq : Classical.choose (Finset.mem_image.mp b.2) = i := hres_inj hspec.2
        change f ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩, _⟩ =
            w.1 (Classical.choose (Finset.mem_image.mp b.2)) at hb
        rwa [hi_eq] at hb
    have h1 := card_filter_disjoint_block (∅ : Finset (Fin (2 ^ m))) resSet
      (Finset.disjoint_empty_left _) (fun _ => True) (fun _ _ _ => Iff.rfl)
      (fun g : resSet → ZMod 3 => g = targetRes)
    have h1_lhs : (Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
        True ∧ (fun b : resSet => f b.1) = targetRes)).card = (Finset.univ.filter P_res).card := by
      congr 1; ext f; simp [hP_res_iff]
    have h1_rhs1 :
        (Finset.univ.filter (fun _ : Fin (2 ^ m) → ZMod 3 => True)).card = 3 ^ (2 ^ m) := by
      simp
    have h1_rhs2 : (Finset.univ.filter (fun g : resSet → ZMod 3 => g = targetRes)).card = 1 := by
      simp [Finset.filter_eq']
    rw [h1_lhs, h1_rhs1, h1_rhs2, hcard_resSet, mul_one] at h1
    -- Now peel off `topBlkOf m`.
    have hdisj_rt : Disjoint resSet (topBlkOf m (le_refl m) (by omega)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨l, _, hl⟩
      have hval := congrArg Fin.val hl
      dsimp at hval
      have := resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩
        (Nat.le_of_lt_succ i.isLt) w
      have hlt : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r.isLt⟩ < 2 ^ m - s := this
      omega
    let targetTop : topBlkOf m (le_refl m) (by omega) → ZMod 3 := fun b =>
      if b.1.val = 2 ^ m - s then 1 else 0
    have hP_top_iff : ∀ f : Fin (2 ^ m) → ZMod 3,
        isTopPat m (le_refl m) (by omega) f ↔
          (fun b : topBlkOf m (le_refl m) (by omega) => f b.1) = targetTop := by
      intro f
      constructor
      · intro hf
        ext b
        rcases Finset.mem_image.mp b.2 with ⟨l, _, hl⟩
        dsimp [targetTop]
        rw [← hl]
        rw [hf l]
        simp
      · intro hf l
        let b : topBlkOf m (le_refl m) (by omega) :=
          ⟨⟨2 ^ m - s + l.val, by have := l.isLt; omega⟩,
            Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩⟩
        have hb := congrFun hf b
        have heq : (2 ^ m - s + l.val = 2 ^ m - s) ↔ l.val = 0 := by omega
        simpa [b, targetTop, heq] using hb
    have h2 := card_filter_disjoint_block resSet (topBlkOf m (le_refl m) (by omega)) hdisj_rt
      P_res
      (fun f g hfg => by
        constructor <;> intro hf i
        · rw [← hfg _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]; exact hf i
        · rw [hfg _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]; exact hf i)
      (fun g : topBlkOf m (le_refl m) (by omega) → ZMod 3 => g = targetTop)
    have h2_lhs : (Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
        P_res f ∧ (fun b : topBlkOf m (le_refl m) (by omega) => f b.1) = targetTop)).card =
        (Finset.univ.filter P_base).card := by
      congr 1; ext f; simp [P_base, P_res, hP_top_iff]
    have h2_rhs2 : (Finset.univ.filter
        (fun g : topBlkOf m (le_refl m) (by omega) → ZMod 3 => g = targetTop)).card = 1 := by
      simp [Finset.filter_eq']
    rw [h2_lhs, h2_rhs2, hcard_topBlk m (le_refl m) (by omega), mul_one] at h2
    have h1R :
        ((Finset.univ.filter P_res).card : ℝ) * (3 : ℝ) ^ (r.val + 1) = (3 : ℝ) ^ (2 ^ m) := by
      exact_mod_cast h1
    have h2R :
        ((Finset.univ.filter P_base).card : ℝ) * (3 : ℝ) ^ s = (Finset.univ.filter P_res).card := by
      exact_mod_cast h2
    have h3ne : (3 : ℝ) ≠ 0 := by norm_num
    rw [inv_pow, inv_pow]
    field_simp [h3ne]
    calc
      ((Finset.univ.filter P_base).card : ℝ) * (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ s
          = ((Finset.univ.filter P_base).card : ℝ) * (3 : ℝ) ^ s * (3 : ℝ) ^ (r.val + 1) := by ring
      _ = ((Finset.univ.filter P_res).card : ℝ) * (3 : ℝ) ^ (r.val + 1) := by rw [h2R]
      _ = (3 : ℝ) ^ (2 ^ m) := h1R
  -- Step 3: Induct over subsets `S ⊆ prefixFinset w` to peel off each prefix avoidance block.
  have hstep : ∀ S : Finset (Fin r.val), S ⊆ prefixFinset w →
      ((Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
          P_base f ∧ ∀ i ∈ S, ∀ hi : w.1 i.castSucc ≠ 0,
            ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
                (by have := hpref_big i hi; omega) f)).card : ℝ) / (3 : ℝ) ^ (2 ^ m) =
        (3 : ℝ)⁻¹ ^ (r.val + 1) * (3 : ℝ)⁻¹ ^ s * (1 - (3 : ℝ)⁻¹ ^ s) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [hcard_base]
    | insert a S ha ih =>
      intro hsub
      have haMem : a ∈ prefixFinset w := hsub (Finset.mem_insert_self a S)
      have ha_ne : w.1 a.castSucc ≠ 0 := (Finset.mem_filter.mp haMem).2
      have hSsub : S ⊆ prefixFinset w := Finset.Subset.trans (Finset.subset_insert a S) hsub
      let ma := prefLvl a ha_ne
      have hma_lt : ma < m := hpref_lt a ha_ne
      have hma_big : 2 * s + 2 < 2 ^ ma := hpref_big a ha_ne
      let Ba := topBlkOf ma (le_of_lt hma_lt) (by omega)
      -- Define `U` covering `P_base` and all blocks in `S`.
      let U : Finset (Fin (2 ^ m)) :=
        U_base ∪ S.biUnion (fun i =>
          if hi : w.1 i.castSucc ≠ 0 then
            topBlkOf (prefLvl i hi) (le_of_lt (hpref_lt i hi)) (by have := hpref_big i hi; omega)
          else ∅)
      have hdisj : Disjoint U Ba := by
        rw [Finset.disjoint_left]
        intro x hxU hxBa
        rcases Finset.mem_image.mp hxBa with ⟨la, _, hla⟩
        have hxval : x.val = 2 ^ ma - s + la.val := (congrArg Fin.val hla).symm
        rcases Finset.mem_union.mp hxU with hxBase | hxS
        · rcases Finset.mem_union.mp hxBase with hxRes | hxTopM
          · rcases Finset.mem_image.mp hxRes with ⟨k, _, hk⟩
            have hkv : x.val = resPos s ⟨k.val, lt_of_lt_of_le k.isLt r.isLt⟩ :=
              (congrArg Fin.val hk).symm
            by_cases hka : k.val ≤ a.val
            · have hlt : resPos s ⟨k.val, lt_of_lt_of_le k.isLt r.isLt⟩ < 2 ^ ma - s :=
                resPos_lt_topBlock s (r := ⟨a.val, lt_trans a.isLt r.isLt⟩)
                  ⟨k.val, lt_of_lt_of_le k.isLt r.isLt⟩ hka (prefixWord w a ha_ne)
              omega
            · have hge : 2 ^ ma ≤ resPos s ⟨k.val, lt_of_lt_of_le k.isLt r.isLt⟩ :=
                two_pow_le_resPos_of_lt s (r := ⟨a.val, lt_trans a.isLt r.isLt⟩)
                  ⟨k.val, lt_of_lt_of_le k.isLt r.isLt⟩ (Nat.lt_of_not_le hka)
                  (prefixWord w a ha_ne)
              have := la.isLt
              omega
          · rcases Finset.mem_image.mp hxTopM with ⟨lm, _, hlm⟩
            have hmv : x.val = 2 ^ m - s + lm.val := (congrArg Fin.val hlm).symm
            have hpow : 2 * 2 ^ ma ≤ 2 ^ m := by
              rw [mul_comm, ← pow_succ]
              exact Nat.pow_le_pow_right (by omega) hma_lt
            have := la.isLt
            omega
        · rcases Finset.mem_biUnion.mp hxS with ⟨i, hiS, hxi⟩
          have hi_ne : w.1 i.castSucc ≠ 0 := (Finset.mem_filter.mp (hSsub hiS)).2
          rw [dite_eq_left hi_ne] at hxi
          rcases Finset.mem_image.mp hxi with ⟨li, _, hli⟩
          have hiv : x.val = 2 ^ prefLvl i hi_ne - s + li.val := (congrArg Fin.val hli).symm
          have hne_ia : i.val ≠ a.val := fun heq => ha (Fin.ext heq ▸ hiS)
          rcases lt_or_gt_of_ne hne_ia with hlt | hgt
          · have hltL : prefLvl i hi_ne < ma := levelOf_lt_of_round_lt hlt _ _
            have hpow : 2 * 2 ^ prefLvl i hi_ne ≤ 2 ^ ma := by
              rw [mul_comm, ← pow_succ]
              exact Nat.pow_le_pow_right (by omega) hltL
            have hbig_i := hpref_big i hi_ne
            have := li.isLt
            omega
          · have hltL : ma < prefLvl i hi_ne := levelOf_lt_of_round_lt hgt _ _
            have hpow : 2 * 2 ^ ma ≤ 2 ^ prefLvl i hi_ne := by
              rw [mul_comm, ← pow_succ]
              exact Nat.pow_le_pow_right (by omega) hltL
            have := la.isLt
            omega
      let Q_S : (Fin (2 ^ m) → ZMod 3) → Prop := fun f =>
        P_base f ∧ ∀ i ∈ S, ∀ hi : w.1 i.castSucc ≠ 0,
          ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
              (by have := hpref_big i hi; omega) f
      have hQ_S_dep : ∀ f g : Fin (2 ^ m) → ZMod 3, (∀ x ∈ U, f x = g x) → (Q_S f ↔ Q_S g) := by
        intro f g hfg
        have hfg_base : P_base f ↔ P_base g := by
          constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, fun l => ?_⟩
          · rw [← hfg _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))]; exact h1 i
          · rw [← hfg _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)))]; exact h2 l
          · rw [hfg _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))]; exact h1 i
          · rw [hfg _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)))]; exact h2 l
        have hfg_S : ∀ i ∈ S, ∀ hi : w.1 i.castSucc ≠ 0,
            isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
              (by have := hpref_big i hi; omega) f ↔
            isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
              (by have := hpref_big i hi; omega) g := by
          intro i hiS hi
          constructor <;> intro h l
          · have hmem : (⟨2 ^ prefLvl i hi - s + l.val, by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_of_lt (hpref_lt i hi))
                have := l.isLt; omega⟩ : Fin (2 ^ m)) ∈ U := by
              apply Finset.mem_union_right
              refine Finset.mem_biUnion.mpr ⟨i, hiS, ?_⟩
              rw [dite_eq_left hi]
              exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
            rw [← hfg _ hmem]; exact h l
          · have hmem : (⟨2 ^ prefLvl i hi - s + l.val, by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_of_lt (hpref_lt i hi))
                have := l.isLt; omega⟩ : Fin (2 ^ m)) ∈ U := by
              apply Finset.mem_union_right
              refine Finset.mem_biUnion.mpr ⟨i, hiS, ?_⟩
              rw [dite_eq_left hi]
              exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
            rw [hfg _ hmem]; exact h l
        constructor <;> intro ⟨hb, hS'⟩
        · exact ⟨hfg_base.mp hb, fun i hiS hi h => hS' i hiS hi ((hfg_S i hiS hi).mpr h)⟩
        · exact ⟨hfg_base.mpr hb, fun i hiS hi h => hS' i hiS hi ((hfg_S i hiS hi).mp h)⟩
      let targetA : Ba → ZMod 3 := fun b => if b.1.val = 2 ^ ma - s then 1 else 0
      have hPa_iff : ∀ f : Fin (2 ^ m) → ZMod 3,
          (¬ isTopPat ma (le_of_lt hma_lt) (by omega) f) ↔
            (fun b : Ba => f b.1) ≠ targetA := by
        intro f
        rw [not_iff_not]
        constructor
        · intro hf
          ext b
          rcases Finset.mem_image.mp b.2 with ⟨l, _, hl⟩
          dsimp [targetA]
          rw [← hl]
          rw [hf l]
          simp
        · intro hf l
          let b : Ba := ⟨⟨2 ^ ma - s + l.val, by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_of_lt hma_lt)
            have := l.isLt; omega⟩, Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩⟩
          have hb := congrFun hf b
          have heq : (2 ^ ma - s + l.val = 2 ^ ma - s) ↔ l.val = 0 := by omega
          simpa [b, targetA, heq] using hb
      have hblk := card_filter_disjoint_block U Ba hdisj Q_S hQ_S_dep
        (fun g : Ba → ZMod 3 => g ≠ targetA)
      have hblk_lhs : (Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
          Q_S f ∧ (fun b : Ba => f b.1) ≠ targetA)).card =
          (Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
            P_base f ∧ ∀ i ∈ insert a S, ∀ hi : w.1 i.castSucc ≠ 0,
              ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
                  (by have := hpref_big i hi; omega) f)).card := by
        congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q_S, ← hPa_iff, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hb, hS'⟩, ha'⟩
          refine ⟨hb, fun i hi hi_ne => ?_⟩
          rcases hi with rfl | hiS
          · exact ha'
          · exact hS' i hiS hi_ne
        · rintro ⟨hb, hall⟩
          exact ⟨⟨hb, fun i hiS hi_ne => hall i (Or.inr hiS) hi_ne⟩, hall a (Or.inl rfl) ha_ne⟩
      have hcard_Ba : Ba.card = s := hcard_topBlk ma (le_of_lt hma_lt) (by omega)
      have hcard_ne :
          (Finset.univ.filter (fun g : Ba → ZMod 3 => g ≠ targetA)).card = 3 ^ s - 1 := by
        have htot : (Finset.univ : Finset (Ba → ZMod 3)).card = 3 ^ s := by
          simp [hcard_Ba]
        have h1 : (Finset.univ.filter (fun g : Ba → ZMod 3 => g = targetA)).card = 1 := by
          simp [Finset.filter_eq']
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Ba → ZMod 3)))
          (p := fun g => g = targetA)
        rw [htot, h1] at hadd
        change 1 + (Finset.univ.filter (fun g : Ba → ZMod 3 => g ≠ targetA)).card = 3 ^ s at hadd
        omega
      rw [hblk_lhs, hcard_Ba, hcard_ne] at hblk
      have hblkR :
          ((Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
            P_base f ∧ ∀ i ∈ insert a S, ∀ hi : w.1 i.castSucc ≠ 0,
              ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
                  (by have := hpref_big i hi; omega) f)).card : ℝ) * (3 : ℝ) ^ s =
            ((Finset.univ.filter Q_S).card : ℝ) * ((3 : ℝ) ^ s - 1) := by
        have h1 : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by omega)
        have hcast : ((3 ^ s - 1 : ℕ) : ℝ) = (3 : ℝ) ^ s - 1 := by
          rw [Nat.cast_sub h1]; push_cast; rfl
        rw [← hcast]
        exact_mod_cast hblk
      have h3s_ne : (3 : ℝ) ^ s ≠ 0 := by positivity
      have hih := ih hSsub
      rw [Finset.card_insert_of_notMem ha, pow_succ]
      have hdiv : ((3 : ℝ) ^ s - 1) / (3 : ℝ) ^ s = 1 - (3 : ℝ)⁻¹ ^ s := by
        rw [inv_pow]
        field_simp [h3s_ne]
      calc
        ((Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
            P_base f ∧ ∀ i ∈ insert a S, ∀ hi : w.1 i.castSucc ≠ 0,
              ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
                  (by have := hpref_big i hi; omega) f)).card : ℝ) / (3 : ℝ) ^ (2 ^ m)
            = (((Finset.univ.filter Q_S).card : ℝ) / (3 : ℝ) ^ (2 ^ m)) *
                (((3 : ℝ) ^ s - 1) / (3 : ℝ) ^ s) := by
              field_simp [h3s_ne]
              linarith [hblkR]
        _ = (3 : ℝ)⁻¹ ^ (r.val + 1) * (3 : ℝ)⁻¹ ^ s *
              (1 - (3 : ℝ)⁻¹ ^ s) ^ S.card * (1 - (3 : ℝ)⁻¹ ^ s) := by
              rw [hih, hdiv]
        _ = (3 : ℝ)⁻¹ ^ (r.val + 1) * (3 : ℝ)⁻¹ ^ s *
              ((1 - (3 : ℝ)⁻¹ ^ s) ^ S.card * (1 - (3 : ℝ)⁻¹ ^ s)) := by ring
  have hfinal := hstep (prefixFinset w) (Finset.Subset.refl _)
  have hcard_eq : (Finset.univ.filter P_all).card =
      (Finset.univ.filter (fun f : Fin (2 ^ m) → ZMod 3 =>
        P_base f ∧ ∀ i ∈ prefixFinset w, ∀ hi : w.1 i.castSucc ≠ 0,
          ¬ isTopPat (prefLvl i hi) (le_of_lt (hpref_lt i hi))
              (by have := hpref_big i hi; omega) f)).card := by
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_all, P_base, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun i hi _ => h3 i hi⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun i hi => h3 i hi (Finset.mem_filter.mp hi).2⟩
  rw [hcard_eq]
  exact hfinal

private lemma sum_pow_wt_zmod3 (r : ℕ) (p : ℝ) :
    ∑ u : Fin r → ZMod 3, (1 - p) ^ (Finset.univ.filter (fun i : Fin r => u i ≠ 0)).card =
      (3 - 2 * p) ^ r := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    let e : (Fin (r + 1) → ZMod 3) ≃ (Fin r → ZMod 3) × ZMod 3 :=
      { toFun := fun u => (fun i => u i.castSucc, u (Fin.last r))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun u => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun q => by
          ext i
          · simp
          · simp }
    rw [Fintype.sum_equiv e _ (fun q =>
        (1 - p) ^ (Finset.univ.filter (fun i : Fin r => q.1 i ≠ 0)).card *
          if q.2 = 0 then 1 else 1 - p)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hsum3 : (∑ z : ZMod 3, if z = 0 then (1 : ℝ) else 1 - p) = 3 - 2 * p := by
        change (∑ z : Fin 3, if z = 0 then (1 : ℝ) else 1 - p) = 3 - 2 * p
        rw [Fin.sum_univ_three]
        simp
        ring
      simp_rw [hsum3]
      rw [← Finset.sum_mul, ih, pow_succ]
    · intro u
      have hcard :
          (Finset.univ.filter (fun i : Fin (r + 1) => u i ≠ 0)).card =
            (Finset.univ.filter (fun i : Fin r => u i.castSucc ≠ 0)).card +
              if u (Fin.last r) = 0 then 0 else 1 := by
        simp only [Finset.card_filter]
        rw [Fin.sum_univ_castSucc]
        by_cases hz : u (Fin.last r) = 0 <;> simp [hz]
      rw [hcard]
      by_cases hz : u (Fin.last r) = 0
      · simp [e, hz]
      · simp [e, hz, pow_succ]

private lemma density_sum_ge (s : ℕ) (hs : 1 ≤ s) :
    (2 : ℝ) / 3 ≤
      ∑ r : Fin (numRounds s), ∑ w : Word r.val,
        ((XSet s r w).card : ℝ) / (3 : ℝ) ^ (2 ^ (levelOf s r w)) := by
  set p : ℝ := (3 : ℝ)⁻¹ ^ s
  have hround : ∀ r : Fin (numRounds s),
      (∑ w : Word r.val, ((XSet s r w).card : ℝ) / (3 : ℝ) ^ (2 ^ (levelOf s r w))) =
        (2 / 3 * p) * (1 - 2 / 3 * p) ^ r.val := by
    intro r
    simp_rw [card_XSet_ratio s hs r]
    rw [Fintype.sum_equiv (wordEquivProd r.val) _ (fun q =>
        (3 : ℝ)⁻¹ ^ (r.val + 1) * p *
          (1 - p) ^ (Finset.univ.filter (fun i : Fin r.val => q.1 i ≠ 0)).card)]
    · rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ]
      have hz : Fintype.card { z : ZMod 3 // z ≠ 0 } = 2 := by decide
      rw [hz]
      simp_rw [nsmul_eq_mul, ← Finset.mul_sum]
      rw [sum_pow_wt_zmod3]
      have h1 : (3 : ℝ)⁻¹ ^ (r.val + 1) = (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ r.val := by
        rw [pow_succ']
      rw [h1]
      have h2 : (3 : ℝ)⁻¹ ^ r.val * (3 - 2 * p) ^ r.val = (1 - 2 / 3 * p) ^ r.val := by
        rw [← mul_pow]
        congr 1
        ring
      calc
        (2 : ℝ) * ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ r.val * p * (3 - 2 * p) ^ r.val)
            = (2 / 3 * p) * ((3 : ℝ)⁻¹ ^ r.val * (3 - 2 * p) ^ r.val) := by ring
        _ = (2 / 3 * p) * (1 - 2 / 3 * p) ^ r.val := by rw [h2]
    · intro w
      rfl
  simp_rw [hround]
  set x : ℝ := 2 / 3 * p
  have hx_pos : 0 < x := by positivity
  have hx_lt1 : x < 1 := by
    have hps : p ≤ 1 := by
      rw [show p = (3 : ℝ)⁻¹ ^ s from rfl]
      exact pow_le_one₀ (by positivity) (by norm_num)
    rw [show x = 2 / 3 * p from rfl]
    linarith
  have hgeom : (∑ r : Fin (numRounds s), x * (1 - x) ^ r.val) = 1 - (1 - x) ^ numRounds s := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - x) ^ k),
      geom_sum_eq (by linarith)]
    field_simp [ne_of_gt hx_pos]
    ring
  rw [hgeom]
  -- Bernoulli bound: `(1 - x)^R * (1 + R * x) ≤ (1 - x)^R * (1 + x)^R = (1 - x^2)^R ≤ 1`.
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        1 + ((n : ℝ) + 1) * x ≤ (1 + (n : ℝ) * x) * (1 + x) := by
          have : 0 ≤ (n : ℝ) * x * x := by positivity
          linarith
        _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
  have h1 : (1 + (numRounds s : ℝ) * x) ≤ (1 + x) ^ numRounds s := hbern (numRounds s)
  have hprod : (1 - x) ^ numRounds s * (1 + (numRounds s : ℝ) * x) ≤ 1 := by
    calc
      (1 - x) ^ numRounds s * (1 + (numRounds s : ℝ) * x)
          ≤ (1 - x) ^ numRounds s * (1 + x) ^ numRounds s := by
            exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
      _ = (1 - x ^ 2) ^ numRounds s := by rw [← mul_pow]; congr 1; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hRx : (numRounds s : ℝ) * x = 2 := by
    simp only [numRounds, x, p, pow_succ, inv_pow]
    push_cast
    have h3s : (3 : ℝ) ^ s ≠ 0 := by positivity
    field_simp [h3s]
  rw [hRx] at hprod
  linarith

/- ### Section 4: Base-3 encoding and open-interval distance bounds -/

private def digitsVal {n : ℕ} (f : Fin n → ZMod 3) : ℕ :=
  ∑ i : Fin n, (f i).val * 3 ^ i.val

private lemma digitsVal_lt {n : ℕ} (f : Fin n → ZMod 3) : digitsVal f < 3 ^ n := by
  induction n with
  | zero => simp [digitsVal]
  | succ n ih =>
    rw [digitsVal, Fin.sum_univ_castSucc, pow_succ]
    have hprev : ∑ i : Fin n, (f i.castSucc).val * 3 ^ i.val < 3 ^ n := ih (fun i => f i.castSucc)
    have hlast : (f (Fin.last n)).val ≤ 2 := by
      have := (f (Fin.last n)).val_lt
      omega
    have hmul : (f (Fin.last n)).val * 3 ^ n ≤ 2 * 3 ^ n :=
      Nat.mul_le_mul_right (3 ^ n) hlast
    dsimp [Fin.castSucc, Fin.last] at hprev hmul ⊢
    omega

private lemma digitsVal_injective {n : ℕ} : Function.Injective (digitsVal (n := n)) := by
  induction n with
  | zero =>
    intro f g _; ext i; exact Fin.elim0 i
  | succ n ih =>
    intro f g heq
    rw [digitsVal, digitsVal, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have hf : ∑ i : Fin n, (f i.castSucc).val * 3 ^ i.val < 3 ^ n :=
      digitsVal_lt (fun i => f i.castSucc)
    have hg : ∑ i : Fin n, (g i.castSucc).val * 3 ^ i.val < 3 ^ n :=
      digitsVal_lt (fun i => g i.castSucc)
    have heq' : ∑ i : Fin n, (f i.castSucc).val * 3 ^ i.val + (f (Fin.last n)).val * 3 ^ n =
        ∑ i : Fin n, (g i.castSucc).val * 3 ^ i.val + (g (Fin.last n)).val * 3 ^ n := by
      simpa [Fin.val_castSucc, Fin.val_last] using heq
    have hlast_val : (f (Fin.last n)).val = (g (Fin.last n)).val := by
      have hdiv1 : (∑ i : Fin n, (f i.castSucc).val * 3 ^ i.val +
          (f (Fin.last n)).val * 3 ^ n) / 3 ^ n = (f (Fin.last n)).val := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hf, zero_add]
      have hdiv2 : (∑ i : Fin n, (g i.castSucc).val * 3 ^ i.val +
          (g (Fin.last n)).val * 3 ^ n) / 3 ^ n = (g (Fin.last n)).val := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hg, zero_add]
      rw [← hdiv1, ← hdiv2, heq']
    have hlast : f (Fin.last n) = g (Fin.last n) := ZMod.val_injective 3 hlast_val
    have hprev_eq : digitsVal (fun i : Fin n => f i.castSucc) =
        digitsVal (fun i : Fin n => g i.castSucc) := by
      dsimp [digitsVal]
      rw [hlast_val] at heq'
      omega
    have hprev := ih hprev_eq
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · exact congrFun hprev j

private lemma digitsVal_div_eq {n k : ℕ} (hk : k ≤ n) (f g : Fin n → ZMod 3)
    (hagree : ∀ i : Fin n, k ≤ i.val → f i = g i) :
    digitsVal f / 3 ^ k = digitsVal g / 3 ^ k := by
  have hsplit : ∀ h : Fin n → ZMod 3,
      digitsVal h =
        digitsVal (fun i : Fin k => h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) +
        (∑ j : Fin (n - k), (h ⟨j.val + k, by omega⟩).val * 3 ^ j.val) * 3 ^ k := by
    intro h
    rw [digitsVal, digitsVal]
    let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      { toFun := fun i =>
          if hi : i.val < k then Sum.inl ⟨i.val, hi⟩
          else Sum.inr ⟨i.val - k, by omega⟩
        invFun := fun s => match s with
          | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          | Sum.inr j => ⟨j.val + k, by omega⟩
        left_inv := fun i => by
          by_cases hi : i.val < k
          · simp [hi]
          · have : i.val - k + k = i.val := by omega
            simp [hi, this]
        right_inv := fun s => by
          cases s with
          | inl i => simp [i.isLt]
          | inr j =>
            have : ¬ (j.val + k < k) := by omega
            simp [this] }
    rw [Fintype.sum_equiv e _ (fun s => match s with
        | Sum.inl i => (h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val * 3 ^ i.val
        | Sum.inr j => (h ⟨j.val + k, by omega⟩).val * 3 ^ (j.val + k))]
    · rw [Fintype.sum_sum_type, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [pow_add, mul_assoc]
    · intro i
      by_cases hi : i.val < k
      · simp [e, hi]
      · have hsub : i.val - k + k = i.val := by omega
        simp [e, hi, hsub]
  rw [hsplit f, hsplit g,
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (digitsVal_lt _), Nat.div_eq_of_lt (digitsVal_lt _), zero_add, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [hagree ⟨j.val + k, by omega⟩ (by dsimp; omega)]

/-- Interleaved base-3 digit vector of `(a, b) : FT T × FT T`:
`a` occupies the most significant `N` trits in increasing index order,
and `b` occupies the least significant `N` trits in reversed index order. -/
private noncomputable def combineDigits (s : ℕ) (p : FT (towerHeight s) × FT (towerHeight s)) :
    Fin (2 * ambientDim s) → ZMod 3 :=
  fun i =>
    if hi : i.val < ambientDim s then
      digits (towerHeight s) p.2 ⟨ambientDim s - 1 - i.val, by
        have hN : ambientDim s = 2 ^ towerHeight s := rfl; omega⟩
    else
      digits (towerHeight s) p.1 ⟨i.val - ambientDim s, by
        have hN : ambientDim s = 2 ^ towerHeight s := rfl; omega⟩

private noncomputable def encode (s : ℕ) (p : FT (towerHeight s) × FT (towerHeight s)) : ℕ :=
  digitsVal (combineDigits s p)

private lemma encode_lt (s : ℕ) (p : FT (towerHeight s) × FT (towerHeight s)) :
    encode s p < 3 ^ (2 * ambientDim s) :=
  digitsVal_lt (combineDigits s p)

private lemma encode_injective (s : ℕ) : Function.Injective (encode s) := by
  intro p₁ p₂ heq
  have hcomb := digitsVal_injective heq
  have hN : ambientDim s = 2 ^ towerHeight s := rfl
  have ha : p₁.1 = p₂.1 := by
    apply (digits (towerHeight s)).injective
    ext i
    have h0 := congrFun hcomb ⟨i.val + ambientDim s, by have := i.isLt; omega⟩
    have hnot : ¬ (i.val + ambientDim s < ambientDim s) := by omega
    simpa [combineDigits, hnot] using h0
  have hb : p₁.2 = p₂.2 := by
    apply (digits (towerHeight s)).injective
    ext i
    have h0 := congrFun hcomb ⟨ambientDim s - 1 - i.val, by have := i.isLt; omega⟩
    have hlt : ambientDim s - 1 - i.val < ambientDim s := by have := i.isLt; omega
    have hinv : ambientDim s - 1 - (ambientDim s - 1 - i.val) = i.val := by have := i.isLt; omega
    simpa [combineDigits, hlt, hinv] using h0
  exact Prod.ext ha hb

/-- Open interval in `(0, 1)` corresponding to grid coordinate `p`. -/
private noncomputable def cellInterval (s : ℕ)
    (p : FT (towerHeight s) × FT (towerHeight s)) : Set ℝ :=
  Ioo ((encode s p : ℝ) / (3 : ℝ) ^ (2 * ambientDim s))
    (((encode s p : ℝ) + 1) / (3 : ℝ) ^ (2 * ambientDim s))

private lemma cellInterval_disjoint {s : ℕ} {p₁ p₂ : FT (towerHeight s) × FT (towerHeight s)}
    (hne : p₁ ≠ p₂) : Disjoint (cellInterval s p₁) (cellInterval s p₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 * ambientDim s) := by positivity
  have hne' : encode s p₁ ≠ encode s p₂ := fun h => hne (encode_injective s h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hle : (encode s p₁ : ℝ) + 1 ≤ encode s p₂ := by exact_mod_cast hlt
    have h1 : x < ((encode s p₁ : ℝ) + 1) / (3 : ℝ) ^ (2 * ambientDim s) := hx₁.2
    have h2 : (encode s p₂ : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) < x := hx₂.1
    have h3 : ((encode s p₁ : ℝ) + 1) / (3 : ℝ) ^ (2 * ambientDim s) ≤
        (encode s p₂ : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) :=
      div_le_div_of_nonneg_right hle (le_of_lt hpos)
    linarith
  · have hle : (encode s p₂ : ℝ) + 1 ≤ encode s p₁ := by exact_mod_cast hgt
    have h1 : x < ((encode s p₂ : ℝ) + 1) / (3 : ℝ) ^ (2 * ambientDim s) := hx₂.2
    have h2 : (encode s p₁ : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) < x := hx₁.1
    have h3 : ((encode s p₂ : ℝ) + 1) / (3 : ℝ) ^ (2 * ambientDim s) ≤
        (encode s p₁ : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) :=
      div_le_div_of_nonneg_right hle (le_of_lt hpos)
    linarith

private lemma abs_sub_lt_of_div_eq {s k : ℕ}
    {p₁ p₂ : FT (towerHeight s) × FT (towerHeight s)}
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ cellInterval s p₁) (hx₂ : x₂ ∈ cellInterval s p₂)
    (hdiv : encode s p₁ / 3 ^ k = encode s p₂ / 3 ^ k) :
    |x₁ - x₂| < (3 : ℝ) ^ k / (3 : ℝ) ^ (2 * ambientDim s) := by
  set Q := encode s p₁ / 3 ^ k
  have hDpos : (0 : ℝ) < (3 : ℝ) ^ (2 * ambientDim s) := by positivity
  have hbound : ∀ p, encode s p / 3 ^ k = Q → ∀ x ∈ cellInterval s p,
      ((Q * 3 ^ k : ℕ) : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) < x ∧
      x < (((Q + 1) * 3 ^ k : ℕ) : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) := by
    intro p hp x hx
    have hlo : Q * 3 ^ k ≤ encode s p := by
      rw [← hp]; exact Nat.div_mul_le_self (encode s p) (3 ^ k)
    have hhi : encode s p + 1 ≤ (Q + 1) * 3 ^ k := by
      have hlt : encode s p < (Q + 1) * 3 ^ k := by
        rw [← hp, add_mul, one_mul]
        have hdm := Nat.div_add_mod (encode s p) (3 ^ k)
        rw [mul_comm (3 ^ k)] at hdm
        have hmod := Nat.mod_lt (encode s p) (by positivity : 0 < 3 ^ k)
        omega
      exact hlt
    have hloR : ((Q * 3 ^ k : ℕ) : ℝ) ≤ (encode s p : ℝ) := by exact_mod_cast hlo
    have hhiR : (encode s p : ℝ) + 1 ≤ (((Q + 1) * 3 ^ k : ℕ) : ℝ) := by exact_mod_cast hhi
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right hloR (le_of_lt hDpos)) hx.1,
           lt_of_lt_of_le hx.2 (div_le_div_of_nonneg_right hhiR (le_of_lt hDpos))⟩
  have hb₁ := hbound p₁ rfl x₁ hx₁
  have hb₂ := hbound p₂ hdiv.symm x₂ hx₂
  have hdiff : (((Q + 1) * 3 ^ k : ℕ) : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) -
      ((Q * 3 ^ k : ℕ) : ℝ) / (3 : ℝ) ^ (2 * ambientDim s) =
      (3 : ℝ) ^ k / (3 : ℝ) ^ (2 * ambientDim s) := by
    push_cast
    ring
  rw [abs_lt]
  constructor <;> linarith

private lemma dist_lt_of_first_agree {s k : ℕ} (hk : k ≤ ambientDim s)
    {a₁ b₁ a₂ b₂ : FT (towerHeight s)} {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ cellInterval s (a₁, b₁)) (hx₂ : x₂ ∈ cellInterval s (a₂, b₂))
    (hagree : ∀ i : Fin (ambientDim s), k ≤ i.val →
      digits (towerHeight s) a₁ i = digits (towerHeight s) a₂ i) :
    |x₁ - x₂| < (3 : ℝ) ^ k / (3 : ℝ) ^ (ambientDim s) := by
  have hdiv : encode s (a₁, b₁) / 3 ^ (ambientDim s + k) =
      encode s (a₂, b₂) / 3 ^ (ambientDim s + k) := by
    apply digitsVal_div_eq (by omega)
    intro i hi
    have hnot : ¬ (i.val < ambientDim s) := by omega
    simp only [combineDigits, hnot, ↓reduceDIte]
    exact hagree ⟨i.val - ambientDim s, by omega⟩ (by dsimp; omega)
  have hlt := abs_sub_lt_of_div_eq hx₁ hx₂ hdiv
  have hpow : (3 : ℝ) ^ (ambientDim s + k) / (3 : ℝ) ^ (2 * ambientDim s) =
      (3 : ℝ) ^ k / (3 : ℝ) ^ (ambientDim s) := by
    rw [two_mul, pow_add, pow_add]
    have hne : (3 : ℝ) ^ (ambientDim s) ≠ 0 := by positivity
    field_simp [hne]
  rwa [hpow] at hlt

private lemma dist_lt_of_second_agree {s k : ℕ} (hk : k ≤ ambientDim s)
    {a b₁ b₂ : FT (towerHeight s)} {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ cellInterval s (a, b₁)) (hx₂ : x₂ ∈ cellInterval s (a, b₂))
    (hagree : ∀ i : Fin (ambientDim s), i.val < k →
      digits (towerHeight s) b₁ i = digits (towerHeight s) b₂ i) :
    |x₁ - x₂| < 1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ k) := by
  have hdiv : encode s (a, b₁) / 3 ^ (ambientDim s - k) =
      encode s (a, b₂) / 3 ^ (ambientDim s - k) := by
    apply digitsVal_div_eq (by omega)
    intro i hi
    by_cases hlt : i.val < ambientDim s
    · simp only [combineDigits, hlt, ↓reduceDIte]
      exact hagree ⟨ambientDim s - 1 - i.val, by omega⟩ (by dsimp; omega)
    · simp only [combineDigits, hlt, ↓reduceDIte]
  have hlt := abs_sub_lt_of_div_eq hx₁ hx₂ hdiv
  have hpow : (3 : ℝ) ^ (ambientDim s - k) / (3 : ℝ) ^ (2 * ambientDim s) =
      1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ k) := by
    have hsum : (ambientDim s - k) + k = ambientDim s := Nat.sub_add_cancel hk
    have hne1 : (3 : ℝ) ^ (ambientDim s) ≠ 0 := by positivity
    have hne2 : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hne3 : (3 : ℝ) ^ (2 * ambientDim s) ≠ 0 := by positivity
    rw [div_eq_div_iff hne3 (mul_ne_zero hne1 hne2), one_mul]
    calc
      (3 : ℝ) ^ (ambientDim s - k) * ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ k)
          = ((3 : ℝ) ^ (ambientDim s - k) * (3 : ℝ) ^ k) * (3 : ℝ) ^ (ambientDim s) := by ring
      _ = (3 : ℝ) ^ ((ambientDim s - k) + k) * (3 : ℝ) ^ (ambientDim s) := by rw [← pow_add]
      _ = (3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (ambientDim s) := by rw [hsum]
      _ = (3 : ℝ) ^ (2 * ambientDim s) := by rw [← pow_add, two_mul]
  rwa [hpow] at hlt

/- ### Section 5: Marked cells, open counterexample set, measure, and rectangle bound -/

private noncomputable def isMarked (s : ℕ)
    (p q : FT (towerHeight s) × FT (towerHeight s)) : Prop :=
  ∃ (r : Fin (numRounds s)) (w : Word r.val),
    p.1 + q.1 ∈ XSet s r w ∧
    projTo (levelOf_le s r w) (p.2 + q.2 - p.1 * q.1) = 0

private noncomputable def markedFinset (s : ℕ) :
    Finset ((FT (towerHeight s) × FT (towerHeight s)) ×
      (FT (towerHeight s) × FT (towerHeight s))) :=
  open scoped Classical in
  Finset.univ.filter (fun pq => isMarked s pq.1 pq.2)

private noncomputable def counterexampleSet (s : ℕ) : Set (ℝ × ℝ) :=
  ⋃ pq ∈ markedFinset s, cellInterval s pq.1 ×ˢ cellInterval s pq.2

private lemma counterexampleSet_isOpen (s : ℕ) : IsOpen (counterexampleSet s) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo.prod isOpen_Ioo

private lemma counterexampleSet_subset (s : ℕ) :
    counterexampleSet s ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  refine iUnion₂_subset fun pq _ => prod_mono ?_ ?_
  · intro x hx
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 * ambientDim s) := by positivity
    have hle : (encode s pq.1 : ℝ) + 1 ≤ (3 : ℝ) ^ (2 * ambientDim s) := by
      exact_mod_cast (encode_lt s pq.1)
    exact ⟨le_of_lt (lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)) hx.1),
      le_of_lt (lt_of_lt_of_le hx.2 ((div_le_one hpos).mpr hle))⟩
  · intro y hy
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 * ambientDim s) := by positivity
    have hle : (encode s pq.2 : ℝ) + 1 ≤ (3 : ℝ) ^ (2 * ambientDim s) := by
      exact_mod_cast (encode_lt s pq.2)
    exact ⟨le_of_lt (lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)) hy.1),
      le_of_lt (lt_of_lt_of_le hy.2 ((div_le_one hpos).mpr hle))⟩

private lemma card_markedFinset_ratio (s : ℕ) (hs : 1 ≤ s) :
    ((markedFinset s).card : ℝ) / ((3 : ℝ) ^ (ambientDim s)) ^ 4 =
      (∑ r : Fin (numRounds s), ∑ w : Word r.val,
        ((XSet s r w).card : ℝ) / (3 : ℝ) ^ (2 ^ (levelOf s r w))) /
        (3 : ℝ) ^ (ambientDim s) := by
  classical
  let q := 3 ^ (ambientDim s)
  -- For fixed `p = (a, b)`, count marked `q' = (c, d)` via `(c, d) ↦ (a + c, b + d - a * c)`.
  have hrow : ∀ p : FT (towerHeight s) × FT (towerHeight s),
      (Finset.univ.filter (fun q' => isMarked s p q')).card =
        ∑ r : Fin (numRounds s), ∑ w : Word r.val,
          (XSet s r w).card * 3 ^ (ambientDim s - 2 ^ (levelOf s r w)) := by
    intro p
    let e : (FT (towerHeight s) × FT (towerHeight s)) ≃
        (FT (towerHeight s) × FT (towerHeight s)) :=
      { toFun := fun q' => (p.1 + q'.1, p.2 + q'.2 - p.1 * q'.1)
        invFun := fun u => (u.1 - p.1, u.2 - p.2 + p.1 * (u.1 - p.1))
        left_inv := fun q' => by ext <;> ring
        right_inv := fun u => by ext <;> ring }
    let pieces : (r : Fin (numRounds s)) → (w : Word r.val) →
        Finset (FT (towerHeight s) × FT (towerHeight s)) :=
      fun r w =>
        (XSet s r w) ×ˢ (Finset.univ.filter (fun v : FT (towerHeight s) =>
          projTo (levelOf_le s r w) v = 0))
    let allPieces : Finset (FT (towerHeight s) × FT (towerHeight s)) :=
      Finset.univ.biUnion fun r : Fin (numRounds s) =>
        Finset.univ.biUnion fun w : Word r.val => pieces r w
    have hbij : (Finset.univ.filter (fun q' => isMarked s p q')).card = allPieces.card := by
      refine Finset.card_bij (fun q' _ => e q') ?_ ?_ ?_
      · intro q' hq'
        rw [Finset.mem_filter] at hq'
        rcases hq'.2 with ⟨r, w, hx, hv⟩
        simp only [allPieces, Finset.mem_biUnion, Finset.mem_univ, true_and, pieces,
          Finset.mem_product, Finset.mem_filter]
        exact ⟨r, w, hx, hv⟩
      · intro q₁ _ q₂ _ heq; exact e.injective heq
      · intro u hu
        refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
        simp only [allPieces, Finset.mem_biUnion, Finset.mem_univ, true_and, pieces,
          Finset.mem_product, Finset.mem_filter] at hu
        rcases hu with ⟨r, w, hx, hv⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, r, w, ?_, ?_⟩
        · have : p.1 + (e.symm u).1 = u.1 := by dsimp [e]; ring
          rwa [this]
        · have : p.2 + (e.symm u).2 - p.1 * (e.symm u).1 = u.2 := by dsimp [e]; ring
          rwa [this]
    rw [hbij]
    have hdisj_r : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (numRounds s))))
        (fun r => Finset.univ.biUnion fun w : Word r.val => pieces r w) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pieces,
        Finset.mem_product] at hu₁ hu₂
      rcases hu₁ with ⟨w₁, hx₁, _⟩
      rcases hu₂ with ⟨w₂, hx₂, _⟩
      exact hne (XSet_pairwise_disjoint hs hx₁ hx₂).1
    have hdisj_w : ∀ r : Fin (numRounds s),
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Word r.val))) (pieces r) := by
      intro r w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [pieces, Finset.mem_product] at hu₁ hu₂
      exact hne (eq_of_heq (XSet_pairwise_disjoint hs hu₁.1 hu₂.1).2)
    rw [Finset.card_biUnion hdisj_r]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion (hdisj_w r)]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.card_product, card_ker_projTo (levelOf_le s r w)]
  have htot : (markedFinset s).card =
      (3 ^ (ambientDim s)) ^ 2 *
        ∑ r : Fin (numRounds s), ∑ w : Word r.val,
          (XSet s r w).card * 3 ^ (ambientDim s - 2 ^ (levelOf s r w)) := by
    have hsum : (markedFinset s).card =
        ∑ p : FT (towerHeight s) × FT (towerHeight s),
          (Finset.univ.filter (fun q' => isMarked s p q')).card := by
      simp only [markedFinset, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_FT, smul_eq_mul, sq]
  rw [htot]
  push_cast
  have hqne : (3 : ℝ) ^ (ambientDim s) ≠ 0 := by positivity
  have hterm : ∀ (r : Fin (numRounds s)) (w : Word r.val),
      ((XSet s r w).card : ℝ) * (3 : ℝ) ^ (ambientDim s - 2 ^ (levelOf s r w)) =
        (((XSet s r w).card : ℝ) / (3 : ℝ) ^ (2 ^ (levelOf s r w))) *
          (3 : ℝ) ^ (ambientDim s) := by
    intro r w
    have hle : 2 ^ (levelOf s r w) ≤ ambientDim s :=
      Nat.pow_le_pow_right (by omega) (levelOf_le s r w)
    have h3ne : (3 : ℝ) ^ (2 ^ (levelOf s r w)) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff h3ne, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  simp_rw [hterm, ← Finset.sum_mul]
  field_simp [hqne]

private lemma volume_counterexampleSet_ge (s : ℕ) (hs : 1 ≤ s) :
    (2 : ℝ) / (3 * (3 : ℝ) ^ (ambientDim s)) ≤ (volume (counterexampleSet s)).toReal := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(markedFinset s) : Set _)
      (fun pq : (FT (towerHeight s) × FT (towerHeight s)) ×
          (FT (towerHeight s) × FT (towerHeight s)) =>
        cellInterval s pq.1 ×ˢ cellInterval s pq.2) := by
    intro pq₁ _ pq₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    apply hne
    have h1 : pq₁.1 = pq₂.1 := by
      by_contra h
      exact Set.disjoint_left.mp (cellInterval_disjoint h) hx₁ hx₂
    have h2 : pq₁.2 = pq₂.2 := by
      by_contra h
      exact Set.disjoint_left.mp (cellInterval_disjoint h) hy₁ hy₂
    exact Prod.ext h1 h2
  have hmeas : ∀ pq ∈ markedFinset s,
      MeasurableSet (cellInterval s pq.1 ×ˢ cellInterval s pq.2) :=
    fun _ _ => measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_cell : ∀ pq : (FT (towerHeight s) × FT (towerHeight s)) ×
      (FT (towerHeight s) × FT (towerHeight s)),
      volume (cellInterval s pq.1 ×ˢ cellInterval s pq.2) =
        ENNReal.ofReal (1 / ((3 : ℝ) ^ (ambientDim s)) ^ 4) := by
    intro pq
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hvolI : ∀ p, volume (cellInterval s p) =
        ENNReal.ofReal (1 / (3 : ℝ) ^ (2 * ambientDim s)) := by
      intro p
      rw [cellInterval, Real.volume_Ioo]
      congr 1
      ring
    rw [hvolI pq.1, hvolI pq.2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : ((3 : ℝ) ^ (2 * ambientDim s)) * ((3 : ℝ) ^ (2 * ambientDim s)) =
        ((3 : ℝ) ^ (ambientDim s)) ^ 4 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    rw [div_mul_div_comm, one_mul, hpow]
  have hvol : volume (counterexampleSet s) =
      ENNReal.ofReal (((markedFinset s).card : ℝ) / ((3 : ℝ) ^ (ambientDim s)) ^ 4) := by
    rw [counterexampleSet, measure_biUnion_finset hdisj hmeas]
    simp_rw [hvol_cell, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  rw [hvol, ENNReal.toReal_ofReal (by positivity), card_markedFinset_ratio s hs]
  have hdens := density_sum_ge s hs
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (ambientDim s) := by positivity
  calc
    (2 : ℝ) / (3 * (3 : ℝ) ^ (ambientDim s))
        = ((2 : ℝ) / 3) / (3 : ℝ) ^ (ambientDim s) := by ring
    _ ≤ (∑ r : Fin (numRounds s), ∑ w : Word r.val,
          ((XSet s r w).card : ℝ) / (3 : ℝ) ^ (2 ^ (levelOf s r w))) /
          (3 : ℝ) ^ (ambientDim s) := div_le_div_of_nonneg_right hdens (le_of_lt hpos)

private lemma counterexampleSet_nonempty (s : ℕ) (hs : 1 ≤ s) :
    (counterexampleSet s).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h := volume_counterexampleSet_ge s hs
  rw [hemp, measure_empty, ENNReal.toReal_zero] at h
  have hpos : (0 : ℝ) < (2 : ℝ) / (3 * (3 : ℝ) ^ (ambientDim s)) := by positivity
  linarith

/--
Core rectangle bound assuming `(r₀₀, w₀₀)` is maximal among the four corners and `(0, 1)` shares
it.
-/
private lemma rect_bound_of_max_and_row {s : ℕ} (hs : 1 ≤ s)
    {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : FT (towerHeight s)}
    {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : x₀ ∈ cellInterval s (a₀, b₀)) (hx₁ : x₁ ∈ cellInterval s (a₁, b₁))
    (hy₀ : y₀ ∈ cellInterval s (c₀, d₀)) (hy₁ : y₁ ∈ cellInterval s (c₁, d₁))
    {rK r₁₀ r₁₁ : Fin (numRounds s)} {wK : Word rK.val} {w₁₀ : Word r₁₀.val} {w₁₁ : Word r₁₁.val}
    (h10_le : levelOf s r₁₀ w₁₀ ≤ levelOf s rK wK)
    (h11_le : levelOf s r₁₁ w₁₁ ≤ levelOf s rK wK)
    (hm00 : a₀ + c₀ ∈ XSet s rK wK ∧ projTo (levelOf_le s rK wK) (b₀ + d₀ - a₀ * c₀) = 0)
    (hm01 : a₀ + c₁ ∈ XSet s rK wK ∧ projTo (levelOf_le s rK wK) (b₀ + d₁ - a₀ * c₁) = 0)
    (hm10 : a₁ + c₀ ∈ XSet s r₁₀ w₁₀ ∧ projTo (levelOf_le s r₁₀ w₁₀) (b₁ + d₀ - a₁ * c₀) = 0)
    (hm11 : a₁ + c₁ ∈ XSet s r₁₁ w₁₁ ∧ projTo (levelOf_le s r₁₁ w₁₁) (b₁ + d₁ - a₁ * c₁) = 0) :
    |x₀ - x₁| * |y₀ - y₁| < 1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := by
  set K := levelOf s rK wK
  have hKT : K ≤ towerHeight s := levelOf_le s rK wK
  have h2K_le : 2 ^ K ≤ ambientDim s := Nat.pow_le_pow_right (by omega) hKT
  have h2K_big : 2 * s + 2 < 2 ^ K := two_pow_levelOf_gt_two_mul_s s rK wK
  have hprod_eq :
      ((3 : ℝ) ^ (2 ^ K - s + 1) / (3 : ℝ) ^ (ambientDim s)) *
        (1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (2 ^ K))) =
        1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := by
    have hsum : (2 ^ K - s + 1) + (s - 1) = 2 ^ K := by omega
    have h1 : (3 : ℝ) ^ (ambientDim s) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (2 ^ K) ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ (s - 1) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    rw [← pow_add, hsum]
  by_cases hc : c₀ = c₁
  · -- Case 1: `c₀ = c₁`.
    have hd_ker : projTo hKT (d₀ - d₁) = 0 := by
      have hsub : d₀ - d₁ = (b₀ + d₀ - a₀ * c₀) - (b₀ + d₁ - a₀ * c₁) := by rw [hc]; ring
      rw [hsub, map_sub, hm00.2, hm01.2, sub_self]
    have hy_lt : |y₀ - y₁| < 1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (2 ^ K)) := by
      rw [hc] at hy₀
      apply dist_lt_of_second_agree h2K_le hy₀ hy₁
      intro i hi
      have h0 := (projTo_eq_zero_iff hKT (d₀ - d₁)).mp hd_ker i hi
      rw [map_sub, Pi.sub_apply] at h0
      exact sub_eq_zero.mp h0
    have hx_lt : |x₀ - x₁| < (3 : ℝ) ^ (2 ^ K - s + 1) / (3 : ℝ) ^ (ambientDim s) := by
      apply dist_lt_of_first_agree (by omega) hx₀ hx₁
      intro i hi
      have hsub : a₀ - a₁ = (a₀ + c₀) - (a₁ + c₀) := by ring
      have hdig0 : digits (towerHeight s) (a₀ - a₁) i = 0 := by
        rw [hsub, map_sub, Pi.sub_apply]
        apply sub_eq_zero.mpr
        by_cases hiK : 2 ^ K ≤ i.val
        · rw [XSet_digit_zero_ge hm00.1 i hiK]
          have h10_pow : 2 ^ (levelOf s r₁₀ w₁₀) ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by omega) h10_le
          rw [XSet_digit_zero_ge hm10.1 i (le_trans h10_pow hiK)]
        · have hl_lt : i.val - (2 ^ K - s) < s := by omega
          have hl_pos : i.val - (2 ^ K - s) ≠ 0 := by omega
          have h00_0 : digits (towerHeight s) (a₀ + c₀) i = 0 := by
            have htb := XSet_hasTopBlock hm00.1 ⟨i.val - (2 ^ K - s), hl_lt⟩
            have hidx : (⟨2 ^ K - s + (i.val - (2 ^ K - s)), by omega⟩ : Fin (ambientDim s)) = i :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at htb
            simpa [hl_pos] using htb
          have h10_0 : digits (towerHeight s) (a₁ + c₀) i = 0 := by
            rcases lt_or_eq_of_le h10_le with hlt | heq
            · exact XSet_digit_zero_of_lt_level hm10.1 hlt i (by change 2 ^ K - s ≤ i.val; omega)
            · rcases levelOf_inj heq with ⟨rfl, hw⟩
              obtain rfl : w₁₀ = wK := eq_of_heq hw
              have htb := XSet_hasTopBlock hm10.1 ⟨i.val - (2 ^ K - s), hl_lt⟩
              have hidx :
                  (⟨2 ^ K - s + (i.val - (2 ^ K - s)), by omega⟩ : Fin (ambientDim s)) = i :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at htb
              simpa [hl_pos] using htb
          rw [h00_0, h10_0]
      rw [map_sub, Pi.sub_apply] at hdig0
      exact sub_eq_zero.mp hdig0
    calc
      |x₀ - x₁| * |y₀ - y₁|
          < ((3 : ℝ) ^ (2 ^ K - s + 1) / (3 : ℝ) ^ (ambientDim s)) *
              (1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (2 ^ K))) := by
            exact mul_lt_mul'' hx_lt hy_lt (abs_nonneg _) (abs_nonneg _)
      _ = 1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := hprod_eq
  · -- Case 2: `c₀ ≠ c₁`.
    -- Show `r₁₀ = r₁₁` and `w₁₀ = w₁₁` via reserved positions `0, ..., rK`.
    have hr10_le : r₁₀.val ≤ rK.val := round_le_of_levelOf_le h10_le
    have hr11_le : r₁₁.val ≤ rK.val := round_le_of_levelOf_le h11_le
    have hres_agree : ∀ i : Fin (rK.val + 1),
        digits (towerHeight s) (a₁ + c₀) ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt rK.isLt⟩,
          resPos_lt_ambient s ⟨i.val, lt_of_lt_of_le i.isLt rK.isLt⟩⟩ =
        digits (towerHeight s) (a₁ + c₁) ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt rK.isLt⟩,
          resPos_lt_ambient s ⟨i.val, lt_of_lt_of_le i.isLt rK.isLt⟩⟩ := by
      intro i
      have hident : (a₁ + c₁) - (a₁ + c₀) = (a₀ + c₁) - (a₀ + c₀) := by ring
      have hdiff0 : digits (towerHeight s) ((a₀ + c₁) - (a₀ + c₀))
          ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt rK.isLt⟩,
            resPos_lt_ambient s ⟨i.val, lt_of_lt_of_le i.isLt rK.isLt⟩⟩ = 0 := by
        rw [map_sub, Pi.sub_apply, XSet_digit_resPos hm01.1 i, XSet_digit_resPos hm00.1 i]
        exact sub_self _
      rw [← hident, map_sub, Pi.sub_apply] at hdiff0
      exact (sub_eq_zero.mp hdiff0).symm
    have hr10_eq_r11 : r₁₀ = r₁₁ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let i : Fin (rK.val + 1) := ⟨r₁₁.val, Nat.lt_succ_of_le hr11_le⟩
        have h0 := hres_agree i
        have h10_z : digits (towerHeight s) (a₁ + c₀)
            ⟨resPos s ⟨r₁₁.val, r₁₁.isLt⟩, resPos_lt_ambient s r₁₁⟩ = 0 :=
          XSet_digit_zero_ge hm10.1 _ (two_pow_le_resPos_of_lt s r₁₁ hlt w₁₀)
        have h11_nz : digits (towerHeight s) (a₁ + c₁)
            ⟨resPos s ⟨r₁₁.val, r₁₁.isLt⟩, resPos_lt_ambient s r₁₁⟩ = w₁₁.1 (Fin.last r₁₁.val) :=
          XSet_digit_resPos hm11.1 (Fin.last r₁₁.val)
        exact w₁₁.2 (h11_nz.symm.trans (h0.symm.trans h10_z))
      · let i : Fin (rK.val + 1) := ⟨r₁₀.val, Nat.lt_succ_of_le hr10_le⟩
        have h0 := hres_agree i
        have h11_z : digits (towerHeight s) (a₁ + c₁)
            ⟨resPos s ⟨r₁₀.val, r₁₀.isLt⟩, resPos_lt_ambient s r₁₀⟩ = 0 :=
          XSet_digit_zero_ge hm11.1 _ (two_pow_le_resPos_of_lt s r₁₀ hgt w₁₁)
        have h10_nz : digits (towerHeight s) (a₁ + c₀)
            ⟨resPos s ⟨r₁₀.val, r₁₀.isLt⟩, resPos_lt_ambient s r₁₀⟩ = w₁₀.1 (Fin.last r₁₀.val) :=
          XSet_digit_resPos hm10.1 (Fin.last r₁₀.val)
        exact w₁₀.2 (h10_nz.symm.trans (h0.trans h11_z))
    subst hr10_eq_r11
    have hw10_eq_w11 : w₁₀ = w₁₁ := by
      ext i
      have h0 := hres_agree ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr10_le)⟩
      have h10_w := XSet_digit_resPos hm10.1 i
      have h11_w := XSet_digit_resPos hm11.1 i
      exact h10_w.symm.trans (h0.trans h11_w)
    subst hw10_eq_w11
    set J := levelOf s r₁₀ w₁₀
    have hJT : J ≤ towerHeight s := levelOf_le s r₁₀ w₁₀
    -- Alternating sum of the 4 residuals lies in `ker (projTo hJT)`.
    have h00_J : projTo hJT (b₀ + d₀ - a₀ * c₀) = 0 := by
      rw [projTo_trans h10_le hKT, hm00.2, map_zero]
    have h01_J : projTo hJT (b₀ + d₁ - a₀ * c₁) = 0 := by
      rw [projTo_trans h10_le hKT, hm01.2, map_zero]
    have halt : projTo hJT ((c₀ - c₁) * (a₁ - a₀)) = 0 := by
      have hid : (c₀ - c₁) * (a₁ - a₀) =
          (b₀ + d₀ - a₀ * c₀) - (b₀ + d₁ - a₀ * c₁) -
          (b₁ + d₀ - a₁ * c₀) + (b₁ + d₁ - a₁ * c₁) := by ring
      rw [hid, map_add, map_sub, map_sub, h00_J, h01_J, hm10.2, hm11.2]
      ring
    -- `c₀ - c₁ = (a₁ + c₀) - (a₁ + c₁)` lies in `range (embedTo hJT)` and is nonzero.
    have hc_mem : embedTo hJT (projTo hJT (c₀ - c₁)) = c₀ - c₁ := by
      apply eq_embedTo_of_digits_zero hJT
      intro i hi
      have hsub : c₀ - c₁ = (a₁ + c₀) - (a₁ + c₁) := by ring
      rw [hsub, map_sub, Pi.sub_apply, XSet_digit_zero_ge hm10.1 i hi,
        XSet_digit_zero_ge hm11.1 i hi]
      exact sub_self _
    have hu_ne : projTo hJT (c₀ - c₁) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc_mem
      exact hc (sub_eq_zero.mp hc_mem.symm)
    have ha_ker : projTo hJT (a₁ - a₀) = 0 := by
      rw [← hc_mem, projTo_embedTo_mul hJT] at halt
      exact (mul_eq_zero.mp halt).resolve_left hu_ne
    -- Prove `J = K`: if `J < K`, then `(r₁₀, w₁₀)` is a prefix of `(rK, wK)`, contradicting `XSet`.
    have hJK : J = K := by
      by_contra hne
      have hlt : J < K := lt_of_le_of_ne h10_le hne
      have hagreeJ : ∀ i : Fin (ambientDim s), i.val < 2 ^ J →
          digits (towerHeight s) (a₀ + c₀) i = digits (towerHeight s) (a₁ + c₀) i := by
        intro i hi
        have hsub : (a₁ + c₀) - (a₀ + c₀) = a₁ - a₀ := by ring
        have h0 := (projTo_eq_zero_iff hJT (a₁ - a₀)).mp ha_ker i hi
        rw [← hsub, map_sub, Pi.sub_apply] at h0
        exact (sub_eq_zero.mp h0).symm
      have hr_lt : r₁₀.val < rK.val := by
        rcases lt_or_eq_of_le hr10_le with hlt' | heq'
        · exact hlt'
        · exfalso
          have hr_eq : r₁₀ = rK := Fin.ext heq'
          subst hr_eq
          have hw_eq : w₁₀ = wK := by
            ext i
            have hltJ : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r₁₀.isLt⟩ < 2 ^ J := by
              have : resPos s ⟨i.val, lt_of_lt_of_le i.isLt r₁₀.isLt⟩ < 2 ^ J - s :=
                resPos_lt_topBlock s ⟨i.val, lt_of_lt_of_le i.isLt r₁₀.isLt⟩
                  (Nat.le_of_lt_succ i.isLt) w₁₀
              omega
            have ha := hagreeJ ⟨resPos s ⟨i.val, lt_of_lt_of_le i.isLt r₁₀.isLt⟩,
              resPos_lt_ambient s ⟨i.val, lt_of_lt_of_le i.isLt r₁₀.isLt⟩⟩ hltJ
            have h0 := XSet_digit_resPos hm00.1 i
            have h1 := XSet_digit_resPos hm10.1 i
            exact h1.symm.trans (ha.symm.trans h0)
          subst hw_eq
          exact hne rfl
      have hpref_w : ∀ k : Fin (r₁₀.val + 1),
          w₁₀.1 k = wK.1 ⟨k.val, by have := k.isLt; omega⟩ := by
        intro k
        have hltJ : resPos s ⟨k.val, lt_of_lt_of_le k.isLt r₁₀.isLt⟩ < 2 ^ J := by
          have : resPos s ⟨k.val, lt_of_lt_of_le k.isLt r₁₀.isLt⟩ < 2 ^ J - s :=
            resPos_lt_topBlock s ⟨k.val, lt_of_lt_of_le k.isLt r₁₀.isLt⟩
              (Nat.le_of_lt_succ k.isLt) w₁₀
          omega
        have ha := hagreeJ ⟨resPos s ⟨k.val, lt_of_lt_of_le k.isLt r₁₀.isLt⟩,
          resPos_lt_ambient s ⟨k.val, lt_of_lt_of_le k.isLt r₁₀.isLt⟩⟩ hltJ
        have h0 := XSet_digit_resPos hm00.1 ⟨k.val, by have := k.isLt; omega⟩
        have h1 := XSet_digit_resPos hm10.1 k
        exact h1.symm.trans (ha.symm.trans h0)
      have hi_nz : wK.1 (⟨r₁₀.val, hr_lt⟩ : Fin rK.val).castSucc ≠ 0 := by
        have := hpref_w (Fin.last r₁₀.val)
        simpa [Fin.castSucc, Fin.last] using this ▸ w₁₀.2
      have hpw_eq : prefixWord wK ⟨r₁₀.val, hr_lt⟩ hi_nz = w₁₀ := by
        ext k
        exact (hpref_w k).symm
      have hnot_tb := XSet_not_prefix_topBlock hm00.1 ⟨r₁₀.val, hr_lt⟩ hi_nz
      have htb10 := XSet_hasTopBlock hm10.1
      have h2J_big : 2 * s + 2 < 2 ^ J := two_pow_levelOf_gt_two_mul_s s r₁₀ w₁₀
      have htb00 : hasTopBlock s J hJT (by omega) (a₀ + c₀) := by
        intro l
        have hltJ : 2 ^ J - s + l.val < 2 ^ J := by have := l.isLt; omega
        have hN : ambientDim s = 2 ^ towerHeight s := rfl
        rw [hagreeJ ⟨2 ^ J - s + l.val, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hJT; omega⟩ hltJ]
        exact htb10 l
      apply hnot_tb
      intro l
      have hlvl :
          levelOf s ⟨r₁₀.val, lt_trans hr_lt rK.isLt⟩ (prefixWord wK ⟨r₁₀.val, hr_lt⟩ hi_nz) =
            J := by
        change levelOf s r₁₀ (prefixWord wK ⟨r₁₀.val, hr_lt⟩ hi_nz) = levelOf s r₁₀ w₁₀
        rw [hpw_eq]
      have h0 := htb00 l
      have hN : ambientDim s = 2 ^ towerHeight s := rfl
      have hidx : (⟨2 ^ levelOf s ⟨r₁₀.val, lt_trans hr_lt rK.isLt⟩
            (prefixWord wK ⟨r₁₀.val, hr_lt⟩ hi_nz) - s + l.val,
          by
            have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2)
              (levelOf_le s ⟨r₁₀.val, lt_trans hr_lt rK.isLt⟩
                (prefixWord wK ⟨r₁₀.val, hr_lt⟩ hi_nz))
            have h2 := two_pow_levelOf_gt_two_mul_s s ⟨r₁₀.val, lt_trans hr_lt rK.isLt⟩
              (prefixWord wK ⟨r₁₀.val, hr_lt⟩ hi_nz)
            have := l.isLt
            omega⟩ : Fin (ambientDim s)) =
          ⟨2 ^ J - s + l.val, by
            have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hJT
            have := l.isLt
            omega⟩ := Fin.ext (by dsimp; rw [hlvl])
      rw [hidx]
      exact h0
    -- Now `J = K`, so `(r₁₀, w₁₀) = (rK, wK)` and `a₀ = a₁`!
    rcases levelOf_inj hJK with ⟨rfl, hw⟩
    obtain rfl : w₁₀ = wK := eq_of_heq hw
    have ha_mem : embedTo hKT (projTo hKT (a₁ - a₀)) = a₁ - a₀ := by
      apply eq_embedTo_of_digits_zero hKT
      intro i hi
      have hsub : a₁ - a₀ = (a₁ + c₀) - (a₀ + c₀) := by ring
      rw [hsub, map_sub, Pi.sub_apply, XSet_digit_zero_ge hm10.1 i hi,
        XSet_digit_zero_ge hm00.1 i hi]
      exact sub_self _
    have ha_eq : a₀ = a₁ := by
      rw [ha_ker, map_zero] at ha_mem
      exact (sub_eq_zero.mp ha_mem.symm).symm
    have hb_ker : projTo hKT (b₀ - b₁) = 0 := by
      have hsub : b₀ - b₁ = (b₀ + d₀ - a₀ * c₀) - (b₁ + d₀ - a₁ * c₀) := by rw [ha_eq]; ring
      rw [hsub, map_sub, hm00.2, hm10.2, sub_self]
    have hx_lt : |x₀ - x₁| < 1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (2 ^ K)) := by
      rw [ha_eq] at hx₀
      apply dist_lt_of_second_agree h2K_le hx₀ hx₁
      intro i hi
      have h0 := (projTo_eq_zero_iff hKT (b₀ - b₁)).mp hb_ker i hi
      rw [map_sub, Pi.sub_apply] at h0
      exact sub_eq_zero.mp h0
    have hy_lt : |y₀ - y₁| < (3 : ℝ) ^ (2 ^ K - s + 1) / (3 : ℝ) ^ (ambientDim s) := by
      apply dist_lt_of_first_agree (by omega) hy₀ hy₁
      intro i hi
      have hsub : c₀ - c₁ = (a₀ + c₀) - (a₀ + c₁) := by ring
      have hdig0 : digits (towerHeight s) (c₀ - c₁) i = 0 := by
        rw [hsub, map_sub, Pi.sub_apply]
        apply sub_eq_zero.mpr
        by_cases hiK : 2 ^ K ≤ i.val
        · rw [XSet_digit_zero_ge hm00.1 i hiK, XSet_digit_zero_ge hm01.1 i hiK]
        · have hl_lt : i.val - (2 ^ K - s) < s := by omega
          have hidx : (⟨2 ^ K - s + (i.val - (2 ^ K - s)), by omega⟩ : Fin (ambientDim s)) = i :=
            Fin.ext (by dsimp; omega)
          have h00 := XSet_hasTopBlock hm00.1 ⟨i.val - (2 ^ K - s), hl_lt⟩
          have h01 := XSet_hasTopBlock hm01.1 ⟨i.val - (2 ^ K - s), hl_lt⟩
          rw [hidx] at h00 h01
          rw [h00, h01]
      rw [map_sub, Pi.sub_apply] at hdig0
      exact sub_eq_zero.mp hdig0
    calc
      |x₀ - x₁| * |y₀ - y₁|
          < (1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (2 ^ K))) *
              ((3 : ℝ) ^ (2 ^ K - s + 1) / (3 : ℝ) ^ (ambientDim s)) := by
            exact mul_lt_mul'' hx_lt hy_lt (abs_nonneg _) (abs_nonneg _)
      _ = ((3 : ℝ) ^ (2 ^ K - s + 1) / (3 : ℝ) ^ (ambientDim s)) *
            (1 / ((3 : ℝ) ^ (ambientDim s) * (3 : ℝ) ^ (2 ^ K))) := by ring
      _ = 1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := hprod_eq

/-- Core rectangle bound assuming `(0, 0)` achieves the maximum level among the four corners. -/
private lemma rect_bound_of_max {s : ℕ} (hs : 1 ≤ s)
    {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : FT (towerHeight s)}
    {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : x₀ ∈ cellInterval s (a₀, b₀)) (hx₁ : x₁ ∈ cellInterval s (a₁, b₁))
    (hy₀ : y₀ ∈ cellInterval s (c₀, d₀)) (hy₁ : y₁ ∈ cellInterval s (c₁, d₁))
    {r₀₀ r₀₁ r₁₀ r₁₁ : Fin (numRounds s)}
    {w₀₀ : Word r₀₀.val} {w₀₁ : Word r₀₁.val} {w₁₀ : Word r₁₀.val} {w₁₁ : Word r₁₁.val}
    (h01_le : levelOf s r₀₁ w₀₁ ≤ levelOf s r₀₀ w₀₀)
    (h10_le : levelOf s r₁₀ w₁₀ ≤ levelOf s r₀₀ w₀₀)
    (h11_le : levelOf s r₁₁ w₁₁ ≤ levelOf s r₀₀ w₀₀)
    (hm00 : a₀ + c₀ ∈ XSet s r₀₀ w₀₀ ∧ projTo (levelOf_le s r₀₀ w₀₀) (b₀ + d₀ - a₀ * c₀) = 0)
    (hm01 : a₀ + c₁ ∈ XSet s r₀₁ w₀₁ ∧ projTo (levelOf_le s r₀₁ w₀₁) (b₀ + d₁ - a₀ * c₁) = 0)
    (hm10 : a₁ + c₀ ∈ XSet s r₁₀ w₁₀ ∧ projTo (levelOf_le s r₁₀ w₁₀) (b₁ + d₀ - a₁ * c₀) = 0)
    (hm11 : a₁ + c₁ ∈ XSet s r₁₁ w₁₁ ∧ projTo (levelOf_le s r₁₁ w₁₁) (b₁ + d₁ - a₁ * c₁) = 0) :
    |x₀ - x₁| * |y₀ - y₁| < 1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := by
  -- Use `x₀₀ + x₁₁ = x₀₁ + x₁₀` in characteristic 3 at position `2^K - s`.
  set K := levelOf s r₀₀ w₀₀
  have h2K_le : 2 ^ K ≤ ambientDim s := Nat.pow_le_pow_right (by omega) (levelOf_le s r₀₀ w₀₀)
  have h2K_big : 2 * s + 2 < 2 ^ K := two_pow_levelOf_gt_two_mul_s s r₀₀ w₀₀
  let idx : Fin (ambientDim s) := ⟨2 ^ K - s, by omega⟩
  have h00_1 : digits (towerHeight s) (a₀ + c₀) idx = 1 := XSet_digit_top_first hs hm00.1
  have h01_or_10 : levelOf s r₀₁ w₀₁ = K ∨ levelOf s r₁₀ w₁₀ = K := by
    by_contra hneither
    push Not at hneither
    have h01_0 : digits (towerHeight s) (a₀ + c₁) idx = 0 :=
      XSet_digit_zero_of_lt_level hm01.1 (lt_of_le_of_ne h01_le hneither.1) idx (le_refl _)
    have h10_0 : digits (towerHeight s) (a₁ + c₀) idx = 0 :=
      XSet_digit_zero_of_lt_level hm10.1 (lt_of_le_of_ne h10_le hneither.2) idx (le_refl _)
    have h11_01 : digits (towerHeight s) (a₁ + c₁) idx = 0 ∨
        digits (towerHeight s) (a₁ + c₁) idx = 1 := by
      rcases lt_or_eq_of_le h11_le with hlt | heq
      · exact Or.inl (XSet_digit_zero_of_lt_level hm11.1 hlt idx (le_refl _))
      · rcases levelOf_inj heq with ⟨rfl, hw⟩
        obtain rfl : w₁₁ = w₀₀ := eq_of_heq hw
        exact Or.inr (XSet_digit_top_first hs hm11.1)
    have hident : (a₀ + c₀) + (a₁ + c₁) = (a₀ + c₁) + (a₁ + c₀) := by ring
    have hdig : digits (towerHeight s) (a₀ + c₀) idx + digits (towerHeight s) (a₁ + c₁) idx =
        digits (towerHeight s) (a₀ + c₁) idx + digits (towerHeight s) (a₁ + c₀) idx := by
      calc
        digits (towerHeight s) (a₀ + c₀) idx + digits (towerHeight s) (a₁ + c₁) idx
            = digits (towerHeight s) ((a₀ + c₀) + (a₁ + c₁)) idx :=
              (congrFun (map_add (digits (towerHeight s)) (a₀ + c₀) (a₁ + c₁)) idx).symm
        _ = digits (towerHeight s) ((a₀ + c₁) + (a₁ + c₀)) idx := by rw [hident]
        _ = digits (towerHeight s) (a₀ + c₁) idx + digits (towerHeight s) (a₁ + c₀) idx :=
              congrFun (map_add (digits (towerHeight s)) (a₀ + c₁) (a₁ + c₀)) idx
    rw [h00_1, h01_0, h10_0, add_zero] at hdig
    rcases h11_01 with h0 | h1
    · rw [h0] at hdig; exact (by decide : (1 : ZMod 3) + 0 ≠ 0) hdig
    · rw [h1] at hdig; exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hdig
  rcases h01_or_10 with heq01 | heq10
  · rcases levelOf_inj heq01 with ⟨rfl, hw⟩
    obtain rfl : w₀₁ = w₀₀ := eq_of_heq hw
    exact rect_bound_of_max_and_row hs hx₀ hx₁ hy₀ hy₁ h10_le h11_le hm00 hm01 hm10 hm11
  · rcases levelOf_inj heq10 with ⟨rfl, hw⟩
    obtain rfl : w₁₀ = w₀₀ := eq_of_heq hw
    have hsym : ∀ (a b c d : FT (towerHeight s)) (r : Fin (numRounds s)) (w : Word r.val),
        (a + c ∈ XSet s r w ∧ projTo (levelOf_le s r w) (b + d - a * c) = 0) →
        (c + a ∈ XSet s r w ∧ projTo (levelOf_le s r w) (d + b - c * a) = 0) := by
      intro a b c d r w ⟨h1, h2⟩
      exact ⟨by rwa [add_comm], by convert h2 using 2; ring⟩
    have h := rect_bound_of_max_and_row hs hy₀ hy₁ hx₀ hx₁ h01_le h11_le
      (hsym _ _ _ _ _ _ hm00) (hsym _ _ _ _ _ _ hm10)
      (hsym _ _ _ _ _ _ hm01) (hsym _ _ _ _ _ _ hm11)
    rwa [mul_comm] at h

private lemma counterexampleSet_rect_lt (s : ℕ) (hs : 1 ≤ s)
    {x₁ x₂ y₁ y₂ : ℝ}
    (hrect : {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ counterexampleSet s) :
    |x₁ - x₂| * |y₁ - y₂| < 1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := by
  have h11 : (x₁, y₁) ∈ counterexampleSet s := hrect (by simp)
  have h21 : (x₂, y₁) ∈ counterexampleSet s := hrect (by simp)
  have h22 : (x₂, y₂) ∈ counterexampleSet s := hrect (by simp)
  have h12 : (x₁, y₂) ∈ counterexampleSet s := hrect (by simp)
  have unpack : ∀ {x y : ℝ}, (x, y) ∈ counterexampleSet s →
      ∃ p q, isMarked s p q ∧ x ∈ cellInterval s p ∧ y ∈ cellInterval s q := by
    intro x y hxy
    simp only [counterexampleSet, mem_iUnion, markedFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_prod] at hxy
    rcases hxy with ⟨⟨p, q⟩, hm, hx, hy⟩
    exact ⟨p, q, hm, hx, hy⟩
  rcases unpack h11 with ⟨p₁, q₁, hm11, hx₁, hy₁⟩
  rcases unpack h21 with ⟨p₂, q₁', hm21, hx₂, hy₁'⟩
  rcases unpack h22 with ⟨p₂', q₂, hm22, hx₂', hy₂⟩
  rcases unpack h12 with ⟨p₁', q₂', hm12, hx₁', hy₂'⟩
  have hq₁ : q₁' = q₁ := by
    by_contra hne; exact Set.disjoint_left.mp (cellInterval_disjoint hne) hy₁' hy₁
  have hp₂ : p₂' = p₂ := by
    by_contra hne; exact Set.disjoint_left.mp (cellInterval_disjoint hne) hx₂' hx₂
  have hp₁ : p₁' = p₁ := by
    by_contra hne; exact Set.disjoint_left.mp (cellInterval_disjoint hne) hx₁' hx₁
  have hq₂ : q₂' = q₂ := by
    by_contra hne; exact Set.disjoint_left.mp (cellInterval_disjoint hne) hy₂' hy₂
  subst q₁' p₂' p₁' q₂'
  rcases p₁ with ⟨a₀, b₀⟩
  rcases p₂ with ⟨a₁, b₁⟩
  rcases q₁ with ⟨c₀, d₀⟩
  rcases q₂ with ⟨c₁, d₁⟩
  rcases hm11 with ⟨r₀₀, w₀₀, hm00⟩
  rcases hm12 with ⟨r₀₁, w₀₁, hm01⟩
  rcases hm21 with ⟨r₁₀, w₁₀, hm10⟩
  rcases hm22 with ⟨r₁₁, w₁₁, hm11⟩
  set L00 := levelOf s r₀₀ w₀₀
  set L01 := levelOf s r₀₁ w₀₁
  set L10 := levelOf s r₁₀ w₁₀
  set L11 := levelOf s r₁₁ w₁₁
  rcases le_total L00 L01 with h00_01 | h01_00 <;>
    rcases le_total L10 L11 with h10_11 | h11_10
  · rcases le_total L01 L11 with h01_11 | h11_01
    · have h := rect_bound_of_max hs hx₂ hx₁ hy₂ hy₁
        h10_11 h01_11 (le_trans h00_01 h01_11) hm11 hm10 hm01 hm00
      simpa [abs_sub_comm] using h
    · have h := rect_bound_of_max hs hx₁ hx₂ hy₂ hy₁
        h00_01 h11_01 (le_trans h10_11 h11_01) hm01 hm00 hm11 hm10
      simpa [abs_sub_comm] using h
  · rcases le_total L01 L10 with h01_10 | h10_01
    · have h := rect_bound_of_max hs hx₂ hx₁ hy₁ hy₂
        h11_10 (le_trans h00_01 h01_10) h01_10 hm10 hm11 hm00 hm01
      simpa [abs_sub_comm] using h
    · have h := rect_bound_of_max hs hx₁ hx₂ hy₂ hy₁
        h00_01 (le_trans h11_10 h10_01) h10_01 hm01 hm00 hm11 hm10
      simpa [abs_sub_comm] using h
  · rcases le_total L00 L11 with h00_11 | h11_00
    · have h := rect_bound_of_max hs hx₂ hx₁ hy₂ hy₁
        h10_11 (le_trans h01_00 h00_11) h00_11 hm11 hm10 hm01 hm00
      simpa [abs_sub_comm] using h
    · exact rect_bound_of_max hs hx₁ hx₂ hy₁ hy₂
        h01_00 (le_trans h10_11 h11_00) h11_00 hm00 hm01 hm10 hm11
  · rcases le_total L00 L10 with h00_10 | h10_00
    · have h := rect_bound_of_max hs hx₂ hx₁ hy₁ hy₂
        h11_10 h00_10 (le_trans h01_00 h00_10) hm10 hm11 hm00 hm01
      simpa [abs_sub_comm] using h
    · exact rect_bound_of_max hs hx₁ hx₂ hy₁ hy₂
        h01_00 h10_00 (le_trans h11_10 h10_00) hm00 hm01 hm10 hm11

/--
Suppose that $A$ is an open subset of $[0, 1]^2$ with measure $\alpha$. Are there four points in
$A$ determining an axis-parallel rectangle with area $\ge c \alpha^2$?

The answer is no, disproved by Vjekoslav Kovač [Ko26]
(https://hexagonmath.org/2611.01444v1).
-/
theorem green_85_proof :
  ¬ (∃ c > 0, ∀ A : Set (ℝ × ℝ),
    IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
    A.Nonempty →
    let α := (volume A).toReal
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      c * α ^ 2 ≤ |x₁ - x₂| * |y₁ - y₂|) := by
  rintro ⟨c, hc, hmain⟩
  -- Pick `s ≥ 1` large enough that `9 / (4 * 3 ^ (s - 1)) ≤ c`.
  obtain ⟨k, hk⟩ := exists_nat_gt (9 / (4 * c))
  have hk_pow : (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have : k ≤ 3 ^ k := le_of_lt (Nat.lt_pow_self (by omega : 1 < 3))
    exact_mod_cast this
  let s := k + 1
  have hs : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le k)
  have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hcs : 9 / (4 * (3 : ℝ) ^ (s - 1)) ≤ c := by
    have h1 : 9 / (4 * c) < (3 : ℝ) ^ k := lt_of_lt_of_le hk hk_pow
    have h4c : 0 < 4 * c := by linarith
    have hmul : 9 < (3 : ℝ) ^ k * (4 * c) := (div_lt_iff₀ h4c).mp h1
    have h43k : 0 < 4 * (3 : ℝ) ^ k := by positivity
    rw [show s - 1 = k from Nat.add_sub_cancel k 1, div_le_iff₀ h43k]
    linarith
  obtain ⟨x₁, x₂, y₁, y₂, hrect, harea⟩ :=
    hmain (counterexampleSet s) (counterexampleSet_isOpen s)
      (counterexampleSet_subset s) (counterexampleSet_nonempty s hs)
  have hvol := volume_counterexampleSet_ge s hs
  have hrect_lt := counterexampleSet_rect_lt s hs hrect
  have hα2 :
      4 / (9 * ((3 : ℝ) ^ (ambientDim s)) ^ 2) ≤ (volume (counterexampleSet s)).toReal ^ 2 := by
    have hsq := sq_le_sq'
      (by linarith [show (0 : ℝ) ≤ 2 / (3 * (3 : ℝ) ^ (ambientDim s)) by positivity])
      hvol
    have hcalc : (2 / (3 * (3 : ℝ) ^ (ambientDim s))) ^ 2 =
        4 / (9 * ((3 : ℝ) ^ (ambientDim s)) ^ 2) := by ring
    rwa [hcalc] at hsq
  have hlb : 1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2) ≤
      c * (volume (counterexampleSet s)).toReal ^ 2 := by
    calc
      1 / ((3 : ℝ) ^ (s - 1) * ((3 : ℝ) ^ (ambientDim s)) ^ 2)
          = (9 / (4 * (3 : ℝ) ^ (s - 1))) * (4 / (9 * ((3 : ℝ) ^ (ambientDim s)) ^ 2)) := by
            have h1 : (3 : ℝ) ^ (s - 1) ≠ 0 := by positivity
            have h2 : ((3 : ℝ) ^ (ambientDim s)) ^ 2 ≠ 0 := by positivity
            field_simp [h1, h2]
      _ ≤ c * (volume (counterexampleSet s)).toReal ^ 2 := by
            exact mul_le_mul hcs hα2 (by positivity) (le_of_lt hc)
  linarith

end Green85
