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

public import Erdos944.Defs
public import Erdos944.Ws42Common

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! # WS42 Part A: k = 4 Cyclic Graph Construction Criterion -/

@[expose] public section


namespace WS42K4Graph

open SimpleGraph WS42Common

/-! ## Section 1: Cyclic Graph Definition -/

/-- A forward chord edge of type `i` inside a `q`-step gap starting at `x`. -/
def isChord {r : ℕ} (D : CyclicData r) (u v : ZMod D.n) : Prop :=
  ∃ (i : Fin (3 * D.t + 1)) (x : ZMod D.n) (j ℓ : Fin (3 * D.t + 2)),
    x.val % (3 * D.t + 1) = i.val ∧
    4 ≤ ℓ.val ∧ ℓ.val % 3 = 1 ∧ j.val + ℓ.val ≤ 3 * D.t + 1 ∧
    u = x + (j.val : ZMod D.n) * (D.a i : ZMod D.n) ∧
    v = x + ((j.val + ℓ.val : ℕ) : ZMod D.n) * (D.a i : ZMod D.n)

instance instDecidableIsChord {r : ℕ} (D : CyclicData r) (u v : ZMod D.n) :
    Decidable (isChord D u v) := by
  haveI : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  unfold isChord
  infer_instance

/-- Adjacency relation for the cyclic `(4, r)`-graph built from `D`. -/
def cyclicAdj {r : ℕ} (D : CyclicData r) (u v : ZMod D.n) : Prop :=
  (v - u) ∈ D.S ∨ isChord D u v ∨ isChord D v u

instance instDecidableCyclicAdj {r : ℕ} (D : CyclicData r) :
    DecidableRel (cyclicAdj D) := fun u v => by
  unfold cyclicAdj
  infer_instance

lemma isChord_ne {r : ℕ} (D : CyclicData r) {u v : ZMod D.n}
    (h : isChord D u v) : u ≠ v := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  rcases h with ⟨i, x, j, ℓ, _, hℓ4, _, _, hu, hv⟩
  intro heq
  have hdiff : v - u = (ℓ.val : ZMod D.n) * (D.a i : ZMod D.n) := by
    rw [hu, hv, Nat.cast_add]; ring
  rw [heq, sub_self] at hdiff
  have hmul : (ℓ.val : ZMod D.n) = 0 := by
    have h0 := congrArg (· * (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)) hdiff.symm
    rw [mul_assoc, Units.mul_inv, mul_one, zero_mul] at h0
    exact h0
  have hval : (ℓ.val : ZMod D.n).val = 0 := by rw [hmul]; simp
  have hlt : ℓ.val < D.n := lt_of_le_of_lt (by omega : ℓ.val ≤ 3 * D.t + 1) D.hq_lt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  omega

/-- The simple graph `G` on `ZMod D.n` defined by `D`. -/
def cyclicGraph {r : ℕ} (D : CyclicData r) : SimpleGraph (ZMod D.n) where
  Adj := cyclicAdj D
  symm := ⟨fun u v h => by
    rcases h with hS | hC | hC
    · left
      have heq : u - v = -(v - u) := by ring
      rw [heq]
      exact D.S_symm _ hS
    · exact Or.inr (Or.inr hC)
    · exact Or.inr (Or.inl hC)⟩
  loopless := ⟨fun u h => by
    rcases h with hS | hC | hC
    · rw [sub_self] at hS
      exact D.S_no_zero hS
    · exact isChord_ne D hC rfl
    · exact isChord_ne D hC rfl⟩

instance instDecidableRelCyclicGraph {r : ℕ} (D : CyclicData r) :
    DecidableRel (cyclicGraph D).Adj :=
  instDecidableCyclicAdj D

/-! ## Section 2: Punctured 3-Colorings -/

/-- Punctured 3-coloring associated to deleting vertex `v`. -/
def puncturedColor {r : ℕ} (D : CyclicData r) (v : ZMod D.n) (u : ZMod D.n) : Fin 3 :=
  let i : Fin (3 * D.t + 1) := ⟨v.val % (3 * D.t + 1), Nat.mod_lt _ (by omega)⟩
  ⟨((((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)).val % 3, Nat.mod_lt _ (by omega)⟩

private lemma mod_eq_sub_of_ge {a b : ℕ} (hge : b ≤ a) (hlt : a < b + b) :
    a % b = a - b := by
  have heq : a = (a - b) + b := by omega
  conv_lhs => rw [heq]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod3_ne_of_add_mod_n {n y d : ℕ} (hn3 : n % 3 = 1)
    (hy : y < n) (hd : d < n) (hd3 : d % 3 = 2) :
    y % 3 ≠ ((y + d) % n) % 3 := by
  by_cases hlt : y + d < n
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hmod : (y + d) % n = y + d - n := mod_eq_sub_of_ge (by omega) (by omega)
    rw [hmod]
    omega

private lemma val_castHom_eq_mod {n q : ℕ} [NeZero n] [NeZero q] (hdvd : q ∣ n) (z : ZMod n) :
    (ZMod.castHom hdvd (ZMod q) z).val = z.val % q := by
  have h1 : ZMod.castHom hdvd (ZMod q) z = (z.val : ZMod q) := by
    calc
      ZMod.castHom hdvd (ZMod q) z = ZMod.castHom hdvd (ZMod q) (z.val : ZMod n) := by
        rw [ZMod.natCast_zmod_val]
      _ = (z.val : ZMod q) := by simp
  rw [h1, ZMod.val_natCast]

private lemma puncturedColor_chord {r : ℕ} (D : CyclicData r) (v u w : ZMod D.n)
    (_hu : u ≠ v) (hw : w ≠ v) (hC : isChord D u w) :
    puncturedColor D v u ≠ puncturedColor D v w := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  let q : ℕ := 3 * D.t + 1
  have : NeZero q := ⟨by omega⟩
  let iv : Fin q := ⟨v.val % q, Nat.mod_lt _ (by omega)⟩
  rcases hC with ⟨i, x, j, ℓ, hxmod, hℓ4, hℓ3, hjℓ, hu_eq, hw_eq⟩
  intro hcol
  have hval_eq :
      ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)).val % 3 =
      ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v)).val % 3 := by
    simpa [puncturedColor, iv, q] using congrArg Fin.val hcol
  by_cases hi : i = iv
  · subst hi
    let φ : ZMod D.n →+* ZMod q := ZMod.castHom D.hq_dvd (ZMod q)
    have hφx : φ x = φ v := by
      apply ZMod.val_injective q
      rw [val_castHom_eq_mod D.hq_dvd x, val_castHom_eq_mod D.hq_dvd v]
      exact hxmod
    have hφxv : φ (x - v) = 0 := by rw [map_sub, hφx, sub_self]
    set yx : ℕ := ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v)).val with hyx_def
    have hyx_mod : yx % q = 0 := by
      rw [hyx_def, ← val_castHom_eq_mod D.hq_dvd]
      change (φ ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v))).val = 0
      rw [map_mul, hφxv, mul_zero, ZMod.val_zero]
    have hyx_lt : yx < D.n := ZMod.val_lt _
    have hyx_dvd : q ∣ yx := Nat.dvd_of_mod_eq_zero hyx_mod
    have hyx_add_le : yx + q ≤ D.n := by
      rcases hyx_dvd with ⟨a, ha⟩
      rcases D.hq_dvd with ⟨b, hb⟩
      have hb' : D.n = q * b := hb
      have hab : a < b := by nlinarith
      have hmul : q * (a + 1) ≤ q * b := Nat.mul_le_mul_left q hab
      linarith
    have hinv_l : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (D.a iv : ZMod D.n) = 1 :=
      Units.inv_mul (D.a iv)
    have hu_norm : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v) =
        ((yx + j.val : ℕ) : ZMod D.n) := by
      rw [hu_eq, Nat.cast_add, hyx_def, ZMod.natCast_zmod_val]
      calc
        (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) *
            (x + (j.val : ZMod D.n) * (D.a iv : ZMod D.n) - v)
            = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) +
              (j.val : ZMod D.n) *
              ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (D.a iv : ZMod D.n)) := by ring
        _ = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) + (j.val : ZMod D.n) := by
              rw [hinv_l, mul_one]
    have hw_norm : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v) =
        ((yx + j.val + ℓ.val : ℕ) : ZMod D.n) := by
      rw [hw_eq, hyx_def]
      push_cast
      rw [ZMod.natCast_zmod_val]
      calc
        (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) *
            (x + ((j.val : ZMod D.n) + (ℓ.val : ZMod D.n)) * (D.a iv : ZMod D.n) - v)
            = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) +
              ((j.val : ZMod D.n) + (ℓ.val : ZMod D.n)) *
              ((((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (D.a iv : ZMod D.n)) := by ring
        _ = (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (x - v) +
              (j.val : ZMod D.n) + (ℓ.val : ZMod D.n) := by
              rw [hinv_l, mul_one]; ring
    have hlt_u : yx + j.val < D.n := by omega
    have hlt_w : yx + j.val + ℓ.val < D.n := by
      by_contra hge
      have heq_n : yx + j.val + ℓ.val = D.n := by omega
      have hw0 : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v) = 0 := by
        rw [hw_norm, heq_n, ZMod.natCast_self]
      have hwv0 : w - v = 0 := by
        have h1 := congrArg ((D.a iv : ZMod D.n) * ·) hw0
        simpa [← mul_assoc, Units.mul_inv] using h1
      exact hw (sub_eq_zero.mp hwv0)
    rw [hu_norm, hw_norm, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hlt_w] at hval_eq
    omega
  · set yu : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)
    set d : ZMod D.n := (ℓ.val : ZMod D.n) * (D.a i : ZMod D.n) *
      (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)
    have hw_eq' : (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v) = yu + d := by
      simp only [yu, d, hu_eq, hw_eq, Nat.cast_add]
      ring
    have hd3 : d.val % 3 = 2 :=
      D.cond_ii i iv hi ℓ.val hℓ4 (by omega) hℓ3
    have hneq := mod3_ne_of_add_mod_n D.hn_mod3 (ZMod.val_lt yu) (ZMod.val_lt d) hd3
    rw [hw_eq', ZMod.val_add] at hval_eq
    exact hneq hval_eq

/-- Every punctured graph `G - v` is properly 3-colored by `puncturedColor D v`. -/
lemma puncturedColor_valid {r : ℕ} (D : CyclicData r) (v : ZMod D.n) :
    ∀ u w : ZMod D.n, u ≠ v → w ≠ v → (cyclicGraph D).Adj u w →
      puncturedColor D v u ≠ puncturedColor D v w := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  intro u w hu hw hadj
  rcases hadj with hS | hC | hC
  · let q : ℕ := 3 * D.t + 1
    let iv : Fin q := ⟨v.val % q, Nat.mod_lt _ (by omega)⟩
    set yu : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (u - v)
    set yw : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - v)
    set d : ZMod D.n := (((D.a iv)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) * (w - u)
    have hyw : yw = yu + d := by simp only [yu, yw, d]; ring
    have hyu_ne0 : yu ≠ 0 := by
      intro h0
      have h1 := congrArg ((D.a iv : ZMod D.n) * ·) h0
      have huv0 : u - v = 0 := by simpa [yu, ← mul_assoc, Units.mul_inv] using h1
      exact hu (sub_eq_zero.mp huv0)
    have hyw_ne0 : yw ≠ 0 := by
      intro h0
      have h1 := congrArg ((D.a iv : ZMod D.n) * ·) h0
      have hwv0 : w - v = 0 := by simpa [yw, ← mul_assoc, Units.mul_inv] using h1
      exact hw (sub_eq_zero.mp hwv0)
    have hyu_pos : 0 < yu.val := Nat.pos_of_ne_zero (fun h => hyu_ne0 ((ZMod.val_eq_zero yu).mp h))
    have hyw_pos : 0 < yw.val := Nat.pos_of_ne_zero (fun h => hyw_ne0 ((ZMod.val_eq_zero yw).mp h))
    have hyu_lt : yu.val < D.n := ZMod.val_lt yu
    have hci := D.cond_i iv (w - u) hS
    intro hcol
    have hval_eq : yu.val % 3 = yw.val % 3 := by
      simpa [puncturedColor, iv, q, yu, yw] using congrArg Fin.val hcol
    rw [hyw, ZMod.val_add] at hval_eq hyw_pos
    rcases hci with hd1 | hdn1 | ⟨_, hdlt, hd3⟩
    · change d.val = 1 at hd1
      rw [hd1] at hval_eq hyw_pos
      by_cases hlt : yu.val + 1 < D.n
      · rw [Nat.mod_eq_of_lt hlt] at hval_eq; omega
      · have heq : yu.val + 1 = D.n := by omega
        rw [heq, Nat.mod_self] at hyw_pos; omega
    · change d.val = D.n - 1 at hdn1
      rw [hdn1] at hval_eq hyw_pos
      by_cases h1 : yu.val = 1
      · have heq : yu.val + (D.n - 1) = D.n := by omega
        rw [heq, Nat.mod_self] at hyw_pos; omega
      · have hmod : (yu.val + (D.n - 1)) % D.n = yu.val - 1 := by
          rw [mod_eq_sub_of_ge (by omega) (by omega)]
          omega
        rw [hmod] at hval_eq; omega
    · exact mod3_ne_of_add_mod_n D.hn_mod3 hyu_lt hdlt hd3 hval_eq
  · exact puncturedColor_chord D v u w hu hw hC
  · exact (puncturedColor_chord D v w u hw hu hC).symm

/-! ## Section 3: Pure-ℤ Height Character and Deficit Bound -/

/-- Canonical half-set `J = {s ∈ S : 0 < s < n / 2}` of direction pairs. -/
def Jset {r : ℕ} (D : CyclicData r) : Finset (ZMod D.n) :=
  D.S.filter (fun s => 0 < s.val ∧ 2 * s.val < D.n)

/-- Canonical representative in `Jset D` for any `s ∈ D.S`. -/
def jRep {r : ℕ} (D : CyclicData r) (s : ZMod D.n) : ZMod D.n :=
  if 2 * s.val < D.n then s else -s

private lemma jRep_mem_Jset {r : ℕ} (D : CyclicData r) {s : ZMod D.n} (hs : s ∈ D.S) :
    jRep D s ∈ Jset D := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  have hs0 : s ≠ 0 := fun h => D.S_no_zero (h ▸ hs)
  have : NeZero s := ⟨hs0⟩
  have hs_pos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs0 ((ZMod.val_eq_zero s).mp h))
  have hs_lt : s.val < D.n := ZMod.val_lt s
  have h2ne : 2 * s.val ≠ D.n := by
    intro h2
    have hadd : (s + s).val = 0 := by
      rw [ZMod.val_add, show s.val + s.val = D.n by omega, Nat.mod_self]
    exact D.S_no_inv s hs ((ZMod.val_eq_zero (s + s)).mp hadd)
  unfold jRep Jset
  rw [Finset.mem_filter]
  split_ifs with hlt
  · exact ⟨hs, hs_pos, hlt⟩
  · have hneg_val : (-s).val = D.n - s.val := ZMod.val_neg_of_ne_zero s
    refine ⟨D.S_symm s hs, ?_, ?_⟩ <;> omega

private lemma jRep_eq_iff {r : ℕ} (D : CyclicData r) {s1 s2 : ZMod D.n} :
    jRep D s1 = jRep D s2 → s1 = s2 ∨ s1 = -s2 := by
  unfold jRep
  split_ifs with h1 h2 h2 <;> intro h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by rw [← neg_neg s1, h])
  · exact Or.inl (neg_inj.mp h)

/-- Vertices `v` whose `s`-edge `(v, v + s)` is monochromatic under `c`. -/
def badDirSet {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (s : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun v => c v = c (v + s))

/-- Number of bad edges in direction `s`. -/
def badDirCount {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (s : ZMod n) : ℕ :=
  (badDirSet c s).card

private lemma badDirCount_neg {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (s : ZMod n) :
    badDirCount c (-s) = badDirCount c s := by
  unfold badDirCount badDirSet
  refine Finset.card_bij (fun v _ => v + (-s)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    simpa [add_assoc, neg_add_cancel] using hv.symm
  · intro v1 _ v2 _ h
    exact add_right_cancel h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨w + s, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [add_assoc, add_neg_cancel] using hw.symm

private lemma badDirCount_jRep {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (s : ZMod D.n) :
    badDirCount c (jRep D s) = badDirCount c s := by
  unfold jRep
  split_ifs
  · rfl
  · exact badDirCount_neg c s

private lemma sum_badDirCount_Jset_le {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) :
    ∑ s ∈ Jset D, badDirCount c s ≤ (badEdges (cyclicGraph D) c).card := by
  let dirEdges : ZMod D.n → Finset (Sym2 (ZMod D.n)) :=
    fun s => (badDirSet c s).image (fun v => s(v, v + s))
  have hcard : ∀ s ∈ Jset D, (dirEdges s).card = badDirCount c s := by
    intro s hs
    have hsS : s ∈ D.S := (Finset.mem_filter.mp hs).1
    refine Finset.card_image_of_injOn ?_
    intro v1 _ v2 _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hss : s + s = 0 := by
        have : v2 + (s + s) = v2 + 0 := by
          calc
            v2 + (s + s) = (v2 + s) + s := (add_assoc _ _ _).symm
            _ = v1 + s := by rw [← h1]
            _ = v2 := h2
            _ = v2 + 0 := (add_zero _).symm
        exact add_left_cancel this
      exact D.S_no_inv s hsS hss
  have hdisj : (Jset D : Set (ZMod D.n)).PairwiseDisjoint dirEdges := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      exact hne (add_left_cancel h2).symm
    · have hs12 : s1 = -s2 := by
        have hsum0 : v2 + (s2 + s1) = v2 + 0 := by
          rw [← add_assoc, h2, ← h1, add_zero]
        exact eq_neg_of_add_eq_zero_right (add_left_cancel hsum0)
      rcases Finset.mem_filter.mp hs1 with ⟨_, _, hlt1⟩
      rcases Finset.mem_filter.mp hs2 with ⟨_, hpos2, hlt2⟩
      have hs2_ne0 : s2 ≠ 0 := fun h => by subst h; simp at hpos2
      have : NeZero s2 := ⟨hs2_ne0⟩
      have hneg_val : (-s2).val = D.n - s2.val := ZMod.val_neg_of_ne_zero s2
      rw [hs12, hneg_val] at hlt1
      omega
  have hsub : (Jset D).biUnion dirEdges ⊆ badEdges (cyclicGraph D) c := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨s, hs, hmem⟩
    have hsS : s ∈ D.S := (Finset.mem_filter.mp hs).1
    rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
    rw [mem_badEdges_mk]
    refine ⟨Or.inl (by simpa using hsS), (Finset.mem_filter.mp hv).2⟩
  calc
    ∑ s ∈ Jset D, badDirCount c s = ∑ s ∈ Jset D, (dirEdges s).card := by
      refine Finset.sum_congr rfl fun s hs => (hcard s hs).symm
    _ = ((Jset D).biUnion dirEdges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (badEdges (cyclicGraph D) c).card := Finset.card_le_card hsub

private lemma exists_proper_unit {r : ℕ} (D : CyclicData r) [NeZero D.n] (c : ZMod D.n → Fin 3)
    (hbad : (badEdges (cyclicGraph D) c).card ≤ r) :
    ∃ i0 : Fin (3 * D.t + 1), ∀ v : ZMod D.n, c v ≠ c (v + (D.a i0 : ZMod D.n)) := by
  by_contra hnone
  push Not at hnone
  let f : Fin (3 * D.t + 1) → ZMod D.n := fun i => jRep D (D.a i : ZMod D.n)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases jRep_eq_iff D hij with h1 | h2
    · exact (D.a_distinct i j hne).1 h1
    · exact (D.a_distinct i j hne).2 h2
  have hf_sub : Finset.univ.image f ⊆ Jset D := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact jRep_mem_Jset D (D.S_has_a i)
  have hge1 : ∀ i : Fin (3 * D.t + 1), 1 ≤ badDirCount c (f i) := by
    intro i
    rw [badDirCount_jRep]
    rcases hnone i with ⟨v, hv⟩
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hsum : 3 * D.t + 1 ≤ ∑ s ∈ Jset D, badDirCount c s := by
    calc
      3 * D.t + 1 = ∑ _i : Fin (3 * D.t + 1), (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin (3 * D.t + 1), badDirCount c (f i) :=
        Finset.sum_le_sum fun i _ => hge1 i
      _ = ∑ s ∈ Finset.univ.image f, badDirCount c s :=
        (Finset.sum_image (fun i _ j _ h => hf_inj h)).symm
      _ ≤ ∑ s ∈ Jset D, badDirCount c s :=
        Finset.sum_le_sum_of_subset hf_sub
  have hle := (sum_badDirCount_Jset_le D c).trans hbad
  have ht := D.ht
  omega

/-- Signed step increment `σ(x, y) ∈ {-1, 1}` for distinct colors `x, y ∈ Fin 3`. -/
def σ (x y : Fin 3) : ℤ :=
  if (y.val + 3 - x.val) % 3 = 1 then 1 else -1

private lemma σ_eq_one_or_neg_one (x y : Fin 3) : σ x y = 1 ∨ σ x y = -1 := by
  decide +revert

private lemma σ_mod3 {x y : Fin 3} (h : x ≠ y) :
    (σ x y + (x.val : ℤ) - (y.val : ℤ)) % 3 = 0 := by
  decide +revert

private lemma σ_square {c0 c1 c2 c3 : Fin 3}
    (h01 : c0 ≠ c1) (h12 : c1 ≠ c2) (h32 : c3 ≠ c2) (h03 : c0 ≠ c3) :
    σ c0 c1 + σ c1 c2 = σ c0 c3 + σ c3 c2 := by
  decide +revert

/-- Height along a proper unit `a0`. -/
def unitHeight {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, σ (c ((j : ZMod n) * a0)) (c (((j + 1 : ℕ) : ZMod n) * a0))

private lemma unitHeight_succ {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (k : ℕ) :
    unitHeight c a0 (k + 1) =
      unitHeight c a0 k + σ (c ((k : ZMod n) * a0)) (c (((k + 1 : ℕ) : ZMod n) * a0)) := by
  unfold unitHeight
  rw [Finset.sum_range_succ]

private lemma unitHeight_mod3 {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n)
    (hprop : ∀ v : ZMod n, c v ≠ c (v + a0)) (k : ℕ) :
    (unitHeight c a0 k + ((c 0).val : ℤ) - ((c ((k : ZMod n) * a0)).val : ℤ)) % 3 = 0 := by
  induction k with
  | zero => simp [unitHeight]
  | succ k ih =>
    rw [unitHeight_succ]
    have hne : c ((k : ZMod n) * a0) ≠ c (((k + 1 : ℕ) : ZMod n) * a0) := by
      have heq : (((k + 1 : ℕ) : ZMod n) * a0) = (k : ZMod n) * a0 + a0 := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [heq]
      exact hprop _
    have hs := σ_mod3 hne
    omega

private lemma unitHeight_mod2 {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (k : ℕ) :
    (unitHeight c a0 k - (k : ℤ)) % 2 = 0 := by
  induction k with
  | zero => simp [unitHeight]
  | succ k ih =>
    rw [unitHeight_succ]
    have h1 := σ_eq_one_or_neg_one (c ((k : ZMod n) * a0)) (c (((k + 1 : ℕ) : ZMod n) * a0))
    omega

private lemma sum_step_shift {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (m : ℕ) :
    ∑ k ∈ Finset.range n,
      σ (c (((k + m : ℕ) : ZMod n) * a0)) (c (((k + m + 1 : ℕ) : ZMod n) * a0)) =
    unitHeight c a0 n := by
  induction m with
  | zero => simp [unitHeight]
  | succ m ih =>
    rw [← ih]
    let g : ℕ → ℤ := fun j =>
      σ (c ((j : ZMod n) * a0)) (c (((j + 1 : ℕ) : ZMod n) * a0))
    have hper : ∀ j, g (j + n) = g j := by
      intro j
      dsimp only [g]
      have h1 : ((j + n : ℕ) : ZMod n) = (j : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      have h2 : ((j + n + 1 : ℕ) : ZMod n) = ((j + 1 : ℕ) : ZMod n) := by
        rw [show j + n + 1 = (j + 1) + n by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [h1, h2]
    change ∑ k ∈ Finset.range n, g (k + (m + 1)) = ∑ k ∈ Finset.range n, g (k + m)
    have h1 : ∑ k ∈ Finset.range (n + 1), g (k + m) =
        (∑ k ∈ Finset.range n, g (k + m)) + g (n + m) := Finset.sum_range_succ _ n
    have h2 : ∑ k ∈ Finset.range (n + 1), g (k + m) =
        (∑ k ∈ Finset.range n, g (k + 1 + m)) + g (0 + m) := Finset.sum_range_succ' _ n
    have h3 : g (n + m) = g (0 + m) := by
      rw [Nat.add_comm n m, Nat.zero_add, hper m]
    have h4 : ∑ k ∈ Finset.range n, g (k + (m + 1)) =
        ∑ k ∈ Finset.range n, g (k + 1 + m) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show k + (m + 1) = k + 1 + m by omega]
    linarith

private lemma sum_unitHeight_diff {n : ℕ} (c : ZMod n → Fin 3) (a0 : ZMod n) (m : ℕ) :
    ∑ k ∈ Finset.range n, (unitHeight c a0 (k + m) - unitHeight c a0 k) =
      (m : ℤ) * unitHeight c a0 n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ k, unitHeight c a0 (k + (m + 1)) - unitHeight c a0 k =
        (unitHeight c a0 (k + m) - unitHeight c a0 k) +
        σ (c (((k + m : ℕ) : ZMod n) * a0)) (c (((k + m + 1 : ℕ) : ZMod n) * a0)) := by
      intro k
      rw [show k + (m + 1) = (k + m) + 1 by omega, unitHeight_succ]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ih, sum_step_shift]
    push_cast
    ring

/-- The integer character `K` extracted from a proper unit `a0`. -/
def heightChar {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (a0 : (ZMod n)ˣ) : ℤ :=
  let K0 : ℤ := (unitHeight c (a0 : ZMod n) n - 3 * (n : ℤ)) / 6
  ((((K0 : ZMod n) * ((a0⁻¹ : (ZMod n)ˣ) : ZMod n)).val : ℕ) : ℤ)

/-- For any wholly proper direction `u`, the total step sum satisfies the `6n` congruence. -/
private lemma proper_dir_congr {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (a0 : (ZMod n)ˣ) (ha0 : ∀ v : ZMod n, c v ≠ c (v + (a0 : ZMod n)))
    (u : ZMod n) (hu : ∀ v : ZMod n, c v ≠ c (v + u)) :
    (6 * (n : ℤ)) ∣
      ((∑ v : ZMod n, σ (c v) (c (v + u))) -
        (3 * (n : ℤ) + 6 * heightChar c a0 * (u.val : ℤ))) := by
  set K0 : ℤ := (unitHeight c (a0 : ZMod n) n - 3 * (n : ℤ)) / 6
  have hh3 : unitHeight c (a0 : ZMod n) n % 3 = 0 := by
    have h := unitHeight_mod3 c (a0 : ZMod n) ha0 n
    simpa [ZMod.natCast_self] using h
  have hh2 : (unitHeight c (a0 : ZMod n) n - (n : ℤ)) % 2 = 0 :=
    unitHeight_mod2 c (a0 : ZMod n) n
  have hh_eq : unitHeight c (a0 : ZMod n) n = 3 * (n : ℤ) + 6 * K0 := by
    dsimp [K0]; omega
  set m : ℕ := ((((a0⁻¹ : (ZMod n)ˣ) : ZMod n) * u).val) with hm_def
  have hma0 : (m : ZMod n) * (a0 : ZMod n) = u := by
    rw [hm_def, ZMod.natCast_zmod_val]
    calc
      (((a0⁻¹ : (ZMod n)ˣ) : ZMod n) * u) * (a0 : ZMod n)
          = u * ((((a0⁻¹ : (ZMod n)ˣ) : ZMod n) * (a0 : ZMod n))) := by ring
      _ = u := by rw [Units.inv_mul, mul_one]
  let f : ℕ → ℤ := fun k =>
    (unitHeight c (a0 : ZMod n) (k + m) - unitHeight c (a0 : ZMod n) k) -
      σ (c ((k : ZMod n) * (a0 : ZMod n))) (c ((k : ZMod n) * (a0 : ZMod n) + u))
  have hf_const : ∀ k : ℕ, f k = f 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      dsimp only [f]
      rw [show k + 1 + m = (k + m) + 1 by omega, unitHeight_succ, unitHeight_succ]
      set v0 : ZMod n := (k : ZMod n) * (a0 : ZMod n)
      set v1 : ZMod n := ((k + 1 : ℕ) : ZMod n) * (a0 : ZMod n)
      set v2 : ZMod n := ((k + m + 1 : ℕ) : ZMod n) * (a0 : ZMod n)
      set v3 : ZMod n := ((k + m : ℕ) : ZMod n) * (a0 : ZMod n)
      have hv1 : v1 = v0 + (a0 : ZMod n) := by
        simp only [v0, v1, Nat.cast_add, Nat.cast_one]; ring
      have hv3 : v3 = v0 + u := by
        simp only [v0, v3, Nat.cast_add, ← hma0]; ring
      have hv2_a : v2 = v1 + u := by
        simp only [v1, v2, Nat.cast_add, Nat.cast_one, ← hma0]; ring
      have hv2_b : v2 = v3 + (a0 : ZMod n) := by
        simp only [v2, v3, Nat.cast_add, Nat.cast_one]; ring
      have hsq := σ_square
        (hv1 ▸ ha0 v0)
        (hv2_a ▸ hu v1)
        (hv2_b ▸ ha0 v3)
        (hv3 ▸ hu v0)
      rw [← hv3, ← hv2_a]
      linarith
  set Du : ℤ := f 0
  have hDu_eq : Du = unitHeight c (a0 : ZMod n) m - σ (c 0) (c u) := by
    simp [Du, f, unitHeight]
  have hDu3 : Du % 3 = 0 := by
    rw [hDu_eq]
    have h1 := unitHeight_mod3 c (a0 : ZMod n) ha0 m
    rw [hma0] at h1
    have h2 := σ_mod3 (show c 0 ≠ c u by simpa using hu 0)
    omega
  have hDu2 : (Du - ((m : ℤ) - 1)) % 2 = 0 := by
    rw [hDu_eq]
    have h1 := unitHeight_mod2 c (a0 : ZMod n) m
    have h2 := σ_eq_one_or_neg_one (c 0) (c u)
    omega
  have h6dvd : (6 : ℤ) ∣ (3 * (m : ℤ) - Du - 3) := by
    omega
  have hsum_eq : ∑ v : ZMod n, σ (c v) (c (v + u)) =
      (m : ℤ) * unitHeight c (a0 : ZMod n) n - (n : ℤ) * Du := by
    have hbij : ∑ v : ZMod n, σ (c v) (c (v + u)) =
        ∑ k ∈ Finset.range n,
          σ (c ((k : ZMod n) * (a0 : ZMod n))) (c ((k : ZMod n) * (a0 : ZMod n) + u)) := by
      symm
      refine Finset.sum_bij (fun k _ => (k : ZMod n) * (a0 : ZMod n)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k1 hk1 k2 hk2 heq
        have h1 : (k1 : ZMod n) = (k2 : ZMod n) := by
          have hmul := congrArg (· * (((a0⁻¹ : (ZMod n)ˣ) : ZMod n))) heq
          simpa [mul_assoc, Units.mul_inv] using hmul
        have hv1 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hk1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hk2)] at hv1
        exact hv1
      · intro v _
        let k : ℕ := (v * (((a0⁻¹ : (ZMod n)ˣ) : ZMod n))).val
        refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ k ∈ Finset.range n,
        σ (c ((k : ZMod n) * (a0 : ZMod n))) (c ((k : ZMod n) * (a0 : ZMod n) + u)) =
          (unitHeight c (a0 : ZMod n) (k + m) - unitHeight c (a0 : ZMod n) k) - Du := by
      intro k _
      have hfk : f k = Du := hf_const k
      dsimp only [f] at hfk
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_unitHeight_diff,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKm : ((n : ℤ)) ∣ (heightChar c a0 * (u.val : ℤ) - (m : ℤ) * K0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [heightChar, ZMod.natCast_zmod_val]
    have h1 : (K0 : ZMod n) * (((a0⁻¹ : (ZMod n)ˣ) : ZMod n)) * u =
        (m : ZMod n) * (K0 : ZMod n) := by
      rw [hm_def, ZMod.natCast_zmod_val]
      ring
    simpa [K0, sub_eq_zero] using h1
  rcases h6dvd with ⟨q1, hq1⟩
  rcases hKm with ⟨q2, hq2⟩
  refine ⟨q1 - q2, ?_⟩
  rw [hsum_eq, hh_eq]
  linear_combination (n : ℤ) * hq1 - 6 * hq2

/-- Total increment of a 3-step word `(u1, u2, u3)` starting at `v`. -/
def word3Inc {n : ℕ} (c : ZMod n → Fin 3) (u1 u2 u3 : ZMod n) (v : ZMod n) : ℤ :=
  σ (c v) (c (v + u1)) +
  σ (c (v + u1)) (c (v + u1 + u2)) +
  σ (c (v + u1 + u2)) (c (v + u1 + u2 + u3))

private lemma word3Inc_props {n : ℕ} (c : ZMod n → Fin 3) (u1 u2 u3 s : ZMod n)
    (hsum : u1 + u2 + u3 = s)
    (hu1 : ∀ v, c v ≠ c (v + u1))
    (hu2 : ∀ v, c v ≠ c (v + u2))
    (hu3 : ∀ v, c v ≠ c (v + u3)) (v : ZMod n) :
    (word3Inc c u1 u2 u3 v = 3 ∨ word3Inc c u1 u2 u3 v = 1 ∨
      word3Inc c u1 u2 u3 v = -1 ∨ word3Inc c u1 u2 u3 v = -3) ∧
    (word3Inc c u1 u2 u3 v + ((c v).val : ℤ) - ((c (v + s)).val : ℤ)) % 3 = 0 ∧
    (c v ≠ c (v + s) → |word3Inc c u1 u2 u3 v| ≤ 1) := by
  have h1 := σ_eq_one_or_neg_one (c v) (c (v + u1))
  have h2 := σ_eq_one_or_neg_one (c (v + u1)) (c (v + u1 + u2))
  have h3 := σ_eq_one_or_neg_one (c (v + u1 + u2)) (c (v + u1 + u2 + u3))
  have hm1 := σ_mod3 (hu1 v)
  have hm2 := σ_mod3 (hu2 (v + u1))
  have hm3 := σ_mod3 (hu3 (v + u1 + u2))
  have hv_end : v + u1 + u2 + u3 = v + s := by rw [← hsum]; ring
  rw [hv_end] at hm3
  have hvals : word3Inc c u1 u2 u3 v = 3 ∨ word3Inc c u1 u2 u3 v = 1 ∨
      word3Inc c u1 u2 u3 v = -1 ∨ word3Inc c u1 u2 u3 v = -3 := by
    unfold word3Inc
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega
  have hmod : (word3Inc c u1 u2 u3 v + ((c v).val : ℤ) - ((c (v + s)).val : ℤ)) % 3 = 0 := by
    unfold word3Inc
    rw [hv_end]
    omega
  refine ⟨hvals, hmod, ?_⟩
  intro hne
  have hne_val : (c v).val ≠ (c (v + s)).val := fun h => hne (Fin.ext h)
  have hlt1 : (c v).val < 3 := (c v).isLt
  have hlt2 : (c (v + s)).val < 3 := (c (v + s)).isLt
  rcases hvals with h | h | h | h
  · rw [h] at hmod; omega
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h] at hmod; omega

private lemma word3_sum_congr {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (a0 : (ZMod n)ˣ) (ha0 : ∀ v : ZMod n, c v ≠ c (v + (a0 : ZMod n)))
    (u1 u2 u3 s : ZMod n) (hsum : u1 + u2 + u3 = s)
    (hu1 : ∀ v, c v ≠ c (v + u1))
    (hu2 : ∀ v, c v ≠ c (v + u2))
    (hu3 : ∀ v, c v ≠ c (v + u3)) :
    (6 * (n : ℤ)) ∣
      ((∑ v : ZMod n, word3Inc c u1 u2 u3 v) -
        (3 * (n : ℤ) + 6 * heightChar c a0 * (s.val : ℤ))) := by
  have h1 := proper_dir_congr c a0 ha0 u1 hu1
  have h2 := proper_dir_congr c a0 ha0 u2 hu2
  have h3 := proper_dir_congr c a0 ha0 u3 hu3
  have hshift2 : ∑ v : ZMod n, σ (c (v + u1)) (c (v + u1 + u2)) =
      ∑ v : ZMod n, σ (c v) (c (v + u2)) :=
    Equiv.sum_comp (Equiv.addRight u1) (fun v => σ (c v) (c (v + u2)))
  have hshift3 : ∑ v : ZMod n, σ (c (v + u1 + u2)) (c (v + u1 + u2 + u3)) =
      ∑ v : ZMod n, σ (c v) (c (v + u3)) := by
    have heq : (fun v : ZMod n => σ (c (v + u1 + u2)) (c (v + u1 + u2 + u3))) =
        (fun v : ZMod n => σ (c (v + (u1 + u2))) (c (v + (u1 + u2) + u3))) := by
      funext v; simp [add_assoc]
    rw [heq]
    exact Equiv.sum_comp (Equiv.addRight (u1 + u2)) (fun v => σ (c v) (c (v + u3)))
  have htot : ∑ v : ZMod n, word3Inc c u1 u2 u3 v =
      (∑ v : ZMod n, σ (c v) (c (v + u1))) +
      (∑ v : ZMod n, σ (c v) (c (v + u2))) +
      (∑ v : ZMod n, σ (c v) (c (v + u3))) := by
    simp only [word3Inc, Finset.sum_add_distrib, hshift2, hshift3]
  have hs_dvd : (n : ℤ) ∣
      (((u1.val : ℤ) + (u2.val : ℤ) + (u3.val : ℤ)) - (s.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val, hsum, sub_self]
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  rcases h3 with ⟨q3, hq3⟩
  rcases hs_dvd with ⟨q4, hq4⟩
  refine ⟨q1 + q2 + q3 + 1 + heightChar c a0 * q4, ?_⟩
  rw [htot]
  linear_combination hq1 + hq2 + hq3 + 6 * heightChar c a0 * hq4

private lemma exists_proper_word3_Jset {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (hbad : (badEdges (cyclicGraph D) c).card ≤ r)
    {s : ZMod D.n} (hs : s ∈ Jset D) :
    ∃ u1 u2 u3 : ZMod D.n, u1 + u2 + u3 = s ∧
      (∀ v, c v ≠ c (v + u1)) ∧ (∀ v, c v ≠ c (v + u2)) ∧
      (∀ v, c v ≠ c (v + u3)) := by
  by_cases hprop : ∀ v : ZMod D.n, c v ≠ c (v + s)
  · have hneg : ∀ v : ZMod D.n, c v ≠ c (v + (-s)) := by
      intro v heq
      exact hprop (v + (-s)) (by simpa [add_assoc] using heq.symm)
    exact ⟨s, s, -s, by ring, hprop, hprop, hneg⟩
  · push Not at hprop
    rcases Finset.mem_filter.mp hs with ⟨hsS, hs_pos, hs_half⟩
    rcases D.cond_iii s hsS hs_pos hs_half with ⟨w, hwS, hw_sum, hw_ne, hw_disj⟩
    by_contra hnone
    push Not at hnone
    have hbad_word : ∀ m : Fin r, ∃ k : Fin 3, 1 ≤ badDirCount c (w m k) := by
      intro m
      by_contra hall
      push Not at hall
      have h0 : ∀ k : Fin 3, ∀ v, c v ≠ c (v + w m k) := by
        intro k v hv
        have hpos : 1 ≤ badDirCount c (w m k) :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
        have := hall k
        omega
      rcases hnone (w m 0) (w m 1) (w m 2) (hw_sum m) (h0 0) (h0 1) with ⟨v, hv⟩
      exact h0 2 v hv
    choose km hkm using hbad_word
    let f : Fin r → ZMod D.n := fun m => jRep D (w m (km m))
    have hf_inj : Function.Injective f := by
      intro m1 m2 heq
      by_contra hne
      rcases jRep_eq_iff D heq with h1 | h2
      · exact (hw_disj m1 m2 hne (km m1) (km m2)).1 h1
      · exact (hw_disj m1 m2 hne (km m1) (km m2)).2 h2
    have hf_sub : Finset.univ.image f ⊆ Jset D := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact jRep_mem_Jset D (hwS m (km m))
    have hs_notin : s ∉ Finset.univ.image f := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, _, heq⟩
      have hrep_s : jRep D s = s := by simp [jRep, hs_half]
      rw [← hrep_s] at heq
      rcases jRep_eq_iff D heq with h1 | h2
      · exact (hw_ne m (km m)).1 h1
      · exact (hw_ne m (km m)).2 h2
    have hsub_ins : insert s (Finset.univ.image f) ⊆ Jset D :=
      Finset.insert_subset_iff.mpr ⟨hs, hf_sub⟩
    have hs_ge1 : 1 ≤ badDirCount c s := by
      rcases hprop with ⟨v, hv⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hsum : r + 1 ≤ ∑ x ∈ Jset D, badDirCount c x := by
      calc
        r + 1 = 1 + ∑ _m : Fin r, (1 : ℕ) := by simp; omega
        _ ≤ badDirCount c s + ∑ m : Fin r, badDirCount c (f m) := by
          refine Nat.add_le_add hs_ge1 (Finset.sum_le_sum fun m _ => ?_)
          rw [badDirCount_jRep]
          exact hkm m
        _ = badDirCount c s + ∑ x ∈ Finset.univ.image f, badDirCount c x := by
          rw [Finset.sum_image (fun m1 _ m2 _ h => hf_inj h)]
        _ = ∑ x ∈ insert s (Finset.univ.image f), badDirCount c x :=
          (Finset.sum_insert hs_notin).symm
        _ ≤ ∑ x ∈ Jset D, badDirCount c x :=
          Finset.sum_le_sum_of_subset hsub_ins
    have hle := (sum_badDirCount_Jset_le D c).trans hbad
    omega

private lemma exists_proper_word3 {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (hbad : (badEdges (cyclicGraph D) c).card ≤ r)
    {s : ZMod D.n} (hs : s ∈ D.S) :
    ∃ u1 u2 u3 : ZMod D.n, u1 + u2 + u3 = s ∧
      (∀ v, c v ≠ c (v + u1)) ∧ (∀ v, c v ≠ c (v + u2)) ∧
      (∀ v, c v ≠ c (v + u3)) := by
  by_cases hJ : s ∈ Jset D
  · exact exists_proper_word3_Jset D c hbad hJ
  · have hnegJ : -s ∈ Jset D := by
      have hrep := jRep_mem_Jset D hs
      unfold jRep at hrep
      split_ifs at hrep with hlt
      · exfalso
        have hs0 : s ≠ 0 := fun h => D.S_no_zero (h ▸ hs)
        have hs_pos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs0 ((ZMod.val_eq_zero s).mp h))
        exact hJ (Finset.mem_filter.mpr ⟨hs, hs_pos, hlt⟩)
      · exact hrep
    rcases exists_proper_word3_Jset D c hbad hnegJ with ⟨u1, u2, u3, hsum, hu1, hu2, hu3⟩
    have hneg_prop : ∀ u : ZMod D.n,
        (∀ v, c v ≠ c (v + u)) → (∀ v, c v ≠ c (v + (-u))) := by
      intro u hu v heq
      exact hu (v + (-u)) (by simpa [add_assoc] using heq.symm)
    exact ⟨-u1, -u2, -u3, by rw [show -u1 + -u2 + -u3 = -(u1 + u2 + u3) by ring, hsum, neg_neg],
      hneg_prop u1 hu1, hneg_prop u2 hu2, hneg_prop u3 hu3⟩

private lemma abs_ge_of_congr_6n {n : ℕ} (hn : 0 < n) (K : ℤ) (s : ZMod n) (S : ℤ)
    (hdvd : (6 * (n : ℤ)) ∣ (S - (3 * (n : ℤ) + 6 * K * (s.val : ℤ)))) :
    let x : ℕ := ((K * (s.val : ℤ)) % (n : ℤ)).toNat
    3 * (n : ℤ) - 6 * ((min x (n - x) : ℕ) : ℤ) ≤ |S| := by
  intro x
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  have hmod_nonneg : 0 ≤ (K * (s.val : ℤ)) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
  have hmod_lt : (K * (s.val : ℤ)) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
  have hx_cast : (x : ℤ) = (K * (s.val : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hx_lt : x < n := by omega
  have hdiv_mod : K * (s.val : ℤ) =
      (n : ℤ) * ((K * (s.val : ℤ)) / (n : ℤ)) + (x : ℤ) := by
    rw [hx_cast]
    have h := Int.emod_add_mul_ediv (K * (s.val : ℤ)) (n : ℤ)
    linarith
  rcases hdvd with ⟨q0, hq0⟩
  set q : ℤ := q0 + (K * (s.val : ℤ)) / (n : ℤ)
  have hS : S = 3 * (n : ℤ) + 6 * (x : ℤ) + 6 * (n : ℤ) * q := by
    linear_combination hq0 + 6 * hdiv_mod
  by_cases hq_ge : 0 ≤ q
  · have h1 : 3 * (n : ℤ) ≤ S := by nlinarith
    have h2 : S ≤ |S| := le_abs_self S
    have h3 : (0 : ℤ) ≤ ((min x (n - x) : ℕ) : ℤ) := Nat.cast_nonneg _
    omega
  · by_cases hq_eq : q = -1
    · rw [hq_eq] at hS
      by_cases hhalf : 2 * x ≤ n
      · have hmin : min x (n - x) = x := min_eq_left (by omega)
        rw [hmin]
        have hneg : -S ≤ |S| := neg_le_abs S
        omega
      · have hmin : min x (n - x) = n - x := min_eq_right (by omega)
        rw [hmin]
        have hpos : S ≤ |S| := le_abs_self S
        omega
    · have hq_le : q ≤ -2 := by omega
      have h1 : S ≤ -(3 * (n : ℤ)) := by nlinarith
      have h2 : -S ≤ |S| := neg_le_abs S
      have h3 : (0 : ℤ) ≤ ((min x (n - x) : ℕ) : ℤ) := Nat.cast_nonneg _
      omega

private lemma abs_word3_sum_le {n : ℕ} [NeZero n] (c : ZMod n → Fin 3)
    (u1 u2 u3 s : ZMod n) (hsum : u1 + u2 + u3 = s)
    (hu1 : ∀ v, c v ≠ c (v + u1))
    (hu2 : ∀ v, c v ≠ c (v + u2))
    (hu3 : ∀ v, c v ≠ c (v + u3)) :
    |∑ v : ZMod n, word3Inc c u1 u2 u3 v| ≤ (n : ℤ) + 2 * (badDirCount c s : ℤ) := by
  have hpt : ∀ v : ZMod n,
      |word3Inc c u1 u2 u3 v| ≤ if c v = c (v + s) then (3 : ℤ) else 1 := by
    intro v
    rcases word3Inc_props c u1 u2 u3 s hsum hu1 hu2 hu3 v with ⟨hvals, _, hne⟩
    split_ifs with heq
    · rcases hvals with h | h | h | h <;> simp [h]
    · exact hne heq
  calc
    |∑ v : ZMod n, word3Inc c u1 u2 u3 v|
        ≤ ∑ v : ZMod n, |word3Inc c u1 u2 u3 v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : ZMod n, (if c v = c (v + s) then (3 : ℤ) else 1) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ = ∑ v : ZMod n, ((1 : ℤ) + if c v = c (v + s) then (2 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ = (n : ℤ) + 2 * (badDirCount c s : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        unfold badDirCount badDirSet
        ring

private lemma deficit_le_badDirCount {r : ℕ} (D : CyclicData r) [NeZero D.n]
    (c : ZMod D.n → Fin 3) (hbad : (badEdges (cyclicGraph D) c).card ≤ r)
    (a0 : (ZMod D.n)ˣ) (ha0 : ∀ v : ZMod D.n, c v ≠ c (v + (a0 : ZMod D.n)))
    {s : ZMod D.n} (hs : s ∈ D.S) :
    deficit D.n (heightChar c a0) s ≤ badDirCount c s := by
  rcases exists_proper_word3 D c hbad hs with ⟨u1, u2, u3, hsum, hu1, hu2, hu3⟩
  have hcongr := word3_sum_congr c a0 ha0 u1 u2 u3 s hsum hu1 hu2 hu3
  have hlo := abs_ge_of_congr_6n D.hn_pos (heightChar c a0) s _ hcongr
  have hhi := abs_word3_sum_le c u1 u2 u3 s hsum hu1 hu2 hu3
  unfold deficit
  dsimp only at hlo ⊢
  set x : ℕ := ((heightChar c a0 * (s.val : ℤ)) % (D.n : ℤ)).toNat
  by_cases hle : 3 * min x (D.n - x) ≤ D.n
  · omega
  · have : D.n - 3 * min x (D.n - x) = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    omega

/-! ## Section 4: Andrásfai Winding Bound (Lemma 2.3) -/

/-- Adjacency of the Andrásfai-like graph `B_t` on `Fin (3 * t + 2)`. -/
def btAdj (t : ℕ) (i j : Fin (3 * t + 2)) : Prop :=
  (i.val < j.val ∧ (j.val - i.val) % 3 = 1) ∨
  (j.val < i.val ∧ (i.val - j.val) % 3 = 1)

instance instDecidableBtAdj (t : ℕ) : DecidableRel (btAdj t) := fun i j => by
  unfold btAdj
  infer_instance

/-- The graph `B_t` on `Fin (3 * t + 2)`. -/
def btGraph (t : ℕ) : SimpleGraph (Fin (3 * t + 2)) where
  Adj := btAdj t
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

instance instDecidableRelBtGraph (t : ℕ) : DecidableRel (btGraph t).Adj :=
  instDecidableBtAdj t

/-- Cyclic successor on `Fin (3 * t + 2)`. -/
def cycNext (t : ℕ) (k : Fin (3 * t + 2)) : Fin (3 * t + 2) :=
  ⟨(k.val + 1) % (3 * t + 2), Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift by `d` on `Fin (3 * t + 2)`. -/
def cycShift (t : ℕ) (d : ℕ) (k : Fin (3 * t + 2)) : Fin (3 * t + 2) :=
  ⟨(k.val + d) % (3 * t + 2), Nat.mod_lt _ (by omega)⟩

private lemma mod_add_mod_eq (a b c N : ℕ) :
    ((a + b) % N + c) % N = (a + (b + c)) % N := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cycShift_add (t a b : ℕ) (k : Fin (3 * t + 2)) :
    cycShift t a (cycShift t b k) = cycShift t (b + a) k := by
  ext
  exact mod_add_mod_eq k.val b a (3 * t + 2)

private lemma cycShift_succ (t d : ℕ) (k : Fin (3 * t + 2)) :
    cycNext t (cycShift t d k) = cycShift t (d + 1) k :=
  cycShift_add t 1 d k

private lemma cycNext_adj (t : ℕ) (k : Fin (3 * t + 2)) :
    (btGraph t).Adj k (cycNext t k) := by
  change btAdj t k (cycNext t k)
  simp only [btAdj, cycNext]
  by_cases h : k.val + 1 < 3 * t + 2
  · left
    rw [Nat.mod_eq_of_lt h]
    omega
  · right
    have hk : k.val = 3 * t + 1 := by omega
    rw [show k.val + 1 = 3 * t + 2 by omega, Nat.mod_self]
    omega

private lemma btAdj_cycShift (t d : ℕ) (i j : Fin (3 * t + 2)) :
    (btGraph t).Adj (cycShift t d i) (cycShift t d j) ↔ (btGraph t).Adj i j := by
  let N := 3 * t + 2
  have h1 : ∀ a b : Fin N, ∀ s : ℕ,
      (btGraph t).Adj a b → (btGraph t).Adj (cycShift t s a) (cycShift t s b) := by
    intro a b s hab
    let r := s % N
    have hshift : ∀ x : Fin N, (cycShift t s x).val = (x.val + r) % N := by
      intro x
      simp only [cycShift, r, N, Nat.add_mod, Nat.mod_mod]
    have hstep : ∀ x y : Fin N, x.val < y.val → (y.val - x.val) % 3 = 1 →
        btAdj t (cycShift t s x) (cycShift t s y) := by
      intro x y hlt hmod
      unfold btAdj
      rw [hshift x, hshift y]
      have hr : r < N := Nat.mod_lt _ (by omega)
      by_cases h1 : x.val + r < N
      · by_cases h2 : y.val + r < N
        · left
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
          omega
        · right
          rw [Nat.mod_eq_of_lt h1, mod_eq_sub_of_ge (by omega) (by omega)]
          omega
      · left
        rw [mod_eq_sub_of_ge (by omega) (by omega), mod_eq_sub_of_ge (by omega) (by omega)]
        omega
    rcases hab with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
    · exact hstep a b hlt hmod
    · exact (hstep b a hlt hmod).symm
  have hinv : ∀ x : Fin N, cycShift t (N - d % N) (cycShift t d x) = x := by
    intro x
    ext
    simp only [cycShift, N]
    have hd : d % N ≤ N := le_of_lt (Nat.mod_lt _ (by omega))
    have hmod : (x.val + d) % N + (N - d % N) ≡ x.val [MOD N] := by
      calc
        (x.val + d) % N + (N - d % N) ≡ (x.val + d) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ ≡ (x.val + d % N) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm)
        _ = x.val + N := by omega
        _ ≡ x.val [MOD N] := by simp [Nat.ModEq]
    rw [hmod, Nat.mod_eq_of_lt x.isLt]
  constructor
  · intro h
    have hback := h1 _ _ (N - d % N) h
    rwa [hinv i, hinv j] at hback
  · exact h1 i j d

private lemma cycShift_bijective (t d : ℕ) : Function.Bijective (cycShift t d) := by
  let N := 3 * t + 2
  have hinv : ∀ x : Fin N, cycShift t (N - d % N) (cycShift t d x) = x := by
    intro x
    ext
    simp only [cycShift, N]
    have hd : d % N ≤ N := le_of_lt (Nat.mod_lt _ (by omega))
    have hmod : (x.val + d) % N + (N - d % N) ≡ x.val [MOD N] := by
      calc
        (x.val + d) % N + (N - d % N) ≡ (x.val + d) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ ≡ (x.val + d % N) + (N - d % N) [MOD N] :=
          Nat.ModEq.add_right _ (Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm)
        _ = x.val + N := by omega
        _ ≡ x.val [MOD N] := by simp [Nat.ModEq]
    rw [hmod, Nat.mod_eq_of_lt x.isLt]
  refine ⟨Function.LeftInverse.injective hinv, ?_⟩
  exact (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective hinv)).2

/-- Maximal valid step increment from color `x` to color `y`. -/
def maxInc (x y : Fin 3) : ℤ :=
  if x = y then 3 else if (y.val + 3 - x.val) % 3 = 1 then 1 else -1

private lemma maxInc_ge_neg_one (x y : Fin 3) : -1 ≤ maxInc x y := by
  decide +revert

private lemma maxInc_pair_ne {x y : Fin 3} (h : x ≠ y) :
    maxInc x y + maxInc y x = 0 := by
  decide +revert

private lemma maxInc_le_one_of_ne {x y : Fin 3} (h : x ≠ y) :
    maxInc x y ≤ 1 := by
  decide +revert

private lemma maxInc_mod3 (x y : Fin 3) :
    (maxInc x y + (x.val : ℤ) - (y.val : ℤ)) % 3 = 0 := by
  decide +revert

private lemma maxInc_window {c0 c1 c2 c3 c4 : Fin 3}
    (h01 : c0 = c1) (h12 : c1 ≠ c2) (h23 : c2 ≠ c3) (h34 : c3 ≠ c4) :
    maxInc c0 c1 + maxInc c1 c2 + maxInc c2 c3 + maxInc c3 c4 ≤ maxInc c0 c4 + 3 := by
  decide +revert

/-- Cyclic sum of maximal increments around `Fin (3 * t + 2)`. -/
def cycleSum (t : ℕ) (col : Fin (3 * t + 2) → Fin 3) : ℤ :=
  ∑ j : Fin (3 * t + 2), maxInc (col j) (col (cycNext t j))

private lemma cycleSum_cycShift (t d : ℕ) (col : Fin (3 * t + 2) → Fin 3) :
    cycleSum t (col ∘ cycShift t d) = cycleSum t col := by
  unfold cycleSum
  have h1 : ∀ j : Fin (3 * t + 2),
      maxInc (col (cycShift t d j)) (col (cycShift t d (cycNext t j))) =
      maxInc (col (cycShift t d j)) (col (cycNext t (cycShift t d j))) := by
    intro j
    congr 2
    change cycShift t d (cycShift t 1 j) = cycShift t 1 (cycShift t d j)
    rw [cycShift_add, cycShift_add, Nat.add_comm 1 d]
  simp only [Function.comp_apply, h1]
  exact Fintype.sum_bijective (cycShift t d) (cycShift_bijective t d) _ _ (fun _ => rfl)

private lemma badEdges_card_cycShift (t d : ℕ) (col : Fin (3 * t + 2) → Fin 3) :
    (badEdges (btGraph t) (col ∘ cycShift t d)).card = (badEdges (btGraph t) col).card := by
  refine Finset.card_bij (fun e _ => Sym2.map (cycShift t d) e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [mem_badEdges_mk] at he
      change s(cycShift t d i, cycShift t d j) ∈ badEdges (btGraph t) col
      rw [mem_badEdges_mk, btAdj_cycShift]
      exact he
  · intro e1 _ e2 _ h
    exact Sym2.map.injective (cycShift_bijective t d).1 h
  · intro e he
    let f := Equiv.ofBijective (cycShift t d) (cycShift_bijective t d)
    have hf : ∀ x, cycShift t d (f.symm x) = x := fun x => f.apply_symm_apply x
    refine ⟨Sym2.map f.symm e, ?_, ?_⟩
    · induction e using Sym2.ind with
      | _ i j =>
        rw [mem_badEdges_mk] at he
        change s(f.symm i, f.symm j) ∈ badEdges (btGraph t) (col ∘ cycShift t d)
        rw [mem_badEdges_mk, ← btAdj_cycShift t d]
        simpa [Function.comp_apply, hf] using he
    · induction e using Sym2.ind with
      | _ i j =>
        change s(cycShift t d (f.symm i), cycShift t d (f.symm j)) = s(i, j)
        rw [hf, hf]

/-- Deletion embedding `B_t ↪ B_{t+1}` omitting vertices `1, 2, 3`. -/
def btEmb (t : ℕ) (k : Fin (3 * t + 2)) : Fin (3 * (t + 1) + 2) :=
  if k.val = 0 then ⟨0, by omega⟩ else ⟨k.val + 3, by omega⟩

private lemma btEmb_injective (t : ℕ) : Function.Injective (btEmb t) := by
  intro a b h
  unfold btEmb at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (by omega)
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)

private lemma btEmb_adj (t : ℕ) {a b : Fin (3 * t + 2)}
    (hab : (btGraph t).Adj a b) : (btGraph (t + 1)).Adj (btEmb t a) (btEmb t b) := by
  change btAdj (t + 1) (btEmb t a) (btEmb t b)
  unfold btAdj btEmb
  rcases hab with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
  · split_ifs with ha hb hb
    · omega
    · left; dsimp; omega
    · omega
    · left; dsimp; omega
  · split_ifs with ha hb hb
    · omega
    · omega
    · right; dsimp; omega
    · right; dsimp; omega

private lemma btEmb_ne_one (t : ℕ) (k : Fin (3 * t + 2)) :
    btEmb t k ≠ ⟨1, by omega⟩ := by
  unfold btEmb
  split_ifs
  · intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  · intro h; have hv : k.val + 3 = 1 := congrArg Fin.val h; omega

private lemma cycleSum_mod3 (t : ℕ) (col : Fin (3 * t + 2) → Fin 3) :
    cycleSum t col % 3 = 0 := by
  unfold cycleSum
  have hzero : (∑ j : Fin (3 * t + 2),
      (((col j).val : ℤ) - ((col (cycNext t j)).val : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hbij : ∑ j : Fin (3 * t + 2), ((col (cycNext t j)).val : ℤ) =
        ∑ j : Fin (3 * t + 2), ((col j).val : ℤ) := by
      have hnext_eq : cycNext t = cycShift t 1 := by funext x; rfl
      rw [hnext_eq]
      exact Fintype.sum_bijective (cycShift t 1) (cycShift_bijective t 1) _ _ (fun _ => rfl)
    linarith
  have hdvd : (3 : ℤ) ∣ ∑ j : Fin (3 * t + 2),
      (maxInc (col j) (col (cycNext t j)) +
        (((col j).val : ℤ) - ((col (cycNext t j)).val : ℤ))) := by
    refine Finset.dvd_sum fun j _ => ?_
    have h := maxInc_mod3 (col j) (col (cycNext t j))
    omega
  rw [Finset.sum_add_distrib, hzero, add_zero] at hdvd
  omega

/-- Key induction in Lemma 2.3: at most `t` bad `B_t` edges imply `cycleSum t col ≤ 3 * t`. -/
private lemma cycleSum_le (t : ℕ) :
    ∀ col : Fin (3 * t + 2) → Fin 3,
      (badEdges (btGraph t) col).card ≤ t → cycleSum t col ≤ 3 * (t : ℤ) := by
  induction t with
  | zero =>
    intro col hbad
    have hne : col ⟨0, by omega⟩ ≠ col ⟨1, by omega⟩ := by
      intro heq
      have hmem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ badEdges (btGraph 0) col := by
        rw [mem_badEdges_mk]
        exact ⟨Or.inl ⟨by change (0 : ℕ) < 1; omega,
          by change (1 - 0) % 3 = 1; omega⟩, heq⟩
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hsum : cycleSum 0 col =
        maxInc (col ⟨0, by omega⟩) (col ⟨1, by omega⟩) +
        maxInc (col ⟨1, by omega⟩) (col ⟨0, by omega⟩) := by
      simp [cycleSum, Fin.sum_univ_two, cycNext]
    rw [hsum, maxInc_pair_ne hne]
    omega
  | succ t ih =>
    intro col hbad
    let N := 3 * (t + 1) + 2
    let B : Finset (Fin N) := Finset.univ.filter (fun k => col k = col (cycNext (t + 1) k))
    by_cases hB : B = ∅
    · have hall : ∀ j : Fin N, col j ≠ col (cycNext (t + 1) j) := by
        intro j heq
        have hmem : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
        rw [hB] at hmem
        exact Finset.notMem_empty j hmem
      have hle : cycleSum (t + 1) col ≤ (N : ℤ) := by
        calc
          cycleSum (t + 1) col ≤ ∑ _j : Fin N, (1 : ℤ) :=
            Finset.sum_le_sum fun j _ => maxInc_le_one_of_ne (hall j)
          _ = (N : ℤ) := by simp
      have hmod := cycleSum_mod3 (t + 1) col
      omega
    · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
      have hB_le : B.card ≤ t + 1 := by
        let f : Fin N → Sym2 (Fin N) := fun k => s(k, cycNext (t + 1) k)
        have hf_inj : Function.Injective f := by
          intro k1 k2 heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · exfalso
            have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            simp only [cycNext] at hv1 hv2
            have hstep : ∀ x : Fin N, (x.val + 1) % N =
                if x.val + 1 < N then x.val + 1 else 0 := by
              intro x
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [show x.val + 1 = N by omega, Nat.mod_self]
            have s1 := hstep k1
            have s2 := hstep k2
            rw [s1] at hv2
            rw [s2] at hv1
            split_ifs at hv1 hv2 <;> omega
        have hsub : B.image f ⊆ badEdges (btGraph (t + 1)) col := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
          rw [mem_badEdges_mk]
          exact ⟨cycNext_adj (t + 1) k, (Finset.mem_filter.mp hk).2⟩
        calc
          B.card = (B.image f).card := (Finset.card_image_of_injective B hf_inj).symm
          _ ≤ (badEdges (btGraph (t + 1)) col).card := Finset.card_le_card hsub
          _ ≤ t + 1 := hbad
      -- Pigeonhole: find a bad cycle edge followed by 3 proper cycle edges.
      have hwin : ∃ k ∈ B,
          cycShift (t + 1) 1 k ∉ B ∧
          cycShift (t + 1) 2 k ∉ B ∧
          cycShift (t + 1) 3 k ∉ B := by
        by_contra hnone
        push Not at hnone
        have hcov : (Finset.univ : Finset (Fin N)) ⊆
            B.biUnion (fun k => {k, cycShift (t + 1) 1 k, cycShift (t + 1) 2 k}) := by
          intro x _
          rcases hB_ne with ⟨b0, hb0⟩
          have hex : ∃ d : ℕ, ∃ k ∈ B, cycShift (t + 1) d k = x := by
            refine ⟨(x.val + N - b0.val) % N, b0, hb0, ?_⟩
            ext
            simp only [cycShift, N]
            have h1 : b0.val + (x.val + N - b0.val) % N ≡ x.val [MOD N] := by
              calc
                b0.val + (x.val + N - b0.val) % N
                    ≡ b0.val + (x.val + N - b0.val) [MOD N] :=
                      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
                _ = x.val + N := by omega
                _ ≡ x.val [MOD N] := by simp [Nat.ModEq]
            rw [h1, Nat.mod_eq_of_lt x.isLt]
          classical
          set d0 := Nat.find hex with hd0_def
          rcases Nat.find_spec hex with ⟨k, hkB, hkx⟩
          rw [← hd0_def] at hkx
          have hd0_le : d0 ≤ 2 := by
            by_contra hgt
            have hnext : cycShift (t + 1) 1 k ∈ B ∨ cycShift (t + 1) 2 k ∈ B ∨
                cycShift (t + 1) 3 k ∈ B := by
              by_cases h1 : cycShift (t + 1) 1 k ∈ B
              · exact Or.inl h1
              · by_cases h2 : cycShift (t + 1) 2 k ∈ B
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (hnone k hkB h1 h2))
            rcases hnext with h1 | h2 | h3
            · exact Nat.find_min hex (show d0 - 1 < Nat.find hex by omega)
                ⟨cycShift (t + 1) 1 k, h1, by
                  rw [cycShift_add, show 1 + (d0 - 1) = d0 by omega]; exact hkx⟩
            · exact Nat.find_min hex (show d0 - 2 < Nat.find hex by omega)
                ⟨cycShift (t + 1) 2 k, h2, by
                  rw [cycShift_add, show 2 + (d0 - 2) = d0 by omega]; exact hkx⟩
            · exact Nat.find_min hex (show d0 - 3 < Nat.find hex by omega)
                ⟨cycShift (t + 1) 3 k, h3, by
                  rw [cycShift_add, show 3 + (d0 - 3) = d0 by omega]; exact hkx⟩
          refine Finset.mem_biUnion.mpr ⟨k, hkB, ?_⟩
          have hd0_cases : d0 = 0 ∨ d0 = 1 ∨ d0 = 2 := by omega
          rcases hd0_cases with h0 | h1 | h2
          · rw [h0] at hkx
            have hkx0 : k = x := by
              rw [← hkx]
              ext
              dsimp [cycShift]
              exact (Nat.mod_eq_of_lt k.isLt).symm
            simp [hkx0]
          · rw [h1] at hkx; simp [hkx]
          · rw [h2] at hkx; simp [hkx]
        have hcard_le : N ≤ 3 * B.card := by
          calc
            N = (Finset.univ : Finset (Fin N)).card := by simp
            _ ≤ (B.biUnion (fun k => {k, cycShift (t + 1) 1 k, cycShift (t + 1) 2 k})).card :=
              Finset.card_le_card hcov
            _ ≤ ∑ k ∈ B,
                  ({k, cycShift (t + 1) 1 k, cycShift (t + 1) 2 k} : Finset (Fin N)).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _k ∈ B, 3 := Finset.sum_le_sum fun _ _ => by
              calc
                ({_, _, _} : Finset (Fin N)).card ≤ ({_, _} : Finset (Fin N)).card + 1 :=
                  Finset.card_insert_le _ _
                _ ≤ ({_} : Finset (Fin N)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp
            _ = 3 * B.card := by simp [Nat.mul_comm]
        omega
      rcases hwin with ⟨k0, hk0B, hk1, hk2, hk3⟩
      -- Rotate so `k0` sits at `0`.
      let col' : Fin N → Fin 3 := col ∘ cycShift (t + 1) k0.val
      have hbad' : (badEdges (btGraph (t + 1)) col').card ≤ t + 1 := by
        rwa [badEdges_card_cycShift]
      have hsum' : cycleSum (t + 1) col' = cycleSum (t + 1) col :=
        cycleSum_cycShift (t + 1) k0.val col
      have hshift0 : ∀ a : ℕ, (ha : a < N) →
          cycShift (t + 1) k0.val ⟨a, ha⟩ = cycShift (t + 1) a k0 := by
        intro a ha
        ext
        simp only [cycShift, N]
        congr 1; omega
      have h01 : col' ⟨0, by omega⟩ = col' ⟨1, by omega⟩ := by
        have h := (Finset.mem_filter.mp hk0B).2
        simp only [col', Function.comp_apply, hshift0 0 (by omega), hshift0 1 (by omega)]
        have h0 : cycShift (t + 1) 0 k0 = k0 := by
          ext; dsimp [cycShift]; exact Nat.mod_eq_of_lt k0.isLt
        have h1 : cycShift (t + 1) 1 k0 = cycNext (t + 1) k0 := rfl
        rw [h0, h1]
        exact h
      have hnotB : ∀ a : ℕ, (ha : a < N) → (ha1 : a + 1 < N) →
          cycShift (t + 1) a k0 ∉ B → col' ⟨a, ha⟩ ≠ col' ⟨a + 1, ha1⟩ := by
        intro a ha ha1 hnot heq
        apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [col', Function.comp_apply, hshift0 a ha, hshift0 (a + 1) ha1] at heq
        rwa [cycShift_succ]
      have h12 : col' ⟨1, by omega⟩ ≠ col' ⟨2, by omega⟩ :=
        hnotB 1 (by omega) (by omega) hk1
      have h23 : col' ⟨2, by omega⟩ ≠ col' ⟨3, by omega⟩ :=
        hnotB 2 (by omega) (by omega) hk2
      have h34 : col' ⟨3, by omega⟩ ≠ col' ⟨4, by omega⟩ :=
        hnotB 3 (by omega) (by omega) hk3
      -- Apply IH to `col' ∘ btEmb t`.
      let col'' : Fin (3 * t + 2) → Fin 3 := col' ∘ btEmb t
      have hbad'' : (badEdges (btGraph t) col'').card ≤ t := by
        let g : Sym2 (Fin (3 * t + 2)) → Sym2 (Fin N) := Sym2.map (btEmb t)
        have hg_inj : Function.Injective g := Sym2.map.injective (btEmb_injective t)
        have hsub : (badEdges (btGraph t) col'').image g ⊆ badEdges (btGraph (t + 1)) col' := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
          induction e0 using Sym2.ind with
          | _ a b =>
            rw [mem_badEdges_mk] at he0
            change s(btEmb t a, btEmb t b) ∈ badEdges (btGraph (t + 1)) col'
            rw [mem_badEdges_mk]
            exact ⟨btEmb_adj t he0.1, he0.2⟩
        have h01_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈
            badEdges (btGraph (t + 1)) col' := by
          rw [mem_badEdges_mk]
          exact ⟨Or.inl ⟨by change (0 : ℕ) < 1; omega,
            by change (1 - 0) % 3 = 1; omega⟩, h01⟩
        have h01_notin : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∉
            (badEdges (btGraph t) col'').image g := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨e0, _, heq⟩
          induction e0 using Sym2.ind with
          | _ a b =>
            change s(btEmb t a, btEmb t b) = s(⟨0, by omega⟩, ⟨1, by omega⟩) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact btEmb_ne_one t b h
            · exact btEmb_ne_one t a h
        have hcard_ins : (badEdges (btGraph t) col'').card + 1 ≤
            (badEdges (btGraph (t + 1)) col').card := by
          calc
            (badEdges (btGraph t) col'').card + 1
                = ((badEdges (btGraph t) col'').image g).card + 1 := by
                  rw [Finset.card_image_of_injective _ hg_inj]
            _ = (insert s(⟨0, by omega⟩, ⟨1, by omega⟩)
                  ((badEdges (btGraph t) col'').image g)).card :=
                  (Finset.card_insert_of_notMem h01_notin).symm
            _ ≤ (badEdges (btGraph (t + 1)) col').card :=
                  Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h01_mem, hsub⟩)
        omega
      have hIH : cycleSum t col'' ≤ 3 * (t : ℤ) := ih col'' hbad''
      -- Compare `cycleSum (t + 1) col'` with `cycleSum t col''`.
      have hdiff : cycleSum (t + 1) col' - cycleSum t col'' =
          (maxInc (col' ⟨0, by omega⟩) (col' ⟨1, by omega⟩) +
           maxInc (col' ⟨1, by omega⟩) (col' ⟨2, by omega⟩) +
           maxInc (col' ⟨2, by omega⟩) (col' ⟨3, by omega⟩) +
           maxInc (col' ⟨3, by omega⟩) (col' ⟨4, by omega⟩)) -
          maxInc (col' ⟨0, by omega⟩) (col' ⟨4, by omega⟩) := by
        unfold cycleSum
        let S0 : Finset (Fin N) :=
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
        have hsplit1 : ∑ j : Fin N, maxInc (col' j) (col' (cycNext (t + 1) j)) =
            (∑ j ∈ S0, maxInc (col' j) (col' (cycNext (t + 1) j))) +
            (∑ j ∈ Finset.univ \ S0, maxInc (col' j) (col' (cycNext (t + 1) j))) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S0)]
          ring
        have hsplit2 : ∑ j : Fin (3 * t + 2), maxInc (col'' j) (col'' (cycNext t j)) =
            maxInc (col'' ⟨0, by omega⟩) (col'' (cycNext t ⟨0, by omega⟩)) +
            ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
              maxInc (col'' j) (col'' (cycNext t j)) :=
          (Finset.add_sum_erase Finset.univ
            (fun j => maxInc (col'' j) (col'' (cycNext t j))) (Finset.mem_univ _)).symm
        have hrest : ∑ j ∈ Finset.univ \ S0, maxInc (col' j) (col' (cycNext (t + 1) j)) =
            ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
              maxInc (col'' j) (col'' (cycNext t j)) := by
          symm
          refine Finset.sum_bij (fun j _ => btEmb t j) ?_ ?_ ?_ ?_
          · intro j hj
            have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S0,
              Finset.mem_insert, Finset.mem_singleton, btEmb, hj0, ↓reduceIte]
            rintro (h | h | h | h)
            · have hv : j.val + 3 = 0 := congrArg Fin.val h; omega
            · have hv : j.val + 3 = 1 := congrArg Fin.val h; omega
            · have hv : j.val + 3 = 2 := congrArg Fin.val h; omega
            · have hv : j.val + 3 = 3 := congrArg Fin.val h; omega
          · intro a _ b _ h; exact btEmb_injective t h
          · intro y hy
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S0,
              Finset.mem_insert, Finset.mem_singleton] at hy
            have hy4 : 4 ≤ y.val := by
              by_contra hlt
              apply hy
              have : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 := by omega
              rcases this with h | h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
              · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
            refine ⟨⟨y.val - 3, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            · unfold btEmb; split_ifs with h0
              · dsimp at h0; omega
              · ext; dsimp; omega
          · intro j hj
            have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hnext_eq : btEmb t (cycNext t j) = cycNext (t + 1) (btEmb t j) := by
              apply Fin.ext
              unfold btEmb
              rw [ite_eq_right hj0]
              split_ifs with h0
              · simp only [cycNext, Fin.val_mk] at h0 ⊢
                have hj_last : j.val = 3 * t + 1 := by
                  by_contra hne
                  have hlt : j.val + 1 < 3 * t + 2 := by omega
                  rw [Nat.mod_eq_of_lt hlt] at h0
                  omega
                rw [show j.val + 3 + 1 = N by omega, Nat.mod_self]
              · simp only [cycNext, Fin.val_mk] at h0 ⊢
                have hlt : j.val + 1 < 3 * t + 2 := by
                  by_contra hge
                  have heq : j.val + 1 = 3 * t + 2 := by omega
                  rw [heq, Nat.mod_self] at h0
                  exact h0 rfl
                rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show j.val + 3 + 1 < N by omega)]
            simp only [col'', Function.comp_apply, hnext_eq]
        have hS0 : ∑ j ∈ S0, maxInc (col' j) (col' (cycNext (t + 1) j)) =
            maxInc (col' ⟨0, by omega⟩) (col' ⟨1, by omega⟩) +
            maxInc (col' ⟨1, by omega⟩) (col' ⟨2, by omega⟩) +
            maxInc (col' ⟨2, by omega⟩) (col' ⟨3, by omega⟩) +
            maxInc (col' ⟨3, by omega⟩) (col' ⟨4, by omega⟩) := by
          have h01' : (⟨0, by omega⟩ : Fin N) ∉
              ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin N)) := by
            simp [Fin.ext_iff]
          have h12' : (⟨1, by omega⟩ : Fin N) ∉
              ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin N)) := by
            simp [Fin.ext_iff]
          have h23' : (⟨2, by omega⟩ : Fin N) ∉ ({⟨3, by omega⟩} : Finset (Fin N)) := by
            simp [Fin.ext_iff]
          dsimp only [S0]
          rw [Finset.sum_insert h01', Finset.sum_insert h12', Finset.sum_insert h23',
            Finset.sum_singleton]
          have hn0 : cycNext (t + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; simp [cycNext]
          have hn1 : cycNext (t + 1) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; simp [cycNext]
          have hn2 : cycNext (t + 1) ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
            ext; simp only [cycNext, Fin.val_mk]; exact Nat.mod_eq_of_lt (by omega)
          have hn3 : cycNext (t + 1) ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
            ext; simp only [cycNext, Fin.val_mk]; exact Nat.mod_eq_of_lt (by omega)
          rw [hn0, hn1, hn2, hn3]
          ring
        have h0_new : maxInc (col'' ⟨0, by omega⟩) (col'' (cycNext t ⟨0, by omega⟩)) =
            maxInc (col' ⟨0, by omega⟩) (col' ⟨4, by omega⟩) := by
          have he0 : btEmb t ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [btEmb]
          have he1 : btEmb t (cycNext t ⟨0, by omega⟩) = ⟨4, by omega⟩ := by
            ext
            simp only [btEmb, cycNext, Nat.zero_add,
              Nat.mod_eq_of_lt (show 1 < 3 * t + 2 by omega)]
            simp
          simp only [col'', Function.comp_apply, he0, he1]
        rw [hsplit1, hsplit2, hrest, hS0, h0_new]
        ring
      have hw := maxInc_window h01 h12 h23 h34
      rw [← hsum']
      push_cast
      linarith

/-- Lemma 2.3 (Andrásfai winding bound) for path increments along `0, ..., 3 * t + 1`. -/
private lemma winding_bound (t : ℕ) (col : Fin (3 * t + 2) → Fin 3)
    (hbad : (badEdges (btGraph t) col).card ≤ t)
    (inc : Fin (3 * t + 1) → ℤ)
    (hinc : ∀ j : Fin (3 * t + 1),
      (inc j = 3 ∨ inc j = 1 ∨ inc j = -1 ∨ inc j = -3) ∧
      (inc j + ((col j.castSucc).val : ℤ) - ((col j.succ).val : ℤ)) % 3 = 0 ∧
      (col j.castSucc ≠ col j.succ → |inc j| ≤ 1)) :
    |∑ j : Fin (3 * t + 1), inc j| ≤ (3 * t + 1 : ℤ) := by
  have hupper : ∀ (col' : Fin (3 * t + 2) → Fin 3) (inc' : Fin (3 * t + 1) → ℤ),
      (badEdges (btGraph t) col').card ≤ t →
      (∀ j : Fin (3 * t + 1),
        (inc' j = 3 ∨ inc' j = 1 ∨ inc' j = -1 ∨ inc' j = -3) ∧
        (inc' j + ((col' j.castSucc).val : ℤ) - ((col' j.succ).val : ℤ)) % 3 = 0 ∧
        (col' j.castSucc ≠ col' j.succ → |inc' j| ≤ 1)) →
      ∑ j : Fin (3 * t + 1), inc' j ≤ (3 * t + 1 : ℤ) := by
    intro col' inc' hbad' hinc'
    have hpt : ∀ j : Fin (3 * t + 1),
        inc' j ≤ maxInc (col' j.castSucc) (col' j.succ) := by
      intro j
      rcases hinc' j with ⟨hvals, hmod, hne⟩
      by_cases heq : col' j.castSucc = col' j.succ
      · rw [heq]; unfold maxInc; simp; rcases hvals with h | h | h | h <;> omega
      · have habs := hne heq
        have hlt1 : (col' j.castSucc).val < 3 := (col' j.castSucc).isLt
        have hlt2 : (col' j.succ).val < 3 := (col' j.succ).isLt
        unfold maxInc
        rw [ite_eq_right heq]
        split_ifs with h1 <;> rcases hvals with h | h | h | h <;> omega
    have hsplit : cycleSum t col' =
        (∑ j : Fin (3 * t + 1), maxInc (col' j.castSucc) (col' j.succ)) +
        maxInc (col' ⟨3 * t + 1, by omega⟩) (col' ⟨0, by omega⟩) := by
      unfold cycleSum
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnext : cycNext t j.castSucc = j.succ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt (show j.val + 1 < 3 * t + 2 by omega)]
        rw [hnext]
      · have hlast : Fin.last (3 * t + 1) = ⟨3 * t + 1, by omega⟩ := rfl
        have hnext : cycNext t ⟨3 * t + 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; simp [cycNext]
        rw [hlast, hnext]
    have hcyc := cycleSum_le t col' hbad'
    have hclose := maxInc_ge_neg_one (col' ⟨3 * t + 1, by omega⟩) (col' ⟨0, by omega⟩)
    have hsum_le : ∑ j : Fin (3 * t + 1), inc' j ≤
        ∑ j : Fin (3 * t + 1), maxInc (col' j.castSucc) (col' j.succ) :=
      Finset.sum_le_sum fun j _ => hpt j
    linarith
  rw [abs_le]
  refine ⟨?_, hupper col inc hbad hinc⟩
  -- Reverse the path and negate increments for the lower bound.
  let rev : Fin (3 * t + 2) → Fin (3 * t + 2) := fun k => ⟨3 * t + 1 - k.val, by omega⟩
  have hrev_inv : ∀ k, rev (rev k) = k := by intro k; ext; dsimp [rev]; omega
  have hrev_adj : ∀ a b, (btGraph t).Adj (rev a) (rev b) ↔ (btGraph t).Adj a b := by
    intro a b
    change btAdj t (rev a) (rev b) ↔ btAdj t a b
    unfold btAdj rev
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; dsimp at h1 h2; omega
    · left; dsimp at h1 h2; omega
    · right; dsimp; omega
    · left; dsimp; omega
  let colRev : Fin (3 * t + 2) → Fin 3 := col ∘ rev
  have hbadRev : (badEdges (btGraph t) colRev).card ≤ t := by
    have hcard : (badEdges (btGraph t) colRev).card = (badEdges (btGraph t) col).card := by
      refine Finset.card_bij (fun e _ => Sym2.map rev e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_badEdges_mk] at he
          change s(rev a, rev b) ∈ badEdges (btGraph t) col
          rw [mem_badEdges_mk, hrev_adj]
          exact he
      · intro e1 _ e2 _ h
        exact Sym2.map.injective (Function.LeftInverse.injective hrev_inv) h
      · intro e he
        refine ⟨Sym2.map rev e, ?_, ?_⟩
        · induction e using Sym2.ind with
          | _ a b =>
            rw [mem_badEdges_mk] at he
            change s(rev a, rev b) ∈ badEdges (btGraph t) colRev
            rw [mem_badEdges_mk, ← hrev_adj]
            simpa [colRev, Function.comp_apply, hrev_inv] using he
        · induction e using Sym2.ind with
          | _ a b => change s(rev (rev a), rev (rev b)) = s(a, b); simp [hrev_inv]
    omega
  let revJ : Fin (3 * t + 1) → Fin (3 * t + 1) := fun j => ⟨3 * t - j.val, by omega⟩
  have hrevJ_inv : ∀ j, revJ (revJ j) = j := by intro j; ext; dsimp [revJ]; omega
  let incRev : Fin (3 * t + 1) → ℤ := fun j => -inc (revJ j)
  have hincRev : ∀ j : Fin (3 * t + 1),
      (incRev j = 3 ∨ incRev j = 1 ∨ incRev j = -1 ∨ incRev j = -3) ∧
      (incRev j + ((colRev j.castSucc).val : ℤ) - ((colRev j.succ).val : ℤ)) % 3 = 0 ∧
      (colRev j.castSucc ≠ colRev j.succ → |incRev j| ≤ 1) := by
    intro j
    have he1 : rev j.castSucc = (revJ j).succ := by ext; dsimp [rev, revJ]; omega
    have he2 : rev j.succ = (revJ j).castSucc := by ext; dsimp [rev, revJ]; omega
    rcases hinc (revJ j) with ⟨hvals, hmod, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [incRev]; rcases hvals with h | h | h | h <;> omega
    · simp only [incRev, colRev, Function.comp_apply, he1, he2]; omega
    · intro h
      simp only [incRev, abs_neg]
      apply hne
      intro heq
      apply h
      simp only [colRev, Function.comp_apply, he1, he2, heq]
  have hup := hupper colRev incRev hbadRev hincRev
  have hsum_rev : ∑ j : Fin (3 * t + 1), incRev j = -(∑ j : Fin (3 * t + 1), inc j) := by
    simp only [incRev, Finset.sum_neg_distrib]
    congr 1
    exact Fintype.sum_bijective revJ
      ⟨Function.LeftInverse.injective hrevJ_inv,
        (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective hrevJ_inv)).2⟩
      _ _ (fun _ => rfl)
  linarith

/-! ## Section 5: Gap Partition and Main Theorem -/

/-- Vertex `k` of the `m`-th `q`-step gap along direction `D.a i`. -/
def gapVert {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1))
    (m : Fin (D.n / (3 * D.t + 1))) (k : Fin (3 * D.t + 2)) : ZMod D.n :=
  (((i.val + m.val * (3 * D.t + 1)) : ℕ) : ZMod D.n) +
    (k.val : ZMod D.n) * (D.a i : ZMod D.n)

private lemma gapVert_injective {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1))
    (m : Fin (D.n / (3 * D.t + 1))) : Function.Injective (gapVert D i m) := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  intro k1 k2 heq
  unfold gapVert at heq
  have h1 : (k1.val : ZMod D.n) * (D.a i : ZMod D.n) =
      (k2.val : ZMod D.n) * (D.a i : ZMod D.n) := add_left_cancel heq
  have h2 : (k1.val : ZMod D.n) = (k2.val : ZMod D.n) := by
    have hmul := congrArg (· * (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)) h1
    simpa [mul_assoc, Units.mul_inv] using hmul
  have hv := congrArg ZMod.val h2
  have hk1 : k1.val < D.n := lt_of_le_of_lt (by omega : k1.val ≤ 3 * D.t + 1) D.hq_lt
  have hk2 : k2.val < D.n := lt_of_le_of_lt (by omega : k2.val ≤ 3 * D.t + 1) D.hq_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hv
  exact Fin.ext hv

private lemma gapVert_adj {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1))
    (m : Fin (D.n / (3 * D.t + 1))) {k1 k2 : Fin (3 * D.t + 2)}
    (hadj : (btGraph D.t).Adj k1 k2) :
    (cyclicGraph D).Adj (gapVert D i m k1) (gapVert D i m k2) := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  let q := 3 * D.t + 1
  have hMq : (D.n / q) * q = D.n := Nat.div_mul_cancel D.hq_dvd
  let x : ZMod D.n := ((i.val + m.val * q : ℕ) : ZMod D.n)
  have hx_lt : i.val + m.val * q < D.n := by
    have hm : m.val + 1 ≤ D.n / q := m.isLt
    have hmul : (m.val + 1) * q ≤ (D.n / q) * q := Nat.mul_le_mul_right q hm
    have hi : i.val < q := i.isLt
    nlinarith
  have hx_mod : x.val % q = i.val := by
    dsimp only [x]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt i.isLt]
  have hfwd : ∀ a b : Fin (3 * D.t + 2), a.val < b.val → (b.val - a.val) % 3 = 1 →
      (cyclicGraph D).Adj (gapVert D i m a) (gapVert D i m b) := by
    intro a b hlt hmod
    by_cases h1 : b.val - a.val = 1
    · left
      have hdiff : gapVert D i m b - gapVert D i m a = (D.a i : ZMod D.n) := by
        unfold gapVert
        have hb : b.val = a.val + 1 := by omega
        rw [hb]
        push_cast
        ring
      rw [hdiff]
      exact D.S_has_a i
    · right; left
      refine ⟨i, x, a, ⟨b.val - a.val, by omega⟩, hx_mod, by dsimp; omega, hmod,
        by dsimp; omega, rfl, ?_⟩
      unfold gapVert
      dsimp only [x, q]
      congr 2
      congr 1
      omega
  rcases hadj with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
  · exact hfwd k1 k2 hlt hmod
  · exact (cyclicGraph D).symm.symm _ _ (hfwd k2 k1 hlt hmod)

private lemma gap_partition_bijective {r : ℕ} (D : CyclicData r) (i : Fin (3 * D.t + 1)) :
    Function.Bijective
      (fun p : Fin (D.n / (3 * D.t + 1)) × Fin (3 * D.t + 1) =>
        gapVert D i p.1 p.2.castSucc) := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  let q := 3 * D.t + 1
  have : NeZero q := ⟨by omega⟩
  have hMq : (D.n / q) * q = D.n := Nat.div_mul_cancel D.hq_dvd
  have hinj : Function.Injective
      (fun p : Fin (D.n / q) × Fin q => gapVert D i p.1 p.2.castSucc) := by
    intro ⟨m1, j1⟩ ⟨m2, j2⟩ heq
    dsimp only [gapVert] at heq
    let φ : ZMod D.n →+* ZMod q := ZMod.castHom D.hq_dvd (ZMod q)
    have hφ := congrArg φ heq
    have hφx : ∀ m : Fin (D.n / q),
        φ (((i.val + m.val * q : ℕ) : ZMod D.n)) = (i.val : ZMod q) := by
      intro m
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [map_add, map_add, map_mul, map_mul, hφx m1, hφx m2, map_natCast, map_natCast] at hφ
    have hj_mul : (j1.val : ZMod q) * φ (D.a i : ZMod D.n) =
        (j2.val : ZMod q) * φ (D.a i : ZMod D.n) := by
      simpa only [Fin.val_castSucc] using add_left_cancel hφ
    have hφinv : φ (D.a i : ZMod D.n) * φ (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hj_eq : (j1.val : ZMod q) = (j2.val : ZMod q) := by
      have hmul := congrArg (· * φ (((D.a i)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)) hj_mul
      simpa [mul_assoc, hφinv] using hmul
    have hjv := congrArg ZMod.val hj_eq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt j1.isLt, Nat.mod_eq_of_lt j2.isLt] at hjv
    have hj : j1 = j2 := Fin.ext hjv
    subst hj
    have hx_eq : ((i.val + m1.val * q : ℕ) : ZMod D.n) =
        ((i.val + m2.val * q : ℕ) : ZMod D.n) := add_right_cancel heq
    have hxv := congrArg ZMod.val hx_eq
    have hlt : ∀ m : Fin (D.n / q), i.val + m.val * q < D.n := by
      intro m
      have hm : m.val + 1 ≤ D.n / q := m.isLt
      have hmul : (m.val + 1) * q ≤ (D.n / q) * q := Nat.mul_le_mul_right q hm
      have hi : i.val < q := i.isLt
      nlinarith
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt m1), Nat.mod_eq_of_lt (hlt m2)] at hxv
    have hm : m1 = m2 :=
      Fin.ext (Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) (Nat.add_left_cancel hxv))
    subst hm
    rfl
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin (D.n / q) × Fin q) = Fintype.card (ZMod D.n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, hMq]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2

/-- Every 3-coloring of `cyclicGraph D` has strictly more than `r` monochromatic edges. -/
lemma badEdges_gt_r {r : ℕ} (D : CyclicData r) [NeZero D.n] (c : ZMod D.n → Fin 3) :
    r < (badEdges (cyclicGraph D) c).card := by
  by_contra hle
  push Not at hle
  rcases exists_proper_unit D c hle with ⟨i0, hi0⟩
  set K : ℤ := heightChar c (D.a i0)
  have hF_le : ∑ s ∈ Jset D, deficit D.n K s ≤ r := by
    calc
      ∑ s ∈ Jset D, deficit D.n K s ≤ ∑ s ∈ Jset D, badDirCount c s :=
        Finset.sum_le_sum fun s hs =>
          deficit_le_badDirCount D c hle (D.a i0) hi0 (Finset.mem_filter.mp hs).1
      _ ≤ (badEdges (cyclicGraph D) c).card := sum_badDirCount_Jset_le D c
      _ ≤ r := hle
  rcases D.cond_iv K hF_le with ⟨i, hdef_pos⟩
  rcases exists_proper_word3 D c hle (D.S_has_a i) with ⟨u1, u2, u3, hsum, hu1, hu2, hu3⟩
  have hcongr := word3_sum_congr c (D.a i0) hi0 u1 u2 u3 (D.a i : ZMod D.n) hsum hu1 hu2 hu3
  have hlo := abs_ge_of_congr_6n D.hn_pos K (D.a i : ZMod D.n) _ hcongr
  have hgt_n : (D.n : ℤ) < |∑ v : ZMod D.n, word3Inc c u1 u2 u3 v| := by
    unfold deficit at hdef_pos
    dsimp only at hdef_pos hlo
    set x : ℕ := ((K * ((D.a i : ZMod D.n).val : ℤ)) % (D.n : ℤ)).toNat
    omega
  -- Upper bound via partitioning `ZMod D.n` into `D.n / q` gaps and Lemma 2.3.
  let q := 3 * D.t + 1
  let M := D.n / q
  have hMq : M * q = D.n := Nat.div_mul_cancel D.hq_dvd
  have hgap_bound : ∀ m : Fin M,
      |∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)| ≤ (q : ℤ) := by
    intro m
    let colm : Fin (3 * D.t + 2) → Fin 3 := c ∘ gapVert D i m
    have hbadm : (badEdges (btGraph D.t) colm).card ≤ D.t := by
      let g : Sym2 (Fin (3 * D.t + 2)) → Sym2 (ZMod D.n) := Sym2.map (gapVert D i m)
      have hg_inj : Function.Injective g := Sym2.map.injective (gapVert_injective D i m)
      have hsub : (badEdges (btGraph D.t) colm).image g ⊆ badEdges (cyclicGraph D) c := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with
        | _ a b =>
          rw [mem_badEdges_mk] at he0
          change s(gapVert D i m a, gapVert D i m b) ∈ badEdges (cyclicGraph D) c
          rw [mem_badEdges_mk]
          exact ⟨gapVert_adj D i m he0.1, he0.2⟩
      calc
        (badEdges (btGraph D.t) colm).card
            = ((badEdges (btGraph D.t) colm).image g).card :=
              (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ (badEdges (cyclicGraph D) c).card := Finset.card_le_card hsub
        _ ≤ r := hle
        _ ≤ D.t := D.ht
    have hincm : ∀ j : Fin q,
        let δ := word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)
        (δ = 3 ∨ δ = 1 ∨ δ = -1 ∨ δ = -3) ∧
        (δ + ((colm j.castSucc).val : ℤ) - ((colm j.succ).val : ℤ)) % 3 = 0 ∧
        (colm j.castSucc ≠ colm j.succ → |δ| ≤ 1) := by
      intro j
      have hsucc : gapVert D i m j.succ = gapVert D i m j.castSucc + (D.a i : ZMod D.n) := by
        unfold gapVert
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      simpa only [colm, Function.comp_apply, hsucc] using
        word3Inc_props c u1 u2 u3 (D.a i : ZMod D.n) hsum hu1 hu2 hu3 (gapVert D i m j.castSucc)
    exact winding_bound D.t colm hbadm _ hincm
  have hsum_part : ∑ v : ZMod D.n, word3Inc c u1 u2 u3 v =
      ∑ m : Fin M, ∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc) := by
    rw [← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_bijective _ (gap_partition_bijective D i) _ _ (fun _ => rfl)
  have hle_n : |∑ v : ZMod D.n, word3Inc c u1 u2 u3 v| ≤ (D.n : ℤ) := by
    rw [hsum_part]
    calc
      |∑ m : Fin M, ∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)|
          ≤ ∑ m : Fin M, |∑ j : Fin q, word3Inc c u1 u2 u3 (gapVert D i m j.castSucc)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin M, (q : ℤ) := Finset.sum_le_sum fun m _ => hgap_bound m
      _ = (D.n : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact_mod_cast hMq
  omega

/-- Theorem 2.1: any `CyclicData r` (with `1 ≤ r`) produces a `(4, r)`-graph. -/
theorem erdos944_k4_of_cyclicData (r : ℕ) (hr : 1 ≤ r) (D : WS42Common.CyclicData r) :
    ∃ (V : Type 0) (G : SimpleGraph V), WS42Common.IsErdos944Prop G 4 r := by
  have : NeZero D.n := ⟨Nat.ne_of_gt D.hn_pos⟩
  refine ⟨ZMod D.n, cyclicGraph D, ?_⟩
  exact isErdos944Prop_of_punctured_and_badEdges (cyclicGraph D) 4 r (by omega) hr
    (fun v => ⟨puncturedColor D v, puncturedColor_valid D v⟩)
    (fun c => badEdges_gt_r D c)

end WS42K4Graph
